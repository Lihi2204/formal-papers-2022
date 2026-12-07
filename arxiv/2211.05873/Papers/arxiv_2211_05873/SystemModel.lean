module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadaf Ul Zuhra, Samir M. Perlaza, H.
   Vincent Poor, Mikael Skoglund, "Information-Energy Regions in the Finite Block-Length Regime
   with Finite Channel Inputs", arXiv:2211.05873 (v2), https://arxiv.org/abs/2211.05873.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import PaperLib.Combinatorics.Enumerative.Multinomial.Deficient
import Mathlib.Analysis.Complex.Order
import TauCeti.MeasureTheory.Measure.Real

/-!
# System Model for Finite Block-Length Simultaneous Information and Energy Transmission

This module formalizes the system model for finite block-length simultaneous information and energy
transmission (SIET) over a discrete-time complex additive white Gaussian noise (AWGN) channel with
finite channel input alphabets under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_05873.NmCode`: an `(n, M, 𝒳, P)`-code with positive block-length `n`,
  positive codebook size `M`, finite complex constellation `𝒳`, peak-amplitude constraint `P > 0`,
  injective codewords in `𝒳^n` bounded by `P`, and pairwise disjoint measurable decoding regions.
- `Papers.arxiv_2211_05873.codewordCount`, `Papers.arxiv_2211_05873.codewordTypeReal`,
  `Papers.arxiv_2211_05873.codewordTypePMF`, `Papers.arxiv_2211_05873.codeTypeReal`,
  `Papers.arxiv_2211_05873.codeTypePMF`, `Papers.arxiv_2211_05873.codeTypeSupport`,
  `Papers.arxiv_2211_05873.IsConstantComposition`: empirical codeword types, average code type,
  type support, and constant composition codes.
- `Papers.arxiv_2211_05873.typeClassFinset`,
  `Papers.arxiv_2211_05873.card_typeClassFinset_eq_multinomial`,
  `Papers.arxiv_2211_05873.card_le_typeClassFinset`: exact multinomial cardinality of a
  type class and upper bound on `M`.
- `Papers.arxiv_2211_05873.infoRate`: information transmission rate `(log_2 M) / n`.
- `Papers.arxiv_2211_05873.channelCov`, `Papers.arxiv_2211_05873.channelMeasure`,
  `Papers.arxiv_2211_05873.channelPDFReal`, `Papers.arxiv_2211_05873.codewordDEP`,
  `Papers.arxiv_2211_05873.avgDEP`, `Papers.arxiv_2211_05873.mapDecodingSet`: complex AWGN
  channel law, Gaussian density, decoding error probability (DEP), and MAP decision regions.
- `Papers.arxiv_2211_05873.codewordEnergy`, `Papers.arxiv_2211_05873.codeEnergy`,
  `Papers.arxiv_2211_05873.avgEOP`: non-linear harvested energy and energy outage probability
  (EOP).
- `Papers.arxiv_2211_05873.NmEDCode`, `Papers.arxiv_2211_05873.nonempty_nmEDCode_witness`:
  `(n, M, 𝒳, P, ε, B, δ)`-codes and an explicit non-degenerate intended-domain witness.

## Source correspondence

`SIETjournalv10_nocolor.tex` (,
`arXiv:2211.05873v2`):
- , : `NmCode`.
- , , , :
  `codewordTypeReal`, `codewordTypePMF`, `codeTypeReal`, `codeTypePMF`,
  `IsConstantComposition`.
- : `infoRate`.
- , , , ,
  , , , :
  `channelMeasure`, `channelPDFReal`, `channelMeasure_eq_withDensity`, `mapDecodingSet`,
  `codewordDEP`, `codewordDEP_eq_one_sub_setIntegral`, `avgDEP`.
- , , , ,
  : `codewordEnergy`, `codeEnergy`, `avgEOP`.
- : `NmEDCode`.

## Formalization Notes

None for the system model (`DefNmCode`, `DefHC`, `def:nmed_code`); distinct codewords
(`Function.Injective codeword`) and measurability of decoding regions are made explicit as
standard structural assumptions required by `M ≤ L^n` and Lebesgue integration.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix ComplexOrder

namespace Papers.arxiv_2211_05873

/-! ### Codes and alphabets -/

/-- An `(n, M, 𝒳, P)`-code for finite block-length SIET over an AWGN channel with finite complex
input alphabet `𝒳`, block-length `n > 0`, codebook size `M > 0`, peak-amplitude constraint `P > 0`,
injective codewords, and pairwise disjoint measurable decoding regions. -/
@[ext]
structure NmCode where
  /-- Number of channel uses (block length). -/
  n : ℕ
  /-- Positivity of block length. -/
  n_pos : 0 < n
  /-- Number of messages in the codebook. -/
  M : ℕ
  /-- Positivity of codebook size. -/
  M_pos : 0 < M
  /-- Finite set of complex channel input symbols. -/
  X : Finset ℂ
  /-- Peak-amplitude constraint `P > 0`. -/
  P : ℝ
  /-- Positivity of peak-amplitude constraint. -/
  P_pos : 0 < P
  /-- Codeword encoder mapping each message index to a length-`n` complex vector. -/
  codeword : Fin M → Fin n → ℂ
  /-- Every codeword symbol belongs to the input alphabet `X`. -/
  codeword_mem : ∀ i m, codeword i m ∈ X
  /-- Distinct messages are assigned distinct codewords. -/
  codeword_injective : Function.Injective codeword
  /-- Peak-amplitude bound `‖u_m(i)‖ ≤ P` for every codeword symbol. -/
  codeword_norm_le : ∀ i m, ‖codeword i m‖ ≤ P
  /-- Decoding region `𝒟_i ⊆ ℂ^n` associated with message `i`. -/
  decodingSet : Fin M → Set (Fin n → ℂ)
  /-- Measurability of each decoding region. -/
  decodingSet_measurable : ∀ i, MeasurableSet (decodingSet i)
  /-- Pairwise disjointness of distinct decoding regions. -/
  decodingSet_disjoint : ∀ ⦃i j : Fin M⦄, i ≠ j → Disjoint (decodingSet i) (decodingSet j)

namespace NmCode

/-- The input alphabet `C.X` of any `NmCode` is nonempty. -/
theorem alphabet_nonempty (C : NmCode) : C.X.Nonempty :=
  ⟨C.codeword ⟨0, C.M_pos⟩ ⟨0, C.n_pos⟩, C.codeword_mem ⟨0, C.M_pos⟩ ⟨0, C.n_pos⟩⟩

/-- The cardinality of the input alphabet `C.X` is strictly positive. -/
theorem alphabet_card_pos (C : NmCode) : 0 < C.X.card :=
  C.alphabet_nonempty.card_pos

/-- Instance witnessing nonemptiness of the subtype `↥C.X`. -/
instance instNonemptyAlphabet (C : NmCode) : Nonempty ↥C.X :=
  C.alphabet_nonempty.coe_sort

/-- The codebook size `C.M` cannot exceed `C.X.card ^ C.n`. -/
theorem card_le_alphabet_pow (C : NmCode) : C.M ≤ C.X.card ^ C.n := by
  let f : Fin C.M → (Fin C.n → ↥C.X) := fun i m ↦ ⟨C.codeword i m, C.codeword_mem i m⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply C.codeword_injective
    funext m
    exact congrArg Subtype.val (congrFun hij m)
  have hcard := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using hcard

/-- If `C.M ≥ 2`, the input alphabet contains at least two distinct symbols. -/
theorem alphabet_nontrivial_of_two_le_M (C : NmCode) (hM : 2 ≤ C.M) : 2 ≤ C.X.card := by
  by_contra hlt
  have hle : C.X.card ≤ 1 := by omega
  have hpow : C.X.card ^ C.n ≤ 1 := by
    calc
      C.X.card ^ C.n ≤ 1 ^ C.n := Nat.pow_le_pow_left hle C.n
      _ = 1 := one_pow C.n
  linarith [C.card_le_alphabet_pow]

end NmCode

/-! ### Empirical types and constant composition codes -/

/-- Multiplicity of symbol `x` in codeword `i` of `C`. -/
def codewordCount (C : NmCode) (i : Fin C.M) (x : ℂ) : ℕ :=
  let _ := Classical.decPred fun m : Fin C.n ↦ C.codeword i m = x
  (Finset.univ.filter fun m : Fin C.n ↦ C.codeword i m = x).card

/-- Definitional equation for `codewordCount`. -/
theorem codewordCount_def (C : NmCode) (i : Fin C.M) (x : ℂ)
    [DecidablePred fun m : Fin C.n ↦ C.codeword i m = x] :
    codewordCount C i x =
      (Finset.univ.filter fun m : Fin C.n ↦ C.codeword i m = x).card := by
  simp only [codewordCount]
  congr 1
  ext m
  simp

/-- Indicator-sum characterization of `codewordCount`. -/
theorem codewordCount_eq_sum_ite (C : NmCode) (i : Fin C.M) (x : ℂ)
    [DecidablePred fun m : Fin C.n ↦ C.codeword i m = x] :
    (codewordCount C i x : ℝ) =
      ∑ m : Fin C.n, if C.codeword i m = x then (1 : ℝ) else 0 := by
  rw [codewordCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs <;> norm_num

/-- Sum of `codewordCount` over `C.X` equals the block length `C.n`. -/
@[simp, grind =]
theorem sum_codewordCount (C : NmCode) (i : Fin C.M) :
    ∑ x ∈ C.X, codewordCount C i x = C.n := by
  classical
  simp_rw [codewordCount_def]
  rw [← Finset.card_biUnion (fun x _ y _ hxy ↦ Finset.disjoint_filter.mpr fun m _ hmx hmy ↦
    hxy (hmx.symm.trans hmy))]
  have huniv : C.X.biUnion (fun x ↦ Finset.univ.filter fun m : Fin C.n ↦ C.codeword i m = x) =
      Finset.univ := by
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨C.codeword i m, C.codeword_mem i m, rfl⟩
  rw [huniv, Finset.card_fin]

/-- A symbol outside `C.X` has count zero in every codeword. -/
@[simp, grind =]
theorem codewordCount_eq_zero_of_notMem (C : NmCode) (i : Fin C.M) {x : ℂ} (hx : x ∉ C.X) :
    codewordCount C i x = 0 := by
  classical
  rw [codewordCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m _ hm
  exact hx (hm ▸ C.codeword_mem i m)

/-- Real-valued empirical type `P_{u(i)}(x)` of codeword `i`. -/
def codewordTypeReal (C : NmCode) (i : Fin C.M) (x : ℂ) : ℝ :=
  (codewordCount C i x : ℝ) / C.n

/-- Definitional equation for `codewordTypeReal`. -/
theorem codewordTypeReal_def (C : NmCode) (i : Fin C.M) (x : ℂ) :
    codewordTypeReal C i x = (codewordCount C i x : ℝ) / C.n :=
  rfl

/-- `codewordTypeReal` is nonnegative everywhere. -/
theorem codewordTypeReal_nonneg (C : NmCode) (i : Fin C.M) (x : ℂ) :
    0 ≤ codewordTypeReal C i x := by
  rw [codewordTypeReal_def]
  positivity

/-- Sum of `codewordTypeReal C i` over `C.X` equals `1`. -/
@[simp, grind =]
theorem sum_codewordTypeReal (C : NmCode) (i : Fin C.M) :
    ∑ x ∈ C.X, codewordTypeReal C i x = 1 := by
  simp only [codewordTypeReal_def, ← Finset.sum_div, ← Nat.cast_sum, sum_codewordCount]
  exact div_self (Nat.cast_ne_zero.mpr C.n_pos.ne')

/-- A symbol outside `C.X` has zero empirical probability in every codeword. -/
@[simp, grind =]
theorem codewordTypeReal_eq_zero_of_notMem (C : NmCode) (i : Fin C.M) {x : ℂ} (hx : x ∉ C.X) :
    codewordTypeReal C i x = 0 := by
  simp [codewordTypeReal_def, codewordCount_eq_zero_of_notMem C i hx]

/-- Empirical type `P_{u(i)}` as a `PMF` on the alphabet subtype `↥C.X`. -/
def codewordTypePMF (C : NmCode) (i : Fin C.M) : PMF ↥C.X :=
  PMF.ofFintype (fun x : ↥C.X ↦ (codewordCount C i x.1 : ℝ≥0∞) / C.n) (by
    rw [show (∑ x : ↥C.X, (codewordCount C i x.1 : ℝ≥0∞) / C.n) =
        ∑ x : ↥C.X, (codewordCount C i x.1 : ℝ≥0∞) * (C.n : ℝ≥0∞)⁻¹ from by
      simp only [div_eq_mul_inv]]
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    have hsum : ∑ x : ↥C.X, codewordCount C i x.1 = C.n := by
      rw [← sum_codewordCount C i, ← Finset.sum_coe_sort C.X]
    rw [hsum, ← div_eq_mul_inv]
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr C.n_pos.ne') (ENNReal.natCast_ne_top C.n))

/-- Pointwise evaluation of `codewordTypePMF`. -/
@[simp, grind =]
theorem codewordTypePMF_apply (C : NmCode) (i : Fin C.M) (x : ↥C.X) :
    codewordTypePMF C i x = (codewordCount C i x.1 : ℝ≥0∞) / C.n :=
  rfl

/-- Real value of `codewordTypePMF` matches `codewordTypeReal`. -/
@[grind =]
theorem toReal_codewordTypePMF (C : NmCode) (i : Fin C.M) (x : ↥C.X) :
    (codewordTypePMF C i x).toReal = codewordTypeReal C i x.1 := by
  rw [codewordTypePMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    codewordTypeReal_def]

/-- Average real-valued code type `P_𝒞(x) = (1 / M) ∑_{i=1}^M P_{u(i)}(x)`. -/
def codeTypeReal (C : NmCode) (x : ℂ) : ℝ :=
  (∑ i : Fin C.M, codewordTypeReal C i x) / C.M

/-- Definitional equation for `codeTypeReal`. -/
theorem codeTypeReal_def (C : NmCode) (x : ℂ) :
    codeTypeReal C x = (∑ i : Fin C.M, codewordTypeReal C i x) / C.M :=
  rfl

/-- `codeTypeReal` is nonnegative everywhere. -/
theorem codeTypeReal_nonneg (C : NmCode) (x : ℂ) : 0 ≤ codeTypeReal C x := by
  rw [codeTypeReal_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ codewordTypeReal_nonneg C i x)
    (Nat.cast_nonneg C.M)

/-- `codeTypeReal C x ≤ 1` for every `x : ℂ`. -/
theorem codeTypeReal_le_one (C : NmCode) (x : ℂ) : codeTypeReal C x ≤ 1 := by
  rw [codeTypeReal_def]
  have hM : (0 : ℝ) < C.M := Nat.cast_pos.mpr C.M_pos
  rw [div_le_one hM]
  calc
    ∑ i : Fin C.M, codewordTypeReal C i x
        ≤ ∑ _i : Fin C.M, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [codewordTypeReal_def]
          have hn : (0 : ℝ) < C.n := Nat.cast_pos.mpr C.n_pos
          rw [div_le_one hn]
          have hcard : codewordCount C i x ≤ C.n := by
            classical
            have hsub := Finset.card_le_univ
              (Finset.univ.filter fun m : Fin C.n ↦ C.codeword i m = x)
            simpa [codewordCount_def, Fintype.card_fin] using hsub
          exact Nat.cast_le.mpr hcard
    _ = C.M := by simp

/-- Sum of `codeTypeReal C` over `C.X` equals `1`. -/
@[simp, grind =]
theorem sum_codeTypeReal (C : NmCode) : ∑ x ∈ C.X, codeTypeReal C x = 1 := by
  simp only [codeTypeReal_def, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [sum_codewordTypeReal, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.mpr C.M_pos.ne')

/-- A symbol outside `C.X` has zero average probability in the code. -/
@[simp, grind =]
theorem codeTypeReal_eq_zero_of_notMem (C : NmCode) {x : ℂ} (hx : x ∉ C.X) :
    codeTypeReal C x = 0 := by
  simp [codeTypeReal_def, codewordTypeReal_eq_zero_of_notMem _ _ hx]

/-- Average code type `P_𝒞` as a `PMF` on the alphabet subtype `↥C.X`. -/
def codeTypePMF (C : NmCode) : PMF ↥C.X :=
  PMF.ofFintype
    (fun x : ↥C.X ↦
      ((∑ i : Fin C.M, codewordCount C i x.1 : ℕ) : ℝ≥0∞) / ((C.M * C.n : ℕ) : ℝ≥0∞))
    (by
      rw [show (∑ x : ↥C.X, ((∑ i : Fin C.M, codewordCount C i x.1 : ℕ) : ℝ≥0∞) /
            ((C.M * C.n : ℕ) : ℝ≥0∞)) =
          ∑ x : ↥C.X, ((∑ i : Fin C.M, codewordCount C i x.1 : ℕ) : ℝ≥0∞) *
            ((C.M * C.n : ℕ) : ℝ≥0∞)⁻¹ from by
        simp only [div_eq_mul_inv]]
      rw [← Finset.sum_mul, ← Nat.cast_sum, Finset.sum_comm]
      have hsum : ∑ i : Fin C.M, ∑ x : ↥C.X, codewordCount C i x.1 = C.M * C.n := by
        have hin : ∀ i : Fin C.M, ∑ x : ↥C.X, codewordCount C i x.1 = C.n := fun i ↦ by
          rw [← sum_codewordCount C i, ← Finset.sum_coe_sort C.X]
        simp_rw [hin]
        simp [Finset.sum_const, smul_eq_mul]
      rw [hsum, ← div_eq_mul_inv]
      exact ENNReal.div_self (Nat.cast_ne_zero.mpr (Nat.mul_pos C.M_pos C.n_pos).ne')
        (ENNReal.natCast_ne_top _))

/-- Pointwise evaluation of `codeTypePMF`. -/
@[simp, grind =]
theorem codeTypePMF_apply (C : NmCode) (x : ↥C.X) :
    codeTypePMF C x =
      ((∑ i : Fin C.M, codewordCount C i x.1 : ℕ) : ℝ≥0∞) / ((C.M * C.n : ℕ) : ℝ≥0∞) :=
  rfl

/-- Real value of `codeTypePMF` matches `codeTypeReal`. -/
@[grind =]
theorem toReal_codeTypePMF (C : NmCode) (x : ↥C.X) :
    (codeTypePMF C x).toReal = codeTypeReal C x.1 := by
  rw [codeTypePMF_apply, codeTypeReal_def]
  simp_rw [codewordTypeReal_def, ← Finset.sum_div, ← Nat.cast_sum]
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_mul, div_div,
    mul_comm (C.n : ℝ) (C.M : ℝ)]

/-- Support of the average code type `codeTypeReal C` inside `C.X`. -/
def codeTypeSupport (C : NmCode) : Finset ℂ :=
  let _ := Classical.decPred fun x ↦ 0 < codeTypeReal C x
  C.X.filter fun x ↦ 0 < codeTypeReal C x

/-- Membership characterization for `codeTypeSupport`. -/
@[simp, grind =]
theorem mem_codeTypeSupport (C : NmCode) (x : ℂ) :
    x ∈ codeTypeSupport C ↔ x ∈ C.X ∧ 0 < codeTypeReal C x := by
  classical
  simp only [codeTypeSupport]
  rw [Finset.mem_filter]

/-- `codeTypeSupport C` is a subset of `C.X`. -/
theorem codeTypeSupport_subset (C : NmCode) : codeTypeSupport C ⊆ C.X := by
  intro x hx
  exact (mem_codeTypeSupport C x |>.mp hx).1

/-- `codeTypeSupport C` is nonempty since `∑ x ∈ C.X, codeTypeReal C x = 1`. -/
theorem codeTypeSupport_nonempty (C : NmCode) : (codeTypeSupport C).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hzero : ∀ x ∈ C.X, codeTypeReal C x = 0 := by
    intro x hx
    have hnot : x ∉ codeTypeSupport C := by simp [hemp]
    rw [mem_codeTypeSupport] at hnot
    push Not at hnot
    exact le_antisymm (hnot hx) (codeTypeReal_nonneg C x)
  have hsum := sum_codeTypeReal C
  rw [Finset.sum_eq_zero hzero] at hsum
  norm_num at hsum

/-- Sum of `codeTypeReal C` over `codeTypeSupport C` equals `1`. -/
@[simp, grind =]
theorem sum_codeTypeReal_support (C : NmCode) :
    ∑ x ∈ codeTypeSupport C, codeTypeReal C x = 1 := by
  rw [← sum_codeTypeReal C]
  refine Finset.sum_subset (codeTypeSupport_subset C) fun x hx hnot ↦ ?_
  rw [mem_codeTypeSupport] at hnot
  push Not at hnot
  exact le_antisymm (hnot hx) (codeTypeReal_nonneg C x)

/-- Constant-composition property: every codeword induces the same empirical type as `P_𝒞`. -/
def IsConstantComposition (C : NmCode) : Prop :=
  ∀ i : Fin C.M, ∀ x ∈ C.X, codewordTypeReal C i x = codeTypeReal C x

/-- Definitional equation for `IsConstantComposition`. -/
theorem isConstantComposition_def (C : NmCode) :
    IsConstantComposition C =
      (∀ i : Fin C.M, ∀ x ∈ C.X, codewordTypeReal C i x = codeTypeReal C x) :=
  rfl

/-- Equivalence characterization for `IsConstantComposition`. -/
@[simp, grind =]
theorem isConstantComposition_iff {C : NmCode} :
    IsConstantComposition C ↔
      ∀ i : Fin C.M, ∀ x ∈ C.X, codewordTypeReal C i x = codeTypeReal C x :=
  Iff.rfl

/-- Characterization of `IsConstantComposition` in terms of `PMF` equality. -/
theorem isConstantComposition_iff_pmf (C : NmCode) :
    IsConstantComposition C ↔ ∀ i : Fin C.M, codewordTypePMF C i = codeTypePMF C := by
  constructor
  · intro h i
    ext x
    rw [← ENNReal.ofReal_toReal ((codewordTypePMF C i).apply_ne_top x),
      ← ENNReal.ofReal_toReal ((codeTypePMF C).apply_ne_top x),
      toReal_codewordTypePMF, toReal_codeTypePMF, h i x.1 x.2]
  · intro h i x hx
    have hpmf := congrArg (fun p : PMF ↥C.X ↦ (p ⟨x, hx⟩).toReal) (h i)
    rw [toReal_codewordTypePMF, toReal_codeTypePMF] at hpmf
    exact hpmf

/-- In a constant-composition code, all codewords have identical symbol counts. -/
theorem codewordCount_const_of_isConstantComposition {C : NmCode} (hCC : IsConstantComposition C)
    (i j : Fin C.M) (x : ℂ) : codewordCount C i x = codewordCount C j x := by
  by_cases hx : x ∈ C.X
  · have hi := hCC i x hx
    have hj := hCC j x hx
    have hn : (C.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr C.n_pos.ne'
    have heq : codewordTypeReal C i x = codewordTypeReal C j x := hi.trans hj.symm
    simp only [codewordTypeReal_def, div_eq_div_iff hn hn] at heq
    exact Nat.cast_injective (mul_right_cancel₀ hn heq)
  · simp [codewordCount_eq_zero_of_notMem, hx]

/-- For a constant-composition code, `n * P_𝒞(x)` is an integer equal to `codewordCount C i x`. -/
theorem natCast_mul_codeTypeReal_eq_codewordCount {C : NmCode} (hCC : IsConstantComposition C)
    (i : Fin C.M) (x : ℂ) : (C.n : ℝ) * codeTypeReal C x = codewordCount C i x := by
  by_cases hx : x ∈ C.X
  · rw [← hCC i x hx, codewordTypeReal_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr C.n_pos.ne')]
  · simp [codeTypeReal_eq_zero_of_notMem _ hx, codewordCount_eq_zero_of_notMem _ _ hx]

/-- In a constant-composition code, symbol-summed empirical weights coincide across codewords. -/
theorem sum_filter_codewordTypeReal_eq_codeTypeReal {C : NmCode} (hCC : IsConstantComposition C)
    (i : Fin C.M) (S : Finset ℂ) (hS : S ⊆ C.X) :
    ∑ x ∈ S, codewordTypeReal C i x = ∑ x ∈ S, codeTypeReal C x :=
  Finset.sum_congr rfl fun x hx ↦ hCC i x (hS hx)

/-! ### Type classes and multinomial cardinality -/

/-- The finset of all length-`n` vectors in `X^n` having exact symbol multiplicity profile `k`. -/
def typeClassFinset (n : ℕ) (X : Finset ℂ) (k : ↥X → ℕ) : Finset (Fin n → ↥X) :=
  let _ := Classical.decEq ℂ
  Finset.univ.filter fun u : Fin n → ↥X ↦
    ∀ x : ↥X, (Finset.univ.filter fun m : Fin n ↦ u m = x).card = k x

/-- Membership characterization for `typeClassFinset`. -/
@[simp, grind =]
theorem mem_typeClassFinset {n : ℕ} {X : Finset ℂ} {k : ↥X → ℕ} {u : Fin n → ↥X} :
    u ∈ typeClassFinset n X k ↔
      ∀ x : ↥X,
        (let _ := Classical.decEq ℂ
         Finset.univ.filter fun m : Fin n ↦ u m = x).card = k x := by
  simp only [typeClassFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every constant-composition codeword lies in the type class defined by its counts. -/
theorem codeword_mem_typeClassFinset {C : NmCode} (hCC : IsConstantComposition C) (i : Fin C.M) :
    (fun m : Fin C.n ↦ (⟨C.codeword i m, C.codeword_mem i m⟩ : ↥C.X)) ∈
      typeClassFinset C.n C.X (fun x : ↥C.X ↦ codewordCount C ⟨0, C.M_pos⟩ x.1) := by
  classical
  rw [mem_typeClassFinset]
  intro x
  rw [codewordCount_const_of_isConstantComposition hCC ⟨0, C.M_pos⟩ i x.1]
  rw [codewordCount_def]
  congr 1
  ext m
  simp [Subtype.ext_iff]

/-- Exact multinomial cardinality `n! / ∏_{x ∈ X} k(x)!` of a type class when `∑ x, k(x) = n`. -/
theorem card_typeClassFinset_eq_multinomial (n : ℕ) (X : Finset ℂ) (k : ↥X → ℕ)
    (hk : ∑ x : ↥X, k x = n) :
    (typeClassFinset n X k).card = Nat.multinomial Finset.univ k := by
  classical
  let L : ↥X → Finset (WithZero ↥X) := fun x ↦ {(x : WithZero ↥X)}
  have hL : PaperLib.Finset.IsDisjointNonzeroPalettes L := by
    refine PaperLib.Finset.isDisjointNonzeroPalettes_iff.mpr ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
    · simp [L]
    · simp only [L, Finset.disjoint_singleton]
      intro heq
      exact hxy (WithZero.coe_injective heq)
  have hcard_mp : (PaperLib.Finset.multiPaletteVectors (Fin n) L k).card =
      Nat.multinomial Finset.univ k := by
    rw [PaperLib.Finset.card_multiPaletteVectors hL k]
    have hprod : ∏ x : ↥X, (L x).card ^ k x = 1 := by simp [L]
    have hsum_le : ∑ x : ↥X, k x ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin, hk]
    rw [hprod, mul_one, PaperLib.Nat.deficientMultinomial_of_le hsum_le, Fintype.card_fin, hk,
      Nat.choose_self, one_mul]
  rw [← hcard_mp]
  let emb : (Fin n → ↥X) → Fin n → WithZero ↥X := fun u m ↦ (u m : WithZero ↥X)
  refine Finset.card_nbij emb ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_coe, mem_typeClassFinset] at hu
    rw [Finset.mem_coe, PaperLib.Finset.mem_multiPaletteVectors]
    refine ⟨fun m ↦ Or.inr ⟨u m, by simp [emb, L]⟩, fun x ↦ ?_⟩
    rw [← hu x]
    congr 1
    ext m
    simp [emb, L]
  · intro u₁ _ u₂ _ hEq
    funext m
    exact WithZero.coe_injective (congrFun hEq m)
  · intro v hv
    rw [Finset.mem_coe] at hv
    have hham := PaperLib.Finset.hammingNorm_eq_sum_of_mem_multiPaletteVectors hL hv
    rw [hk] at hham
    have hsupp_card : (Finset.univ.filter fun m : Fin n ↦ v m ≠ 0).card =
        (Finset.univ : Finset (Fin n)).card := by
      simpa [hammingNorm] using hham
    have hall_nz : ∀ m : Fin n, v m ≠ 0 := by
      intro m
      have heq : (Finset.univ.filter fun m : Fin n ↦ v m ≠ 0) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hsupp_card)
      have hm : m ∈ Finset.univ.filter fun m : Fin n ↦ v m ≠ 0 := heq.symm ▸ Finset.mem_univ m
      exact (Finset.mem_filter.mp hm).2
    have hv_mem := (PaperLib.Finset.mem_multiPaletteVectors.mp hv).1
    have hv_card := (PaperLib.Finset.mem_multiPaletteVectors.mp hv).2
    have hex : ∀ m : Fin n, ∃ x : ↥X, (x : WithZero ↥X) = v m := fun m ↦ by
      rcases hv_mem m with h0 | ⟨x, hx⟩
      · exact absurd h0 (hall_nz m)
      · exact ⟨x, (Finset.mem_singleton.mp hx).symm⟩
    let u : Fin n → ↥X := fun m ↦ (hex m).choose
    have hu_eq : emb u = v := funext fun m ↦ (hex m).choose_spec
    refine ⟨u, ?_, hu_eq⟩
    rw [Finset.mem_coe, mem_typeClassFinset]
    intro x
    rw [← hv_card x]
    congr 1
    ext m
    have hm : (u m : WithZero ↥X) = v m := (hex m).choose_spec
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, L, Finset.mem_singleton, ← hm, WithZero.coe_inj]

/-- A constant-composition codebook size `C.M` is bounded by the type-class cardinality
`n! / ∏_{x ∈ X} (codewordCount C 0 x)!`. -/
theorem card_le_typeClassFinset {C : NmCode} (hCC : IsConstantComposition C) :
    C.M ≤ Nat.multinomial Finset.univ (fun x : ↥C.X ↦ codewordCount C ⟨0, C.M_pos⟩ x.1) := by
  let k : ↥C.X → ℕ := fun x ↦ codewordCount C ⟨0, C.M_pos⟩ x.1
  have hk : ∑ x : ↥C.X, k x = C.n := by
    simpa [k, ← Finset.sum_coe_sort C.X] using sum_codewordCount C ⟨0, C.M_pos⟩
  rw [← card_typeClassFinset_eq_multinomial C.n C.X k hk]
  let enc : Fin C.M → Fin C.n → ↥C.X := fun i m ↦ ⟨C.codeword i m, C.codeword_mem i m⟩
  have henc_inj : Function.Injective enc := fun i j hij ↦ by
    apply C.codeword_injective
    funext m
    exact congrArg Subtype.val (congrFun hij m)
  have hle : Fintype.card (Fin C.M) ≤ (typeClassFinset C.n C.X k).card := by
    have hinj := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin C.M))) enc
      (fun i _ ↦ codeword_mem_typeClassFinset hCC i) (fun i _ j _ hij ↦ henc_inj hij)
    simpa [k] using hinj
  simpa using hle

/-! ### Information transmission rate -/

/-- Information transmission rate `R(𝒞) = (log_2 M) / n` in bits per channel use. -/
def infoRate (C : NmCode) : ℝ :=
  Real.logb 2 C.M / C.n

/-- Definitional equation for `infoRate`. -/
theorem infoRate_def (C : NmCode) : infoRate C = Real.logb 2 C.M / C.n :=
  rfl

/-- `infoRate` is nonnegative for every `NmCode`. -/
theorem infoRate_nonneg (C : NmCode) : 0 ≤ infoRate C := by
  rw [infoRate_def]
  have hM1 : (1 : ℝ) ≤ C.M := Nat.one_le_cast.mpr C.M_pos
  exact div_nonneg (Real.logb_nonneg (by norm_num) hM1) (Nat.cast_nonneg C.n)

/-- `infoRate C ≤ log_2 |C.X|` for every `NmCode`. -/
theorem infoRate_le_logb_card (C : NmCode) : infoRate C ≤ Real.logb 2 C.X.card := by
  rw [infoRate_def]
  have hn_pos : (0 : ℝ) < C.n := Nat.cast_pos.mpr C.n_pos
  have hM_pos : (0 : ℝ) < C.M := Nat.cast_pos.mpr C.M_pos
  have hpow : (C.M : ℝ) ≤ (C.X.card : ℝ) ^ C.n := by exact_mod_cast C.card_le_alphabet_pow
  have hlog : Real.logb 2 C.M ≤ Real.logb 2 ((C.X.card : ℝ) ^ C.n) :=
    Real.logb_le_logb_of_le (by norm_num) hM_pos hpow
  rw [Real.logb_pow] at hlog
  exact (div_le_iff₀ hn_pos).mpr (by linarith)

/-! ### Complex AWGN channel law and decoding error probability -/

/-- Complex AWGN covariance matrix `σ^2 • I_n`. -/
def channelCov (n : ℕ) (σ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)

/-- Definitional equation for `channelCov`. -/
theorem channelCov_def (n : ℕ) (σ : ℝ) :
    channelCov n σ = ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) :=
  rfl

/-- For `σ > 0`, `channelCov n σ` is Hermitian positive definite. -/
theorem channelCov_posDef (n : ℕ) {σ : ℝ} (hσ : 0 < σ) : (channelCov n σ).PosDef := by
  have hc : (0 : ℂ) < ((σ ^ 2 : ℝ) : ℂ) := Complex.zero_lt_real.mpr (sq_pos_of_pos hσ)
  simpa [channelCov_def] using (Matrix.PosDef.one (n := Fin n) (R := ℂ)).smul hc

/-- For any `σ`, `channelCov n σ` is Hermitian positive semidefinite. -/
theorem channelCov_posSemidef (n : ℕ) (σ : ℝ) : (channelCov n σ).PosSemidef := by
  have hc : (0 : ℂ) ≤ ((σ ^ 2 : ℝ) : ℂ) := Complex.zero_le_real.mpr (sq_nonneg σ)
  simpa [channelCov_def] using (Matrix.PosSemidef.one (n := Fin n) (R := ℂ)).smul hc

/-- Channel output distribution on `Fin C.n → ℂ` given transmitted codeword `i` and noise
variance parameter `σ > 0`. -/
def channelMeasure (C : NmCode) (σ : ℝ) (i : Fin C.M) : Measure (Fin C.n → ℂ) :=
  properComplexGaussianMeasure (C.codeword i) (channelCov C.n σ)

/-- Definitional equation for `channelMeasure`. -/
theorem channelMeasure_def (C : NmCode) (σ : ℝ) (i : Fin C.M) :
    channelMeasure C σ i = properComplexGaussianMeasure (C.codeword i) (channelCov C.n σ) :=
  rfl

/-- `channelMeasure C σ i` is a probability measure. -/
instance isProbabilityMeasure_channelMeasure (C : NmCode) (σ : ℝ) (i : Fin C.M) :
    IsProbabilityMeasure (channelMeasure C σ i) := by
  rw [channelMeasure_def]
  infer_instance

/-- Real conditional probability density `f_{Y|X}(y | u) = (π σ^2)^(-n) exp(-‖y - u‖^2 / σ^2)`
of the `n`-use complex AWGN channel. -/
def channelPDFReal (n : ℕ) (σ : ℝ) (u y : Fin n → ℂ) : ℝ :=
  ((Real.pi * σ ^ 2) ^ n)⁻¹ * Real.exp (-(∑ m : Fin n, ‖y m - u m‖ ^ 2) / σ ^ 2)

/-- Definitional equation for `channelPDFReal`. -/
theorem channelPDFReal_def (n : ℕ) (σ : ℝ) (u y : Fin n → ℂ) :
    channelPDFReal n σ u y =
      ((Real.pi * σ ^ 2) ^ n)⁻¹ * Real.exp (-(∑ m : Fin n, ‖y m - u m‖ ^ 2) / σ ^ 2) :=
  rfl

/-- Positivity of `channelPDFReal` whenever `σ > 0`. -/
theorem channelPDFReal_pos (n : ℕ) {σ : ℝ} (hσ : 0 < σ) (u y : Fin n → ℂ) :
    0 < channelPDFReal n σ u y := by
  rw [channelPDFReal_def]
  positivity

/-- Agreement of `properComplexGaussianPDFReal` at `channelCov n σ` with `channelPDFReal`. -/
theorem properComplexGaussianPDFReal_channelCov_eq (n : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (u y : Fin n → ℂ) :
    properComplexGaussianPDFReal u (channelCov n σ) y = channelPDFReal n σ u y := by
  have hpos := channelCov_posDef n hσ
  rw [properComplexGaussianPDFReal_of_posDef u y hpos, channelPDFReal_def]
  have hs2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hinv : (channelCov n σ)⁻¹ = (((σ ^ 2)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    apply Matrix.inv_eq_left_inv
    rw [channelCov_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_cast
    simp [hs2]
  have hquad : (star (y - u) ⬝ᵥ (channelCov n σ)⁻¹ *ᵥ (y - u)).re =
      (∑ m : Fin n, ‖y m - u m‖ ^ 2) / σ ^ 2 := by
    rw [hinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
    have hsum : (star (y - u) ⬝ᵥ (y - u)).re = ∑ m : Fin n, ‖y m - u m‖ ^ 2 := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Pi.star_apply, Pi.sub_apply, Complex.star_def]
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hsum, inv_mul_eq_div]
  have hdet : (channelCov n σ).det.re = (σ ^ 2) ^ n := by
    rw [channelCov_def, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hquad, hdet, Fintype.card_fin, ← mul_pow, div_eq_inv_mul, ← neg_div]

/-- For `σ > 0`, `channelMeasure C σ i` has density `ENNReal.ofReal (channelPDFReal ...)`
relative to real Lebesgue product volume on `Fin C.n → ℂ`. -/
theorem channelMeasure_eq_withDensity (C : NmCode) {σ : ℝ} (hσ : 0 < σ) (i : Fin C.M) :
    channelMeasure C σ i =
      volume.withDensity fun y ↦ ENNReal.ofReal (channelPDFReal C.n σ (C.codeword i) y) := by
  rw [channelMeasure_def, properComplexGaussianMeasure_eq_withDensity (C.codeword i)
    (channelCov_posDef C.n hσ)]
  refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
  rw [properComplexGaussianPDF_eq_ofReal]
  dsimp only
  rw [properComplexGaussianPDFReal_channelCov_eq C.n hσ]

/-- Measurability of `channelPDFReal n σ u`. -/
@[fun_prop]
theorem measurable_channelPDFReal (n : ℕ) (σ : ℝ) (u : Fin n → ℂ) :
    Measurable (channelPDFReal n σ u) := by
  have hdef : channelPDFReal n σ u =
      fun y ↦ ((Real.pi * σ ^ 2) ^ n)⁻¹ * Real.exp (-(∑ m : Fin n, ‖y m - u m‖ ^ 2) / σ ^ 2) :=
    rfl
  rw [hdef]
  fun_prop

/-- Decoding error probability `γ_i(𝒞) = 1 - P_{Y|u(i)}(𝒟_i)` for codeword `i`. -/
def codewordDEP (C : NmCode) (σ : ℝ) (i : Fin C.M) : ℝ :=
  1 - (channelMeasure C σ i).real (C.decodingSet i)

/-- Definitional equation for `codewordDEP`. -/
theorem codewordDEP_def (C : NmCode) (σ : ℝ) (i : Fin C.M) :
    codewordDEP C σ i = 1 - (channelMeasure C σ i).real (C.decodingSet i) :=
  rfl

/-- `codewordDEP C σ i` equals the probability of landing outside `C.decodingSet i`. -/
theorem codewordDEP_eq_measureReal_compl (C : NmCode) (σ : ℝ) (i : Fin C.M) :
    codewordDEP C σ i = (channelMeasure C σ i).real (C.decodingSet i)ᶜ := by
  rw [codewordDEP_def, measureReal_compl (C.decodingSet_measurable i), probReal_univ]

/-- Density-integral formula for `codewordDEP` when `σ > 0`. -/
theorem codewordDEP_eq_one_sub_setIntegral (C : NmCode) {σ : ℝ} (hσ : 0 < σ) (i : Fin C.M) :
    codewordDEP C σ i = 1 - ∫ y in C.decodingSet i, channelPDFReal C.n σ (C.codeword i) y := by
  rw [codewordDEP_def]
  congr 1
  have hm : (channelMeasure C σ i) (C.decodingSet i) =
      ∫⁻ y in C.decodingSet i, ENNReal.ofReal (channelPDFReal C.n σ (C.codeword i) y) := by
    rw [channelMeasure_eq_withDensity C hσ i, withDensity_apply _ (C.decodingSet_measurable i)]
  have hnonneg : ∀ᵐ y ∂(volume.restrict (C.decodingSet i)),
      0 ≤ channelPDFReal C.n σ (C.codeword i) y :=
    ae_of_all _ fun y ↦ (channelPDFReal_pos C.n hσ _ _).le
  rw [measureReal_def, hm,
    MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnonneg
      (measurable_channelPDFReal C.n σ (C.codeword i)).aestronglyMeasurable]

/-- `0 ≤ codewordDEP C σ i`. -/
theorem codewordDEP_nonneg (C : NmCode) (σ : ℝ) (i : Fin C.M) : 0 ≤ codewordDEP C σ i := by
  rw [codewordDEP_eq_measureReal_compl]
  exact measureReal_nonneg

/-- `codewordDEP C σ i ≤ 1`. -/
theorem codewordDEP_le_one (C : NmCode) (σ : ℝ) (i : Fin C.M) : codewordDEP C σ i ≤ 1 := by
  rw [codewordDEP_def]
  linarith [measureReal_nonneg (μ := channelMeasure C σ i) (s := C.decodingSet i)]

/-- Average decoding error probability `γ(𝒞) = (1 / M) ∑_{i=1}^M γ_i(𝒞)`. -/
def avgDEP (C : NmCode) (σ : ℝ) : ℝ :=
  (∑ i : Fin C.M, codewordDEP C σ i) / C.M

/-- Definitional equation for `avgDEP`. -/
theorem avgDEP_def (C : NmCode) (σ : ℝ) :
    avgDEP C σ = (∑ i : Fin C.M, codewordDEP C σ i) / C.M :=
  rfl

/-- `0 ≤ avgDEP C σ`. -/
theorem avgDEP_nonneg (C : NmCode) (σ : ℝ) : 0 ≤ avgDEP C σ := by
  rw [avgDEP_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ codewordDEP_nonneg C σ i) (Nat.cast_nonneg C.M)

/-- `avgDEP C σ ≤ 1`. -/
theorem avgDEP_le_one (C : NmCode) (σ : ℝ) : avgDEP C σ ≤ 1 := by
  rw [avgDEP_def]
  have hM : (0 : ℝ) < C.M := Nat.cast_pos.mpr C.M_pos
  rw [div_le_one hM]
  calc
    ∑ i : Fin C.M, codewordDEP C σ i ≤ ∑ _i : Fin C.M, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ codewordDEP_le_one C σ i
    _ = C.M := by simp

/-- Maximum a posteriori (minimum-distance) decoding region for message `i`. -/
def mapDecodingSet (C : NmCode) (i : Fin C.M) : Set (Fin C.n → ℂ) :=
  {y | ∀ i' : Fin C.M, ∑ m : Fin C.n, ‖y m - C.codeword i m‖ ^ 2 ≤
    ∑ m : Fin C.n, ‖y m - C.codeword i' m‖ ^ 2}

/-- Membership characterization for `mapDecodingSet`. -/
@[simp, grind =]
theorem mem_mapDecodingSet (C : NmCode) (i : Fin C.M) (y : Fin C.n → ℂ) :
    y ∈ mapDecodingSet C i ↔
      ∀ i' : Fin C.M, ∑ m : Fin C.n, ‖y m - C.codeword i m‖ ^ 2 ≤
        ∑ m : Fin C.n, ‖y m - C.codeword i' m‖ ^ 2 :=
  Iff.rfl

/-- `mapDecodingSet C i` is measurable. -/
theorem measurableSet_mapDecodingSet (C : NmCode) (i : Fin C.M) :
    MeasurableSet (mapDecodingSet C i) := by
  have hset : mapDecodingSet C i =
      ⋂ i' : Fin C.M, {y : Fin C.n → ℂ | ∑ m : Fin C.n, ‖y m - C.codeword i m‖ ^ 2 ≤
        ∑ m : Fin C.n, ‖y m - C.codeword i' m‖ ^ 2} := by
    ext y; simp
  rw [hset]
  refine MeasurableSet.iInter fun i' ↦ ?_
  exact measurableSet_le (by fun_prop) (by fun_prop)

/-! ### Non-linear harvested energy and energy outage probability -/

/-- Expected harvested energy `e_i = k₁ ∑_m ‖u_m(i)‖^2 + k₂ ∑_m ‖u_m(i)‖^4` for codeword `i`. -/
def codewordEnergy (C : NmCode) (k₁ k₂ : ℝ) (i : Fin C.M) : ℝ :=
  k₁ * (∑ m : Fin C.n, ‖C.codeword i m‖ ^ 2) + k₂ * (∑ m : Fin C.n, ‖C.codeword i m‖ ^ 4)

/-- Definitional equation for `codewordEnergy`. -/
theorem codewordEnergy_def (C : NmCode) (k₁ k₂ : ℝ) (i : Fin C.M) :
    codewordEnergy C k₁ k₂ i =
      k₁ * (∑ m : Fin C.n, ‖C.codeword i m‖ ^ 2) + k₂ * (∑ m : Fin C.n, ‖C.codeword i m‖ ^ 4) :=
  rfl

/-- Type-based formula `e_i = k₁ ∑_x n P_{u(i)}(x) ‖x‖^2 + k₂ ∑_x n P_{u(i)}(x) ‖x‖^4`. -/
theorem codewordEnergy_eq_sum_type (C : NmCode) (k₁ k₂ : ℝ) (i : Fin C.M) :
    codewordEnergy C k₁ k₂ i =
      k₁ * (∑ x ∈ C.X, (C.n : ℝ) * codewordTypeReal C i x * ‖x‖ ^ 2) +
        k₂ * (∑ x ∈ C.X, (C.n : ℝ) * codewordTypeReal C i x * ‖x‖ ^ 4) := by
  classical
  have hpow : ∀ p : ℕ, ∑ m : Fin C.n, ‖C.codeword i m‖ ^ p =
      ∑ x ∈ C.X, (C.n : ℝ) * codewordTypeReal C i x * ‖x‖ ^ p := fun p ↦ by
    have hcoeff : ∀ x ∈ C.X, (C.n : ℝ) * codewordTypeReal C i x =
        ∑ m : Fin C.n, if C.codeword i m = x then (1 : ℝ) else 0 := fun x _ ↦ by
      rw [codewordTypeReal_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr C.n_pos.ne')]
      exact codewordCount_eq_sum_ite C i x
    calc
      ∑ m : Fin C.n, ‖C.codeword i m‖ ^ p
          = ∑ m : Fin C.n, ∑ x ∈ C.X, if C.codeword i m = x then ‖x‖ ^ p else 0 := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            simp [C.codeword_mem i m]
      _ = ∑ x ∈ C.X, ∑ m : Fin C.n, if C.codeword i m = x then ‖x‖ ^ p else 0 := Finset.sum_comm
      _ = ∑ x ∈ C.X, (C.n : ℝ) * codewordTypeReal C i x * ‖x‖ ^ p := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [hcoeff x hx, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp
  rw [codewordEnergy_def, hpow 2, hpow 4]

/-- Nonnegativity of `codewordEnergy` when `0 ≤ k₁` and `0 ≤ k₂`. -/
theorem codewordEnergy_nonneg (C : NmCode) {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (i : Fin C.M) : 0 ≤ codewordEnergy C k₁ k₂ i := by
  rw [codewordEnergy_def]
  exact add_nonneg
    (mul_nonneg hk₁ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg hk₂ (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4))

/-- Average-type harvested energy `e_𝒞 = k₁ ∑_x n P_𝒞(x) ‖x‖^2 + k₂ ∑_x n P_𝒞(x) ‖x‖^4`. -/
def codeEnergy (C : NmCode) (k₁ k₂ : ℝ) : ℝ :=
  k₁ * (∑ x ∈ C.X, (C.n : ℝ) * codeTypeReal C x * ‖x‖ ^ 2) +
    k₂ * (∑ x ∈ C.X, (C.n : ℝ) * codeTypeReal C x * ‖x‖ ^ 4)

/-- Definitional equation for `codeEnergy`. -/
theorem codeEnergy_def (C : NmCode) (k₁ k₂ : ℝ) :
    codeEnergy C k₁ k₂ =
      k₁ * (∑ x ∈ C.X, (C.n : ℝ) * codeTypeReal C x * ‖x‖ ^ 2) +
        k₂ * (∑ x ∈ C.X, (C.n : ℝ) * codeTypeReal C x * ‖x‖ ^ 4) :=
  rfl

/-- For a constant-composition code, every codeword harvests the exact same energy `codeEnergy`. -/
theorem codewordEnergy_eq_codeEnergy_of_isConstantComposition {C : NmCode}
    (hCC : IsConstantComposition C) (k₁ k₂ : ℝ) (i : Fin C.M) :
    codewordEnergy C k₁ k₂ i = codeEnergy C k₁ k₂ := by
  rw [codewordEnergy_eq_sum_type, codeEnergy_def]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun x hx ↦ by rw [hCC i x hx]
  · congr 1
    exact Finset.sum_congr rfl fun x hx ↦ by rw [hCC i x hx]

/-- Energy outage probability `θ(𝒞, B) = (1 / M) ∑_{i=1}^M 1_{e_i < B}`. -/
def avgEOP (C : NmCode) (k₁ k₂ B : ℝ) : ℝ :=
  let _ := Classical.decPred fun i : Fin C.M ↦ codewordEnergy C k₁ k₂ i < B
  ((Finset.univ.filter fun i : Fin C.M ↦ codewordEnergy C k₁ k₂ i < B).card : ℝ) / C.M

/-- Indicator-sum formula for `avgEOP`. -/
theorem avgEOP_eq_sum_ite (C : NmCode) (k₁ k₂ B : ℝ)
    [DecidablePred fun i : Fin C.M ↦ codewordEnergy C k₁ k₂ i < B] :
    avgEOP C k₁ k₂ B =
      (∑ i : Fin C.M, if codewordEnergy C k₁ k₂ i < B then (1 : ℝ) else 0) / C.M := by
  simp only [avgEOP]
  rw [Finset.filter_congr_decidable, Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> norm_num

/-- `0 ≤ avgEOP C k₁ k₂ B`. -/
theorem avgEOP_nonneg (C : NmCode) (k₁ k₂ B : ℝ) : 0 ≤ avgEOP C k₁ k₂ B := by
  classical
  rw [avgEOP_eq_sum_ite]
  positivity

/-- `avgEOP C k₁ k₂ B ≤ 1`. -/
theorem avgEOP_le_one (C : NmCode) (k₁ k₂ B : ℝ) : avgEOP C k₁ k₂ B ≤ 1 := by
  classical
  rw [avgEOP_eq_sum_ite]
  have hM : (0 : ℝ) < C.M := Nat.cast_pos.mpr C.M_pos
  rw [div_le_one hM]
  calc
    ∑ i : Fin C.M, (if codewordEnergy C k₁ k₂ i < B then (1 : ℝ) else 0)
        ≤ ∑ _i : Fin C.M, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
    _ = C.M := by simp

/-- For a constant-composition code, `avgEOP` reduces to the indicator `1_{e_𝒞 < B}`. -/
theorem avgEOP_of_isConstantComposition {C : NmCode} (hCC : IsConstantComposition C)
    (k₁ k₂ B : ℝ) [Decidable (codeEnergy C k₁ k₂ < B)] :
    avgEOP C k₁ k₂ B = if codeEnergy C k₁ k₂ < B then (1 : ℝ) else 0 := by
  classical
  rw [avgEOP_eq_sum_ite]
  have hM : (C.M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr C.M_pos.ne'
  have hsum : (∑ i : Fin C.M, if codewordEnergy C k₁ k₂ i < B then (1 : ℝ) else 0) =
      ∑ _i : Fin C.M, if codeEnergy C k₁ k₂ < B then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [codewordEnergy_eq_codeEnergy_of_isConstantComposition hCC k₁ k₂ i]
    split_ifs <;> rfl
  rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hM]

/-! ### `(n, M, 𝒳, P, ε, B, δ)`-codes and intended-domain witness -/

/-- An `(n, M, 𝒳, P, ε, B, δ)`-code for finite block-length SIET, extending `NmCode` with channel
noise scale `σ > 0`, energy harvester parameters `k₁, k₂ > 0`, target DEP bound `ε ∈ [0, 1]`,
target energy threshold `B`, and target EOP bound `δ ∈ [0, 1]`. -/
structure NmEDCode extends NmCode where
  /-- Channel noise standard deviation parameter `σ > 0`. -/
  σ : ℝ
  /-- Positivity of `σ`. -/
  σ_pos : 0 < σ
  /-- Second-order energy harvester constant `k₁ > 0`. -/
  k₁ : ℝ
  /-- Positivity of `k₁`. -/
  k₁_pos : 0 < k₁
  /-- Fourth-order energy harvester constant `k₂ > 0`. -/
  k₂ : ℝ
  /-- Positivity of `k₂`. -/
  k₂_pos : 0 < k₂
  /-- Target decoding error probability upper bound `ε ∈ [0, 1]`. -/
  ε : ℝ
  /-- Nonnegativity of `ε`. -/
  ε_nonneg : 0 ≤ ε
  /-- Upper bound `ε ≤ 1`. -/
  ε_le_one : ε ≤ 1
  /-- Target harvested energy threshold `B`. -/
  B : ℝ
  /-- Target energy outage probability upper bound `δ ∈ [0, 1]`. -/
  δ : ℝ
  /-- Nonnegativity of `δ`. -/
  δ_nonneg : 0 ≤ δ
  /-- Upper bound `δ ≤ 1`. -/
  δ_le_one : δ ≤ 1
  /-- Decoding error probability constraint `γ(𝒞) ≤ ε`. -/
  avgDEP_le : avgDEP toNmCode σ ≤ ε
  /-- Energy outage probability constraint `θ(𝒞, B) ≤ δ`. -/
  avgEOP_le : avgEOP toNmCode k₁ k₂ B ≤ δ

/-- Helper codebook on `Fin 6 → Fin 4 → ℂ` over `{2, -1}` of constant composition `(2, 2)`. -/
private def witnessCodewords : Fin 6 → Fin 4 → ℂ
  | 0 => ![2, 2, -1, -1]
  | 1 => ![2, -1, 2, -1]
  | 2 => ![2, -1, -1, 2]
  | 3 => ![-1, 2, 2, -1]
  | 4 => ![-1, 2, -1, 2]
  | 5 => ![-1, -1, 2, 2]

private lemma witnessCodewords_mem (i : Fin 6) (m : Fin 4) :
    witnessCodewords i m ∈ ({(2 : ℂ), (-1 : ℂ)} : Finset ℂ) := by
  fin_cases i <;> fin_cases m <;> simp [witnessCodewords]

private lemma witnessCodewords_inj : Function.Injective witnessCodewords := by
  intro i j hij
  have h0 := congrArg (fun f : Fin 4 → ℂ ↦ (f 0).re) hij
  have h1 := congrArg (fun f : Fin 4 → ℂ ↦ (f 1).re) hij
  have h2 := congrArg (fun f : Fin 4 → ℂ ↦ (f 2).re) hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; simp [witnessCodewords] at h0 h1 h2; linarith)

private lemma witnessCodewords_norm (i : Fin 6) (m : Fin 4) :
    ‖witnessCodewords i m‖ ≤ 2 := by
  fin_cases i <;> fin_cases m <;> simp [witnessCodewords]

private def witnessDecodingSet (i : Fin 6) : Set (Fin 4 → ℂ) :=
  Set.pi Set.univ fun m ↦ if (witnessCodewords i m).re > 0 then {z : ℂ | 0 < z.re}
    else {z : ℂ | z.re < 0}

private lemma measurableSet_witnessDecodingSet (i : Fin 6) :
    MeasurableSet (witnessDecodingSet i) := by
  refine MeasurableSet.univ_pi fun m ↦ ?_
  split_ifs
  · exact measurableSet_lt measurable_const Complex.continuous_re.measurable
  · exact measurableSet_lt Complex.continuous_re.measurable measurable_const

private lemma disjoint_witnessDecodingSet {i j : Fin 6} (hij : i ≠ j) :
    Disjoint (witnessDecodingSet i) (witnessDecodingSet j) := by
  rw [Set.disjoint_left]
  intro y hyi hyj
  have hne : ∃ m : Fin 4, witnessCodewords i m ≠ witnessCodewords j m := by
    by_contra h
    push Not at h
    exact hij (witnessCodewords_inj (funext h))
  obtain ⟨m, hm⟩ := hne
  have hyim := hyi m (Set.mem_univ m)
  have hyjm := hyj m (Set.mem_univ m)
  dsimp only at hyim hyjm
  have hmi := witnessCodewords_mem i m
  have hmj := witnessCodewords_mem j m
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmi hmj
  rcases hmi with hmi | hmi <;> rcases hmj with hmj | hmj
  · exact hm (hmi.trans hmj.symm)
  · rw [hmi] at hyim; rw [hmj] at hyjm
    norm_num at hyim hyjm
    linarith
  · rw [hmi] at hyim; rw [hmj] at hyjm
    norm_num at hyim hyjm
    linarith
  · exact hm (hmi.trans hmj.symm)

/-- Active intended-domain witness: a concrete non-degenerate constant-composition
`(n = 4, M = 6, 𝒳 = {2, -1}, P = 2, ε, B = 1, δ = 0)`-code with disjoint half-plane product
decoding regions, `0 < ε < 1`, and zero outage probability. -/
theorem nonempty_nmEDCode_witness :
    ∃ C : NmEDCode,
      C.n = 4 ∧ C.M = 6 ∧ C.X = {(2 : ℂ), (-1 : ℂ)} ∧
        IsConstantComposition C.toNmCode ∧ 0 < C.ε ∧ C.ε < 1 ∧ C.δ = 0 := by
  let nm : NmCode :=
    { n := 4
      n_pos := by norm_num
      M := 6
      M_pos := by norm_num
      X := {(2 : ℂ), (-1 : ℂ)}
      P := 2
      P_pos := by norm_num
      codeword := witnessCodewords
      codeword_mem := witnessCodewords_mem
      codeword_injective := witnessCodewords_inj
      codeword_norm_le := witnessCodewords_norm
      decodingSet := witnessDecodingSet
      decodingSet_measurable := measurableSet_witnessDecodingSet
      decodingSet_disjoint := fun i j hij ↦ disjoint_witnessDecodingSet hij }
  let _ : ∀ i, IsProbabilityMeasure (channelMeasure nm 1 i) :=
    fun i ↦ isProbabilityMeasure_channelMeasure nm 1 i
  have hCC : IsConstantComposition nm := by
    have hcnt : ∀ i : Fin 6, codewordCount nm i 2 = 2 ∧ codewordCount nm i (-1) = 2 := by
      intro i
      classical
      rw [codewordCount_def, codewordCount_def]
      change (Finset.univ.filter fun m : Fin 4 ↦ witnessCodewords i m = 2).card = 2 ∧
        (Finset.univ.filter fun m : Fin 4 ↦ witnessCodewords i m = -1).card = 2
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_four, Fin.sum_univ_four]
      fin_cases i <;>
        exact ⟨by simp [witnessCodewords]; norm_num, by simp [witnessCodewords]; norm_num⟩
    intro i x hx
    simp only [nm, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [codewordTypeReal_def, codeTypeReal_def]
      change (codewordCount nm i 2 : ℝ) / 4 =
        (∑ j : Fin 6, (codewordCount nm j 2 : ℝ) / 4) / 6
      simp only [(hcnt _).1]
      norm_num
    · rw [codewordTypeReal_def, codeTypeReal_def]
      change (codewordCount nm i (-1) : ℝ) / 4 =
        (∑ j : Fin 6, (codewordCount nm j (-1) : ℝ) / 4) / 6
      simp only [(hcnt _).2]
      norm_num
  have hopen : ∀ i : Fin 6, IsOpen (witnessDecodingSet i) := fun i ↦ by
    refine isOpen_set_pi Set.finite_univ fun m _ ↦ ?_
    split_ifs
    · exact isOpen_lt continuous_const Complex.continuous_re
    · exact isOpen_lt Complex.continuous_re continuous_const
  have hne : ∀ i : Fin 6, (witnessDecodingSet i).Nonempty := fun i ↦ by
    refine ⟨witnessCodewords i, fun m _ ↦ ?_⟩
    dsimp only [witnessDecodingSet]
    have hm := witnessCodewords_mem i m
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h2 | hm1
    · simp [h2]
    · simp [hm1]
      norm_num
  have hpos_meas : ∀ i : Fin 6, 0 < (channelMeasure nm 1 i).real (witnessDecodingSet i) :=
    fun i ↦ by
      have hm_eq := channelMeasure_eq_withDensity nm one_pos i
      have hpos : 0 < channelMeasure nm 1 i (witnessDecodingSet i) := by
        rw [hm_eq, withDensity_apply _ (measurableSet_witnessDecodingSet i),
          setLIntegral_pos_iff (by fun_prop)]
        have hsupp : Function.support
            (fun y ↦ ENNReal.ofReal (channelPDFReal nm.n 1 (nm.codeword i) y)) = Set.univ :=
          Set.eq_univ_of_forall fun y ↦
            (ENNReal.ofReal_pos.mpr (channelPDFReal_pos nm.n one_pos _ _)).ne'
        rw [hsupp, Set.univ_inter]
        exact (hopen i).measure_pos volume (hne i)
      exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hlt1_meas : ∀ i : Fin 6, (channelMeasure nm 1 i).real (witnessDecodingSet i) < 1 :=
    fun i ↦ by
      have h01 : ∃ j : Fin 6, j ≠ i := ⟨if i = 0 then 1 else 0, by
        split_ifs with h
        · simp [h]
        · exact Ne.symm h⟩
      obtain ⟨j, hji⟩ := h01
      have hj_pos : 0 < (channelMeasure nm 1 i).real (witnessDecodingSet j) := by
        have hm_eq := channelMeasure_eq_withDensity nm one_pos i
        have hpos : 0 < channelMeasure nm 1 i (witnessDecodingSet j) := by
          rw [hm_eq, withDensity_apply _ (measurableSet_witnessDecodingSet j),
            setLIntegral_pos_iff (by fun_prop)]
          have hsupp : Function.support
              (fun y ↦ ENNReal.ofReal (channelPDFReal nm.n 1 (nm.codeword i) y)) = Set.univ :=
            Set.eq_univ_of_forall fun y ↦
              (ENNReal.ofReal_pos.mpr (channelPDFReal_pos nm.n one_pos _ _)).ne'
          rw [hsupp, Set.univ_inter]
          exact (hopen j).measure_pos volume (hne j)
        exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
      have hle1 :
          (channelMeasure nm 1 i).real (witnessDecodingSet i ∪ witnessDecodingSet j) ≤ 1 := by
        calc
          (channelMeasure nm 1 i).real (witnessDecodingSet i ∪ witnessDecodingSet j)
              ≤ (channelMeasure nm 1 i).real Set.univ :=
                measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
          _ = 1 := probReal_univ
      rw [measureReal_union (disjoint_witnessDecodingSet hji.symm)
        (measurableSet_witnessDecodingSet j) (measure_ne_top _ _) (measure_ne_top _ _)] at hle1
      linarith
  have hdep_pos : 0 < avgDEP nm 1 := by
    rw [avgDEP_def]
    refine div_pos (Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty) (by norm_num)
    rw [codewordDEP_def]
    linarith [hlt1_meas i]
  have hdep_lt1 : avgDEP nm 1 < 1 := by
    rw [avgDEP_def, div_lt_one (by norm_num)]
    calc
      ∑ i : Fin 6, codewordDEP nm 1 i
          < ∑ _i : Fin 6, (1 : ℝ) := by
            refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
            rw [codewordDEP_def]
            linarith [hpos_meas i]
      _ = 6 := by simp
  have heop0 : avgEOP nm 1 1 1 = 0 := by
    classical
    rw [avgEOP_eq_sum_ite]
    have hzero : ∀ i : Fin 6,
        (if codewordEnergy nm 1 1 i < 1 then (1 : ℝ) else 0) = 0 := fun i ↦ by
      refine ite_eq_right ?_
      rw [codewordEnergy_def]
      have hge : 1 ≤ 1 * (∑ m : Fin 4, ‖nm.codeword i m‖ ^ 2) +
          1 * (∑ m : Fin 4, ‖nm.codeword i m‖ ^ 4) := by
        fin_cases i <;>
          simp [nm, witnessCodewords, Fin.sum_univ_four] <;> norm_num
      linarith
    simp [hzero]
  refine ⟨{
    toNmCode := nm
    σ := 1
    σ_pos := by norm_num
    k₁ := 1
    k₁_pos := by norm_num
    k₂ := 1
    k₂_pos := by norm_num
    ε := avgDEP nm 1
    ε_nonneg := avgDEP_nonneg nm 1
    ε_le_one := avgDEP_le_one nm 1
    B := 1
    δ := 0
    δ_nonneg := le_rfl
    δ_le_one := by norm_num
    avgDEP_le := le_rfl
    avgEOP_le := heop0.le }, rfl, rfl, rfl, hCC, hdep_pos, hdep_lt1, rfl⟩

end Papers.arxiv_2211_05873

end
