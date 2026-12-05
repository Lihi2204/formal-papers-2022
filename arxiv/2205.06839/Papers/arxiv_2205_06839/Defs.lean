module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, "On Weighted Greedy-type
   Bases", arXiv:2205.06839 (v1), https://arxiv.org/abs/2205.06839. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06839.Basic
public import Papers.arxiv_2205_06839.Unweighted

/-!
# Weighted Greedy-Type Basis Definitions

Sequential weights, set weights, structured weights, and all weighted greedy-type basis predicates
and least constants (`sInf`) in Lean with standard axioms.

## Main declarations

- Sequential weights: `IsSeqWeight`, `seqWeightSum`, `seqSigmaError`, `seqProjSigmaError`,
  `IsSeqGreedyWith`, `IsSeqGreedy`, `IsSeqAlmostGreedyWith`, `IsSeqAlmostGreedy`,
  `HasSeqPropertyAWith`, `HasSeqPropertyA`, `seqPropertyAConst`, `HasPropertyA`.
- Set & structured weights: `IsSetWeight`, `cardSetWeight`, `ofSeqWeight`, `IsStructuredWeight`,
  `isStructuredWeight_condF_iff_toReal`, `isStructuredWeight_condF_iff_tsub`.
- Weighted predicates & constants: `omegaSigmaError`, `IsOmegaGreedyWith`, `IsOmegaGreedy`,
  `omegaGreedyConst`, `omegaProjSigmaError`, `IsOmegaAlmostGreedyWith`, `IsOmegaAlmostGreedy`,
  `omegaAlmostGreedyConst`, `HasOmegaPropertyAWith`, `HasOmegaPropertyA`, `omegaPropertyAConst`,
  `IsOmegaDisjointDemocraticWith`, `IsOmegaDisjointDemocratic`, `omegaDisjointDemocraticConst`,
  `IsOmegaDisjointSuperDemocraticWith`, `IsOmegaDisjointSuperDemocratic`,
  `omegaDisjointSuperDemocraticConst`, `IsOmegaDemocraticWith`, `IsOmegaDemocratic`,
  `IsOmegaSuperDemocraticWith`, `IsOmegaSuperDemocratic`, `IsChebyshevGreedySum`,
  `exists_isChebyshevGreedySum`, `norm_sub_eq_sInf_of_isChebyshevGreedySum`,
  `IsOmegaSemiGreedyWith`, `IsOmegaSemiGreedy`, `omegaSemiGreedyConst`, `omegaPartialSigmaError`,
  `IsOmegaPartiallyGreedyWith`, `IsOmegaPartiallyGreedy`, `omegaPartiallyGreedyConst`,
  `IsSeqPartiallyGreedyWith`, `IsSeqPartiallyGreedy`, `IsOmegaPSLCWith`, `IsOmegaPSLC`,
  `omegaPSLCConst`, `IsOmegaConservativeWith`, `IsOmegaConservative`,
  `IsOmegaSuperConservativeWith`, `IsOmegaSuperConservative`.

## Source correspondence

Corresponds to `main.tex` (Sections 1–5):
- `\label{e3}`, `\label{e4}` (Def 1.1, lines 123–137): `IsSeqGreedyWith`, `IsSeqAlmostGreedyWith`.
- `\label{dw}`, `\label{dag}` (Def 1.2–1.4, Remark 1.5, lines 157–194):
  `IsSetWeight`, `IsOmegaGreedyWith`, `IsOmegaAlmostGreedyWith`,
  `isSeqGreedyWith_iff_isOmegaGreedyWith_ofSeqWeight`,
  `isSeqAlmostGreedyWith_iff_isOmegaAlmostGreedyWith_ofSeqWeight`.
- Def 2.2, Def 2.6, Remark 2.7 (lines 213–289):
  `HasOmegaPropertyAWith`, `IsOmegaDisjointDemocraticWith`, `IsOmegaDisjointSuperDemocraticWith`,
  `IsOmegaDemocraticWith`, `IsOmegaSuperDemocraticWith`.
- Def 3.2, `\label{sw}` (Def 3.3, lines 357–390): `HasSeqPropertyAWith`, `HasPropertyA`,
  `IsStructuredWeight`.
- `\label{dsg}` (Def 4.1, lines 423–433): `IsChebyshevGreedySum`, `IsOmegaSemiGreedyWith`.
- Def 5.1, `\label{dcs}` (lines 570–605): `IsOmegaPartiallyGreedyWith`,
  `IsOmegaPSLCWith`, `IsOmegaConservativeWith`, `IsOmegaSuperConservativeWith`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Finset Function Set
open scoped ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2205_06839

/-! ### Sequential weights, set weights, structured weights, and weighted predicates -/

section SequentialWeights

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A sequential weight `ς = (s_n)_{n ∈ ℕ}` satisfies `0 < s n` for all `n`. -/
def IsSeqWeight (s : ℕ → ℝ) : Prop := ∀ n : ℕ, 0 < s n

@[simp, grind =]
theorem isSeqWeight_iff (s : ℕ → ℝ) : IsSeqWeight s ↔ ∀ n : ℕ, 0 < s n := Iff.rfl

/-- Sequential weight of a finite set `A`: `s(A) = ∑ n ∈ A, s n`. -/
def seqWeightSum (s : ℕ → ℝ) (A : Finset ℕ) : ℝ := ∑ n ∈ A, s n

theorem seqWeightSum_def (s : ℕ → ℝ) (A : Finset ℕ) :
    seqWeightSum s A = ∑ n ∈ A, s n := (rfl)

@[simp, grind =]
theorem seqWeightSum_empty (s : ℕ → ℝ) : seqWeightSum s ∅ = 0 := by simp [seqWeightSum_def]

theorem seqWeightSum_nonneg {s : ℕ → ℝ} (hs : IsSeqWeight s) (A : Finset ℕ) :
    0 ≤ seqWeightSum s A :=
  Finset.sum_nonneg fun n _ ↦ (hs n).le

/-- Sequential weighted best approximation error `σ_α^ς(x)`. -/
def seqSigmaError (b : SchauderBasis 𝕜 X) (s : ℕ → ℝ) (α : ℝ) (x : X) : ℝ :=
  sInf {r : ℝ | ∃ (A : Finset ℕ) (a : ℕ → 𝕜),
    seqWeightSum s A ≤ α ∧ r = ‖x - ∑ n ∈ A, a n • b n‖}

theorem seqSigmaError_def (b : SchauderBasis 𝕜 X) (s : ℕ → ℝ) (α : ℝ) (x : X) :
    seqSigmaError b s α x = sInf {r : ℝ | ∃ (A : Finset ℕ) (a : ℕ → 𝕜),
      seqWeightSum s A ≤ α ∧ r = ‖x - ∑ n ∈ A, a n • b n‖} := (rfl)

/-- Sequential weighted best projection approximation error `σ̃_α^ς(x)`. -/
def seqProjSigmaError (b : SchauderBasis 𝕜 X) (s : ℕ → ℝ) (α : ℝ) (x : X) : ℝ :=
  sInf {r : ℝ | ∃ A : Finset ℕ, seqWeightSum s A ≤ α ∧ r = ‖x - finsetProj b A x‖}

theorem seqProjSigmaError_def (b : SchauderBasis 𝕜 X) (s : ℕ → ℝ) (α : ℝ) (x : X) :
    seqProjSigmaError b s α x =
      sInf {r : ℝ | ∃ A : Finset ℕ, seqWeightSum s A ≤ α ∧ r = ‖x - finsetProj b A x‖} := (rfl)

/-- `b` is `C`-`ς`-greedy (`1 ≤ C`). -/
def IsSeqGreedyWith (b : SchauderBasis 𝕜 X) (s : ℕ → ℝ) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (x : X) (m : ℕ) (A : Finset ℕ), IsGreedySet b x m A →
    ‖x - finsetProj b A x‖ ≤ C * seqSigmaError b s (seqWeightSum s A) x

@[simp, grind =]
theorem isSeqGreedyWith_iff (b : SchauderBasis 𝕜 X) (s : ℕ → ℝ) (C : ℝ) :
    IsSeqGreedyWith b s C ↔
      1 ≤ C ∧ ∀ (x : X) (m : ℕ) (A : Finset ℕ), IsGreedySet b x m A →
        ‖x - finsetProj b A x‖ ≤ C * seqSigmaError b s (seqWeightSum s A) x := Iff.rfl

/-- `b` is `ς`-greedy if it is `C`-`ς`-greedy for some `C`. -/
def IsSeqGreedy (b : SchauderBasis 𝕜 X) (s : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, IsSeqGreedyWith b s C

@[simp, grind =]
theorem isSeqGreedy_iff (b : SchauderBasis 𝕜 X) (s : ℕ → ℝ) :
    IsSeqGreedy b s ↔ ∃ C : ℝ, IsSeqGreedyWith b s C := Iff.rfl

/-- `b` is `C`-`ς`-almost greedy (`1 ≤ C`). -/
def IsSeqAlmostGreedyWith (b : SchauderBasis 𝕜 X) (s : ℕ → ℝ) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (x : X) (m : ℕ) (A : Finset ℕ), IsGreedySet b x m A →
    ‖x - finsetProj b A x‖ ≤ C * seqProjSigmaError b s (seqWeightSum s A) x

@[simp, grind =]
theorem isSeqAlmostGreedyWith_iff (b : SchauderBasis 𝕜 X) (s : ℕ → ℝ) (C : ℝ) :
    IsSeqAlmostGreedyWith b s C ↔
      1 ≤ C ∧ ∀ (x : X) (m : ℕ) (A : Finset ℕ), IsGreedySet b x m A →
        ‖x - finsetProj b A x‖ ≤ C * seqProjSigmaError b s (seqWeightSum s A) x := Iff.rfl

/-- `b` is `ς`-almost greedy if it is `C`-`ς`-almost greedy for some `C`. -/
def IsSeqAlmostGreedy (b : SchauderBasis 𝕜 X) (s : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, IsSeqAlmostGreedyWith b s C

@[simp, grind =]
theorem isSeqAlmostGreedy_iff (b : SchauderBasis 𝕜 X) (s : ℕ → ℝ) :
    IsSeqAlmostGreedy b s ↔ ∃ C : ℝ, IsSeqAlmostGreedyWith b s C := Iff.rfl

/-- `b` has `C`-`ς`-Property (A) (`1 ≤ C`). -/
def HasSeqPropertyAWith (b : SchauderBasis 𝕜 X) (s : ℕ → ℝ) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (x : X) (A B : Finset ℕ) (ε δ : ℕ → 𝕜),
    coordSupNorm b x ≤ 1 → seqWeightSum s A ≤ seqWeightSum s B →
    AreDisjointWithSupp b A B x → IsSignSeq ε → IsSignSeq δ →
    ‖x + signedIndicatorVec b ε A‖ ≤ C * ‖x + signedIndicatorVec b δ B‖

@[simp, grind =]
theorem hasSeqPropertyAWith_iff (b : SchauderBasis 𝕜 X) (s : ℕ → ℝ) (C : ℝ) :
    HasSeqPropertyAWith b s C ↔
      1 ≤ C ∧ ∀ (x : X) (A B : Finset ℕ) (ε δ : ℕ → 𝕜),
        coordSupNorm b x ≤ 1 → seqWeightSum s A ≤ seqWeightSum s B →
        AreDisjointWithSupp b A B x → IsSignSeq ε → IsSignSeq δ →
        ‖x + signedIndicatorVec b ε A‖ ≤ C * ‖x + signedIndicatorVec b δ B‖ := Iff.rfl

/-- `b` has `ς`-Property (A). -/
def HasSeqPropertyA (b : SchauderBasis 𝕜 X) (s : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, HasSeqPropertyAWith b s C

@[simp, grind =]
theorem hasSeqPropertyA_iff (b : SchauderBasis 𝕜 X) (s : ℕ → ℝ) :
    HasSeqPropertyA b s ↔ ∃ C : ℝ, HasSeqPropertyAWith b s C := Iff.rfl

/-- Least `ς`-Property (A) constant `C_b^ς`. -/
def seqPropertyAConst (b : SchauderBasis 𝕜 X) (s : ℕ → ℝ) : ℝ :=
  sInf {C : ℝ | HasSeqPropertyAWith b s C}

theorem seqPropertyAConst_def (b : SchauderBasis 𝕜 X) (s : ℕ → ℝ) :
    seqPropertyAConst b s = sInf {C : ℝ | HasSeqPropertyAWith b s C} := (rfl)

/-- Unweighted Property (A), i.e., `ς`-Property (A) for `s = fun _ ↦ 1`. -/
def HasPropertyA (b : SchauderBasis 𝕜 X) : Prop :=
  HasSeqPropertyA b (fun _ ↦ 1)

@[simp, grind =]
theorem hasPropertyA_iff (b : SchauderBasis 𝕜 X) :
    HasPropertyA b ↔ HasSeqPropertyA b (fun _ ↦ 1) := Iff.rfl

end SequentialWeights

section SetAndStructuredWeights

/-- A weight on subsets of `ℕ`: `ω ∅ = 0` and `0 < ω A` for every nonempty `A : Set ℕ`. -/
def IsSetWeight (ω : Set ℕ → ℝ≥0∞) : Prop :=
  ω ∅ = 0 ∧ ∀ A : Set ℕ, A.Nonempty → 0 < ω A

theorem isSetWeight_def (ω : Set ℕ → ℝ≥0∞) :
    IsSetWeight ω ↔ ω ∅ = 0 ∧ ∀ A : Set ℕ, A.Nonempty → 0 < ω A := Iff.rfl

@[simp, grind =]
theorem isSetWeight_iff (ω : Set ℕ → ℝ≥0∞) :
    IsSetWeight ω ↔ ω ∅ = 0 ∧ ∀ A : Set ℕ, A.Nonempty → 0 < ω A := Iff.rfl

/-- Cardinality weight `ω(A) = A.encard` on `Set ℕ`. -/
def cardSetWeight (A : Set ℕ) : ℝ≥0∞ := (A.encard : ℝ≥0∞)

theorem cardSetWeight_def (A : Set ℕ) : cardSetWeight A = (A.encard : ℝ≥0∞) := (rfl)

@[simp, grind =]
theorem cardSetWeight_empty : cardSetWeight ∅ = 0 := by simp [cardSetWeight_def]

@[simp, grind =]
theorem cardSetWeight_coe_finset (A : Finset ℕ) : cardSetWeight (A : Set ℕ) = (A.card : ℝ≥0∞) := by
  simp [cardSetWeight_def]

theorem isSetWeight_cardSetWeight : IsSetWeight cardSetWeight := by
  refine ⟨cardSetWeight_empty, fun A hA ↦ ?_⟩
  rw [cardSetWeight_def, ← ENat.toENNReal_zero, ENat.toENNReal_lt]
  exact Set.encard_pos.mpr hA

/-- Set weight induced by a sequential weight `s : ℕ → ℝ`: `ω(A) = ∑' n : A, ENNReal.ofReal (s n)`.
-/
def ofSeqWeight (s : ℕ → ℝ) (A : Set ℕ) : ℝ≥0∞ := ∑' n : A, ENNReal.ofReal (s n)

theorem ofSeqWeight_def (s : ℕ → ℝ) (A : Set ℕ) :
    ofSeqWeight s A = ∑' n : A, ENNReal.ofReal (s n) := (rfl)

@[simp, grind =]
theorem ofSeqWeight_empty (s : ℕ → ℝ) : ofSeqWeight s ∅ = 0 := by simp [ofSeqWeight_def]

@[simp, grind =]
theorem ofSeqWeight_coe_finset (s : ℕ → ℝ) (A : Finset ℕ) (hs : ∀ n ∈ A, 0 ≤ s n) :
    ofSeqWeight s (A : Set ℕ) = ENNReal.ofReal (seqWeightSum s A) := by
  rw [ofSeqWeight_def, seqWeightSum_def, tsum_fintype, ENNReal.ofReal_sum_of_nonneg hs]
  exact (Finset.sum_subtype A (fun _ ↦ Iff.rfl) (fun n ↦ ENNReal.ofReal (s n))).symm

theorem isSetWeight_ofSeqWeight {s : ℕ → ℝ} (hs : IsSeqWeight s) :
    IsSetWeight (ofSeqWeight s) := by
  refine ⟨ofSeqWeight_empty s, fun A ⟨n₀, hn₀⟩ ↦ ?_⟩
  rw [ofSeqWeight_def]
  have hpos : 0 < ENNReal.ofReal (s n₀) := ENNReal.ofReal_pos.mpr (hs n₀)
  exact hpos.trans_le (le_tsum (fun n : A ↦ ENNReal.ofReal (s (n : ℕ))) ⟨n₀, hn₀⟩)

/-- Structured weight on subsets of `ℕ` satisfying conditions (a)–(f). -/
def IsStructuredWeight (ω : Set ℕ → ℝ≥0∞) : Prop :=
  ω ∅ = 0 ∧
  (∀ A : Set ℕ, A.Finite → ω A < ⊤) ∧
  (∀ A : Set ℕ, A.Nonempty → 0 < ω A) ∧
  (∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ A : Set ℕ, (∑' n : A, ω {↑n}) < δ → ω A < ε) ∧
  (∀ M : ℝ, ∃ K : ℝ, ∀ A : Set ℕ, ENNReal.ofReal K ≤ (∑' n : A, ω {↑n}) → ENNReal.ofReal M ≤ ω A) ∧
  (∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ n : ℕ, n ≠ N → ω {n} + ENNReal.ofReal ε < ω {N, n})

theorem isStructuredWeight_def (ω : Set ℕ → ℝ≥0∞) :
    IsStructuredWeight ω ↔
      ω ∅ = 0 ∧
      (∀ A : Set ℕ, A.Finite → ω A < ⊤) ∧
      (∀ A : Set ℕ, A.Nonempty → 0 < ω A) ∧
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
        ∀ A : Set ℕ, (∑' n : A, ω {↑n}) < δ → ω A < ε) ∧
      (∀ M : ℝ, ∃ K : ℝ, ∀ A : Set ℕ,
        ENNReal.ofReal K ≤ (∑' n : A, ω {↑n}) → ENNReal.ofReal M ≤ ω A) ∧
      (∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ n : ℕ, n ≠ N → ω {n} + ENNReal.ofReal ε < ω {N, n}) := Iff.rfl

theorem IsStructuredWeight.isSetWeight {ω : Set ℕ → ℝ≥0∞} (hω : IsStructuredWeight ω) :
    IsSetWeight ω := ⟨hω.1, hω.2.2.1⟩

theorem isStructuredWeight_condF_iff_toReal {ω : Set ℕ → ℝ≥0∞}
    (hfin : ∀ A : Set ℕ, A.Finite → ω A < ⊤) (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    (∀ n : ℕ, n ≠ N → ω {n} + ENNReal.ofReal ε < ω {N, n}) ↔
      ∀ n : ℕ, n ≠ N → ε < (ω {N, n}).toReal - (ω {n}).toReal := by
  have htop1 : ∀ n : ℕ, ω {n} ≠ ⊤ := fun n ↦ (hfin {n} (Set.finite_singleton n)).ne
  have htop2 : ∀ n : ℕ, ω {N, n} ≠ ⊤ := fun n ↦
    (hfin {N, n} (Set.toFinite ({N, n} : Set ℕ))).ne
  refine ⟨fun h n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · have hsum_top : ω {n} + ENNReal.ofReal ε ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨htop1 n, ENNReal.ofReal_ne_top⟩
    have hr := (ENNReal.toReal_lt_toReal hsum_top (htop2 n)).mpr (h n hn)
    rw [ENNReal.toReal_add (htop1 n) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at hr
    linarith
  · have hr := h n hn
    have hlt_r : (ω {n}).toReal + (ENNReal.ofReal ε).toReal < (ω {N, n}).toReal := by
      rw [ENNReal.toReal_ofReal hε.le]; linarith
    rw [← ENNReal.toReal_add (htop1 n) ENNReal.ofReal_ne_top] at hlt_r
    exact (ENNReal.toReal_lt_toReal
      (ENNReal.add_ne_top.mpr ⟨htop1 n, ENNReal.ofReal_ne_top⟩) (htop2 n)).mp hlt_r

theorem isStructuredWeight_condF_iff_tsub (ω : Set ℕ → ℝ≥0∞) (N : ℕ) (ε : ℝ) :
    (∀ n : ℕ, n ≠ N → ω {n} + ENNReal.ofReal ε < ω {N, n}) ↔
      ∀ n : ℕ, n ≠ N → ENNReal.ofReal ε < ω {N, n} - ω {n} := by
  refine ⟨fun h n hn ↦ lt_tsub_iff_left.mpr (by simpa only [add_comm] using h n hn),
    fun h n hn ↦ by simpa only [add_comm] using lt_tsub_iff_left.mp (h n hn)⟩

end SetAndStructuredWeights

section WeightedPredicates

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma sInf_const_attain {S : Set ℝ} (hne : S.Nonempty) (hb : ∀ C ∈ S, 1 ≤ C)
    {rhs lhs : ℝ} (hlhs : 0 ≤ lhs) (hineq : ∀ C ∈ S, rhs ≤ C * lhs) :
    1 ≤ sInf S ∧ rhs ≤ sInf S * lhs := by
  refine ⟨le_csInf hne hb, ?_⟩
  by_cases h0 : lhs = 0
  · obtain ⟨C₀, hC₀⟩ := hne
    have hle := hineq C₀ hC₀
    rw [h0, mul_zero] at hle ⊢; exact hle
  · have hpos : 0 < lhs := lt_of_le_of_ne hlhs (Ne.symm h0)
    rw [← div_le_iff₀ hpos]
    exact le_csInf hne fun C hC ↦ (div_le_iff₀ hpos).mpr (hineq C hC)

/-- Weighted best approximation error `σ_B^ω(x)` (`B : Finset ℕ`). -/
def omegaSigmaError (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) (B : Finset ℕ) (x : X) : ℝ :=
  sInf {r : ℝ | ∃ (A : Finset ℕ) (a : ℕ → 𝕜),
    ω (↑(A \ B) : Set ℕ) ≤ ω (↑(B \ A) : Set ℕ) ∧ r = ‖x - ∑ n ∈ A, a n • b n‖}
theorem omegaSigmaError_def (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) (B : Finset ℕ) (x : X) :
    omegaSigmaError b ω B x = sInf {r : ℝ | ∃ (A : Finset ℕ) (a : ℕ → 𝕜),
      ω (↑(A \ B) : Set ℕ) ≤ ω (↑(B \ A) : Set ℕ) ∧ r = ‖x - ∑ n ∈ A, a n • b n‖} := (rfl)
theorem omegaSigmaError_nonneg (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) (B : Finset ℕ)
    (x : X) : 0 ≤ omegaSigmaError b ω B x :=
  Real.sInf_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- Weighted best projection approximation error `σ̃_B^ω(x)`. -/
def omegaProjSigmaError (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) (B : Finset ℕ) (x : X) : ℝ :=
  sInf {r : ℝ | ∃ A : Finset ℕ,
    ω (↑(A \ B) : Set ℕ) ≤ ω (↑(B \ A) : Set ℕ) ∧ r = ‖x - finsetProj b A x‖}
theorem omegaProjSigmaError_def (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) (B : Finset ℕ) (x : X) :
    omegaProjSigmaError b ω B x = sInf {r : ℝ | ∃ A : Finset ℕ,
      ω (↑(A \ B) : Set ℕ) ≤ ω (↑(B \ A) : Set ℕ) ∧ r = ‖x - finsetProj b A x‖} := (rfl)
theorem omegaProjSigmaError_nonneg (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) (B : Finset ℕ)
    (x : X) : 0 ≤ omegaProjSigmaError b ω B x :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- `b` is `C`-`ω`-greedy (`1 ≤ C`). -/
def IsOmegaGreedyWith (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (x : X) (m : ℕ) (A : Finset ℕ), IsGreedySet b x m A →
    ‖x - finsetProj b A x‖ ≤ C * omegaSigmaError b ω A x
@[simp, grind =] theorem isOmegaGreedyWith_iff (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞)
    (C : ℝ) : IsOmegaGreedyWith b ω C ↔
      1 ≤ C ∧ ∀ (x : X) (m : ℕ) (A : Finset ℕ), IsGreedySet b x m A →
        ‖x - finsetProj b A x‖ ≤ C * omegaSigmaError b ω A x := Iff.rfl
/-- `b` is `ω`-greedy. -/
def IsOmegaGreedy (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) : Prop :=
  ∃ C : ℝ, IsOmegaGreedyWith b ω C
@[simp, grind =] theorem isOmegaGreedy_iff (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) :
    IsOmegaGreedy b ω ↔ ∃ C : ℝ, IsOmegaGreedyWith b ω C := Iff.rfl
/-- Least `ω`-greedy constant `C_g^ω`. -/
def omegaGreedyConst (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) : ℝ :=
  sInf {C : ℝ | IsOmegaGreedyWith b ω C}
theorem omegaGreedyConst_def (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) :
    omegaGreedyConst b ω = sInf {C : ℝ | IsOmegaGreedyWith b ω C} := (rfl)
theorem isOmegaGreedyWith_omegaGreedyConst {b : SchauderBasis 𝕜 X} {ω : Set ℕ → ℝ≥0∞}
    (h : IsOmegaGreedy b ω) : IsOmegaGreedyWith b ω (omegaGreedyConst b ω) := by
  obtain ⟨C₀, hC₀⟩ := h
  exact ⟨le_csInf ⟨C₀, hC₀⟩ fun _ hC ↦ hC.1, fun x m A hA ↦
    (sInf_const_attain (S := {C : ℝ | IsOmegaGreedyWith b ω C}) ⟨C₀, hC₀⟩
      (fun _ hC ↦ hC.1) (omegaSigmaError_nonneg b ω A x) (fun _ hC ↦ hC.2 x m A hA)).2⟩

/-- `b` is `C`-`ω`-almost greedy (`1 ≤ C`). -/
def IsOmegaAlmostGreedyWith (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (x : X) (m : ℕ) (A : Finset ℕ), IsGreedySet b x m A →
    ‖x - finsetProj b A x‖ ≤ C * omegaProjSigmaError b ω A x
@[simp, grind =] theorem isOmegaAlmostGreedyWith_iff (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞)
    (C : ℝ) : IsOmegaAlmostGreedyWith b ω C ↔
      1 ≤ C ∧ ∀ (x : X) (m : ℕ) (A : Finset ℕ), IsGreedySet b x m A →
        ‖x - finsetProj b A x‖ ≤ C * omegaProjSigmaError b ω A x := Iff.rfl
/-- `b` is `ω`-almost greedy. -/
def IsOmegaAlmostGreedy (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) : Prop :=
  ∃ C : ℝ, IsOmegaAlmostGreedyWith b ω C
@[simp, grind =] theorem isOmegaAlmostGreedy_iff (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) :
    IsOmegaAlmostGreedy b ω ↔ ∃ C : ℝ, IsOmegaAlmostGreedyWith b ω C := Iff.rfl
/-- Least `ω`-almost greedy constant `C_{al}^ω`. -/
def omegaAlmostGreedyConst (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) : ℝ :=
  sInf {C : ℝ | IsOmegaAlmostGreedyWith b ω C}
theorem omegaAlmostGreedyConst_def (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) :
    omegaAlmostGreedyConst b ω = sInf {C : ℝ | IsOmegaAlmostGreedyWith b ω C} := (rfl)
theorem isOmegaAlmostGreedyWith_omegaAlmostGreedyConst {b : SchauderBasis 𝕜 X} {ω : Set ℕ → ℝ≥0∞}
    (h : IsOmegaAlmostGreedy b ω) : IsOmegaAlmostGreedyWith b ω (omegaAlmostGreedyConst b ω) := by
  obtain ⟨C₀, hC₀⟩ := h
  exact ⟨le_csInf ⟨C₀, hC₀⟩ fun _ hC ↦ hC.1, fun x m A hA ↦
    (sInf_const_attain (S := {C : ℝ | IsOmegaAlmostGreedyWith b ω C}) ⟨C₀, hC₀⟩
      (fun _ hC ↦ hC.1) (omegaProjSigmaError_nonneg b ω A x) (fun _ hC ↦ hC.2 x m A hA)).2⟩

private lemma ofSeqWeight_sdiff_le_iff {s : ℕ → ℝ} (hs : IsSeqWeight s) (A B : Finset ℕ) :
    ofSeqWeight s (↑(A \ B) : Set ℕ) ≤ ofSeqWeight s (↑(B \ A) : Set ℕ) ↔
      seqWeightSum s A ≤ seqWeightSum s B := by
  rw [ofSeqWeight_coe_finset s (A \ B) (fun n _ ↦ (hs n).le),
    ofSeqWeight_coe_finset s (B \ A) (fun n _ ↦ (hs n).le),
    ENNReal.ofReal_le_ofReal_iff (seqWeightSum_nonneg hs (B \ A))]
  have hA : seqWeightSum s (A \ B) + seqWeightSum s (A ∩ B) = seqWeightSum s A := by
    simp only [seqWeightSum_def]
    have h := Finset.sum_sdiff (f := s) (Finset.inter_subset_left (s₁ := A) (s₂ := B))
    rwa [Finset.sdiff_inter_self_left] at h
  have hB : seqWeightSum s (B \ A) + seqWeightSum s (A ∩ B) = seqWeightSum s B := by
    simp only [seqWeightSum_def]
    have h := Finset.sum_sdiff (f := s) (Finset.inter_subset_left (s₁ := B) (s₂ := A))
    rwa [Finset.sdiff_inter_self_left, Finset.inter_comm B A] at h
  constructor <;> intro <;> linarith

/-- Remark 1.5 (error identity): for a sequential weight `s`, `σ_{s(B)}^s(x) = σ_B^{ω_s}(x)`. -/
theorem seqSigmaError_eq_omegaSigmaError_ofSeqWeight (b : SchauderBasis 𝕜 X) {s : ℕ → ℝ}
    (hs : IsSeqWeight s) (B : Finset ℕ) (x : X) :
    seqSigmaError b s (seqWeightSum s B) x = omegaSigmaError b (ofSeqWeight s) B x := by
  rw [seqSigmaError_def, omegaSigmaError_def]
  congr 1; ext r; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨A, a, hle, hr⟩ ↦ ⟨A, a, (ofSeqWeight_sdiff_le_iff hs A B).mpr hle, hr⟩,
    fun ⟨A, a, hle, hr⟩ ↦ ⟨A, a, (ofSeqWeight_sdiff_le_iff hs A B).mp hle, hr⟩⟩

/-- Remark 1.5 (projection error identity): for a sequential weight `s`,
`σ̃_{s(B)}^s(x) = σ̃_B^{ω_s}(x)`. -/
theorem seqProjSigmaError_eq_omegaProjSigmaError_ofSeqWeight (b : SchauderBasis 𝕜 X) {s : ℕ → ℝ}
    (hs : IsSeqWeight s) (B : Finset ℕ) (x : X) :
    seqProjSigmaError b s (seqWeightSum s B) x = omegaProjSigmaError b (ofSeqWeight s) B x := by
  rw [seqProjSigmaError_def, omegaProjSigmaError_def]
  congr 1; ext r; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨A, hle, hr⟩ ↦ ⟨A, (ofSeqWeight_sdiff_le_iff hs A B).mpr hle, hr⟩,
    fun ⟨A, hle, hr⟩ ↦ ⟨A, (ofSeqWeight_sdiff_le_iff hs A B).mp hle, hr⟩⟩

/-- Remark 1.5: `IsSeqGreedyWith b s C ↔ IsOmegaGreedyWith b (ofSeqWeight s) C`. -/
theorem isSeqGreedyWith_iff_isOmegaGreedyWith_ofSeqWeight (b : SchauderBasis 𝕜 X) {s : ℕ → ℝ}
    (hs : IsSeqWeight s) (C : ℝ) :
    IsSeqGreedyWith b s C ↔ IsOmegaGreedyWith b (ofSeqWeight s) C := by
  simp only [isSeqGreedyWith_iff, isOmegaGreedyWith_iff,
    seqSigmaError_eq_omegaSigmaError_ofSeqWeight b hs]

/-- Remark 1.5: `IsSeqAlmostGreedyWith b s C ↔ IsOmegaAlmostGreedyWith b (ofSeqWeight s) C`. -/
theorem isSeqAlmostGreedyWith_iff_isOmegaAlmostGreedyWith_ofSeqWeight (b : SchauderBasis 𝕜 X)
    {s : ℕ → ℝ} (hs : IsSeqWeight s) (C : ℝ) :
    IsSeqAlmostGreedyWith b s C ↔ IsOmegaAlmostGreedyWith b (ofSeqWeight s) C := by
  simp only [isSeqAlmostGreedyWith_iff, isOmegaAlmostGreedyWith_iff,
    seqProjSigmaError_eq_omegaProjSigmaError_ofSeqWeight b hs]

/-- `b` has `C`-`ω`-Property (A) (`1 ≤ C`). -/
def HasOmegaPropertyAWith (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (x : X) (A B : Finset ℕ) (ε δ : ℕ → 𝕜),
    coordSupNorm b x ≤ 1 → ω (↑A : Set ℕ) ≤ ω (↑B : Set ℕ) → AreDisjointWithSupp b A B x →
    IsSignSeq ε → IsSignSeq δ → ‖x + signedIndicatorVec b ε A‖ ≤ C * ‖x + signedIndicatorVec b δ B‖
@[simp, grind =] theorem hasOmegaPropertyAWith_iff (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞)
    (C : ℝ) : HasOmegaPropertyAWith b ω C ↔
      1 ≤ C ∧ ∀ (x : X) (A B : Finset ℕ) (ε δ : ℕ → 𝕜),
        coordSupNorm b x ≤ 1 → ω (↑A : Set ℕ) ≤ ω (↑B : Set ℕ) → AreDisjointWithSupp b A B x →
        IsSignSeq ε → IsSignSeq δ →
        ‖x + signedIndicatorVec b ε A‖ ≤ C * ‖x + signedIndicatorVec b δ B‖ := Iff.rfl
/-- `b` has `ω`-Property (A). -/
def HasOmegaPropertyA (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) : Prop :=
  ∃ C : ℝ, HasOmegaPropertyAWith b ω C
@[simp, grind =] theorem hasOmegaPropertyA_iff (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) :
    HasOmegaPropertyA b ω ↔ ∃ C : ℝ, HasOmegaPropertyAWith b ω C := Iff.rfl
/-- Least `ω`-Property (A) constant `C_b^ω`. -/
def omegaPropertyAConst (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) : ℝ :=
  sInf {C : ℝ | HasOmegaPropertyAWith b ω C}
theorem omegaPropertyAConst_def (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) :
    omegaPropertyAConst b ω = sInf {C : ℝ | HasOmegaPropertyAWith b ω C} := (rfl)
theorem hasOmegaPropertyAWith_omegaPropertyAConst {b : SchauderBasis 𝕜 X} {ω : Set ℕ → ℝ≥0∞}
    (h : HasOmegaPropertyA b ω) : HasOmegaPropertyAWith b ω (omegaPropertyAConst b ω) := by
  obtain ⟨C₀, hC₀⟩ := h
  exact ⟨le_csInf ⟨C₀, hC₀⟩ fun _ hC ↦ hC.1, fun x A B ε δ hx hw hdisj hε hδ ↦
    (sInf_const_attain (S := {C : ℝ | HasOmegaPropertyAWith b ω C}) ⟨C₀, hC₀⟩
      (fun _ hC ↦ hC.1) (norm_nonneg _) (fun _ hC ↦ hC.2 x A B ε δ hx hw hdisj hε hδ)).2⟩

theorem hasSeqPropertyAWith_iff_hasOmegaPropertyAWith_ofSeqWeight (b : SchauderBasis 𝕜 X)
    {s : ℕ → ℝ} (hs : IsSeqWeight s) (C : ℝ) :
    HasSeqPropertyAWith b s C ↔ HasOmegaPropertyAWith b (ofSeqWeight s) C := by
  simp only [hasSeqPropertyAWith_iff, hasOmegaPropertyAWith_iff]
  refine and_congr_right fun _ ↦ forall₅_congr fun x A B ε δ ↦ ?_
  rw [ofSeqWeight_coe_finset s A (fun n _ ↦ (hs n).le),
    ofSeqWeight_coe_finset s B (fun n _ ↦ (hs n).le),
    ENNReal.ofReal_le_ofReal_iff (seqWeightSum_nonneg hs B)]

/-- `b` is `C`-`ω`-disjoint democratic (`1 ≤ C`). -/
def IsOmegaDisjointDemocraticWith (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ A B : Finset ℕ, ω (↑A : Set ℕ) ≤ ω (↑B : Set ℕ) → Disjoint A B →
    ‖indicatorVec b A‖ ≤ C * ‖indicatorVec b B‖
@[simp, grind =] theorem isOmegaDisjointDemocraticWith_iff (b : SchauderBasis 𝕜 X)
    (ω : Set ℕ → ℝ≥0∞) (C : ℝ) :
    IsOmegaDisjointDemocraticWith b ω C ↔
      1 ≤ C ∧ ∀ A B : Finset ℕ, ω (↑A : Set ℕ) ≤ ω (↑B : Set ℕ) → Disjoint A B →
        ‖indicatorVec b A‖ ≤ C * ‖indicatorVec b B‖ := Iff.rfl
/-- `b` is `ω`-disjoint democratic. -/
def IsOmegaDisjointDemocratic (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) : Prop :=
  ∃ C : ℝ, IsOmegaDisjointDemocraticWith b ω C
@[simp, grind =] theorem isOmegaDisjointDemocratic_iff (b : SchauderBasis 𝕜 X)
    (ω : Set ℕ → ℝ≥0∞) :
    IsOmegaDisjointDemocratic b ω ↔ ∃ C : ℝ, IsOmegaDisjointDemocraticWith b ω C := Iff.rfl
/-- Least `ω`-disjoint democratic constant `C_{d,⊔}^ω`. -/
def omegaDisjointDemocraticConst (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) : ℝ :=
  sInf {C : ℝ | IsOmegaDisjointDemocraticWith b ω C}
theorem omegaDisjointDemocraticConst_def (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) :
    omegaDisjointDemocraticConst b ω = sInf {C : ℝ | IsOmegaDisjointDemocraticWith b ω C} := (rfl)
theorem isOmegaDisjointDemocraticWith_const {b : SchauderBasis 𝕜 X} {ω : Set ℕ → ℝ≥0∞}
    (h : IsOmegaDisjointDemocratic b ω) :
    IsOmegaDisjointDemocraticWith b ω (omegaDisjointDemocraticConst b ω) := by
  obtain ⟨C₀, hC₀⟩ := h
  exact ⟨le_csInf ⟨C₀, hC₀⟩ fun _ hC ↦ hC.1, fun A B hw hdisj ↦
    (sInf_const_attain (S := {C : ℝ | IsOmegaDisjointDemocraticWith b ω C}) ⟨C₀, hC₀⟩
      (fun _ hC ↦ hC.1) (norm_nonneg _) (fun _ hC ↦ hC.2 A B hw hdisj)).2⟩

/-- `b` is `C`-`ω`-disjoint superdemocratic (`1 ≤ C`). -/
def IsOmegaDisjointSuperDemocraticWith (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) (C : ℝ) :
    Prop :=
  1 ≤ C ∧ ∀ (A B : Finset ℕ) (ε δ : ℕ → 𝕜),
    ω (↑A : Set ℕ) ≤ ω (↑B : Set ℕ) → Disjoint A B → IsSignSeq ε → IsSignSeq δ →
    ‖signedIndicatorVec b ε A‖ ≤ C * ‖signedIndicatorVec b δ B‖
@[simp, grind =] theorem isOmegaDisjointSuperDemocraticWith_iff (b : SchauderBasis 𝕜 X)
    (ω : Set ℕ → ℝ≥0∞) (C : ℝ) :
    IsOmegaDisjointSuperDemocraticWith b ω C ↔
      1 ≤ C ∧ ∀ (A B : Finset ℕ) (ε δ : ℕ → 𝕜),
        ω (↑A : Set ℕ) ≤ ω (↑B : Set ℕ) → Disjoint A B → IsSignSeq ε → IsSignSeq δ →
        ‖signedIndicatorVec b ε A‖ ≤ C * ‖signedIndicatorVec b δ B‖ := Iff.rfl
/-- `b` is `ω`-disjoint superdemocratic. -/
def IsOmegaDisjointSuperDemocratic (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) : Prop :=
  ∃ C : ℝ, IsOmegaDisjointSuperDemocraticWith b ω C
@[simp, grind =] theorem isOmegaDisjointSuperDemocratic_iff (b : SchauderBasis 𝕜 X)
    (ω : Set ℕ → ℝ≥0∞) :
    IsOmegaDisjointSuperDemocratic b ω ↔
      ∃ C : ℝ, IsOmegaDisjointSuperDemocraticWith b ω C := Iff.rfl
/-- Least `ω`-disjoint superdemocratic constant `C_{sd,⊔}^ω`. -/
def omegaDisjointSuperDemocraticConst (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) : ℝ :=
  sInf {C : ℝ | IsOmegaDisjointSuperDemocraticWith b ω C}
theorem omegaDisjointSuperDemocraticConst_def (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) :
    omegaDisjointSuperDemocraticConst b ω =
      sInf {C : ℝ | IsOmegaDisjointSuperDemocraticWith b ω C} := (rfl)
theorem isOmegaDisjointSuperDemocraticWith_const {b : SchauderBasis 𝕜 X} {ω : Set ℕ → ℝ≥0∞}
    (h : IsOmegaDisjointSuperDemocratic b ω) :
    IsOmegaDisjointSuperDemocraticWith b ω (omegaDisjointSuperDemocraticConst b ω) := by
  obtain ⟨C₀, hC₀⟩ := h
  exact ⟨le_csInf ⟨C₀, hC₀⟩ fun _ hC ↦ hC.1, fun A B ε δ hw hdisj hε hδ ↦
    (sInf_const_attain (S := {C : ℝ | IsOmegaDisjointSuperDemocraticWith b ω C}) ⟨C₀, hC₀⟩
      (fun _ hC ↦ hC.1) (norm_nonneg _) (fun _ hC ↦ hC.2 A B ε δ hw hdisj hε hδ)).2⟩

/-- `b` is `C`-`ω`-democratic (`1 ≤ C`, without disjointness). -/
def IsOmegaDemocraticWith (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ A B : Finset ℕ, ω (↑A : Set ℕ) ≤ ω (↑B : Set ℕ) →
    ‖indicatorVec b A‖ ≤ C * ‖indicatorVec b B‖
@[simp, grind =] theorem isOmegaDemocraticWith_iff (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞)
    (C : ℝ) : IsOmegaDemocraticWith b ω C ↔
      1 ≤ C ∧ ∀ A B : Finset ℕ, ω (↑A : Set ℕ) ≤ ω (↑B : Set ℕ) →
        ‖indicatorVec b A‖ ≤ C * ‖indicatorVec b B‖ := Iff.rfl
/-- `b` is `ω`-democratic. -/
def IsOmegaDemocratic (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) : Prop :=
  ∃ C : ℝ, IsOmegaDemocraticWith b ω C
@[simp, grind =] theorem isOmegaDemocratic_iff (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) :
    IsOmegaDemocratic b ω ↔ ∃ C : ℝ, IsOmegaDemocraticWith b ω C := Iff.rfl

/-- `b` is `C`-`ω`-superdemocratic (`1 ≤ C`, without disjointness). -/
def IsOmegaSuperDemocraticWith (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (A B : Finset ℕ) (ε δ : ℕ → 𝕜),
    ω (↑A : Set ℕ) ≤ ω (↑B : Set ℕ) → IsSignSeq ε → IsSignSeq δ →
    ‖signedIndicatorVec b ε A‖ ≤ C * ‖signedIndicatorVec b δ B‖
@[simp, grind =] theorem isOmegaSuperDemocraticWith_iff (b : SchauderBasis 𝕜 X)
    (ω : Set ℕ → ℝ≥0∞) (C : ℝ) : IsOmegaSuperDemocraticWith b ω C ↔
      1 ≤ C ∧ ∀ (A B : Finset ℕ) (ε δ : ℕ → 𝕜),
        ω (↑A : Set ℕ) ≤ ω (↑B : Set ℕ) → IsSignSeq ε → IsSignSeq δ →
        ‖signedIndicatorVec b ε A‖ ≤ C * ‖signedIndicatorVec b δ B‖ := Iff.rfl
/-- `b` is `ω`-superdemocratic. -/
def IsOmegaSuperDemocratic (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) : Prop :=
  ∃ C : ℝ, IsOmegaSuperDemocraticWith b ω C
@[simp, grind =] theorem isOmegaSuperDemocratic_iff (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) :
    IsOmegaSuperDemocratic b ω ↔ ∃ C : ℝ, IsOmegaSuperDemocraticWith b ω C := Iff.rfl

theorem isOmegaDemocraticWith_cardSetWeight_iff (b : SchauderBasis 𝕜 X)
    (C : ℝ) : IsOmegaDemocraticWith b cardSetWeight C ↔ IsDemocraticWith b C := by
  simp [isOmegaDemocraticWith_iff, isDemocraticWith_iff]

theorem isOmegaSuperDemocraticWith_cardSetWeight_iff (b : SchauderBasis 𝕜 X)
    (C : ℝ) : IsOmegaSuperDemocraticWith b cardSetWeight C ↔ IsSuperDemocraticWith b C := by
  simp [isOmegaSuperDemocraticWith_iff, isSuperDemocraticWith_iff]

/-- Chebyshev greedy sum predicate `CG_m(x)` associated to a set `A`:
`supp b cg ⊆ A` and `‖x - cg‖ ≤ ‖x - ∑ n ∈ A, a n • b n‖` for every `a : ℕ → 𝕜`. -/
def IsChebyshevGreedySum (b : SchauderBasis 𝕜 X) (x : X) (A : Finset ℕ) (cg : X) : Prop :=
  supp b cg ⊆ (A : Set ℕ) ∧ ∀ a : ℕ → 𝕜, ‖x - cg‖ ≤ ‖x - ∑ n ∈ A, a n • b n‖
@[simp, grind =] theorem isChebyshevGreedySum_iff (b : SchauderBasis 𝕜 X) (x : X) (A : Finset ℕ)
    (cg : X) : IsChebyshevGreedySum b x A cg ↔
      supp b cg ⊆ (A : Set ℕ) ∧ ∀ a : ℕ → 𝕜, ‖x - cg‖ ≤ ‖x - ∑ n ∈ A, a n • b n‖ := Iff.rfl

/-- Every vector `x` and finite index set `A` admits a Chebyshev greedy sum `cg` in
`span 𝕜 (b '' A)` (by finite-dimensional properness over `RCLike 𝕜`). -/
theorem exists_isChebyshevGreedySum (b : SchauderBasis 𝕜 X) (x : X) (A : Finset ℕ) :
    ∃ cg : X, IsChebyshevGreedySum b x A cg := by
  let S : Submodule 𝕜 X := Submodule.span 𝕜 (b '' (A : Set ℕ))
  have hfd : FiniteDimensional 𝕜 S := Module.Finite.span_of_finite 𝕜 (b '' (A : Set ℕ)).toFinite
  have : ProperSpace S := FiniteDimensional.proper 𝕜 S
  let f : S → ℝ := fun y ↦ ‖x - (y : X)‖
  have hf_cont : Continuous f := (continuous_const.sub continuous_subtype_val).norm
  let K : Set S := {y : S | ‖(y : X)‖ ≤ 2 * ‖x‖}
  have hK_closed : IsClosed K := isClosed_le continuous_subtype_val.norm continuous_const
  have hK_bdd : Bornology.IsBounded K :=
    isBounded_iff_forall_norm_le.mpr ⟨2 * ‖x‖, fun y hy ↦ hy⟩
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_ne : K.Nonempty := ⟨0, by simp [K]⟩
  obtain ⟨cgS, _, hmin⟩ := hK_compact.exists_isMinOn hK_ne hf_cont.continuousOn
  refine ⟨(cgS : X), (supp_subset_iff_exists_sum b (cgS : X) A).mpr ?_, fun a ↦ ?_⟩
  · have hmem : (cgS : X) ∈ Submodule.span 𝕜 (b '' (A : Set ℕ)) := cgS.2
    rw [Submodule.mem_span_set] at hmem
    obtain ⟨c, hc_supp, hcsum⟩ := hmem
    refine ⟨fun n ↦ c (b n), ?_⟩
    classical
    have hsub : ↑c.support ⊆ (b '' (A : Set ℕ)) := fun y hy ↦ hc_supp hy
    have hinj : Set.InjOn b (A : Set ℕ) := fun i _ j _ hij ↦ by
      by_contra hne
      have h0 := congrArg (b.coord i) hij
      simp [b.ortho, hne] at h0
    have hto : ∑ y ∈ c.support, c y • y = ∑ y ∈ A.image b, c y • y := by
      refine Finset.sum_subset (fun y hy ↦ ?_) (fun y _ hy0 ↦ ?_)
      · obtain ⟨i, hiA, rfl⟩ := hsub (Finset.mem_coe.mp hy)
        exact Finset.mem_image_of_mem b hiA
      · rw [Finsupp.mem_support_iff, not_not] at hy0
        rw [hy0, zero_smul]
    rw [← hcsum, Finsupp.sum, hto, Finset.sum_image (fun i hi j hj hij ↦ hinj hi hj hij)]
  · let y : X := ∑ n ∈ A, a n • b n
    have hyS : y ∈ S := Submodule.sum_mem _ fun n hn ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hn, rfl⟩)
    by_cases hyK : ‖y‖ ≤ 2 * ‖x‖
    · exact hmin (show (⟨y, hyS⟩ : S) ∈ K from hyK)
    · have h0K : (0 : S) ∈ K := by simp [K]
      have hle0 : ‖x - (cgS : X)‖ ≤ ‖x‖ := by simpa [f] using hmin h0K
      have hygt : 2 * ‖x‖ < ‖y‖ := lt_of_not_ge hyK
      have htri : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
        have hsub : ‖y‖ - ‖x‖ ≤ ‖y - x‖ := norm_sub_norm_le y x
        rwa [norm_sub_rev] at hsub
      exact hle0.trans (by linarith)

theorem norm_sub_eq_sInf_of_isChebyshevGreedySum (b : SchauderBasis 𝕜 X) (x : X) (A : Finset ℕ)
    {cg : X} (hcg : IsChebyshevGreedySum b x A cg) :
    ‖x - cg‖ = sInf {r : ℝ | ∃ a : ℕ → 𝕜, r = ‖x - ∑ n ∈ A, a n • b n‖} := by
  obtain ⟨a₀, ha₀⟩ := (supp_subset_iff_exists_sum b cg A).mp hcg.1
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨‖x‖, fun _ ↦ 0, by simp⟩ fun _ ⟨a, hr⟩ ↦ hr ▸ hcg.2 a
  · exact csInf_le ⟨0, fun _ ⟨_, hr⟩ ↦ hr ▸ norm_nonneg _⟩ ⟨a₀, ha₀ ▸ rfl⟩

/-- `b` is `C`-`ω`-semi-greedy (`1 ≤ C`). -/
def IsOmegaSemiGreedyWith (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (x : X) (m : ℕ) (A : Finset ℕ) (cg : X),
    IsGreedySet b x m A → IsChebyshevGreedySum b x A cg → ‖x - cg‖ ≤ C * omegaSigmaError b ω A x
@[simp, grind =] theorem isOmegaSemiGreedyWith_iff (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞)
    (C : ℝ) : IsOmegaSemiGreedyWith b ω C ↔
      1 ≤ C ∧ ∀ (x : X) (m : ℕ) (A : Finset ℕ) (cg : X),
        IsGreedySet b x m A → IsChebyshevGreedySum b x A cg →
        ‖x - cg‖ ≤ C * omegaSigmaError b ω A x := Iff.rfl
/-- `b` is `ω`-semi-greedy. -/
def IsOmegaSemiGreedy (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) : Prop :=
  ∃ C : ℝ, IsOmegaSemiGreedyWith b ω C
@[simp, grind =] theorem isOmegaSemiGreedy_iff (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) :
    IsOmegaSemiGreedy b ω ↔ ∃ C : ℝ, IsOmegaSemiGreedyWith b ω C := Iff.rfl
/-- Least `ω`-semi-greedy constant `C_s^ω`. -/
def omegaSemiGreedyConst (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) : ℝ :=
  sInf {C : ℝ | IsOmegaSemiGreedyWith b ω C}
theorem omegaSemiGreedyConst_def (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) :
    omegaSemiGreedyConst b ω = sInf {C : ℝ | IsOmegaSemiGreedyWith b ω C} := (rfl)
theorem isOmegaSemiGreedyWith_omegaSemiGreedyConst {b : SchauderBasis 𝕜 X} {ω : Set ℕ → ℝ≥0∞}
    (h : IsOmegaSemiGreedy b ω) : IsOmegaSemiGreedyWith b ω (omegaSemiGreedyConst b ω) := by
  obtain ⟨C₀, hC₀⟩ := h
  exact ⟨le_csInf ⟨C₀, hC₀⟩ fun _ hC ↦ hC.1, fun x m A cg hA hcg ↦
    (sInf_const_attain (S := {C : ℝ | IsOmegaSemiGreedyWith b ω C}) ⟨C₀, hC₀⟩
      (fun _ hC ↦ hC.1) (omegaSigmaError_nonneg b ω A x) (fun _ hC ↦ hC.2 x m A cg hA hcg)).2⟩

/-- Weighted partial-sum approximation error `σ̄_A^ω(x)` using initial segments `Finset.range k`.
-/
def omegaPartialSigmaError (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) (A : Finset ℕ) (x : X) :
    ℝ :=
  sInf {r : ℝ | ∃ k : ℕ,
    ω (↑(Finset.range k \ A) : Set ℕ) ≤ ω (↑(A \ Finset.range k) : Set ℕ) ∧
      r = ‖x - b.proj k x‖}
theorem omegaPartialSigmaError_def (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) (A : Finset ℕ)
    (x : X) : omegaPartialSigmaError b ω A x = sInf {r : ℝ | ∃ k : ℕ,
      ω (↑(Finset.range k \ A) : Set ℕ) ≤ ω (↑(A \ Finset.range k) : Set ℕ) ∧
        r = ‖x - b.proj k x‖} := (rfl)
theorem omegaPartialSigmaError_nonneg (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) (A : Finset ℕ)
    (x : X) : 0 ≤ omegaPartialSigmaError b ω A x :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- `b` is `C`-`ω`-partially greedy (`1 ≤ C`). -/
def IsOmegaPartiallyGreedyWith (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (x : X) (m : ℕ) (A : Finset ℕ), IsGreedySet b x m A →
    ‖x - finsetProj b A x‖ ≤ C * omegaPartialSigmaError b ω A x
@[simp, grind =] theorem isOmegaPartiallyGreedyWith_iff (b : SchauderBasis 𝕜 X)
    (ω : Set ℕ → ℝ≥0∞) (C : ℝ) : IsOmegaPartiallyGreedyWith b ω C ↔
      1 ≤ C ∧ ∀ (x : X) (m : ℕ) (A : Finset ℕ), IsGreedySet b x m A →
        ‖x - finsetProj b A x‖ ≤ C * omegaPartialSigmaError b ω A x := Iff.rfl
/-- `b` is `ω`-partially greedy. -/
def IsOmegaPartiallyGreedy (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) : Prop :=
  ∃ C : ℝ, IsOmegaPartiallyGreedyWith b ω C
@[simp, grind =] theorem isOmegaPartiallyGreedy_iff (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) :
    IsOmegaPartiallyGreedy b ω ↔ ∃ C : ℝ, IsOmegaPartiallyGreedyWith b ω C := Iff.rfl
/-- Least `ω`-partially greedy constant `C_p^ω`. -/
def omegaPartiallyGreedyConst (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) : ℝ :=
  sInf {C : ℝ | IsOmegaPartiallyGreedyWith b ω C}
theorem omegaPartiallyGreedyConst_def (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) :
    omegaPartiallyGreedyConst b ω = sInf {C : ℝ | IsOmegaPartiallyGreedyWith b ω C} := (rfl)
theorem isOmegaPartiallyGreedyWith_omegaPartiallyGreedyConst {b : SchauderBasis 𝕜 X}
    {ω : Set ℕ → ℝ≥0∞} (h : IsOmegaPartiallyGreedy b ω) :
    IsOmegaPartiallyGreedyWith b ω (omegaPartiallyGreedyConst b ω) := by
  obtain ⟨C₀, hC₀⟩ := h
  exact ⟨le_csInf ⟨C₀, hC₀⟩ fun _ hC ↦ hC.1, fun x m A hA ↦
    (sInf_const_attain (S := {C : ℝ | IsOmegaPartiallyGreedyWith b ω C}) ⟨C₀, hC₀⟩
      (fun _ hC ↦ hC.1) (omegaPartialSigmaError_nonneg b ω A x)
      (fun _ hC ↦ hC.2 x m A hA)).2⟩

/-- `b` is `C`-`ς`-partially greedy. -/
def IsSeqPartiallyGreedyWith (b : SchauderBasis 𝕜 X) (s : ℕ → ℝ) (C : ℝ) : Prop :=
  IsOmegaPartiallyGreedyWith b (ofSeqWeight s) C
@[simp, grind =] theorem isSeqPartiallyGreedyWith_iff (b : SchauderBasis 𝕜 X) (s : ℕ → ℝ) (C : ℝ) :
    IsSeqPartiallyGreedyWith b s C ↔ IsOmegaPartiallyGreedyWith b (ofSeqWeight s) C := Iff.rfl
/-- `b` is `ς`-partially greedy. -/
def IsSeqPartiallyGreedy (b : SchauderBasis 𝕜 X) (s : ℕ → ℝ) : Prop :=
  IsOmegaPartiallyGreedy b (ofSeqWeight s)
@[simp, grind =] theorem isSeqPartiallyGreedy_iff (b : SchauderBasis 𝕜 X) (s : ℕ → ℝ) :
    IsSeqPartiallyGreedy b s ↔ IsOmegaPartiallyGreedy b (ofSeqWeight s) := Iff.rfl

/-- `b` is `C`-`ω`-PSLC (`1 ≤ C`). -/
def IsOmegaPSLCWith (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (x : X) (A B : Finset ℕ) (ε δ : ℕ → 𝕜),
    coordSupNorm b x ≤ 1 → ω (↑A : Set ℕ) ≤ ω (↑B : Set ℕ) →
    (∀ a ∈ A, ∀ n ∈ supp b x, a < n) → GreedyBasis.FinsetLt A B →
    Disjoint (↑B : Set ℕ) (supp b x) → IsSignSeq ε → IsSignSeq δ →
    ‖x + signedIndicatorVec b ε A‖ ≤ C * ‖x + signedIndicatorVec b δ B‖
@[simp, grind =] theorem isOmegaPSLCWith_iff (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) (C : ℝ) :
    IsOmegaPSLCWith b ω C ↔
      1 ≤ C ∧ ∀ (x : X) (A B : Finset ℕ) (ε δ : ℕ → 𝕜),
        coordSupNorm b x ≤ 1 → ω (↑A : Set ℕ) ≤ ω (↑B : Set ℕ) →
        (∀ a ∈ A, ∀ n ∈ supp b x, a < n) → GreedyBasis.FinsetLt A B →
        Disjoint (↑B : Set ℕ) (supp b x) → IsSignSeq ε → IsSignSeq δ →
        ‖x + signedIndicatorVec b ε A‖ ≤ C * ‖x + signedIndicatorVec b δ B‖ := Iff.rfl
/-- `b` is `ω`-PSLC. -/
def IsOmegaPSLC (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) : Prop :=
  ∃ C : ℝ, IsOmegaPSLCWith b ω C
@[simp, grind =] theorem isOmegaPSLC_iff (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) :
    IsOmegaPSLC b ω ↔ ∃ C : ℝ, IsOmegaPSLCWith b ω C := Iff.rfl
/-- Least `ω`-PSLC constant `C_{pl}^ω`. -/
def omegaPSLCConst (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) : ℝ :=
  sInf {C : ℝ | IsOmegaPSLCWith b ω C}
theorem omegaPSLCConst_def (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) :
    omegaPSLCConst b ω = sInf {C : ℝ | IsOmegaPSLCWith b ω C} := (rfl)
theorem isOmegaPSLCWith_omegaPSLCConst {b : SchauderBasis 𝕜 X} {ω : Set ℕ → ℝ≥0∞}
    (h : IsOmegaPSLC b ω) : IsOmegaPSLCWith b ω (omegaPSLCConst b ω) := by
  obtain ⟨C₀, hC₀⟩ := h
  exact ⟨le_csInf ⟨C₀, hC₀⟩ fun _ hC ↦ hC.1, fun x A B ε δ hx hw hAx hlt hBx hε hδ ↦
    (sInf_const_attain (S := {C : ℝ | IsOmegaPSLCWith b ω C}) ⟨C₀, hC₀⟩
      (fun _ hC ↦ hC.1) (norm_nonneg _)
      (fun _ hC ↦ hC.2 x A B ε δ hx hw hAx hlt hBx hε hδ)).2⟩

/-- `b` is `C`-`ω`-conservative (`1 ≤ C`). -/
def IsOmegaConservativeWith (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ A B : Finset ℕ, GreedyBasis.FinsetLt A B → ω (↑A : Set ℕ) ≤ ω (↑B : Set ℕ) →
    ‖indicatorVec b A‖ ≤ C * ‖indicatorVec b B‖
@[simp, grind =] theorem isOmegaConservativeWith_iff (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞)
    (C : ℝ) : IsOmegaConservativeWith b ω C ↔
      1 ≤ C ∧ ∀ A B : Finset ℕ, GreedyBasis.FinsetLt A B → ω (↑A : Set ℕ) ≤ ω (↑B : Set ℕ) →
        ‖indicatorVec b A‖ ≤ C * ‖indicatorVec b B‖ := Iff.rfl
/-- `b` is `ω`-conservative. -/
def IsOmegaConservative (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) : Prop :=
  ∃ C : ℝ, IsOmegaConservativeWith b ω C
@[simp, grind =] theorem isOmegaConservative_iff (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) :
    IsOmegaConservative b ω ↔ ∃ C : ℝ, IsOmegaConservativeWith b ω C := Iff.rfl

/-- `b` is `C`-`ω`-superconservative (`1 ≤ C`). -/
def IsOmegaSuperConservativeWith (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (A B : Finset ℕ) (ε δ : ℕ → 𝕜),
    GreedyBasis.FinsetLt A B → ω (↑A : Set ℕ) ≤ ω (↑B : Set ℕ) → IsSignSeq ε → IsSignSeq δ →
    ‖signedIndicatorVec b ε A‖ ≤ C * ‖signedIndicatorVec b δ B‖
@[simp, grind =] theorem isOmegaSuperConservativeWith_iff (b : SchauderBasis 𝕜 X)
    (ω : Set ℕ → ℝ≥0∞) (C : ℝ) : IsOmegaSuperConservativeWith b ω C ↔
      1 ≤ C ∧ ∀ (A B : Finset ℕ) (ε δ : ℕ → 𝕜),
        GreedyBasis.FinsetLt A B → ω (↑A : Set ℕ) ≤ ω (↑B : Set ℕ) → IsSignSeq ε → IsSignSeq δ →
        ‖signedIndicatorVec b ε A‖ ≤ C * ‖signedIndicatorVec b δ B‖ := Iff.rfl
/-- `b` is `ω`-superconservative. -/
def IsOmegaSuperConservative (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) : Prop :=
  ∃ C : ℝ, IsOmegaSuperConservativeWith b ω C
@[simp, grind =] theorem isOmegaSuperConservative_iff (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞) :
    IsOmegaSuperConservative b ω ↔ ∃ C : ℝ, IsOmegaSuperConservativeWith b ω C := Iff.rfl

end WeightedPredicates

end Papers.arxiv_2205_06839
