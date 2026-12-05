module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arda Sahiner, Tolga Ergen, Batu Ozturkler,
   John Pauly, Morteza Mardani, Mert Pilanci, "Unraveling Attention via Convex Duality: Analysis
   and Interpretations of Vision Transformers", arXiv:2205.08078 (v1),
   https://arxiv.org/abs/2205.08078. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_08078.Defs
public import TauCeti.Analysis.Convex.FenchelMoreau
import Mathlib.Analysis.Convex.Continuous

/-!
# Convex Duality and Linear / Block-Pinching Engines

Weight-decay rescaling, Fenchel conjugation, master constrained-nuclear strong duality, and linear
SVD / nuclear-norm block-pinching engines for *Unraveling Attention via Convex Duality: Analysis
and Interpretations of Vision Transformers* (`arXiv:2205.08078v1`, Appendix A.1 Lemmas A.1–A.2,
§3 Corollary 3.2):

## Main declarations

- `IsPosHomogeneous1`, `primalWeightDecayObj`, `primalRescaledObj`, `lem_rescaling_ereal`,
  `lem_rescaling_sInf`: Lemma A.1 (`lem:rescaling`) rescaling equivalence and parameter maps.
- `lossConjugate`, `fenchelDualVal_le_primalRescaledVal`, `masterConvexVal_eq_masterDualVal`:
  Frobenius Fenchel conjugate, unconditional weak duality, and master zero-gap strong duality.
- `matFlattenEquiv`, `linearArchPrimalVal_eq_convexVal`, `linearArchConvexVal_eq_dualVal`,
  `lem_duality_linear`, `exists_primal_of_convexLinear_of_rank_le`: linear architecture convex
  duality and SVD solution recovery.
- `sigmaBlockExtract`, `sigmaBlockDiag`, `sum_sigmaBlockExtract_nuclearNorm_le`,
  `sigmaBlockDiag_nuclearNorm`: nuclear-norm block-pinching inequality and block-diagonal identity.

## Source correspondence

- `lem:rescaling` (`icml2022.tex:586–609`), `lem:duality` (`icml2022.tex:611–645`),
  SVD recovery (`icml2022.tex:693–715`), pinching (`icml2022.tex:717–734`).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for ReLU and Gated-ReLU bounds).
-/

@[expose] public section
namespace Papers.arxiv_2205_08078
open scoped Matrix BigOperators Pointwise NNReal ENNReal InnerProductSpace

/-! ### 1. Lemma A.1 (`lem:rescaling`): Weight-Decay to Norm-Constrained Rescaling -/
section Rescaling
/-- Positive degree-1 homogeneity `g x (α • W₁) = α • g x W₁` for `0 < α`. -/
def IsPosHomogeneous1 {D p₁ p₂ s r : Type*} (g : D → Matrix p₁ p₂ ℝ → Matrix s r ℝ) : Prop :=
  ∀ x W₁ {α : ℝ}, 0 < α → g x (α • W₁) = α • g x W₁

theorem IsPosHomogeneous1.map_zero {D p₁ p₂ s r : Type*} {g : D → Matrix p₁ p₂ ℝ → Matrix s r ℝ}
    (hg : IsPosHomogeneous1 g) (x : D) : g x 0 = 0 := by
  ext i j
  have h := congrFun (congrFun (hg x 0 (α := 2) two_pos) i) j
  simp only [smul_zero, Matrix.smul_apply, smul_eq_mul] at h
  change g x 0 i j = 0
  linarith

/-- Multi-head prediction `∑ j, g (X i) (W₁ j) * W₂ j` on sample `i`. -/
def primalPred {ι D p₁ p₂ r s c : Type*} [Fintype r] (g : D → Matrix p₁ p₂ ℝ → Matrix s r ℝ)
    (X : ι → D) {m : ℕ} (W₁ : Fin m → Matrix p₁ p₂ ℝ) (W₂ : Fin m → Matrix r c ℝ) (i : ι) :
    Matrix s c ℝ := ∑ j : Fin m, g (X i) (W₁ j) * W₂ j

/-- Unrescaled Frobenius weight-decay primal training objective. -/
noncomputable def primalWeightDecayObj {ι D p₁ p₂ r s c : Type*} [Fintype ι] [Fintype p₁]
    [Fintype p₂] [Fintype r] [Fintype c] (g : D → Matrix p₁ p₂ ℝ → Matrix s r ℝ) (X : ι → D)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) {m : ℕ}
    (W₁ : Fin m → Matrix p₁ p₂ ℝ) (W₂ : Fin m → Matrix r c ℝ) : ℝ :=
  ∑ i : ι, L (primalPred g X W₁ W₂ i) (Y i) +
    (β / 2) * ∑ j : Fin m, (frobNorm (W₁ j) ^ 2 + frobNorm (W₂ j) ^ 2)

/-- Rescaled Frobenius-penalized primal training objective. -/
noncomputable def primalRescaledObj {ι D p₁ p₂ r s c : Type*} [Fintype ι] [Fintype r] [Fintype c]
    (g : D → Matrix p₁ p₂ ℝ → Matrix s r ℝ) (X : ι → D) (Y : ι → Matrix s c ℝ)
    (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) {m : ℕ} (W₁ : Fin m → Matrix p₁ p₂ ℝ)
    (W₂ : Fin m → Matrix r c ℝ) : ℝ :=
  ∑ i : ι, L (primalPred g X W₁ W₂ i) (Y i) + β * ∑ j : Fin m, frobNorm (W₂ j)

/-- Unit Frobenius-ball constraint `{P | ∀ j, frobNorm (P.1 j) ≤ 1}` on first-layer weights. -/
def primalRescaledFeasible {p₁ p₂ r c : Type*} [Fintype p₁] [Fintype p₂] (m : ℕ) :
    Set ((Fin m → Matrix p₁ p₂ ℝ) × (Fin m → Matrix r c ℝ)) := {P | ∀ j, frobNorm (P.1 j) ≤ 1}

/-- Extended-real optimal value of `primalWeightDecayObj`. -/
noncomputable def primalWeightDecayVal {ι D p₁ p₂ r s c : Type*} [Fintype ι] [Fintype p₁]
    [Fintype p₂] [Fintype r] [Fintype c] (g : D → Matrix p₁ p₂ ℝ → Matrix s r ℝ) (X : ι → D)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) (m : ℕ) : EReal :=
  ⨅ P : (Fin m → Matrix p₁ p₂ ℝ) × (Fin m → Matrix r c ℝ),
    (primalWeightDecayObj g X Y L β P.1 P.2 : EReal)

/-- Extended-real optimal value of `primalRescaledObj` over `primalRescaledFeasible m`. -/
noncomputable def primalRescaledVal {ι D p₁ p₂ r s c : Type*} [Fintype ι] [Fintype p₁]
    [Fintype p₂] [Fintype r] [Fintype c] (g : D → Matrix p₁ p₂ ℝ → Matrix s r ℝ) (X : ι → D)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) (m : ℕ) : EReal :=
  ⨅ P ∈ primalRescaledFeasible (p₁ := p₁) (p₂ := p₂) (r := r) (c := c) m,
    (primalRescaledObj g X Y L β P.1 P.2 : EReal)

theorem isPosHomogeneous1_iff {D p₁ p₂ s r : Type*} {g : D → Matrix p₁ p₂ ℝ → Matrix s r ℝ} :
    IsPosHomogeneous1 g ↔ ∀ x W₁ {α : ℝ}, 0 < α → g x (α • W₁) = α • g x W₁ := Iff.rfl

theorem primalPred_def {ι D p₁ p₂ r s c : Type*} [Fintype r] (g : D → Matrix p₁ p₂ ℝ → Matrix s r ℝ)
    (X : ι → D) {m : ℕ} (W₁ : Fin m → Matrix p₁ p₂ ℝ) (W₂ : Fin m → Matrix r c ℝ) (i : ι) :
    primalPred g X W₁ W₂ i = ∑ j : Fin m, g (X i) (W₁ j) * W₂ j := rfl

theorem primalWeightDecayObj_def {ι D p₁ p₂ r s c : Type*} [Fintype ι] [Fintype p₁] [Fintype p₂]
    [Fintype r] [Fintype c] (g : D → Matrix p₁ p₂ ℝ → Matrix s r ℝ) (X : ι → D)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) {m : ℕ}
    (W₁ : Fin m → Matrix p₁ p₂ ℝ) (W₂ : Fin m → Matrix r c ℝ) :
    primalWeightDecayObj g X Y L β W₁ W₂ =
      ∑ i : ι, L (primalPred g X W₁ W₂ i) (Y i) +
        (β / 2) * ∑ j : Fin m, (frobNorm (W₁ j) ^ 2 + frobNorm (W₂ j) ^ 2) := rfl

theorem primalRescaledObj_def {ι D p₁ p₂ r s c : Type*} [Fintype ι] [Fintype r] [Fintype c]
    (g : D → Matrix p₁ p₂ ℝ → Matrix s r ℝ) (X : ι → D) (Y : ι → Matrix s c ℝ)
    (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) {m : ℕ} (W₁ : Fin m → Matrix p₁ p₂ ℝ)
    (W₂ : Fin m → Matrix r c ℝ) :
    primalRescaledObj g X Y L β W₁ W₂ =
      ∑ i : ι, L (primalPred g X W₁ W₂ i) (Y i) + β * ∑ j : Fin m, frobNorm (W₂ j) := rfl

theorem mem_primalRescaledFeasible_iff {p₁ p₂ r c : Type*} [Fintype p₁] [Fintype p₂] {m : ℕ}
    {P : (Fin m → Matrix p₁ p₂ ℝ) × (Fin m → Matrix r c ℝ)} :
    P ∈ primalRescaledFeasible m ↔ ∀ j, frobNorm (P.1 j) ≤ 1 := Iff.rfl

theorem primalWeightDecayVal_def {ι D p₁ p₂ r s c : Type*} [Fintype ι] [Fintype p₁] [Fintype p₂]
    [Fintype r] [Fintype c] (g : D → Matrix p₁ p₂ ℝ → Matrix s r ℝ) (X : ι → D)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) (m : ℕ) :
    primalWeightDecayVal g X Y L β m =
      ⨅ P : (Fin m → Matrix p₁ p₂ ℝ) × (Fin m → Matrix r c ℝ),
        (primalWeightDecayObj g X Y L β P.1 P.2 : EReal) := rfl

theorem primalRescaledVal_def {ι D p₁ p₂ r s c : Type*} [Fintype ι] [Fintype p₁] [Fintype p₂]
    [Fintype r] [Fintype c] (g : D → Matrix p₁ p₂ ℝ → Matrix s r ℝ) (X : ι → D)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) (m : ℕ) :
    primalRescaledVal g X Y L β m =
      ⨅ P ∈ primalRescaledFeasible (p₁ := p₁) (p₂ := p₂) (r := r) (c := c) m,
        (primalRescaledObj g X Y L β P.1 P.2 : EReal) := rfl

/-- Weight-to-rescaled head map normalizing `W₁ j` to unit Frobenius norm and scaling `W₂ j`. -/
noncomputable def toRescaledPair {p₁ p₂ r c : Type*} [Fintype p₁] [Fintype p₂] {m : ℕ}
    (W₁ : Fin m → Matrix p₁ p₂ ℝ) (W₂ : Fin m → Matrix r c ℝ) :
    (Fin m → Matrix p₁ p₂ ℝ) × (Fin m → Matrix r c ℝ) :=
  (fun j ↦ if frobNorm (W₁ j) = 0 then 0 else (frobNorm (W₁ j))⁻¹ • W₁ j,
   fun j ↦ frobNorm (W₁ j) • W₂ j)

/-- Feasibility, prediction invariance, and AM–GM norm bound for `toRescaledPair`. -/
theorem toRescaledPair_spec {ι D p₁ p₂ r s c : Type*} [Fintype p₁] [Fintype p₂] [Fintype r]
    [Fintype c] {g : D → Matrix p₁ p₂ ℝ → Matrix s r ℝ} (hg : IsPosHomogeneous1 g) (X : ι → D)
    {m : ℕ} (W₁ : Fin m → Matrix p₁ p₂ ℝ) (W₂ : Fin m → Matrix r c ℝ) :
    toRescaledPair W₁ W₂ ∈ primalRescaledFeasible m ∧
      (∀ i, primalPred g X (toRescaledPair W₁ W₂).1 (toRescaledPair W₁ W₂).2 i =
        primalPred g X W₁ W₂ i) ∧
      ∑ j : Fin m, frobNorm ((toRescaledPair W₁ W₂).2 j) ≤
        (1 / 2 : ℝ) * ∑ j : Fin m, (frobNorm (W₁ j) ^ 2 + frobNorm (W₂ j) ^ 2) := by
  refine ⟨fun j ↦ ?_, fun i ↦ Finset.sum_congr rfl fun j _ ↦ ?_, ?_⟩
  · dsimp only [toRescaledPair]; split_ifs with h0; · simp
    · rw [frobNorm_smul, abs_of_pos (inv_pos.mpr (lt_of_le_of_ne (frobNorm_nonneg _) (Ne.symm h0))),
        inv_mul_cancel₀ h0]
  · dsimp only [toRescaledPair]; split_ifs with h0
    · rw [h0, zero_smul, Matrix.mul_zero, frobNorm_eq_zero_iff.mp h0, hg.map_zero, Matrix.zero_mul]
    · have hp : 0 < frobNorm (W₁ j) := lt_of_le_of_ne (frobNorm_nonneg _) (Ne.symm h0)
      rw [hg (X i) (W₁ j) (inv_pos.mpr hp), Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        inv_mul_cancel₀ h0, one_smul]
  · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    dsimp only [toRescaledPair]; rw [frobNorm_smul, abs_of_nonneg (frobNorm_nonneg _)]
    nlinarith [sq_nonneg (frobNorm (W₁ j) - frobNorm (W₂ j))]

/-- Rescaled-to-balanced weight map setting both layer norms to `√(‖W₁ j‖_F ‖W₂ j‖_F)`. -/
noncomputable def fromRescaledPair {p₁ p₂ r c : Type*} [Fintype p₁] [Fintype p₂] [Fintype r]
    [Fintype c] {m : ℕ} (W₁ : Fin m → Matrix p₁ p₂ ℝ) (W₂ : Fin m → Matrix r c ℝ) :
    (Fin m → Matrix p₁ p₂ ℝ) × (Fin m → Matrix r c ℝ) :=
  (fun j ↦ if frobNorm (W₁ j) * frobNorm (W₂ j) = 0 then 0
      else (Real.sqrt (frobNorm (W₂ j)) / Real.sqrt (frobNorm (W₁ j))) • W₁ j,
   fun j ↦ if frobNorm (W₁ j) * frobNorm (W₂ j) = 0 then 0
      else (Real.sqrt (frobNorm (W₁ j)) / Real.sqrt (frobNorm (W₂ j))) • W₂ j)

/-- Prediction invariance and weight-decay bound for `fromRescaledPair` on unit-norm `W₁`. -/
theorem fromRescaledPair_spec {ι D p₁ p₂ r s c : Type*} [Fintype p₁] [Fintype p₂] [Fintype r]
    [Fintype c] {g : D → Matrix p₁ p₂ ℝ → Matrix s r ℝ} (hg : IsPosHomogeneous1 g) (X : ι → D)
    {m : ℕ} {W₁ : Fin m → Matrix p₁ p₂ ℝ} {W₂ : Fin m → Matrix r c ℝ}
    (hW₁ : ∀ j, frobNorm (W₁ j) ≤ 1) :
    (∀ i, primalPred g X (fromRescaledPair W₁ W₂).1 (fromRescaledPair W₁ W₂).2 i =
      primalPred g X W₁ W₂ i) ∧
      (1 / 2 : ℝ) * ∑ j : Fin m, (frobNorm ((fromRescaledPair W₁ W₂).1 j) ^ 2 +
        frobNorm ((fromRescaledPair W₁ W₂).2 j) ^ 2) ≤ ∑ j : Fin m, frobNorm (W₂ j) := by
  refine ⟨fun i ↦ Finset.sum_congr rfl fun j _ ↦ ?_, ?_⟩
  · dsimp only [fromRescaledPair]; split_ifs with h0
    · rcases mul_eq_zero.mp h0 with h1 | h2
      · rw [frobNorm_eq_zero_iff.mp h1, hg.map_zero, Matrix.zero_mul, Matrix.zero_mul]
      · rw [frobNorm_eq_zero_iff.mp h2, Matrix.mul_zero, Matrix.mul_zero]
    · have h1 := lt_of_le_of_ne (frobNorm_nonneg _) (Ne.symm (left_ne_zero_of_mul h0))
      have h2 := lt_of_le_of_ne (frobNorm_nonneg _) (Ne.symm (right_ne_zero_of_mul h0))
      have hs1 := Real.sqrt_pos.mpr h1; have hs2 := Real.sqrt_pos.mpr h2
      rw [hg (X i) (W₁ j) (div_pos hs2 hs1), Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        div_mul_div_cancel₀ hs1.ne', div_self hs2.ne', one_smul]
  · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    dsimp only [fromRescaledPair]; split_ifs with h0; · simp [frobNorm_nonneg (W₂ j)]
    · have h1 := lt_of_le_of_ne (frobNorm_nonneg _) (Ne.symm (left_ne_zero_of_mul h0))
      have h2 := lt_of_le_of_ne (frobNorm_nonneg _) (Ne.symm (right_ne_zero_of_mul h0))
      have hs1 := Real.sqrt_pos.mpr h1; have hs2 := Real.sqrt_pos.mpr h2
      rw [frobNorm_smul, frobNorm_smul, abs_of_pos (div_pos hs2 hs1), abs_of_pos (div_pos hs1 hs2),
        mul_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
      have heq : (frobNorm (W₂ j) / frobNorm (W₁ j)) * frobNorm (W₁ j) ^ 2 +
          (frobNorm (W₁ j) / frobNorm (W₂ j)) * frobNorm (W₂ j) ^ 2 =
          2 * (frobNorm (W₁ j) * frobNorm (W₂ j)) := by field_simp [h1.ne', h2.ne']; ring
      rw [heq]; nlinarith [hW₁ j, h2.le]

/-- Equivalence of extended-real optimal values between weight-decay and Frobenius-rescaled primal
programs for positively-1-homogeneous feature maps (`0 ≤ β`). -/
theorem lem_rescaling_ereal {ι D p₁ p₂ r s c : Type*} [Fintype ι] [Fintype p₁] [Fintype p₂]
    [Fintype r] [Fintype c] {g : D → Matrix p₁ p₂ ℝ → Matrix s r ℝ} (hg : IsPosHomogeneous1 g)
    (X : ι → D) (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) {β : ℝ}
    (hβ : 0 ≤ β) (m : ℕ) :
    primalWeightDecayVal g X Y L β m = primalRescaledVal g X Y L β m := by
  refine le_antisymm (le_iInf₂ fun P hP ↦ ?_) (le_iInf fun P ↦ ?_)
  · obtain ⟨hpred, hreg⟩ := fromRescaledPair_spec (W₂ := P.2) hg X hP
    refine iInf_le_of_le (fromRescaledPair P.1 P.2) (EReal.coe_le_coe_iff.mpr ?_)
    dsimp only [primalWeightDecayObj, primalRescaledObj]; simp_rw [hpred]; nlinarith
  · obtain ⟨hmem, hpred, hreg⟩ := toRescaledPair_spec hg X P.1 P.2
    refine iInf₂_le_of_le (toRescaledPair P.1 P.2) hmem (EReal.coe_le_coe_iff.mpr ?_)
    dsimp only [primalWeightDecayObj, primalRescaledObj]; simp_rw [hpred]; nlinarith

/-- Equivalence of real `sInf` optimal values between weight-decay and Frobenius-rescaled primal
programs under lower boundedness of sample losses (`0 ≤ β`). -/
theorem lem_rescaling_sInf {ι D p₁ p₂ r s c : Type*} [Fintype ι] [Fintype p₁] [Fintype p₂]
    [Fintype r] [Fintype c] {g : D → Matrix p₁ p₂ ℝ → Matrix s r ℝ} (hg : IsPosHomogeneous1 g)
    (X : ι → D) (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ)
    (hL : ∀ i, BddBelow (Set.range fun R ↦ L R (Y i))) {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    sInf (Set.range fun P : (Fin m → Matrix p₁ p₂ ℝ) × (Fin m → Matrix r c ℝ) ↦
        primalWeightDecayObj g X Y L β P.1 P.2) =
      sInf ((fun P : (Fin m → Matrix p₁ p₂ ℝ) × (Fin m → Matrix r c ℝ) ↦
        primalRescaledObj g X Y L β P.1 P.2) ''
          primalRescaledFeasible (p₁ := p₁) (p₂ := p₂) (r := r) (c := c) m) := by
  choose lb hlb using hL
  have hbdd₁ : BddBelow (Set.range fun P : (Fin m → Matrix p₁ p₂ ℝ) × (Fin m → Matrix r c ℝ) ↦
      primalWeightDecayObj g X Y L β P.1 P.2) := by
    refine ⟨∑ i, lb i, ?_⟩
    rintro _ ⟨P, rfl⟩
    exact le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ ↦ hlb i ⟨_, rfl⟩)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
  have hbdd₂ : BddBelow ((fun P : (Fin m → Matrix p₁ p₂ ℝ) × (Fin m → Matrix r c ℝ) ↦
      primalRescaledObj g X Y L β P.1 P.2) ''
        primalRescaledFeasible (p₁ := p₁) (p₂ := p₂) (r := r) (c := c) m) := by
    refine ⟨∑ i, lb i, ?_⟩
    rintro _ ⟨P, _, rfl⟩
    exact le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ ↦ hlb i ⟨_, rfl⟩)
      (mul_nonneg hβ (Finset.sum_nonneg fun _ _ ↦ frobNorm_nonneg _))
  have hne₂ : ((fun P : (Fin m → Matrix p₁ p₂ ℝ) × (Fin m → Matrix r c ℝ) ↦
      primalRescaledObj g X Y L β P.1 P.2) ''
        primalRescaledFeasible (p₁ := p₁) (p₂ := p₂) (r := r) (c := c) m).Nonempty :=
    ⟨_, ⟨(0, 0), fun _ ↦ by simp, rfl⟩⟩
  refine le_antisymm (le_csInf hne₂ ?_) (le_csInf (Set.range_nonempty _) ?_)
  · rintro _ ⟨P, hP, rfl⟩; obtain ⟨hp, hr⟩ := fromRescaledPair_spec (W₂ := P.2) hg X hP
    refine (csInf_le hbdd₁ ⟨fromRescaledPair P.1 P.2, rfl⟩).trans ?_
    dsimp only [primalWeightDecayObj, primalRescaledObj]; simp_rw [hp]; nlinarith
  · rintro _ ⟨P, rfl⟩; obtain ⟨hm, hp, hr⟩ := toRescaledPair_spec hg X P.1 P.2
    refine (csInf_le hbdd₂ ⟨toRescaledPair P.1 P.2, hm, rfl⟩).trans ?_
    dsimp only [primalWeightDecayObj, primalRescaledObj]; simp_rw [hp]; nlinarith
end Rescaling

/-! ### 2. Fenchel Conjugate, Weak Duality, and Master Constrained-Nuclear Strong Duality -/
section MasterDuality
/-- Frobenius Fenchel conjugate `L*(V, Y) = sup_R (tr(Vᵀ R) - L(R, Y))` under trace pairing. -/
noncomputable def lossConjugate {s c : Type*} [Fintype s] [Fintype c]
    (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (V Y : Matrix s c ℝ) : EReal :=
  TauCeti.fenchelConjugate (Matrix.frobeniusBilin s c) (fun R ↦ (L R Y : EReal)) V

theorem lossConjugate_eq_iSup_trace {s c : Type*} [Fintype s] [Fintype c]
    (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (V Y : Matrix s c ℝ) :
    lossConjugate L V Y = ⨆ R : Matrix s c ℝ, (((Vᵀ * R).trace - L R Y : ℝ) : EReal) := by
  rw [lossConjugate, TauCeti.fenchelConjugate_apply]
  refine iSup_congr fun R ↦ ?_
  rw [Matrix.frobeniusBilin_symm, Matrix.frobeniusBilin_eq_trace_transpose_mul, EReal.coe_sub]

theorem trace_sub_loss_le_lossConjugate {s c : Type*} [Fintype s] [Fintype c]
    (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (V R Y : Matrix s c ℝ) :
    (((Vᵀ * R).trace - L R Y : ℝ) : EReal) ≤ lossConjugate L V Y :=
  lossConjugate_eq_iSup_trace L V Y ▸
    le_iSup (fun R : Matrix s c ℝ ↦ (((Vᵀ * R).trace - L R Y : ℝ) : EReal)) R

theorem lossConjugate_ne_bot {s c : Type*} [Fintype s] [Fintype c]
    (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (V Y : Matrix s c ℝ) : lossConjugate L V Y ≠ ⊥ :=
  fun h ↦ EReal.coe_ne_bot _ (le_bot_iff.mp (h ▸ trace_sub_loss_le_lossConjugate L V 0 Y))

private lemma ereal_coe_sum {α : Type*} (S : Finset α) (f : α → ℝ) :
    ((∑ x ∈ S, f x : ℝ) : EReal) = ∑ x ∈ S, (f x : EReal) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma ereal_sum_ne_bot {α : Type*} (S : Finset α) {a : α → EReal}
    (hbot : ∀ x ∈ S, a x ≠ ⊥) : ∑ x ∈ S, a x ≠ ⊥ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j T hjT ih =>
    rw [Finset.sum_insert hjT]; intro hb; rw [EReal.add_eq_bot_iff] at hb
    exact hb.elim (hbot j (Finset.mem_insert_self j T))
      (ih fun x hx ↦ hbot x (Finset.mem_insert_of_mem hx))

private lemma ereal_sum_eq_top_of_exists_top {ι : Type*} [Fintype ι] {a : ι → EReal}
    (hbot : ∀ i, a i ≠ ⊥) {i₀ : ι} (htop : a i₀ = ⊤) : ∑ i : ι, a i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), htop]
  exact EReal.top_add_of_ne_bot (ereal_sum_ne_bot _ fun x _ ↦ hbot x)

private lemma neg_sum_lossConjugate_le_of_trace_le {ι s c : Type*} [Fintype ι] [Fintype s]
    [Fintype c] (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (V Y R : ι → Matrix s c ℝ) {reg : ℝ}
    (hpair : -∑ i : ι, ((V i)ᵀ * R i).trace ≤ reg) :
    -∑ i : ι, lossConjugate L (V i) (Y i) ≤ ((∑ i : ι, L (R i) (Y i) + reg : ℝ) : EReal) := by
  by_cases htop : ∃ i, lossConjugate L (V i) (Y i) = ⊤
  · obtain ⟨i₀, hi₀⟩ := htop
    rw [ereal_sum_eq_top_of_exists_top (fun i ↦ lossConjugate_ne_bot L (V i) (Y i)) hi₀]
    exact bot_le
  · push Not at htop
    set a : ι → ℝ := fun i ↦ (lossConjugate L (V i) (Y i)).toReal
    have ha_coe (i : ι) : (a i : EReal) = lossConjugate L (V i) (Y i) :=
      EReal.coe_toReal (htop i) (lossConjugate_ne_bot L (V i) (Y i))
    rw [show ∑ i : ι, lossConjugate L (V i) (Y i) = ((∑ i : ι, a i : ℝ) : EReal) by
      simp_rw [← ha_coe]; exact (ereal_coe_sum _ _).symm, ← EReal.coe_neg, EReal.coe_le_coe_iff]
    have hsum_fy : ∑ i : ι, ((V i)ᵀ * R i).trace - ∑ i : ι, L (R i) (Y i) ≤ ∑ i : ι, a i := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
      exact EReal.coe_le_coe_iff.mp ((trace_sub_loss_le_lossConjugate L (V i) (R i) (Y i)).trans_eq
        (ha_coe i).symm)
    linarith

open scoped Matrix.Norms.Frobenius in
/-- Cauchy–Schwarz characterization of `frobNorm M ≤ β` via unit-Frobenius trace pairing. -/
theorem frobNorm_le_iff_forall_trace_mul_le {r c : Type*} [Fintype r] [Fintype c]
    (M : Matrix c r ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    frobNorm M ≤ β ↔ ∀ W₂ : Matrix r c ℝ, frobNorm W₂ ≤ 1 → (M * W₂).trace ≤ β := by
  refine ⟨fun hM W₂ hW₂ ↦ ?_, fun h ↦ ?_⟩
  · have htr : (M * W₂).trace = ⟪Mᵀ, W₂⟫_ℝ := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    rw [htr]
    calc ⟪Mᵀ, W₂⟫_ℝ ≤ ‖Mᵀ‖ * ‖W₂‖ := real_inner_le_norm Mᵀ W₂
      _ = frobNorm M * frobNorm W₂ := by rw [← frobNorm_def, ← frobNorm_def, frobNorm_transpose]
      _ ≤ β * 1 := mul_le_mul hM hW₂ (frobNorm_nonneg _) hβ
      _ = β := mul_one β
  · by_cases hM0 : frobNorm M = 0; · linarith
    · have hM_pos : 0 < frobNorm M := lt_of_le_of_ne (frobNorm_nonneg M) (Ne.symm hM0)
      have hw : frobNorm ((frobNorm M)⁻¹ • Mᵀ) ≤ 1 := by
        rw [frobNorm_smul, frobNorm_transpose, abs_of_pos (inv_pos.mpr hM_pos),
          inv_mul_cancel₀ hM0]
      have hspec := h ((frobNorm M)⁻¹ • Mᵀ) hw
      rwa [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        ← frobNorm_sq_eq_trace_mul_transpose, sq, inv_mul_cancel_left₀ hM0] at hspec

/-- Dual feasible set `{V | ∀ ‖W₁‖_F ≤ 1, ‖∑ i, V_iᵀ g(X_i, W₁)‖_F ≤ β}` of sample dual matrices.
-/
def dualFeasibleSet {ι D p₁ p₂ r s c : Type*} [Fintype ι] [Fintype p₁] [Fintype p₂] [Fintype r]
    [Fintype s] [Fintype c] (g : D → Matrix p₁ p₂ ℝ → Matrix s r ℝ) (X : ι → D) (β : ℝ) :
    Set (ι → Matrix s c ℝ) :=
  {V | ∀ W₁ : Matrix p₁ p₂ ℝ, frobNorm W₁ ≤ 1 → frobNorm (∑ i : ι, (V i)ᵀ * g (X i) W₁) ≤ β}

/-- Extended-real optimal value of the Fenchel dual program over `dualFeasibleSet`. -/
noncomputable def fenchelDualVal {ι D p₁ p₂ r s c : Type*} [Fintype ι] [Fintype p₁] [Fintype p₂]
    [Fintype r] [Fintype s] [Fintype c] (g : D → Matrix p₁ p₂ ℝ → Matrix s r ℝ) (X : ι → D)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) : EReal :=
  ⨆ V ∈ dualFeasibleSet (c := c) g X β, -∑ i : ι, lossConjugate L (V i) (Y i)

theorem mem_dualFeasibleSet_iff {ι D p₁ p₂ r s c : Type*} [Fintype ι] [Fintype p₁] [Fintype p₂]
    [Fintype r] [Fintype s] [Fintype c] {g : D → Matrix p₁ p₂ ℝ → Matrix s r ℝ} {X : ι → D}
    {β : ℝ} {V : ι → Matrix s c ℝ} :
    V ∈ dualFeasibleSet g X β ↔
      ∀ W₁ : Matrix p₁ p₂ ℝ, frobNorm W₁ ≤ 1 → frobNorm (∑ i : ι, (V i)ᵀ * g (X i) W₁) ≤ β :=
  Iff.rfl

theorem fenchelDualVal_def {ι D p₁ p₂ r s c : Type*} [Fintype ι] [Fintype p₁] [Fintype p₂]
    [Fintype r] [Fintype s] [Fintype c] (g : D → Matrix p₁ p₂ ℝ → Matrix s r ℝ) (X : ι → D)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) :
    fenchelDualVal g X Y L β =
      ⨆ V ∈ dualFeasibleSet (c := c) g X β, -∑ i : ι, lossConjugate L (V i) (Y i) := rfl

/-- **Unconditional weak duality (`fenchelDualVal ≤ primalRescaledVal`)** for all `m` and `0 ≤ β`.
-/
theorem fenchelDualVal_le_primalRescaledVal {ι D p₁ p₂ r s c : Type*} [Fintype ι] [Fintype p₁]
    [Fintype p₂] [Fintype r] [Fintype s] [Fintype c] (g : D → Matrix p₁ p₂ ℝ → Matrix s r ℝ)
    (X : ι → D) (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) {β : ℝ}
    (hβ : 0 ≤ β) (m : ℕ) :
    fenchelDualVal g X Y L β ≤ primalRescaledVal g X Y L β m := by
  refine iSup₂_le fun V hV ↦ le_iInf₂ fun P hP ↦ neg_sum_lossConjugate_le_of_trace_le L V Y _ ?_
  have hnegV : (-V) ∈ dualFeasibleSet g X β := fun W₁ hW₁ ↦ by
    have heq : (∑ i : ι, ((-V) i)ᵀ * g (X i) W₁) = -∑ i : ι, (V i)ᵀ * g (X i) W₁ := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.neg_mul]
    rw [heq, frobNorm_neg]; exact hV W₁ hW₁
  calc -∑ i : ι, ((V i)ᵀ * ∑ j : Fin m, g (X i) (P.1 j) * P.2 j).trace
      = ∑ i : ι, (((-V) i)ᵀ * ∑ j : Fin m, g (X i) (P.1 j) * P.2 j).trace := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.neg_mul]
    _ = ∑ j : Fin m, ((∑ i : ι, ((-V) i)ᵀ * g (X i) (P.1 j)) * P.2 j).trace := by
          simp_rw [Matrix.mul_sum, Matrix.trace_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.sum_mul, Matrix.trace_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mul_assoc]
    _ ≤ ∑ j : Fin m, β * frobNorm (P.2 j) := Finset.sum_le_sum fun j _ ↦ by
          by_cases h2 : frobNorm (P.2 j) = 0
          · rw [h2, frobNorm_eq_zero_iff.mp h2, Matrix.mul_zero, Matrix.trace_zero, mul_zero]
          · have hp2 : 0 < frobNorm (P.2 j) := lt_of_le_of_ne (frobNorm_nonneg _) (Ne.symm h2)
            have hw2 : frobNorm ((frobNorm (P.2 j))⁻¹ • P.2 j) ≤ 1 := by
              rw [frobNorm_smul, abs_of_pos (inv_pos.mpr hp2), inv_mul_cancel₀ h2]
            have hle := (frobNorm_le_iff_forall_trace_mul_le _ hβ).mp (hnegV (P.1 j) (hP j)) _ hw2
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hle
            exact ((inv_mul_le_iff₀ hp2).mp hle).trans_eq (mul_comm _ β)
    _ = β * ∑ j : Fin m, frobNorm (P.2 j) := (Finset.mul_sum _ _ _).symm

/-- Weak Fenchel duality between `fenchelDualVal` and `primalWeightDecayVal` (`0 ≤ β`). -/
theorem fenchelDualVal_le_primalWeightDecayVal {ι D p₁ p₂ r s c : Type*} [Fintype ι] [Fintype p₁]
    [Fintype p₂] [Fintype r] [Fintype s] [Fintype c] {g : D → Matrix p₁ p₂ ℝ → Matrix s r ℝ}
    (hg : IsPosHomogeneous1 g) (X : ι → D) (Y : ι → Matrix s c ℝ)
    (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    fenchelDualVal g X Y L β ≤ primalWeightDecayVal g X Y L β m :=
  lem_rescaling_ereal hg X Y L hβ m ▸ fenchelDualVal_le_primalRescaledVal g X Y L hβ m

/-- `constrainedNuclearBall K` is centrally symmetric (`B ∈ B_K → -B ∈ B_K`)
via `-(u vᵀ) = u (-v)ᵀ`. -/
theorem neg_mem_constrainedNuclearBall {μ p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    {K : Matrix μ p ℝ} {B : Matrix p q ℝ} (hB : B ∈ constrainedNuclearBall K) :
    -B ∈ constrainedNuclearBall K := by
  let negL : Matrix p q ℝ →ₗ[ℝ] Matrix p q ℝ := -LinearMap.id
  have hsub : constrainedNuclearBall (q := q) K ⊆ negL ⁻¹' constrainedNuclearBall (q := q) K := by
    refine convexHull_min ?_ ((convex_constrainedNuclearBall K).linear_preimage negL)
    rw [constrainedNuclearAtoms_eq_unitBalls]
    rintro _ ⟨u, v, hKu, hu, hv, rfl⟩
    refine subset_constrainedNuclearBall K ?_; rw [constrainedNuclearAtoms_eq_unitBalls]
    refine ⟨u, -v, hKu, hu, by rwa [WithLp.toLp_neg, norm_neg], ?_⟩
    ext i j; simp [negL, Matrix.vecMulVec_apply]
  exact hsub hB

section MasterProgram
variable {ι s c J : Type*} [Fintype ι] [Fintype s] [Fintype c] [Fintype J]
  {μ p q : J → Type*} [∀ j, Fintype (p j)] [∀ j, Fintype (q j)] [∀ j, DecidableEq (q j)]

/-- Product of constrained nuclear cones `{Z | ∀ j, Z j ∈ constrainedNuclearCone (K j)}`. -/
def masterCone (K : ∀ j : J, Matrix (μ j) (p j) ℝ) : Set (∀ j : J, Matrix (p j) (q j) ℝ) :=
  {Z | ∀ j, Z j ∈ constrainedNuclearCone (K j)}

/-- Master constrained-nuclear convex objective across blocks `j : J`. -/
noncomputable def masterConvexObj (Ψ : ι → ∀ j : J, Matrix (p j) (q j) ℝ →ₗ[ℝ] Matrix s c ℝ)
    (K : ∀ j : J, Matrix (μ j) (p j) ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ)
    (Y : ι → Matrix s c ℝ) (β : ℝ) (Z : ∀ j : J, Matrix (p j) (q j) ℝ) : ℝ :=
  ∑ i : ι, L (∑ j : J, Ψ i j (Z j)) (Y i) + β * ∑ j : J, constrainedNuclearNorm (K j) (Z j)

/-- Extended-real optimal value of `masterConvexObj` over `masterCone K`. -/
noncomputable def masterConvexVal (Ψ : ι → ∀ j : J, Matrix (p j) (q j) ℝ →ₗ[ℝ] Matrix s c ℝ)
    (K : ∀ j : J, Matrix (μ j) (p j) ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ)
    (Y : ι → Matrix s c ℝ) (β : ℝ) : EReal :=
  ⨅ Z ∈ masterCone (q := q) K, (masterConvexObj Ψ K L Y β Z : EReal)

/-- Master dual feasible set `{V | ∀ j, ∀ B ∈ constrainedNuclearBall (K j), tr ≤ β}`. -/
def masterDualFeasible (Ψ : ι → ∀ j : J, Matrix (p j) (q j) ℝ →ₗ[ℝ] Matrix s c ℝ)
    (K : ∀ j : J, Matrix (μ j) (p j) ℝ) (β : ℝ) : Set (ι → Matrix s c ℝ) :=
  {V | ∀ (j : J), ∀ B ∈ constrainedNuclearBall (q := q j) (K j),
    ∑ i : ι, ((V i)ᵀ * Ψ i j B).trace ≤ β}

/-- Extended-real optimal value of the master Fenchel dual program. -/
noncomputable def masterDualVal (Ψ : ι → ∀ j : J, Matrix (p j) (q j) ℝ →ₗ[ℝ] Matrix s c ℝ)
    (K : ∀ j : J, Matrix (μ j) (p j) ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ)
    (Y : ι → Matrix s c ℝ) (β : ℝ) : EReal :=
  ⨆ V ∈ masterDualFeasible Ψ K β, -∑ i : ι, lossConjugate L (V i) (Y i)

omit [Fintype ι] [Fintype s] [Fintype c] [Fintype J] in
theorem mem_masterCone_iff {K : ∀ j : J, Matrix (μ j) (p j) ℝ}
    {Z : ∀ j : J, Matrix (p j) (q j) ℝ} :
    Z ∈ masterCone K ↔ ∀ j, Z j ∈ constrainedNuclearCone (K j) := Iff.rfl

omit [Fintype s] [Fintype c] in
theorem masterConvexObj_def (Ψ : ι → ∀ j : J, Matrix (p j) (q j) ℝ →ₗ[ℝ] Matrix s c ℝ)
    (K : ∀ j : J, Matrix (μ j) (p j) ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ)
    (Y : ι → Matrix s c ℝ) (β : ℝ) (Z : ∀ j : J, Matrix (p j) (q j) ℝ) :
    masterConvexObj Ψ K L Y β Z =
      ∑ i : ι, L (∑ j : J, Ψ i j (Z j)) (Y i) + β * ∑ j : J, constrainedNuclearNorm (K j) (Z j) :=
  rfl

omit [Fintype s] [Fintype c] in
theorem masterConvexVal_def (Ψ : ι → ∀ j : J, Matrix (p j) (q j) ℝ →ₗ[ℝ] Matrix s c ℝ)
    (K : ∀ j : J, Matrix (μ j) (p j) ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ)
    (Y : ι → Matrix s c ℝ) (β : ℝ) :
    masterConvexVal Ψ K L Y β =
      ⨅ Z ∈ masterCone (q := q) K, (masterConvexObj Ψ K L Y β Z : EReal) := rfl

omit [Fintype J] in
theorem mem_masterDualFeasible_iff {Ψ : ι → ∀ j : J, Matrix (p j) (q j) ℝ →ₗ[ℝ] Matrix s c ℝ}
    {K : ∀ j : J, Matrix (μ j) (p j) ℝ} {β : ℝ} {V : ι → Matrix s c ℝ} :
    V ∈ masterDualFeasible Ψ K β ↔ ∀ (j : J), ∀ B ∈ constrainedNuclearBall (q := q j) (K j),
      ∑ i : ι, ((V i)ᵀ * Ψ i j B).trace ≤ β := Iff.rfl

omit [Fintype J] in
theorem masterDualVal_def (Ψ : ι → ∀ j : J, Matrix (p j) (q j) ℝ →ₗ[ℝ] Matrix s c ℝ)
    (K : ∀ j : J, Matrix (μ j) (p j) ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ)
    (Y : ι → Matrix s c ℝ) (β : ℝ) :
    masterDualVal Ψ K L Y β =
      ⨆ V ∈ masterDualFeasible Ψ K β, -∑ i : ι, lossConjugate L (V i) (Y i) := rfl

/-- **Master weak duality (`masterDualVal ≤ masterConvexVal`)**. -/
theorem masterDualVal_le_masterConvexVal
    (Ψ : ι → ∀ j : J, Matrix (p j) (q j) ℝ →ₗ[ℝ] Matrix s c ℝ)
    (K : ∀ j : J, Matrix (μ j) (p j) ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ)
    (Y : ι → Matrix s c ℝ) (β : ℝ) :
    masterDualVal Ψ K L Y β ≤ masterConvexVal Ψ K L Y β := by
  refine iSup₂_le fun V hV ↦ le_iInf₂ fun Z hZ ↦ neg_sum_lossConjugate_le_of_trace_le L V Y _ ?_
  calc -∑ i : ι, ((V i)ᵀ * ∑ j : J, Ψ i j (Z j)).trace
      = ∑ j : J, ∑ i : ι, ((V i)ᵀ * Ψ i j (-Z j)).trace := by
          rw [← Finset.sum_neg_distrib]
          simp_rw [Matrix.mul_sum, Matrix.trace_sum, ← Finset.sum_neg_distrib, map_neg,
            Matrix.mul_neg, Matrix.trace_neg]
          exact Finset.sum_comm
    _ ≤ ∑ j : J, β * constrainedNuclearNorm (K j) (Z j) := Finset.sum_le_sum fun j _ ↦ by
          obtain ⟨B, hB, hZB⟩ := mem_smul_constrainedNuclearBall_of_mem_cone (hZ j)
          have hZneg : -Z j = constrainedNuclearNorm (K j) (Z j) • (-B) := by
            dsimp only at hZB; rw [smul_neg, hZB]
          have heq : ∑ i : ι, ((V i)ᵀ * Ψ i j (-Z j)).trace =
              constrainedNuclearNorm (K j) (Z j) * ∑ i : ι, ((V i)ᵀ * Ψ i j (-B)).trace := by
            rw [hZneg]
            simp_rw [map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Finset.mul_sum]
          rw [heq]
          nlinarith [hV j (-B) (neg_mem_constrainedNuclearBall hB),
            constrainedNuclearNorm_nonneg (K j) (Z j)]
    _ = β * ∑ j : J, constrainedNuclearNorm (K j) (Z j) := (Finset.mul_sum _ _ _).symm

private lemma nonneg_of_forall_pos_linear {a b : ℝ} (h : ∀ lam : ℝ, 0 < lam → 0 ≤ a + lam * b) :
    0 ≤ b := by
  by_contra! hb
  have hnb : -b ≠ 0 := (neg_pos.mpr hb).ne'
  have h1 := h ((|a| + 1) / (-b)) (div_pos (by positivity) (neg_pos.mpr hb))
  have hmul : ((|a| + 1) / (-b)) * (-b) = |a| + 1 := div_mul_cancel₀ _ hnb
  nlinarith [le_abs_self a]

/-- **Master Strong Duality (`masterConvexVal = masterDualVal`)**: zero duality gap for every
convex sample loss `L · (Y i)` and `0 ≤ β`. -/
theorem masterConvexVal_eq_masterDualVal
    (Ψ : ι → ∀ j : J, Matrix (p j) (q j) ℝ →ₗ[ℝ] Matrix s c ℝ)
    (K : ∀ j : J, Matrix (μ j) (p j) ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ)
    (Y : ι → Matrix s c ℝ) (hL : ∀ i, ConvexOn ℝ Set.univ (fun R ↦ L R (Y i)))
    {β : ℝ} (hβ : 0 ≤ β) :
    masterConvexVal Ψ K L Y β = masterDualVal Ψ K L Y β := by
  classical
  refine le_antisymm ?_ (masterDualVal_le_masterConvexVal Ψ K L Y β)
  let H := EuclideanSpace ℝ (ι × s × c)
  let fromH : H → (ι → Matrix s c ℝ) := fun u i r' c' ↦ u.ofLp (i, r', c')
  let toH : (ι → Matrix s c ℝ) → H := fun R ↦ WithLp.toLp 2 (fun idx ↦ R idx.1 idx.2.1 idx.2.2)
  let Pval : (∀ j : J, Matrix (p j) (q j) ℝ) → H → ℝ := fun Z u ↦
    ∑ i : ι, L (∑ j : J, Ψ i j (Z j) + fromH u i) (Y i) +
      β * ∑ j : J, constrainedNuclearNorm (K j) (Z j)
  let w : H → EReal := fun u ↦ ⨅ Z ∈ masterCone (q := q) K, (Pval Z u : EReal)
  have hw0 : w 0 = masterConvexVal Ψ K L Y β :=
    iInf_congr fun Z ↦ iInf_congr fun _ ↦ congrArg (fun r : ℝ ↦ (r : EReal)) (by
      simp [Pval, fromH, masterConvexObj, show (fun r' c' ↦ (0 : ℝ)) = (0 : Matrix s c ℝ) from rfl])
  have h0_cone : (0 : ∀ j : J, Matrix (p j) (q j) ℝ) ∈ masterCone (q := q) K :=
    fun j ↦ zero_mem_constrainedNuclearCone (K j)
  have hw_ne_top (u : H) : w u ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top (Pval 0 u)) (iInf₂_le 0 h0_cone)
  rcases eq_or_ne (w 0) ⊥ with hw0_bot | hw0_ne_bot
  · rw [← hw0, hw0_bot]; exact bot_le
  have hw_ne_bot (u : H) : w u ≠ ⊥ := by
    set c0 : ℝ := (w 0).toReal
    have hc0 : (c0 : EReal) = w 0 := EReal.coe_toReal (hw_ne_top 0) hw0_ne_bot
    have hlb : ((2 * c0 - ∑ i : ι, L (-fromH u i) (Y i) : ℝ) : EReal) ≤ w u := by
      refine le_iInf₂ fun Z hZ ↦ EReal.coe_le_coe_iff.mpr ?_
      have hhalf_cone : (1 / 2 : ℝ) • Z ∈ masterCone (q := q) K :=
        fun j ↦ smul_mem_constrainedNuclearCone (by positivity) (hZ j)
      have hc0_le : c0 ≤ Pval ((1 / 2 : ℝ) • Z) 0 :=
        EReal.coe_le_coe_iff.mp (hc0.trans_le (iInf₂_le ((1 / 2 : ℝ) • Z) hhalf_cone))
      have hconv_i (i : ι) : L (∑ j : J, Ψ i j (((1 / 2 : ℝ) • Z) j) + fromH 0 i) (Y i) ≤
          (1 / 2 : ℝ) * L (∑ j : J, Ψ i j (Z j) + fromH u i) (Y i) +
            (1 / 2 : ℝ) * L (-fromH u i) (Y i) := by
        have hcv := (hL i).2 (x := ∑ j : J, Ψ i j (Z j) + fromH u i) (y := -fromH u i)
          trivial trivial (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)
        have hmid : (1 / 2 : ℝ) • (∑ j : J, Ψ i j (Z j) + fromH u i) +
            (1 / 2 : ℝ) • (-fromH u i) = ∑ j : J, Ψ i j (((1 / 2 : ℝ) • Z) j) + fromH 0 i := by
          have hf0 : fromH 0 i = 0 := rfl
          simp only [Pi.smul_apply, map_smul, ← Finset.smul_sum, hf0, add_zero]; module
        rw [hmid, smul_eq_mul, smul_eq_mul] at hcv; exact hcv
      have hsum_L := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hconv_i i
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_L
      have hnorm_half : ∑ j : J, constrainedNuclearNorm (K j) (((1 / 2 : ℝ) • Z) j) =
          (1 / 2 : ℝ) * ∑ j : J, constrainedNuclearNorm (K j) (Z j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦
          constrainedNuclearNorm_smul_of_nonneg (K j) (by positivity) (hZ j)
      dsimp only [Pval] at hc0_le ⊢; rw [hnorm_half] at hc0_le; linarith
    exact ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hlb)
  let φ : H → ℝ := fun u ↦ (w u).toReal
  have hφ_coe (u : H) : (φ u : EReal) = w u := EReal.coe_toReal (hw_ne_top u) (hw_ne_bot u)
  have hφ_le (Z : ∀ j : J, Matrix (p j) (q j) ℝ) (hZ : Z ∈ masterCone K) (u : H) :
      φ u ≤ Pval Z u := EReal.coe_le_coe_iff.mp ((hφ_coe u).trans_le (iInf₂_le Z hZ))
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩
    have hex₁ : ∃ Z₁ ∈ masterCone (q := q) K, Pval Z₁ u₁ < φ u₁ + ε / 2 := by
      by_contra! hall; have hle : ((φ u₁ + ε / 2 : ℝ) : EReal) ≤ w u₁ :=
        le_iInf₂ fun Z₁ hZ₁ ↦ EReal.coe_le_coe_iff.mpr (hall Z₁ hZ₁)
      rw [← hφ_coe u₁, EReal.coe_le_coe_iff] at hle; linarith
    have hex₂ : ∃ Z₂ ∈ masterCone (q := q) K, Pval Z₂ u₂ < φ u₂ + ε / 2 := by
      by_contra! hall; have hle : ((φ u₂ + ε / 2 : ℝ) : EReal) ≤ w u₂ :=
        le_iInf₂ fun Z₂ hZ₂ ↦ EReal.coe_le_coe_iff.mpr (hall Z₂ hZ₂)
      rw [← hφ_coe u₂, EReal.coe_le_coe_iff] at hle; linarith
    obtain ⟨Z₁, hZ₁, hP₁⟩ := hex₁; obtain ⟨Z₂, hZ₂, hP₂⟩ := hex₂
    have hZ_comb : a • Z₁ + b • Z₂ ∈ masterCone (q := q) K := fun j ↦
      add_mem_constrainedNuclearCone (smul_mem_constrainedNuclearCone ha (hZ₁ j))
        (smul_mem_constrainedNuclearCone hb (hZ₂ j))
    have hL_comb : ∑ i : ι, L (∑ j : J, Ψ i j ((a • Z₁ + b • Z₂) j) + fromH (a • u₁ + b • u₂) i)
          (Y i) ≤ a * ∑ i : ι, L (∑ j : J, Ψ i j (Z₁ j) + fromH u₁ i) (Y i) +
            b * ∑ i : ι, L (∑ j : J, Ψ i j (Z₂ j) + fromH u₂ i) (Y i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcv := (hL i).2 (x := ∑ j : J, Ψ i j (Z₁ j) + fromH u₁ i)
        (y := ∑ j : J, Ψ i j (Z₂ j) + fromH u₂ i) trivial trivial ha hb hab
      have heq : a • (∑ j : J, Ψ i j (Z₁ j) + fromH u₁ i) +
          b • (∑ j : J, Ψ i j (Z₂ j) + fromH u₂ i) =
          ∑ j : J, Ψ i j ((a • Z₁ + b • Z₂) j) + fromH (a • u₁ + b • u₂) i := by
        have hf : fromH (a • u₁ + b • u₂) i = a • fromH u₁ i + b • fromH u₂ i := by ext; rfl
        simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, Finset.sum_add_distrib,
          ← Finset.smul_sum, hf]; module
      rw [heq, smul_eq_mul, smul_eq_mul] at hcv; exact hcv
    have hN_comb : ∑ j : J, constrainedNuclearNorm (K j) ((a • Z₁ + b • Z₂) j) ≤
        a * ∑ j : J, constrainedNuclearNorm (K j) (Z₁ j) +
          b * ∑ j : J, constrainedNuclearNorm (K j) (Z₂ j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦
        (constrainedNuclearNorm_add_le (smul_mem_constrainedNuclearCone ha (hZ₁ j))
          (smul_mem_constrainedNuclearCone hb (hZ₂ j))).trans_eq
            (by rw [constrainedNuclearNorm_smul_of_nonneg (K j) ha (hZ₁ j),
              constrainedNuclearNorm_smul_of_nonneg (K j) hb (hZ₂ j)])
    exact (hφ_le _ hZ_comb _).trans_lt
      (by simp only [smul_eq_mul]; dsimp only [Pval] at hP₁ hP₂ ⊢; nlinarith)
  have hφ_cont : Continuous φ := continuousOn_univ.mp (hφ_conv.continuousOn isOpen_univ)
  have hw_epi : Convex ℝ {p : H × ℝ | w p.1 ≤ p.2} := by
    convert hφ_conv.convex_epigraph using 1; ext ⟨u, r⟩; simp [← hφ_coe u]
  have hw_lsc : LowerSemicontinuous w := by
    rw [show w = fun u ↦ (φ u : EReal) from funext fun u ↦ (hφ_coe u).symm]
    exact (continuous_coe_real_ereal.comp hφ_cont).lowerSemicontinuous
  rw [← hw0]; refine EReal.ge_of_forall_gt_iff_ge.1 fun t ht ↦ ?_
  obtain ⟨ℓ, c₀, hℓ_le, hℓ0⟩ := TauCeti.exists_affine_le_of_lt hw_epi hw_lsc hw_ne_bot ht
  rw [map_zero, zero_add] at hℓ0; subst c₀
  let v_dual : H := (InnerProductSpace.toDual ℝ H).symm ℓ
  let V : ι → Matrix s c ℝ := fromH v_dual
  have hℓ_eq (R : ι → Matrix s c ℝ) : ℓ (toH R) = ∑ i : ι, ((V i)ᵀ * R i).trace := by
    have hv : ℓ (toH R) = ⟪v_dual, toH R⟫_ℝ :=
      (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H)).symm
    rw [hv, PiLp.inner_apply, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Matrix.frobeniusBilin_eq_trace_transpose_mul, Matrix.frobeniusBilin_apply]
    exact Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun c' _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, toH, V, fromH]; ring
  have hminor (Z : ∀ j : J, Matrix (p j) (q j) ℝ) (hZ : Z ∈ masterCone K)
      (R : ι → Matrix s c ℝ) : ∑ i : ι, ((V i)ᵀ * R i).trace + t ≤ Pval Z (toH R) := by
    rw [← hℓ_eq R]
    exact (EReal.coe_le_coe_iff.mp ((hℓ_le (toH R)).trans_eq (hφ_coe _).symm)).trans
      (hφ_le Z hZ (toH R))
  have hV_feas : V ∈ masterDualFeasible Ψ K β := fun j₀ B hB ↦ by
    have hnegB : -B ∈ constrainedNuclearBall (K j₀) := neg_mem_constrainedNuclearBall hB
    suffices h0 : 0 ≤ β - ∑ i : ι, ((V i)ᵀ * Ψ i j₀ B).trace by linarith
    refine nonneg_of_forall_pos_linear (a := ∑ i : ι, L 0 (Y i) - t) fun lam hlam ↦ ?_
    let Z_lam : ∀ j : J, Matrix (p j) (q j) ℝ := Pi.single j₀ (lam • (-B))
    have hZ_mem : Z_lam ∈ masterCone K := fun j ↦ by
      dsimp only [Z_lam]
      by_cases hj : j = j₀
      · subst hj; rw [Pi.single_eq_same]
        exact ((mem_constrainedNuclearCone_and_norm_le_iff hlam.le).mpr ⟨-B, hnegB, rfl⟩).1
      · rw [Pi.single_eq_of_ne hj]; exact zero_mem_constrainedNuclearCone (K j)
    have hZ_norm : ∑ j : J, constrainedNuclearNorm (K j) (Z_lam j) ≤ lam := by
      rw [Fintype.sum_eq_single j₀ fun j hj ↦ by simp [Z_lam, hj]]
      dsimp only [Z_lam]; rw [Pi.single_eq_same]
      exact ((mem_constrainedNuclearCone_and_norm_le_iff hlam.le).mpr ⟨-B, hnegB, rfl⟩).2
    have hm := hminor Z_lam hZ_mem (fun i ↦ lam • Ψ i j₀ B)
    have hsum_Z (i : ι) : ∑ j : J, Ψ i j (Z_lam j) + fromH (toH fun i' ↦ lam • Ψ i' j₀ B) i =
        0 := by
      rw [Fintype.sum_eq_single j₀ fun j hj ↦ by simp [Z_lam, hj],
        show fromH (toH fun i' ↦ lam • Ψ i' j₀ B) i = lam • Ψ i j₀ B by ext; rfl]
      dsimp only [Z_lam]; rw [Pi.single_eq_same, map_smul, map_neg, smul_neg, neg_add_cancel]
    dsimp only [Pval] at hm
    simp_rw [hsum_Z, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Finset.mul_sum] at hm
    nlinarith [mul_le_mul_of_nonneg_left hZ_norm hβ]
  have hconj_ub (R : ι → Matrix s c ℝ) :
      ∑ i : ι, (((V i)ᵀ * R i).trace - L (R i) (Y i)) ≤ -t := by
    have hm := hminor 0 h0_cone R
    have hfR (i : ι) : ∑ j : J, Ψ i j ((0 : ∀ j, Matrix (p j) (q j) ℝ) j) + fromH (toH R) i =
        R i := by
      rw [Finset.sum_eq_zero fun _ _ ↦ by simp, show fromH (toH R) i = R i by ext; rfl, zero_add]
    dsimp only [Pval] at hm
    simp_rw [hfR, Pi.zero_apply, constrainedNuclearNorm_zero, Finset.sum_const_zero, mul_zero,
      add_zero] at hm
    rw [Finset.sum_sub_distrib]; linarith
  have hconj_ne_top (i₀ : ι) : lossConjugate L (V i₀) (Y i₀) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (EReal.coe_ne_top
      (-t + ∑ i ∈ Finset.univ.erase i₀, L 0 (Y i) : ℝ)) ?_
    rw [lossConjugate_eq_iSup_trace]; refine iSup_le fun R₀ ↦ EReal.coe_le_coe_iff.mpr ?_
    let R_single : ι → Matrix s c ℝ := Pi.single i₀ R₀
    have hu := hconj_ub R_single
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hu
    simp only [R_single, Pi.single_eq_same] at hu
    have her : ∑ i ∈ Finset.univ.erase i₀,
        (((V i)ᵀ * R_single i).trace - L (R_single i) (Y i)) =
        -∑ i ∈ Finset.univ.erase i₀, L 0 (Y i) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [R_single, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), Matrix.mul_zero,
        Matrix.trace_zero, zero_sub]
    linarith
  set a : ι → ℝ := fun i ↦ (lossConjugate L (V i) (Y i)).toReal
  have ha_coe (i : ι) : (a i : EReal) = lossConjugate L (V i) (Y i) :=
    EReal.coe_toReal (hconj_ne_top i) (lossConjugate_ne_bot L (V i) (Y i))
  have hsum_a : ∑ i : ι, a i ≤ -t := le_of_forall_pos_lt_add fun ε hε ↦ by
    set δ : ℝ := ε / ((Fintype.card ι : ℝ) + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hex (i : ι) : ∃ R : Matrix s c ℝ, a i - δ < ((V i)ᵀ * R).trace - L R (Y i) := by
      have hlt : ((a i - δ : ℝ) : EReal) < lossConjugate L (V i) (Y i) := by
        rw [← ha_coe i, EReal.coe_lt_coe_iff]; linarith
      rw [lossConjugate_eq_iSup_trace, lt_iSup_iff] at hlt
      obtain ⟨R, hR⟩ := hlt; exact ⟨R, EReal.coe_lt_coe_iff.mp hR⟩
    choose R hR using hex
    have hsum_R := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hR i).le
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_R
    have hcard_δ : (Fintype.card ι : ℝ) * δ < ε := by
      dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith
    have hub := hconj_ub R; rw [Finset.sum_sub_distrib] at hub; linarith
  refine le_iSup₂_of_le V hV_feas ?_
  have hgoal : (t : EReal) ≤ ((-∑ i : ι, a i : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (by linarith)
  rwa [EReal.coe_neg, ereal_coe_sum, show ∑ i : ι, (a i : EReal) =
    ∑ i : ι, lossConjugate L (V i) (Y i) by simp_rw [ha_coe]] at hgoal
end MasterProgram
end MasterDuality

/-! ### 3. Linear Architecture SVD Engine and Block-Separable Pinching -/
section LinearEngines
/-- Coordinate-bijection flattening linear equivalence `Matrix w₁ w₂ ℝ ≃ₗ[ℝ] (p → ℝ)`. -/
def matFlattenEquiv {w₁ w₂ p : Type*} (π : p ≃ w₁ × w₂) : Matrix w₁ w₂ ℝ ≃ₗ[ℝ] (p → ℝ) where
  toFun W k := W (π k).1 (π k).2
  invFun u a b := u (π.symm (a, b))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv W := by ext a b; simp
  right_inv u := by ext k; simp

@[simp, grind =] theorem matFlattenEquiv_apply {w₁ w₂ p : Type*} (π : p ≃ w₁ × w₂)
    (W : Matrix w₁ w₂ ℝ) (k : p) : matFlattenEquiv π W k = W (π k).1 (π k).2 := rfl

@[simp, grind =] theorem matFlattenEquiv_symm_apply {w₁ w₂ p : Type*} (π : p ≃ w₁ × w₂)
    (u : p → ℝ) (a : w₁) (b : w₂) : (matFlattenEquiv π).symm u a b = u (π.symm (a, b)) := rfl

/-- Flattening a matrix along any coordinate bijection preserves the Euclidean / Frobenius norm. -/
theorem norm_toLp_matFlattenEquiv {w₁ w₂ p : Type*} [Fintype w₁] [Fintype w₂] [Fintype p]
    (π : p ≃ w₁ × w₂) (W : Matrix w₁ w₂ ℝ) :
    ‖WithLp.toLp 2 (matFlattenEquiv π W)‖ = frobNorm W := by
  refine (sq_eq_sq₀ (norm_nonneg _) (frobNorm_nonneg W)).mp ?_
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, frobNorm_sq,
    ← Fintype.sum_prod_type (f := fun x : w₁ × w₂ ↦ W x.1 x.2 ^ 2)]
  refine Fintype.sum_equiv π _ _ fun k ↦ ?_
  simp [sq]

/-- Primal weight-decay objective for a general linear multi-head architecture. -/
noncomputable def linearArchPrimalObj {ι s c w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι] [Fintype w₁₁]
    [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (headMap : ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) {m : ℕ}
    (W₁ : Fin m → Matrix w₁₁ w₁₂ ℝ) (W₂ : Fin m → Matrix w₂₁ w₂₂ ℝ) : ℝ :=
  ∑ i : ι, L (∑ j : Fin m, headMap i (W₁ j) (W₂ j)) (Y i) +
    (β / 2) * ∑ j : Fin m, (frobNorm (W₁ j) ^ 2 + frobNorm (W₂ j) ^ 2)

/-- Nuclear-norm convex objective for a general linear multi-head architecture. -/
noncomputable def linearArchConvexObj {ι s c p q : Type*} [Fintype ι] [Fintype p] [Fintype q]
    [DecidableEq q] (Φ : ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ) (Y : ι → Matrix s c ℝ)
    (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) (Z : Matrix p q ℝ) : ℝ :=
  ∑ i : ι, L (Φ i Z) (Y i) + β * Z.nuclearNorm

/-- Extended-real optimal value of `linearArchPrimalObj`. -/
noncomputable def linearArchPrimalVal {ι s c w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι] [Fintype w₁₁]
    [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (headMap : ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) (m : ℕ) : EReal :=
  ⨅ P : (Fin m → Matrix w₁₁ w₁₂ ℝ) × (Fin m → Matrix w₂₁ w₂₂ ℝ),
    (linearArchPrimalObj headMap Y L β P.1 P.2 : EReal)

/-- Extended-real optimal value of `linearArchConvexObj`. -/
noncomputable def linearArchConvexVal {ι s c p q : Type*} [Fintype ι] [Fintype p] [Fintype q]
    [DecidableEq q] (Φ : ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ) (Y : ι → Matrix s c ℝ)
    (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) : EReal :=
  ⨅ Z : Matrix p q ℝ, (linearArchConvexObj Φ Y L β Z : EReal)

/-- Dual feasible set `{V | ∀ ‖Z‖_* ≤ 1, ∑ i, tr(V_iᵀ Φ_i(Z)) ≤ β}` of the linear program. -/
def linearArchDualFeasible {ι s c p q : Type*} [Fintype ι] [Fintype p] [Fintype q] [DecidableEq q]
    [Fintype c] [Fintype s] (Φ : ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ) (β : ℝ) :
    Set (ι → Matrix s c ℝ) :=
  {V | ∀ Z : Matrix p q ℝ, Z.nuclearNorm ≤ 1 → ∑ i : ι, ((V i)ᵀ * Φ i Z).trace ≤ β}

/-- Extended-real optimal value of the linear dual program. -/
noncomputable def linearArchDualVal {ι s c p q : Type*} [Fintype ι] [Fintype s] [Fintype c]
    [Fintype p] [Fintype q] [DecidableEq q] (Φ : ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) : EReal :=
  ⨆ V ∈ linearArchDualFeasible Φ β, -∑ i : ι, lossConjugate L (V i) (Y i)

/-- Primal-to-convex lifting map `Z = ∑ j, vec(W₁ j) vec(W₂ j)ᵀ`. -/
def primalToConvexLinear {w₁₁ w₁₂ w₂₁ w₂₂ p q : Type*}
    (π₁ : p ≃ w₁₁ × w₁₂) (π₂ : q ≃ w₂₁ × w₂₂) {m : ℕ}
    (W₁ : Fin m → Matrix w₁₁ w₁₂ ℝ) (W₂ : Fin m → Matrix w₂₁ w₂₂ ℝ) : Matrix p q ℝ :=
  ∑ j : Fin m, Matrix.vecMulVec (matFlattenEquiv π₁ (W₁ j)) (matFlattenEquiv π₂ (W₂ j))

theorem linearArchPrimalObj_def {ι s c w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι] [Fintype w₁₁]
    [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (headMap : ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) {m : ℕ}
    (W₁ : Fin m → Matrix w₁₁ w₁₂ ℝ) (W₂ : Fin m → Matrix w₂₁ w₂₂ ℝ) :
    linearArchPrimalObj headMap Y L β W₁ W₂ =
      ∑ i : ι, L (∑ j : Fin m, headMap i (W₁ j) (W₂ j)) (Y i) +
        (β / 2) * ∑ j : Fin m, (frobNorm (W₁ j) ^ 2 + frobNorm (W₂ j) ^ 2) := rfl

theorem linearArchConvexObj_def {ι s c p q : Type*} [Fintype ι] [Fintype p] [Fintype q]
    [DecidableEq q] (Φ : ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ) (Y : ι → Matrix s c ℝ)
    (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) (Z : Matrix p q ℝ) :
    linearArchConvexObj Φ Y L β Z = ∑ i : ι, L (Φ i Z) (Y i) + β * Z.nuclearNorm := rfl

theorem linearArchPrimalVal_def {ι s c w₁₁ w₁₂ w₂₁ w₂₂ : Type*} [Fintype ι] [Fintype w₁₁]
    [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂]
    (headMap : ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) (m : ℕ) :
    linearArchPrimalVal headMap Y L β m =
      ⨅ P : (Fin m → Matrix w₁₁ w₁₂ ℝ) × (Fin m → Matrix w₂₁ w₂₂ ℝ),
        (linearArchPrimalObj headMap Y L β P.1 P.2 : EReal) := rfl

theorem linearArchConvexVal_def {ι s c p q : Type*} [Fintype ι] [Fintype p] [Fintype q]
    [DecidableEq q] (Φ : ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ) (Y : ι → Matrix s c ℝ)
    (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) :
    linearArchConvexVal Φ Y L β = ⨅ Z : Matrix p q ℝ, (linearArchConvexObj Φ Y L β Z : EReal) := rfl

theorem mem_linearArchDualFeasible_iff {ι s c p q : Type*} [Fintype ι] [Fintype p] [Fintype q]
    [DecidableEq q] [Fintype c] [Fintype s] {Φ : ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ} {β : ℝ}
    {V : ι → Matrix s c ℝ} :
    V ∈ linearArchDualFeasible Φ β ↔
      ∀ Z : Matrix p q ℝ, Z.nuclearNorm ≤ 1 → ∑ i : ι, ((V i)ᵀ * Φ i Z).trace ≤ β := Iff.rfl

theorem linearArchDualVal_def {ι s c p q : Type*} [Fintype ι] [Fintype s] [Fintype c]
    [Fintype p] [Fintype q] [DecidableEq q] (Φ : ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) (β : ℝ) :
    linearArchDualVal Φ Y L β =
      ⨆ V ∈ linearArchDualFeasible Φ β, -∑ i : ι, lossConjugate L (V i) (Y i) := rfl

theorem primalToConvexLinear_def {w₁₁ w₁₂ w₂₁ w₂₂ p q : Type*}
    (π₁ : p ≃ w₁₁ × w₁₂) (π₂ : q ≃ w₂₁ × w₂₂) {m : ℕ}
    (W₁ : Fin m → Matrix w₁₁ w₁₂ ℝ) (W₂ : Fin m → Matrix w₂₁ w₂₂ ℝ) :
    primalToConvexLinear π₁ π₂ W₁ W₂ =
      ∑ j : Fin m, Matrix.vecMulVec (matFlattenEquiv π₁ (W₁ j)) (matFlattenEquiv π₂ (W₂ j)) := rfl

private lemma nuclearNorm_sum_le {α p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    (S : Finset α) (f : α → Matrix p q ℝ) :
    (∑ x ∈ S, f x).nuclearNorm ≤ ∑ x ∈ S, (f x).nuclearNorm := by
  simpa using constrainedNuclearNorm_sum_le (K := (0 : Matrix Empty p ℝ)) S
    (f := f) (fun _ _ ↦ by simp)

/-- Prediction consistency and nuclear-norm AM–GM bound for `primalToConvexLinear`. -/
theorem primalToConvexLinear_spec {ι s c w₁₁ w₁₂ w₂₁ w₂₂ p q : Type*} [Fintype w₁₁] [Fintype w₁₂]
    [Fintype w₂₁] [Fintype w₂₂] [Fintype p] [Fintype q] [DecidableEq q]
    (π₁ : p ≃ w₁₁ × w₁₂) (π₂ : q ≃ w₂₁ × w₂₂)
    {headMap : ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c ℝ}
    {Φ : ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ}
    (hΦ : ∀ i W₁ W₂,
      Φ i (Matrix.vecMulVec (matFlattenEquiv π₁ W₁) (matFlattenEquiv π₂ W₂)) = headMap i W₁ W₂)
    {m : ℕ} (W₁ : Fin m → Matrix w₁₁ w₁₂ ℝ) (W₂ : Fin m → Matrix w₂₁ w₂₂ ℝ) :
    (∀ i, Φ i (primalToConvexLinear π₁ π₂ W₁ W₂) = ∑ j : Fin m, headMap i (W₁ j) (W₂ j)) ∧
      (primalToConvexLinear π₁ π₂ W₁ W₂).nuclearNorm ≤
        (1 / 2 : ℝ) * ∑ j : Fin m, (frobNorm (W₁ j) ^ 2 + frobNorm (W₂ j) ^ 2) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [primalToConvexLinear, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hΦ i (W₁ j) (W₂ j)
  · rw [primalToConvexLinear, Finset.mul_sum]
    refine (nuclearNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [Matrix.nuclearNorm_vecMulVec, norm_toLp_matFlattenEquiv, norm_toLp_matFlattenEquiv]
    nlinarith [sq_nonneg (frobNorm (W₁ j) - frobNorm (W₂ j))]

private lemma col_toLp_norm_sq {α κ : Type*} [Fintype α] [DecidableEq κ] {Q : Matrix α κ ℝ}
    (hQ : Qᵀ * Q = 1) (k : κ) : ‖WithLp.toLp 2 (fun i ↦ Q i k)‖ ^ 2 = 1 := by
  have hkk := congrFun (congrFun hQ k) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hkk
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simpa only [RCLike.inner_apply, conj_trivial] using hkk

private lemma sum_fin_castLE_of_eq_zero {M : Type*} [AddCommMonoid M] {r m : ℕ} (hm : r ≤ m)
    (g : Fin m → M) (hg0 : ∀ j : Fin m, ¬ j.1 < r → g j = 0) :
    ∑ j : Fin m, g j = ∑ k : Fin r, g (Fin.castLE hm k) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hm))) ?_,
    Finset.sum_map]
  · rfl
  · intro j _ hj
    exact hg0 j fun hlt ↦ hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)

/-- **Convex-to-primal SVD solution recovery**: any `Z` with `Z.rank ≤ m` factors via compact SVD
into `m` balanced primal heads `(W₁, W₂)` matching `Φ i Z` and attaining `Z.nuclearNorm`. -/
theorem exists_primal_of_convexLinear_of_rank_le {ι s c w₁₁ w₁₂ w₂₁ w₂₂ p q : Type*}
    [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂] [Fintype p] [Fintype q] [DecidableEq q]
    (π₁ : p ≃ w₁₁ × w₁₂) (π₂ : q ≃ w₂₁ × w₂₂)
    {headMap : ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c ℝ}
    {Φ : ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ}
    (hΦ : ∀ i W₁ W₂,
      Φ i (Matrix.vecMulVec (matFlattenEquiv π₁ W₁) (matFlattenEquiv π₂ W₂)) = headMap i W₁ W₂)
    (Z : Matrix p q ℝ) {m : ℕ} (hm : Z.rank ≤ m) :
    ∃ (W₁ : Fin m → Matrix w₁₁ w₁₂ ℝ) (W₂ : Fin m → Matrix w₂₁ w₂₂ ℝ),
      primalToConvexLinear π₁ π₂ W₁ W₂ = Z ∧
      (∀ i, ∑ j : Fin m, headMap i (W₁ j) (W₂ j) = Φ i Z) ∧
      (1 / 2 : ℝ) * ∑ j : Fin m, (frobNorm (W₁ j) ^ 2 + frobNorm (W₂ j) ^ 2) =
        Z.nuclearNorm := by
  obtain ⟨U, V, σ, hU, hV, hσ, hZ_svd⟩ := Matrix.exists_compactSVD_pos Z
  have hsum_σ : ∑ k : Fin Z.rank, σ k = Z.nuclearNorm := by
    conv_rhs => rw [hZ_svd]
    exact (Matrix.nuclearNorm_of_svd hU hV fun k ↦ (hσ k).le).symm
  let W₁ : Fin m → Matrix w₁₁ w₁₂ ℝ := fun j ↦
    if hj : j.1 < Z.rank then
      Real.sqrt (σ ⟨j.1, hj⟩) • (matFlattenEquiv π₁).symm (fun r' ↦ U r' ⟨j.1, hj⟩)
    else 0
  let W₂ : Fin m → Matrix w₂₁ w₂₂ ℝ := fun j ↦
    if hj : j.1 < Z.rank then
      Real.sqrt (σ ⟨j.1, hj⟩) • (matFlattenEquiv π₂).symm (fun c' ↦ V c' ⟨j.1, hj⟩)
    else 0
  have hptc : primalToConvexLinear π₁ π₂ W₁ W₂ = Z := by
    rw [primalToConvexLinear, sum_fin_castLE_of_eq_zero hm _ fun j hj ↦ by
      simp [W₁, W₂, hj, show Matrix.vecMulVec (0 : p → ℝ) (0 : q → ℝ) = 0 by ext; simp]]
    ext r' c'; conv_rhs => rw [hZ_svd]
    rw [Matrix.sum_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (Fin.castLE hm k).1 < Z.rank := k.isLt
    have hkeq : (⟨(Fin.castLE hm k).1, hk⟩ : Fin Z.rank) = k := Fin.ext rfl
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    simp only [W₁, W₂, hk, ↓reduceDIte, hkeq, map_smul, LinearEquiv.apply_symm_apply,
      Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    calc (Real.sqrt (σ k) * U r' k) * (Real.sqrt (σ k) * V c' k)
        = U r' k * (Real.sqrt (σ k) * Real.sqrt (σ k)) * V c' k := by ring
      _ = U r' k * σ k * V c' k := by rw [Real.mul_self_sqrt (hσ k).le]
  refine ⟨W₁, W₂, hptc, fun i ↦ ?_, ?_⟩
  · rw [← (primalToConvexLinear_spec π₁ π₂ hΦ W₁ W₂).1 i, hptc]
  · rw [sum_fin_castLE_of_eq_zero hm _ fun j hj ↦ by simp [W₁, W₂, hj], ← hsum_σ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (Fin.castLE hm k).1 < Z.rank := k.isLt
    have hkeq : (⟨(Fin.castLE hm k).1, hk⟩ : Fin Z.rank) = k := Fin.ext rfl
    have hn1 : frobNorm (W₁ (Fin.castLE hm k)) ^ 2 = σ k := by
      rw [← norm_toLp_matFlattenEquiv π₁]; simp only [W₁, hk, ↓reduceDIte, hkeq, map_smul,
        LinearEquiv.apply_symm_apply, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hσ k).le,
        col_toLp_norm_sq hU k, mul_one]
    have hn2 : frobNorm (W₂ (Fin.castLE hm k)) ^ 2 = σ k := by
      rw [← norm_toLp_matFlattenEquiv π₂]; simp only [W₂, hk, ↓reduceDIte, hkeq, map_smul,
        LinearEquiv.apply_symm_apply, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hσ k).le,
        col_toLp_norm_sq hV k, mul_one]
    rw [hn1, hn2]; ring

theorem matrix_rank_le_min_card {p q : Type*} [Fintype p] [Fintype q] (Z : Matrix p q ℝ) :
    Z.rank ≤ min (Fintype.card p) (Fintype.card q) :=
  le_min Z.rank_le_card_height Z.rank_le_card_width

/-- Unconditional convex lower bound `linearArchConvexVal ≤ linearArchPrimalVal` (`0 ≤ β`). -/
theorem linearArchConvexVal_le_primalVal {ι s c w₁₁ w₁₂ w₂₁ w₂₂ p q : Type*} [Fintype ι]
    [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂] [Fintype p] [Fintype q] [DecidableEq q]
    (π₁ : p ≃ w₁₁ × w₁₂) (π₂ : q ≃ w₂₁ × w₂₂)
    {headMap : ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c ℝ}
    {Φ : ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ}
    (hΦ : ∀ i W₁ W₂,
      Φ i (Matrix.vecMulVec (matFlattenEquiv π₁ W₁) (matFlattenEquiv π₂ W₂)) = headMap i W₁ W₂)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    linearArchConvexVal Φ Y L β ≤ linearArchPrimalVal headMap Y L β m := by
  refine le_iInf fun P ↦ ?_
  obtain ⟨hpred, hreg⟩ := primalToConvexLinear_spec π₁ π₂ hΦ P.1 P.2
  refine iInf_le_of_le (primalToConvexLinear π₁ π₂ P.1 P.2) (EReal.coe_le_coe_iff.mpr ?_)
  dsimp only [linearArchConvexObj, linearArchPrimalObj]; simp_rw [hpred]; nlinarith

/-- **Linear Architecture Primal = Convex Equivalence**: exact equality
`linearArchPrimalVal = linearArchConvexVal` whenever `min (card p) (card q) ≤ m` and `0 ≤ β`. -/
theorem linearArchPrimalVal_eq_convexVal {ι s c w₁₁ w₁₂ w₂₁ w₂₂ p q : Type*} [Fintype ι]
    [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype w₂₂] [Fintype p] [Fintype q] [DecidableEq q]
    (π₁ : p ≃ w₁₁ × w₁₂) (π₂ : q ≃ w₂₁ × w₂₂)
    {headMap : ι → Matrix w₁₁ w₁₂ ℝ → Matrix w₂₁ w₂₂ ℝ → Matrix s c ℝ}
    {Φ : ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ}
    (hΦ : ∀ i W₁ W₂,
      Φ i (Matrix.vecMulVec (matFlattenEquiv π₁ W₁) (matFlattenEquiv π₂ W₂)) = headMap i W₁ W₂)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ) {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (hm : min (Fintype.card p) (Fintype.card q) ≤ m) :
    linearArchPrimalVal headMap Y L β m = linearArchConvexVal Φ Y L β := by
  refine le_antisymm (le_iInf fun Z ↦ ?_) (linearArchConvexVal_le_primalVal π₁ π₂ hΦ Y L hβ m)
  obtain ⟨W₁, W₂, _, hpred, hreg⟩ :=
    exists_primal_of_convexLinear_of_rank_le π₁ π₂ hΦ Z ((matrix_rank_le_min_card Z).trans hm)
  refine iInf_le_of_le (W₁, W₂) (EReal.coe_le_coe_iff.mpr ?_)
  dsimp only [linearArchPrimalObj, linearArchConvexObj]; simp_rw [hpred]; nlinarith

/-- **Linear Architecture Convex = Dual Equivalence** via `masterConvexVal_eq_masterDualVal`. -/
theorem linearArchConvexVal_eq_dualVal {ι s c p q : Type*} [Fintype ι] [Fintype s] [Fintype c]
    [Fintype p] [Fintype q] [DecidableEq q] (Φ : ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ)
    (hL : ∀ i, ConvexOn ℝ Set.univ (fun R ↦ L R (Y i))) {β : ℝ} (hβ : 0 ≤ β) :
    linearArchConvexVal Φ Y L β = linearArchDualVal Φ Y L β := by
  let K₀ : Unit → Matrix Empty p ℝ := fun _ ↦ 0
  let Ψ₀ : ι → Unit → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ := fun i _ ↦ Φ i
  have hcvx : linearArchConvexVal Φ Y L β = masterConvexVal Ψ₀ K₀ L Y β :=
    le_antisymm (le_iInf₂ fun Z _ ↦ iInf_le_of_le (Z ()) (by simp [linearArchConvexObj,
      masterConvexObj, K₀, Ψ₀]))
      (le_iInf fun Z ↦ iInf₂_le_of_le (fun _ ↦ Z) (fun _ ↦ by simp [K₀])
        (by simp [linearArchConvexObj, masterConvexObj, K₀, Ψ₀]))
  have hfeas : linearArchDualFeasible Φ β = masterDualFeasible Ψ₀ K₀ β := by
    ext V; simp only [linearArchDualFeasible, masterDualFeasible, Set.mem_ofPred_eq,
      Unique.forall_iff, K₀, Ψ₀]
    refine ⟨fun h B hB ↦ h B (constrainedNuclearBall_subset_nuclearUnitBall 0 B hB),
      fun h Z hZ ↦ h Z ?_⟩
    have hmem : Z ∈ (1 : ℝ) • constrainedNuclearBall (0 : Matrix Empty p ℝ) :=
      (mem_constrainedNuclearCone_and_norm_le_iff zero_le_one).mp ⟨by simp, by simpa using hZ⟩
    rwa [one_smul] at hmem
  rw [hcvx, masterConvexVal_eq_masterDualVal Ψ₀ K₀ L Y hL hβ, masterDualVal, linearArchDualVal,
    hfeas]

theorem ball_subset_trace_le {ι s c μ p q : Type*} [Fintype ι] [Fintype s] [Fintype c]
    [Fintype p] [Fintype q] [DecidableEq q] (K : Matrix μ p ℝ)
    (Φ : ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ) (V : ι → Matrix s c ℝ) {β : ℝ}
    (hatoms : ∀ u v, (∀ idx, 0 ≤ (K *ᵥ u) idx) → ‖WithLp.toLp 2 u‖ ≤ 1 → ‖WithLp.toLp 2 v‖ ≤ 1 →
      ∑ i : ι, ((V i)ᵀ * Φ i (Matrix.vecMulVec u v)).trace ≤ β) :
    ∀ B ∈ constrainedNuclearBall (q := q) K, ∑ i : ι, ((V i)ᵀ * Φ i B).trace ≤ β := by
  let ℓ : Matrix p q ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ ∑ i : ι, ((V i)ᵀ * Φ i M).trace
      map_add' := fun A B ↦ by
        simp_rw [map_add, Matrix.mul_add, Matrix.trace_add, Finset.sum_add_distrib]
      map_smul' := fun r A ↦ by
        simp only [RingHom.id_apply]
        simp_rw [map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum] }
  have hsub : constrainedNuclearBall (q := q) K ⊆ {M : Matrix p q ℝ | ℓ M ≤ β} := by
    refine convexHull_min ?_ (by simpa using (ℓ.convexOn convex_univ).convex_le β)
    rw [constrainedNuclearAtoms_eq_unitBalls]
    rintro _ ⟨u, v, hKu, hu, hv, rfl⟩; exact hatoms u v hKu hu hv
  exact fun B hB ↦ hsub hB

/-- **Linear Architecture Four-Way Strong Duality**: exact equality across weight-decay primal,
rescaled primal, nuclear-norm convex program, and Fenchel dual when `min(card p, card q) ≤ m`. -/
theorem lem_duality_linear {ι D s c w₁₁ w₁₂ w₂₁ p q : Type*} [Fintype ι] [Fintype s] [Fintype c]
    [Fintype w₁₁] [Fintype w₁₂] [Fintype w₂₁] [Fintype p] [Fintype q] [DecidableEq q]
    (π₁ : p ≃ w₁₁ × w₁₂) (π₂ : q ≃ w₂₁ × c)
    {g : D → Matrix w₁₁ w₁₂ ℝ → Matrix s w₂₁ ℝ} (hg : IsPosHomogeneous1 g) (X : ι → D)
    {Φ : ι → Matrix p q ℝ →ₗ[ℝ] Matrix s c ℝ}
    (hΦ : ∀ i W₁ W₂,
      Φ i (Matrix.vecMulVec (matFlattenEquiv π₁ W₁) (matFlattenEquiv π₂ W₂)) = g (X i) W₁ * W₂)
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ)
    (hL : ∀ i, ConvexOn ℝ Set.univ (fun R ↦ L R (Y i))) {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (hm : min (Fintype.card p) (Fintype.card q) ≤ m) :
    primalWeightDecayVal g X Y L β m = primalRescaledVal g X Y L β m ∧
      primalRescaledVal g X Y L β m = linearArchConvexVal Φ Y L β ∧
      linearArchConvexVal Φ Y L β = fenchelDualVal g X Y L β := by
  have h1 := lem_rescaling_ereal hg X Y L hβ m
  have h2 := linearArchPrimalVal_eq_convexVal π₁ π₂ hΦ Y L hβ hm
  have hdual_eq : linearArchDualFeasible Φ β = dualFeasibleSet g X β := by
    ext V; simp only [linearArchDualFeasible, dualFeasibleSet, Set.mem_ofPred_eq]
    refine ⟨fun h W₁ hW₁ ↦ (frobNorm_le_iff_forall_trace_mul_le _ hβ).mpr fun W₂ hW₂ ↦ ?_,
      fun h Z hZ ↦ ?_⟩
    · have hnn : (Matrix.vecMulVec (matFlattenEquiv π₁ W₁) (matFlattenEquiv π₂ W₂)).nuclearNorm ≤
          1 := by
        rw [Matrix.nuclearNorm_vecMulVec, norm_toLp_matFlattenEquiv, norm_toLp_matFlattenEquiv]
        nlinarith [frobNorm_nonneg W₁, frobNorm_nonneg W₂]
      simpa only [hΦ, Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_assoc] using h _ hnn
    · have hball : Z ∈ constrainedNuclearBall (0 : Matrix Empty p ℝ) := by
        have hm' := (mem_constrainedNuclearCone_and_norm_le_iff
          (K := (0 : Matrix Empty p ℝ)) (Z := Z) zero_le_one).mp
          ⟨by simp, by rwa [constrainedNuclearNorm_zero_left]⟩
        rwa [one_smul] at hm'
      refine ball_subset_trace_le (0 : Matrix Empty p ℝ) Φ V (fun u v _ hu hv ↦ ?_) Z hball
      have hcs := (frobNorm_le_iff_forall_trace_mul_le _ hβ).mp
        (h ((matFlattenEquiv π₁).symm u)
          (by rwa [← norm_toLp_matFlattenEquiv π₁, LinearEquiv.apply_symm_apply]))
        ((matFlattenEquiv π₂).symm v)
          (by rwa [← norm_toLp_matFlattenEquiv π₂, LinearEquiv.apply_symm_apply])
      refine (?_ : _ =
        ((∑ i, (V i)ᵀ * g (X i) ((matFlattenEquiv π₁).symm u)) *
          (matFlattenEquiv π₂).symm v).trace).trans_le hcs
      rw [Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [← (matFlattenEquiv π₁).apply_symm_apply u,
        ← (matFlattenEquiv π₂).apply_symm_apply v, hΦ, ← Matrix.mul_assoc]
  exact ⟨h1, h1.symm.trans h2, by
    rw [linearArchConvexVal_eq_dualVal Φ Y L hL hβ, linearArchDualVal, fenchelDualVal, hdual_eq]⟩

/-! #### Block-Separable Nuclear-Norm Pinching -/
section BlockPinching
/-- Diagonal `(b, b)` block extraction from `Matrix (Σ b, P b) (Σ b, Q b) ℝ`. -/
def sigmaBlockExtract {B : Type*} {P Q : B → Type*}
    (Z : Matrix (Σ b : B, P b) (Σ b : B, Q b) ℝ) (b : B) : Matrix (P b) (Q b) ℝ :=
  Matrix.of fun i j ↦ Z ⟨b, i⟩ ⟨b, j⟩

/-- Block-diagonal matrix embedding of a family `∀ b : B, Matrix (P b) (Q b) ℝ`. -/
def sigmaBlockDiag {B : Type*} [DecidableEq B] {P Q : B → Type*}
    (Z : ∀ b : B, Matrix (P b) (Q b) ℝ) : Matrix (Σ b : B, P b) (Σ b : B, Q b) ℝ :=
  Matrix.of fun x y ↦ if h : x.1 = y.1 then Z x.1 x.2 (h ▸ y.2) else 0

@[simp, grind =] theorem sigmaBlockExtract_apply {B : Type*} {P Q : B → Type*}
    (Z : Matrix (Σ b : B, P b) (Σ b : B, Q b) ℝ) (b : B) (i : P b) (j : Q b) :
    sigmaBlockExtract Z b i j = Z ⟨b, i⟩ ⟨b, j⟩ := rfl

@[simp, grind =] theorem sigmaBlockDiag_apply {B : Type*} [DecidableEq B] {P Q : B → Type*}
    (Z : ∀ b : B, Matrix (P b) (Q b) ℝ) (x : Σ b : B, P b) (y : Σ b : B, Q b) :
    sigmaBlockDiag Z x y = if h : x.1 = y.1 then Z x.1 x.2 (h ▸ y.2) else 0 := rfl

@[simp] theorem sigmaBlockExtract_sigmaBlockDiag {B : Type*} [DecidableEq B] {P Q : B → Type*}
    (Z : ∀ b : B, Matrix (P b) (Q b) ℝ) (b : B) :
    sigmaBlockExtract (sigmaBlockDiag Z) b = Z b := by
  ext i j; simp [sigmaBlockExtract, sigmaBlockDiag]

/-- **Nuclear-norm block-pinching inequality**: summing the nuclear norms of the diagonal blocks
`sigmaBlockExtract Z b` never exceeds `Z.nuclearNorm`. -/
theorem sum_sigmaBlockExtract_nuclearNorm_le {B : Type*} [Fintype B] [DecidableEq B]
    {P Q : B → Type*} [∀ b, Fintype (P b)] [∀ b, Fintype (Q b)] [∀ b, DecidableEq (Q b)]
    (Z : Matrix (Σ b : B, P b) (Σ b : B, Q b) ℝ) :
    ∑ b : B, (sigmaBlockExtract Z b).nuclearNorm ≤ Z.nuclearNorm := by
  classical
  open scoped Matrix.Norms.L2Operator in
  have hex (b : B) : ∃ G : Matrix (P b) (Q b) ℝ,
      ‖G‖ ≤ 1 ∧ (Gᵀ * sigmaBlockExtract Z b).trace = (sigmaBlockExtract Z b).nuclearNorm :=
    Matrix.exists_polar_factor_trace_eq (sigmaBlockExtract Z b)
  choose G hG_norm hG_tr using hex
  let G_diag : Matrix (Σ b : B, P b) (Σ b : B, Q b) ℝ := sigmaBlockDiag G
  have hG_op : l2OpNorm G_diag ≤ 1 := by
    open scoped Matrix.Norms.L2Operator in
    rw [l2OpNorm_def, Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg y)
    change ‖G_diag.toEuclideanLin y‖ ^ 2 ≤ ‖y‖ ^ 2
    have hsq_lhs : ‖G_diag.toEuclideanLin y‖ ^ 2 =
        ∑ b : B, ‖(G b).toEuclideanLin (WithLp.toLp 2 fun j : Q b ↦ y.ofLp ⟨b, j⟩)‖ ^ 2 := by
      simp_rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hmv : (G_diag *ᵥ y.ofLp) ⟨b, i⟩ = (G b *ᵥ fun j ↦ y.ofLp ⟨b, j⟩) i := by
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, G_diag, sigmaBlockDiag,
          Matrix.of_apply]
        rw [Finset.sum_eq_single b]; · simp
        · intro b' _ hb'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hb'.symm]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      exact congrArg (fun t ↦ t * t) hmv
    have hsq_rhs : ‖y‖ ^ 2 = ∑ b : B, ‖WithLp.toLp 2 (fun j : Q b ↦ y.ofLp ⟨b, j⟩)‖ ^ 2 := by
      simp_rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Fintype.sum_sigma _
    rw [hsq_lhs, hsq_rhs]; refine Finset.sum_le_sum fun b _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have hop : ‖(G b).toEuclideanLin (WithLp.toLp 2 fun j : Q b ↦ y.ofLp ⟨b, j⟩)‖ ≤
        ‖G b‖ * ‖WithLp.toLp 2 fun j : Q b ↦ y.ofLp ⟨b, j⟩‖ :=
      ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (G b)).le_opNorm _
    exact hop.trans ((mul_le_mul_of_nonneg_right (hG_norm b) (norm_nonneg _)).trans_eq (one_mul _))
  have htr_eq : (G_diagᵀ * Z).trace = ∑ b : B, (sigmaBlockExtract Z b).nuclearNorm := by
    simp_rw [← hG_tr, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_sigma, Finset.sum_eq_single b]
    · simp [G_diag, sigmaBlockDiag, sigmaBlockExtract]
    · intro b' _ hb'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [G_diag, sigmaBlockDiag, hb']
    · intro hb; exact absurd (Finset.mem_univ b) hb
  calc ∑ b : B, (sigmaBlockExtract Z b).nuclearNorm = (G_diagᵀ * Z).trace := htr_eq.symm
    _ ≤ |(G_diagᵀ * Z).trace| := le_abs_self _
    _ ≤ l2OpNorm G_diag * Z.nuclearNorm :=
          abs_trace_transpose_mul_le_l2OpNorm_mul_nuclearNorm G_diag Z
    _ ≤ 1 * Z.nuclearNorm := mul_le_mul_of_nonneg_right hG_op Z.nuclearNorm_nonneg
    _ = Z.nuclearNorm := one_mul _

/-- **Nuclear norm of a block-diagonal matrix**: `(sigmaBlockDiag Z).nuclearNorm` equals the sum of
the nuclear norms of its diagonal blocks `Z b`. -/
@[simp] theorem sigmaBlockDiag_nuclearNorm {B : Type*} [Fintype B] [DecidableEq B]
    {P Q : B → Type*} [∀ b, Fintype (P b)] [∀ b, Fintype (Q b)] [∀ b, DecidableEq (Q b)]
    (Z : ∀ b : B, Matrix (P b) (Q b) ℝ) :
    (sigmaBlockDiag Z).nuclearNorm = ∑ b : B, (Z b).nuclearNorm := by
  classical
  refine le_antisymm ?_ (by simpa only [sigmaBlockExtract_sigmaBlockDiag] using
    sum_sigmaBlockExtract_nuclearNorm_le (sigmaBlockDiag Z))
  let singleBlk (b₀ : B) (M : Matrix (P b₀) (Q b₀) ℝ) : Matrix (Σ b : B, P b) (Σ b : B, Q b) ℝ :=
    sigmaBlockDiag fun b ↦ if h : b = b₀ then h ▸ M else 0
  have hdecomp : sigmaBlockDiag Z = ∑ b : B, singleBlk b (Z b) := by
    ext ⟨bx, ix⟩ ⟨by_, iy⟩; rw [Matrix.sum_apply]; by_cases hxy : bx = by_
    · subst hxy; rw [Finset.sum_eq_single bx]; · simp [singleBlk, sigmaBlockDiag]
      · intro b' _ hb'; simp [singleBlk, sigmaBlockDiag, hb'.symm]
      · intro h; exact absurd (Finset.mem_univ bx) h
    · simp [singleBlk, sigmaBlockDiag, hxy]
  rw [hdecomp]; refine (nuclearNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun b₀ _ ↦ ?_)
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨L₀, R₀, hLR, hnorm⟩ :=
    Matrix.exists_mul_transpose_half_frobenius_sq_eq_nuclearNorm (Z b₀) le_rfl
  let L_pad : Matrix (Σ b : B, P b) (Fin (Z b₀).rank) ℝ :=
    Matrix.of fun x k ↦ if h : x.1 = b₀ then L₀ (h ▸ x.2) k else 0
  let R_pad : Matrix (Σ b : B, Q b) (Fin (Z b₀).rank) ℝ :=
    Matrix.of fun y k ↦ if h : y.1 = b₀ then R₀ (h ▸ y.2) k else 0
  have hmul : L_pad * R_padᵀ = singleBlk b₀ (Z b₀) := by
    ext ⟨bx, ix⟩ ⟨by_, iy⟩; rw [Matrix.mul_apply]; by_cases hbx : bx = b₀
    · subst hbx; by_cases hby : by_ = bx
      · subst hby; simp only [L_pad, R_pad, singleBlk, sigmaBlockDiag, Matrix.of_apply,
          Matrix.transpose_apply, ↓reduceDIte]
        simpa only [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hLR ix) iy
      · simp [L_pad, R_pad, singleBlk, sigmaBlockDiag, hby, Ne.symm hby]
    · simp [L_pad, R_pad, singleBlk, sigmaBlockDiag, hbx]
  have hL_eq : ‖L_pad‖ ^ 2 = ‖L₀‖ ^ 2 := by
    simp_rw [← frobNorm_def, frobNorm_sq, Fintype.sum_sigma]; rw [Finset.sum_eq_single b₀]
    · simp [L_pad]
    · intro b' _ hb'; simp [L_pad, hb']
    · intro h; exact absurd (Finset.mem_univ b₀) h
  have hR_eq : ‖R_pad‖ ^ 2 = ‖R₀‖ ^ 2 := by
    simp_rw [← frobNorm_def, frobNorm_sq, Fintype.sum_sigma]; rw [Finset.sum_eq_single b₀]
    · simp [R_pad]
    · intro b' _ hb'; simp [R_pad, hb']
    · intro h; exact absurd (Finset.mem_univ b₀) h
  exact (Matrix.nuclearNorm_le_half_frobenius_sq_add_of_mul_transpose hmul).trans_eq
    (by rw [hL_eq, hR_eq, hnorm])
end BlockPinching
end LinearEngines

end Papers.arxiv_2205_08078
