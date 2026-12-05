module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Jiang, Mohamed Seif, Ravi Tandon, Ming
   Li, "Answering Count Queries for Genomic Data with Perfect Privacy", arXiv:2202.01806 (v1),
   https://arxiv.org/abs/2202.01806, DOI: https://doi.org/10.1109/TIFS.2023.3288812. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01806.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Symmetric First-Order Markov Genomic Prior

Formalization of the symmetric first-order Markov genomic sequence prior and explicit four-base
initial distribution constructor from `arXiv:2202.01806v1` (Section V):

- `genomicMarkovTransition`, `genomicMarkovPrior`: symmetric first-order Markov transition kernel
  and prior distribution on length-$(N + 1)$ genomic sequences with persistence $\phi \in [0, 1]$,
  recovering `prodPMF` at $\phi = 1 / 4$.
- `genomicBasePMF`, `toReal_genomicBasePMF_apply`: constructor for initial nucleotide `PMF`s from
  explicit nonnegative weights summing to `1`.

## Source correspondence

- `main.tex`: Section V Markov transition model (`main.tex:555-562`,
  Equation `(19)`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2202_01806

local instance instNonemptyGenomicBaseMarkovPrior : Nonempty GenomicBase := ⟨.A⟩

/-! ### Symmetric First-Order Markov Prior -/

section MarkovPrior

/-- Symmetric first-order Markov transition kernel on `GenomicBase`: self-transition probability
$\phi$ and off-diagonal transition probability $(1 - \phi) / 3$. -/
def genomicMarkovTransition (φ : ℝ) (a b : GenomicBase) : ℝ :=
  if a = b then φ else (1 - φ) / 3

/-- Definitional unfolding of `genomicMarkovTransition`. -/
lemma genomicMarkovTransition_def (φ : ℝ) (a b : GenomicBase) :
    genomicMarkovTransition φ a b = if a = b then φ else (1 - φ) / 3 := by rfl

/-- Self-transition probability under `genomicMarkovTransition`. -/
@[simp] lemma genomicMarkovTransition_self (φ : ℝ) (a : GenomicBase) :
    genomicMarkovTransition φ a a = φ := by
  simp [genomicMarkovTransition_def]

/-- Off-diagonal transition probability under `genomicMarkovTransition`. -/
lemma genomicMarkovTransition_of_ne (φ : ℝ) {a b : GenomicBase} (hab : a ≠ b) :
    genomicMarkovTransition φ a b = (1 - φ) / 3 := by
  simp [genomicMarkovTransition_def, hab]

/-- Symmetry of `genomicMarkovTransition`. -/
lemma genomicMarkovTransition_comm (φ : ℝ) (a b : GenomicBase) :
    genomicMarkovTransition φ a b = genomicMarkovTransition φ b a := by
  dsimp [genomicMarkovTransition]
  by_cases h : a = b
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- Nonnegativity of `genomicMarkovTransition` for $\phi \in [0, 1]$. -/
lemma genomicMarkovTransition_nonneg {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (a b : GenomicBase) :
    0 ≤ genomicMarkovTransition φ a b := by
  rw [genomicMarkovTransition_def]
  split_ifs
  · exact hφ0
  · exact div_nonneg (sub_nonneg.mpr hφ1) (by norm_num)

/-- Expand a sum over `GenomicBase` into the four nucleotide terms (in `ℝ`). -/
lemma sum_genomicBase (f : GenomicBase → ℝ) :
    ∑ b : GenomicBase, f b = f .A + f .T + f .G + f .C := by
  rw [Fintype.sum_equiv genomicBaseEquivFin4 f
    (fun i ↦ f (genomicBaseEquivFin4.symm i)) (fun b ↦ by simp)]
  rw [Fin.sum_univ_four]
  simp only [genomicBaseEquivFin4_symm_zero, genomicBaseEquivFin4_symm_one,
    genomicBaseEquivFin4_symm_two, genomicBaseEquivFin4_symm_three]

private lemma sum_genomicBase_ennreal (f : GenomicBase → ℝ≥0∞) :
    ∑ b : GenomicBase, f b = f .A + f .T + f .G + f .C := by
  rw [Fintype.sum_equiv genomicBaseEquivFin4 f
    (fun i ↦ f (genomicBaseEquivFin4.symm i)) (fun b ↦ by simp)]
  rw [Fin.sum_univ_four]
  simp only [genomicBaseEquivFin4_symm_zero, genomicBaseEquivFin4_symm_one,
    genomicBaseEquivFin4_symm_two, genomicBaseEquivFin4_symm_three]

/-- Row sums of `genomicMarkovTransition` equal `1`. -/
lemma sum_genomicMarkovTransition (φ : ℝ) (a : GenomicBase) :
    ∑ b : GenomicBase, genomicMarkovTransition φ a b = 1 := by
  rw [sum_genomicBase]
  cases a <;> simp [genomicMarkovTransition_def] <;> ring

/-- At $\phi = 1 / 4$, `genomicMarkovTransition` is identically `1 / 4`. -/
lemma genomicMarkovTransition_quarter (a b : GenomicBase) :
    genomicMarkovTransition (1 / 4) a b = 1 / 4 := by
  rw [genomicMarkovTransition_def]
  split_ifs <;> norm_num

private def finExtendLast (n : ℕ) {α : Type*} :
    (Fin n → α) × α ≃ (Fin (n + 1) → α) where
  toFun p i := if h : i.1 < n then p.1 ⟨i.1, h⟩ else p.2
  invFun x := (fun i ↦ x i.castSucc, x (Fin.last n))
  left_inv p := Prod.ext
    (funext fun i ↦ dite_eq_left_of_eq_true (eq_true i.isLt))
    (dite_eq_right_of_eq_false (eq_false (lt_irrefl n)))
  right_inv x := funext fun i ↦ by
    by_cases h : i.1 < n
    · simp only [dite_eq_left_of_eq_true (eq_true h)]; rfl
    · have hi : i = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
      subst hi
      exact dite_eq_right_of_eq_false (eq_false (by simp))

private lemma finExtendLast_castSucc (n : ℕ) {α : Type*} (p : (Fin n → α) × α) (i : Fin n) :
    finExtendLast n p i.castSucc = p.1 i :=
  dite_eq_left_of_eq_true (eq_true i.isLt)

private lemma finExtendLast_last (n : ℕ) {α : Type*} (p : (Fin n → α) × α) :
    finExtendLast n p (Fin.last n) = p.2 :=
  dite_eq_right_of_eq_false (eq_false (lt_irrefl n))

/-- Normalization of the Markov sequence weights over `Fin (n + 1) → GenomicBase`. -/
lemma sum_genomicMarkovWeight (p₀ : PMF GenomicBase) (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    ∀ n : ℕ,
      ∑ x : Fin (n + 1) → GenomicBase,
        p₀ (x 0) * ∏ i : Fin n,
          ENNReal.ofReal (genomicMarkovTransition φ (x i.castSucc) (x i.succ)) = 1
  | 0 => by
    let e : (Fin 1 → GenomicBase) ≃ GenomicBase :=
      { toFun := fun x ↦ x 0
        invFun := fun a _ ↦ a
        left_inv := fun x ↦ funext fun i ↦ by fin_cases i; rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.sum_equiv e _ (fun a ↦ p₀ a) (fun x ↦ by simp [e])]
    simpa [tsum_fintype] using p₀.tsum_coe
  | n + 1 => by
    have ih := sum_genomicMarkovWeight p₀ φ hφ0 hφ1 n
    let w : (Fin (n + 1 + 1) → GenomicBase) → ℝ≥0∞ := fun x ↦
      p₀ (x 0) * ∏ i : Fin (n + 1),
        ENNReal.ofReal (genomicMarkovTransition φ (x i.castSucc) (x i.succ))
    have hsplit : ∀ (y : Fin (n + 1) → GenomicBase) (z : GenomicBase),
        w (finExtendLast (n + 1) (y, z)) =
          (p₀ (y 0) * ∏ i : Fin n,
            ENNReal.ofReal (genomicMarkovTransition φ (y i.castSucc) (y i.succ))) *
          ENNReal.ofReal (genomicMarkovTransition φ (y (Fin.last n)) z) := by
      intro y z
      dsimp [w]
      have h0 : finExtendLast (n + 1) (y, z) (0 : Fin (n + 2)) = y 0 :=
        finExtendLast_castSucc (n + 1) (y, z) 0
      rw [h0, Fin.prod_univ_castSucc, ← mul_assoc]
      congr 1
      · congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hcs : finExtendLast (n + 1) (y, z) i.castSucc.castSucc = y i.castSucc :=
          finExtendLast_castSucc (n + 1) (y, z) i.castSucc
        have hs : finExtendLast (n + 1) (y, z) i.castSucc.succ = y i.succ := by
          have hseq : (i.castSucc.succ : Fin (n + 2)) = (i.succ : Fin (n + 1)).castSucc := rfl
          rw [hseq, finExtendLast_castSucc]
        rw [hcs, hs]
      · have hlast1 : finExtendLast (n + 1) (y, z) ((Fin.last n : Fin (n + 1)).castSucc) =
            y (Fin.last n) :=
          finExtendLast_castSucc (n + 1) (y, z) (Fin.last n)
        have hlast2 : finExtendLast (n + 1) (y, z) ((Fin.last n : Fin (n + 1)).succ) = z := by
          rw [Fin.succ_last, finExtendLast_last]
        rw [hlast1, hlast2]
    change ∑ x : Fin (n + 1 + 1) → GenomicBase, w x = 1
    rw [← Fintype.sum_equiv (finExtendLast (n + 1))
      (fun p ↦ w (finExtendLast (n + 1) p)) w (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [hsplit]
    have hrow : ∀ a : GenomicBase,
        ∑ z : GenomicBase, ENNReal.ofReal (genomicMarkovTransition φ a z) = 1 := fun a ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ genomicMarkovTransition_nonneg hφ0 hφ1 a z),
        sum_genomicMarkovTransition, ENNReal.ofReal_one]
    calc ∑ y : Fin (n + 1) → GenomicBase, ∑ z : GenomicBase,
          (p₀ (y 0) * ∏ i : Fin n,
            ENNReal.ofReal (genomicMarkovTransition φ (y i.castSucc) (y i.succ))) *
            ENNReal.ofReal (genomicMarkovTransition φ (y (Fin.last n)) z)
        = ∑ y : Fin (n + 1) → GenomicBase,
            (p₀ (y 0) * ∏ i : Fin n,
              ENNReal.ofReal (genomicMarkovTransition φ (y i.castSucc) (y i.succ))) *
              ∑ z : GenomicBase, ENNReal.ofReal (genomicMarkovTransition φ (y (Fin.last n)) z) :=
          Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ y : Fin (n + 1) → GenomicBase,
            p₀ (y 0) * ∏ i : Fin n,
              ENNReal.ofReal (genomicMarkovTransition φ (y i.castSucc) (y i.succ)) := by
          refine Finset.sum_congr rfl fun y _ ↦ by rw [hrow, mul_one]
      _ = 1 := ih

/-- First-order symmetric Markov prior on length-$(N + 1)$ genomic sequences with initial
distribution `p₀` and persistence parameter $\phi \in [0, 1]$. -/
def genomicMarkovPrior (N : ℕ) (p₀ : PMF GenomicBase) (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    PMF (Fin (N + 1) → GenomicBase) :=
  PMF.ofFintype
    (fun x ↦ p₀ (x 0) * ∏ i : Fin N,
      ENNReal.ofReal (genomicMarkovTransition φ (x i.castSucc) (x i.succ)))
    (sum_genomicMarkovWeight p₀ φ hφ0 hφ1 N)

/-- Definitional unfolding of `genomicMarkovPrior`. -/
lemma genomicMarkovPrior_def (N : ℕ) (p₀ : PMF GenomicBase) (φ : ℝ)
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    genomicMarkovPrior N p₀ φ hφ0 hφ1 =
      PMF.ofFintype
        (fun x ↦ p₀ (x 0) * ∏ i : Fin N,
          ENNReal.ofReal (genomicMarkovTransition φ (x i.castSucc) (x i.succ)))
        (sum_genomicMarkovWeight p₀ φ hφ0 hφ1 N) := by rfl

/-- Pointwise evaluation of `genomicMarkovPrior`. -/
@[simp] lemma genomicMarkovPrior_apply (N : ℕ) (p₀ : PMF GenomicBase) (φ : ℝ)
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (x : Fin (N + 1) → GenomicBase) :
    genomicMarkovPrior N p₀ φ hφ0 hφ1 x =
      p₀ (x 0) * ∏ i : Fin N,
        ENNReal.ofReal (genomicMarkovTransition φ (x i.castSucc) (x i.succ)) :=
  PMF.ofFintype_apply _ _

/-- Real-valued pointwise evaluation of `genomicMarkovPrior`. -/
theorem toReal_genomicMarkovPrior_apply (N : ℕ) (p₀ : PMF GenomicBase) (φ : ℝ)
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (x : Fin (N + 1) → GenomicBase) :
    (genomicMarkovPrior N p₀ φ hφ0 hφ1 x).toReal =
      (p₀ (x 0)).toReal * ∏ i : Fin N,
        genomicMarkovTransition φ (x i.castSucc) (x i.succ) := by
  rw [genomicMarkovPrior_apply, ENNReal.toReal_mul, ENNReal.toReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact ENNReal.toReal_ofReal (genomicMarkovTransition_nonneg hφ0 hφ1 _ _)

/-- When $p_0$ is uniform and $\phi = 1 / 4$, the Markov prior reduces to the i.i.d. uniform
product distribution `prodPMF`. -/
theorem genomicMarkovPrior_quarter_eq_prodPMF (N : ℕ) :
    genomicMarkovPrior N (PMF.uniformFintype GenomicBase) (1 / 4)
        (by norm_num) (by norm_num) =
      prodPMF (fun _ : Fin (N + 1) ↦ PMF.uniformFintype GenomicBase) := by
  ext x
  rw [genomicMarkovPrior_apply, prodPMF_apply]
  simp only [PMF.uniformFintype_apply, card_genomicBase, genomicMarkovTransition_quarter]
  have hq : ENNReal.ofReal (1 / 4 : ℝ) = (4 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  simp only [hq, Nat.cast_ofNat, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_succ']

/-- Construct a `PMF GenomicBase` from explicit nonnegative weights summing to `1`. -/
def genomicBasePMF (wA wT wG wC : ℝ) (hA : 0 ≤ wA) (hT : 0 ≤ wT) (hG : 0 ≤ wG) (hC : 0 ≤ wC)
    (hsum : wA + wT + wG + wC = 1) : PMF GenomicBase :=
  PMF.ofFintype
    (fun b ↦ match b with
      | .A => ENNReal.ofReal wA
      | .T => ENNReal.ofReal wT
      | .G => ENNReal.ofReal wG
      | .C => ENNReal.ofReal wC)
    (by
      rw [sum_genomicBase_ennreal]
      dsimp only
      rw [← ENNReal.ofReal_add hA hT,
        ← ENNReal.ofReal_add (add_nonneg hA hT) hG,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg hA hT) hG) hC,
        hsum, ENNReal.ofReal_one])

/-- Pointwise evaluation of `genomicBasePMF`. -/
@[simp] lemma toReal_genomicBasePMF_apply (wA wT wG wC : ℝ) (hA : 0 ≤ wA) (hT : 0 ≤ wT)
    (hG : 0 ≤ wG) (hC : 0 ≤ wC) (hsum : wA + wT + wG + wC = 1) (b : GenomicBase) :
    (genomicBasePMF wA wT wG wC hA hT hG hC hsum b).toReal =
      match b with | .A => wA | .T => wT | .G => wG | .C => wC := by
  rw [genomicBasePMF, PMF.ofFintype_apply]
  cases b <;> simp [hA, hT, hG, hC]

end MarkovPrior

end Papers.arxiv_2202_01806
end
end
