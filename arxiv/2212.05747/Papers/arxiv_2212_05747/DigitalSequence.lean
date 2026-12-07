module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Pillichshammer, "Optimal periodic
   $L_2$-discrepancy and diaphony bounds for higher order digital sequences",
   arXiv:2212.05747 (v1), https://arxiv.org/abs/2212.05747. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05747.WalshKernel
public import PaperLib.NumberTheory.Discrepancy.Basic
public import PaperLib.NumberTheory.Discrepancy.FourierRKHS
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.PolynomialLattice
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Digital Nets, Higher-Order Digital Sequences, and Interlaced Sobol' Sequences

This module formalizes binary digital nets and digital sequences over $\mathbb{Z}_2$, their dual
nets and Walsh character property, Dick's order-$\alpha$ digital $(t, m, d)$-net and
$(t, d)$-sequence properties with order reduction, digit interlacing of generating matrices, and
the explicit Niederreiter / Sobol' higher-order construction.

## Main declarations

- `Papers.arxiv_2212_05747.DigitalNet`, `digitalNetPoint`, `inDualNet`,
  `sum_walshMulti_digitalNetPoint`: binary digital nets, dual nets, and Walsh character
  orthogonality.
- `DigitalSeqMatrix`, `DigitalSeqMatrix.truncNet`, `digitalSeqPoint`,
  `digitalSeqPoint_exists_digits_zero`: infinite digital sequence generating matrices with
  eventually-zero columns and dyadic rational sequence points in $[0, 1)^d$.
- `rowWeight`, `dickWeight_sum_two_pow_eq_rowWeight`, `IsOrderAlphaDigitalNet`,
  `IsOrderAlphaDigitalSeq`, `IsOrderAlphaDigitalNet.of_le`, `IsOrderAlphaDigitalSeq.of_le`:
  order-$\alpha$ linear-independence quality parameters and Dick's order-reduction bound.
- `interlaceSeqMatrix`, `digitalSeqPoint_interlaceSeqMatrix`, `interlaceSeqMatrix_isOrderAlpha`:
  coordinate digit interlacing of generating matrices and the order-$\alpha$ quality proposition.
- `IsPrimitivePoly`, `exists_primitivePoly_natDegree`, `sobolPoly`, `IsSobolPrimitiveTuple`,
  `niederreiterEntry`, `niederreiterSeq`, `niederreiterSeq_isOrderOne`, `interlacedSobolSeq`,
  `interlacedSobolSeq_isOrderAlpha`, `interlace_niederreiter_entry_eq_zero`: primitive polynomial
  enumeration, Niederreiter's $(t, s)$-sequence construction, and the interlaced Sobol' sequence.

## Source correspondence

- `main.tex` (`arXiv:2212.05747v1`, Section 2 and Section 3):
  - Remark 4 (`main.tex:187–189`): `DigitalNet`, `digitalNetPoint`, `DigitalSeqMatrix`,
    `digitalSeqPoint`.
  - Eq. (8) (`main.tex:324–330`): `inDualNet`, `sum_walshMulti_digitalNetPoint`.
  - Definition 5 (`main.tex:214–221`), Definition 6 (`main.tex:223–225`): `rowWeight`,
    `IsOrderAlphaDigitalNet`, `IsOrderAlphaDigitalSeq`.
  - Eq. (5) (`main.tex:230–231`): `IsOrderAlphaDigitalNet.of_le`, `IsOrderAlphaDigitalSeq.of_le`.
  - Eq. (4) (`main.tex:201–203`): `IsPrimitivePoly`, `sobolPoly`, `IsSobolPrimitiveTuple`,
    `niederreiterEntry`, `niederreiterSeq`, `niederreiterSeq_isOrderOne`.
  - Proposition 8 (`main.tex:266–268`), Eq. (6) (`main.tex:276–278`): `interlaceSeqMatrix`,
    `interlaceSeqMatrix_isOrderAlpha`, `interlacedSobolSeq`, `interlace_niederreiter_entry_eq_zero`,
    `interlacedSobolSeq_isOrderAlpha`.

-/

public section

open scoped BigOperators Matrix Polynomial
open MeasureTheory Set Polynomial

namespace Papers.arxiv_2212_05747

/-! ### 1. Digital Nets, Dual Nets, Character Property, and Digital Sequences -/

/-- A binary digital net over $\mathbb{Z}_2$ given by `d` generating matrices of size `p × m`. -/
abbrev DigitalNet (p m d : ℕ) := Fin d → Matrix (Fin p) (Fin m) (ZMod 2)

/-- The `n`-th point `digitalNetPoint C n ∈ [0, 1)^d` of a digital net `C : DigitalNet p m d`,
formed from the binary expansion of `n` truncated to its lowest `m` digits. -/
noncomputable def digitalNetPoint {p m d : ℕ} (C : DigitalNet p m d) (n : ℕ) : Fin d → ℝ :=
  fun j ↦ ∑ r : Fin p,
    (((C j *ᵥ fun c : Fin m ↦ (QMC.digit 2 n c.1 : ZMod 2)) r).val : ℝ) / (2 : ℝ) ^ (r.1 + 1)

lemma digitalNetPoint_def {p m d : ℕ} (C : DigitalNet p m d) (n : ℕ) (j : Fin d) :
    digitalNetPoint C n j = ∑ r : Fin p,
      (((C j *ᵥ fun c : Fin m ↦ (QMC.digit 2 n c.1 : ZMod 2)) r).val : ℝ) /
        (2 : ℝ) ^ (r.1 + 1) := by rfl

@[simp, grind =] lemma digitalNetPoint_zero {p m d : ℕ} (C : DigitalNet p m d) :
    digitalNetPoint C 0 = 0 := by
  ext j; rw [digitalNetPoint_def]; simp_rw [QMC.digit_zero, Nat.cast_zero]
  change ∑ r : Fin p, ((C j *ᵥ 0) r).val / (2 : ℝ) ^ (r.1 + 1) = 0; simp

private lemma digitalNetPoint_eq_range_sum {p m d : ℕ} (C : DigitalNet p m d) (n : ℕ)
    (j : Fin d) : digitalNetPoint C n j = ∑ r ∈ Finset.range p,
      ((if h : r < p then ((C j *ᵥ fun c : Fin m ↦ (QMC.digit 2 n c.1 : ZMod 2)) ⟨r, h⟩).val
        else 0 : ℕ) : ℝ) / (2 : ℝ) ^ (r + 1) := by
  rw [digitalNetPoint_def, ← Fin.sum_univ_eq_sum_range (fun r ↦
    ((if h : r < p then ((C j *ᵥ fun c : Fin m ↦ (QMC.digit 2 n c.1 : ZMod 2)) ⟨r, h⟩).val
      else 0 : ℕ) : ℝ) / (2 : ℝ) ^ (r + 1))]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [r.2]

/-- Every point of a binary digital net lies in the half-open unit cube `[0, 1)^d`. -/
theorem digitalNetPoint_mem_unitCube {p m d : ℕ} (C : DigitalNet p m d) (n : ℕ) :
    digitalNetPoint C n ∈ unitCube d := by
  rw [mem_unitCube]; intro j; rw [digitalNetPoint_eq_range_sum]
  exact QMC.sum_b_adic_mem_Ico (b := 2) (M := p) (by norm_num) _ fun r hr ↦ by
    simp only [hr, ↓reduceDIte]; exact ZMod.val_lt _

/-- Exact binary fractional digits of `digitalNetPoint C n j`. -/
theorem realDigit_digitalNetPoint {p m d : ℕ} (C : DigitalNet p m d) (n : ℕ) (j : Fin d)
    (a : ℕ) : QMC.realDigit 2 (digitalNetPoint C n j) a = if h : a < p then
      ((C j *ᵥ fun c : Fin m ↦ (QMC.digit 2 n c.1 : ZMod 2)) ⟨a, h⟩).val else 0 := by
  rw [digitalNetPoint_eq_range_sum]
  exact QMC.realDigit_sum_b_adic (b := 2) (M := p) (by norm_num) _
    (fun r hr ↦ by simp only [hr, ↓reduceDIte]; exact ZMod.val_lt _)
    (fun r hr ↦ by simp [Nat.not_lt_of_ge hr]) a

lemma realDigit_digitalNetPoint_lt {p m d : ℕ} (C : DigitalNet p m d) (n : ℕ) (j : Fin d)
    {a : ℕ} (ha : a < p) : QMC.realDigit 2 (digitalNetPoint C n j) a =
      ((C j *ᵥ fun c : Fin m ↦ (QMC.digit 2 n c.1 : ZMod 2)) ⟨a, ha⟩).val := by
  rw [realDigit_digitalNetPoint]; split_ifs; rfl

lemma realDigit_digitalNetPoint_of_le {p m d : ℕ} (C : DigitalNet p m d) (n : ℕ) (j : Fin d)
    {a : ℕ} (ha : p ≤ a) : QMC.realDigit 2 (digitalNetPoint C n j) a = 0 := by
  rw [realDigit_digitalNetPoint]; split_ifs <;> [omega; rfl]

/-- Membership in the dual net $\mathcal{D}$ of a digital net `C`:
$\sum_{j=1}^d C_j^\top \vec{k}_j = \vec{0}$ over $\mathbb{Z}_2$. -/
def inDualNet {p m d : ℕ} (C : DigitalNet p m d) (k : Fin d → ℕ) : Prop :=
  ∑ j : Fin d, (C j)ᵀ *ᵥ (fun r : Fin p ↦ (QMC.digit 2 (k j) r.1 : ZMod 2)) = 0

lemma inDualNet_def {p m d : ℕ} (C : DigitalNet p m d) (k : Fin d → ℕ) : inDualNet C k ↔
    ∑ j : Fin d, (C j)ᵀ *ᵥ (fun r : Fin p ↦ (QMC.digit 2 (k j) r.1 : ZMod 2)) = 0 := by rfl

/-- Decidability of dual-net membership `inDualNet C k`. -/
scoped instance instDecidableInDualNet {p m d : ℕ} (C : DigitalNet p m d) (k : Fin d → ℕ) :
    Decidable (inDualNet C k) := decidable_of_iff _ (inDualNet_def C k).symm

@[simp] lemma zero_inDualNet {p m d : ℕ} (C : DigitalNet p m d) : inDualNet C 0 := by
  simp only [inDualNet_def, Pi.zero_apply, QMC.digit_zero, Nat.cast_zero]
  change ∑ j : Fin d, (C j)ᵀ *ᵥ 0 = 0; simp

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  rcases (by have := ZMod.val_lt z; omega : z.val = 0 ∨ z.val = 1) with h | h
  · exact Or.inl ((ZMod.val_eq_zero z).1 h)
  · exact Or.inr (ZMod.val_injective 2 (by rw [ZMod.val_one]; exact h))

private lemma walshMulti_digitalNetPoint_eq {p m d : ℕ} (C : DigitalNet p m d) (k : Fin d → ℕ)
    (n : ℕ) : QMC.walshMulti 2 k (digitalNetPoint C n) = (-1 : ℂ) ^ (dotProduct
      (∑ j : Fin d, (C j)ᵀ *ᵥ (fun r : Fin p ↦ (QMC.digit 2 (k j) r.1 : ZMod 2)))
      (fun c : Fin m ↦ (QMC.digit 2 n c.1 : ZMod 2))).val := by
  let v : Fin m → ZMod 2 := fun c ↦ (QMC.digit 2 n c.1 : ZMod 2)
  have hcoord : ∀ j : Fin d, QMC.walsh 2 (k j) (digitalNetPoint C n j) =
      QMC.walshRoot 2 ^ (∑ r : Fin p, QMC.digit 2 (k j) r.1 * ((C j *ᵥ v) r).val) := fun j ↦ by
    rw [QMC.walsh_eq_pow_sum (by norm_num : 1 < 2) (le_max_left (QMC.digitLen 2 (k j)) p)]
    congr 1; rw [← Finset.sum_subset (Finset.range_mono (le_max_right (QMC.digitLen 2 (k j)) p))
      fun r _ hr ↦ by rw [Finset.mem_range, not_lt] at hr
                      rw [realDigit_digitalNetPoint_of_le C n j hr, mul_zero],
      ← Fin.sum_univ_eq_sum_range fun r ↦ QMC.digit 2 (k j) r *
        QMC.realDigit 2 (digitalNetPoint C n j) r]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [realDigit_digitalNetPoint_lt C n j r.2]
  rw [QMC.walshMulti_def, Finset.prod_congr rfl fun j _ ↦ hcoord j, Finset.prod_pow_eq_pow_sum,
    ← QMC.walshRoot_pow_mod (by norm_num : 0 < 2), QMC.walshRoot_def,
    show 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I by push_cast; ring,
    Complex.exp_pi_mul_I, ← ZMod.val_natCast (n := 2)]
  congr 2; push_cast; simp_rw [ZMod.natCast_zmod_val]
  have hdot : ∀ j : Fin d, ∑ r : Fin p, (QMC.digit 2 (k j) r.1 : ZMod 2) * (C j *ᵥ v) r =
      dotProduct ((C j)ᵀ *ᵥ (fun r : Fin p ↦ (QMC.digit 2 (k j) r.1 : ZMod 2))) v := fun j ↦ by
    change dotProduct _ (C j *ᵥ v) = _; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp_rw [hdot, dotProduct, Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm

private lemma sum_neg_one_dotProduct {m : ℕ} (w : Fin m → ZMod 2) :
    ∑ n ∈ Finset.range (2 ^ m),
      (-1 : ℂ) ^ (dotProduct w (fun c : Fin m ↦ (QMC.digit 2 n c.1 : ZMod 2))).val =
        if w = 0 then ((2 ^ m : ℕ) : ℂ) else 0 := by
  let toN : (Fin m → ZMod 2) → ℕ := fun v ↦ ∑ c : Fin m, (v c).val * 2 ^ c.1
  have hsum_cast : ∀ v : Fin m → ZMod 2, toN v =
      ∑ i ∈ Finset.range m, (if h : i < m then (v ⟨i, h⟩).val else 0) * 2 ^ i := fun v ↦ by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (if h : i < m then (v ⟨i, h⟩).val else 0) * 2 ^ i)]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [c.2]
  have hbij : ∑ n ∈ Finset.range (2 ^ m),
        (-1 : ℂ) ^ (dotProduct w (fun c : Fin m ↦ (QMC.digit 2 n c.1 : ZMod 2))).val =
      ∑ v : Fin m → ZMod 2, (-1 : ℂ) ^ (dotProduct w v).val :=
    Finset.sum_nbij' (fun n c ↦ (QMC.digit 2 n c.1 : ZMod 2)) toN (fun _ _ ↦ Finset.mem_univ _)
      (fun v _ ↦ Finset.mem_range.2 (hsum_cast v ▸ QMC.sum_lt_pow_of_digits_lt (by norm_num)
        fun i hi ↦ by simp only [hi, ↓reduceDIte]; exact ZMod.val_lt _))
      (fun n hn ↦ by
        rw [show toN (fun c ↦ (QMC.digit 2 n c.1 : ZMod 2)) =
            ∑ i ∈ Finset.range m, QMC.digit 2 n i * 2 ^ i from by
          rw [← Fin.sum_univ_eq_sum_range (fun i ↦ QMC.digit 2 n i * 2 ^ i)]
          exact Finset.sum_congr rfl fun x _ ↦ by
            rw [ZMod.val_natCast_of_lt (QMC.digit_lt (by norm_num : 0 < 2) n x.1)]]
        exact QMC.sum_digit_mul_pow (by norm_num : 1 < 2) (Finset.mem_range.1 hn))
      (fun v _ ↦ by
        ext c; have hdig := QMC.digit_sum_mul_pow (b := 2) (by norm_num) (m := m)
          (g := fun i ↦ if h : i < m then (v ⟨i, h⟩).val else 0)
          (fun i hi ↦ by simp only [hi, ↓reduceDIte]; exact ZMod.val_lt _) c.2
        rw [← hsum_cast] at hdig; simp [hdig, c.2]) (fun _ _ ↦ rfl)
  rw [hbij]; by_cases hw : w = 0
  · subst hw; simp [Finset.card_univ, ZMod.card, Fintype.card_fin]
  · simp only [hw, ↓reduceIte]
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin m, w c₀ ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
    let flip : (Fin m → ZMod 2) → (Fin m → ZMod 2) := fun v ↦ Function.update v c₀ (v c₀ + 1)
    have hflip_inv : Function.Involutive flip := fun v ↦ by
      ext c; by_cases hc : c = c₀
      · subst hc; simp [flip, add_assoc, (by decide : (1 : ZMod 2) + 1 = 0)]
      · simp [flip, hc]
    have hflip_dot : ∀ v, dotProduct w (flip v) = dotProduct w v + 1 := fun v ↦ by
      simp only [dotProduct, flip]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀), Function.update_self,
        (zmod2_eq_zero_or_one (w c₀)).resolve_left hc₀, one_mul,
        Finset.sum_congr rfl fun c hc ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]]
      ring
    have hsum_neg : ∑ v : Fin m → ZMod 2, (-1 : ℂ) ^ (dotProduct w (flip v)).val =
        - ∑ v : Fin m → ZMod 2, (-1 : ℂ) ^ (dotProduct w v).val := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [hflip_dot v]
      rcases zmod2_eq_zero_or_one (dotProduct w v) with h | h
      · rw [h, zero_add]; norm_num [ZMod.val_zero, ZMod.val_one]
      · rw [h, show (1 : ZMod 2) + 1 = 0 by decide]; norm_num [ZMod.val_zero, ZMod.val_one]
    rw [← Fintype.sum_equiv hflip_inv.toPerm _ _ fun v ↦
      congrArg (fun u ↦ (-1 : ℂ) ^ (dotProduct w u).val) (hflip_inv v).symm] at hsum_neg
    exact (mul_eq_zero.1 (by linear_combination hsum_neg :
      (2 : ℂ) * ∑ v : Fin m → ZMod 2, (-1 : ℂ) ^ (dotProduct w v).val = 0)).resolve_left two_ne_zero

/-- Character property of binary digital nets (dual case). -/
theorem sum_walshMulti_digitalNetPoint_of_mem {p m d : ℕ} (C : DigitalNet p m d)
    {k : Fin d → ℕ} (hk : inDualNet C k) :
    ∑ n ∈ Finset.range (2 ^ m), QMC.walshMulti 2 k (digitalNetPoint C n) = ((2 ^ m : ℕ) : ℂ) := by
  simp_rw [walshMulti_digitalNetPoint_eq]
  rw [sum_neg_one_dotProduct, ite_eq_left_iff.2 fun hn ↦ absurd ((inDualNet_def C k).1 hk) hn]

/-- Character property of binary digital nets (non-dual case). -/
theorem sum_walshMulti_digitalNetPoint_of_not_mem {p m d : ℕ} (C : DigitalNet p m d)
    {k : Fin d → ℕ} (hk : ¬ inDualNet C k) :
    ∑ n ∈ Finset.range (2 ^ m), QMC.walshMulti 2 k (digitalNetPoint C n) = 0 := by
  simp_rw [walshMulti_digitalNetPoint_eq]
  rw [sum_neg_one_dotProduct, ite_eq_right_iff.2 fun h ↦ absurd ((inDualNet_def C k).2 h) hk]

/-- Character property of binary digital nets: the normalized sum of `QMC.walshMulti 2 k` over
`digitalNetPoint C n` (`0 ≤ n < 2^m`) is `1` if `k ∈ inDualNet C` and `0` otherwise. -/
theorem sum_walshMulti_digitalNetPoint {p m d : ℕ} (C : DigitalNet p m d) (k : Fin d → ℕ) :
    (1 / ((2 : ℝ) ^ m : ℂ)) *
        ∑ n ∈ Finset.range (2 ^ m), QMC.walshMulti 2 k (digitalNetPoint C n) =
      if inDualNet C k then 1 else 0 := by
  have h2m : ((2 : ℝ) ^ m : ℂ) ≠ 0 := by simp
  by_cases hk : inDualNet C k
  · rw [sum_walshMulti_digitalNetPoint_of_mem C hk, ite_eq_left_iff.2 fun hn ↦ absurd hk hn]
    push_cast; field_simp
  · rw [sum_walshMulti_digitalNetPoint_of_not_mem C hk, ite_eq_right_iff.2 fun h ↦ absurd h hk,
      mul_zero]

/-- Generating matrices `C_1, ..., C_d ∈ ZMod 2 ^ (ℕ × ℕ)` of a digital sequence over
`ZMod 2`, with each column becoming eventually zero. -/
@[ext] structure DigitalSeqMatrix (d : ℕ) where
  /-- Matrix entry `C_j(r, c)` for coordinate `j`, row `r`, and column `c`. -/
  entry : Fin d → ℕ → ℕ → ZMod 2
  /-- Every column `l` of each generating matrix `j` vanishes from some row `K` onward. -/
  col_finite : ∀ (j : Fin d) (l : ℕ), ∃ K : ℕ, ∀ k ≥ K, entry j k l = 0

/-- Left upper `p × m` truncation of a digital sequence generating matrix family. -/
def DigitalSeqMatrix.truncNet {d : ℕ} (C : DigitalSeqMatrix d) (p m : ℕ) : DigitalNet p m d :=
  fun j r c ↦ C.entry j r.1 c.1

lemma DigitalSeqMatrix.truncNet_def {d : ℕ} (C : DigitalSeqMatrix d) (p m : ℕ) :
    C.truncNet p m = fun j r c ↦ C.entry j r.1 c.1 := by rfl

@[simp, grind =] lemma DigitalSeqMatrix.truncNet_apply {d : ℕ} (C : DigitalSeqMatrix d) (p m : ℕ)
    (j : Fin d) (r : Fin p) (c : Fin m) : C.truncNet p m j r c = C.entry j r.1 c.1 := by rfl

/-- The `n`-th point of a digital sequence over `ZMod 2` generated by `C : DigitalSeqMatrix d`. -/
noncomputable def digitalSeqPoint {d : ℕ} (C : DigitalSeqMatrix d) (n : ℕ) : Fin d → ℝ :=
  fun j ↦ ∑' r : ℕ, (((∑ c ∈ Finset.range (QMC.digitLen 2 n),
    C.entry j r c * (QMC.digit 2 n c : ZMod 2)).val : ℝ) / (2 : ℝ) ^ (r + 1))

lemma digitalSeqPoint_def {d : ℕ} (C : DigitalSeqMatrix d) (n : ℕ) (j : Fin d) :
    digitalSeqPoint C n j = ∑' r : ℕ, (((∑ c ∈ Finset.range (QMC.digitLen 2 n),
      C.entry j r c * (QMC.digit 2 n c : ZMod 2)).val : ℝ) / (2 : ℝ) ^ (r + 1)) := by rfl

@[simp, grind =] lemma digitalSeqPoint_zero {d : ℕ} (C : DigitalSeqMatrix d) :
    digitalSeqPoint C 0 = 0 := by ext j; simp [digitalSeqPoint]

/-- Every coordinate of `digitalSeqPoint C n` has a finite row cutoff beyond which all matrix
entries in the active columns vanish. -/
lemma exists_digitalSeqPoint_cutoff {d : ℕ} (C : DigitalSeqMatrix d) (n : ℕ) (j : Fin d) :
    ∃ M : ℕ, ∀ r ≥ M, ∀ c ∈ Finset.range (QMC.digitLen 2 n), C.entry j r c = 0 := by
  choose K hK using fun c : ℕ ↦ C.col_finite j c
  exact ⟨(Finset.range (QMC.digitLen 2 n)).sup K,
    fun r hr c hc ↦ hK c r ((Finset.le_sup hc).trans hr)⟩

/-- Truncating `digitalSeqPoint C n j` to a finite sum once the row digits vanish from `M`
onward. -/
theorem digitalSeqPoint_eq_finite_sum {d : ℕ} (C : DigitalSeqMatrix d) (n : ℕ) (j : Fin d) {M : ℕ}
    (hM : ∀ r ≥ M,
      ∑ c ∈ Finset.range (QMC.digitLen 2 n), C.entry j r c * (QMC.digit 2 n c : ZMod 2) = 0) :
    digitalSeqPoint C n j = ∑ r ∈ Finset.range M,
      (((∑ c ∈ Finset.range (QMC.digitLen 2 n),
        C.entry j r c * (QMC.digit 2 n c : ZMod 2)).val : ℝ) / (2 : ℝ) ^ (r + 1)) := by
  rw [digitalSeqPoint_def C n j]
  exact tsum_eq_sum fun r hr ↦ by rw [Finset.mem_range, not_lt] at hr; simp [hM r hr]

/-- Every point of a digital sequence lies in `[0, 1)^d`. -/
theorem digitalSeqPoint_mem_unitCube {d : ℕ} (C : DigitalSeqMatrix d) (n : ℕ) :
    digitalSeqPoint C n ∈ unitCube d := by
  rw [mem_unitCube]; intro j; obtain ⟨M, hM⟩ := exists_digitalSeqPoint_cutoff C n j
  rw [digitalSeqPoint_eq_finite_sum C n j fun r hr ↦
    Finset.sum_eq_zero fun c hc ↦ by rw [hM r hr c hc, zero_mul]]
  exact QMC.sum_b_adic_mem_Ico (b := 2) (M := M) (by norm_num) _ fun r _ ↦ ZMod.val_lt _

/-- Exact binary fractional digits of `digitalSeqPoint C n j`. -/
theorem realDigit_digitalSeqPoint {d : ℕ} (C : DigitalSeqMatrix d) (n : ℕ) (j : Fin d) (a : ℕ) :
    QMC.realDigit 2 (digitalSeqPoint C n j) a =
      (∑ c ∈ Finset.range (QMC.digitLen 2 n), C.entry j a c * (QMC.digit 2 n c : ZMod 2)).val := by
  obtain ⟨M₀, hM₀⟩ := exists_digitalSeqPoint_cutoff C n j
  have hMsum : ∀ r ≥ max M₀ (a + 1),
      ∑ c ∈ Finset.range (QMC.digitLen 2 n), C.entry j r c * (QMC.digit 2 n c : ZMod 2) = 0 :=
    fun r hr ↦ Finset.sum_eq_zero fun c hc ↦ by
      rw [hM₀ r ((le_max_left M₀ (a + 1)).trans hr) c hc, zero_mul]
  rw [digitalSeqPoint_eq_finite_sum C n j hMsum]
  exact QMC.realDigit_sum_b_adic (b := 2) (M := max M₀ (a + 1)) (by norm_num) _
    (fun r _ ↦ ZMod.val_lt _) (fun r hr ↦ by simp [hMsum r hr]) a

/-- Every coordinate of `digitalSeqPoint C n` is a dyadic rational (has finitely many nonzero
binary digits, uniformly across coordinates). -/
theorem digitalSeqPoint_exists_digits_zero {d : ℕ} (C : DigitalSeqMatrix d) (n : ℕ) :
    ∃ M : ℕ, ∀ (j : Fin d) (a : ℕ), M ≤ a → QMC.realDigit 2 (digitalSeqPoint C n j) a = 0 := by
  choose K hK using fun j : Fin d ↦ exists_digitalSeqPoint_cutoff C n j
  refine ⟨Finset.univ.sup K, fun j a ha ↦ ?_⟩
  rw [realDigit_digitalSeqPoint, Finset.sum_eq_zero fun c hc ↦ by
    rw [hK j a ((Finset.le_sup (Finset.mem_univ j)).trans ha) c hc, zero_mul], ZMod.val_zero]

/-! ### 2. Order-α Digital Nets, Sequences, and Order Reduction -/

/-- The order-$\alpha$ row weight of a subset `S ⊆ Fin p`: the sum of the `min α S.card` largest
1-indexed row positions `(r.1 + 1)` in `S`. -/
def rowWeight (α : ℕ) {p : ℕ} (S : Finset (Fin p)) : ℕ :=
  (((S.image Fin.val).sort (· ≥ ·)).take α).sum + min α S.card

lemma rowWeight_def (α : ℕ) {p : ℕ} (S : Finset (Fin p)) :
    rowWeight α S = (((S.image Fin.val).sort (· ≥ ·)).take α).sum + min α S.card := by rfl

@[simp, grind =] lemma rowWeight_zero {p : ℕ} (S : Finset (Fin p)) : rowWeight 0 S = 0 := by
  simp [rowWeight]
@[simp, grind =] lemma rowWeight_empty (α p : ℕ) : rowWeight α (∅ : Finset (Fin p)) = 0 := by
  simp [rowWeight]

@[simp, grind =] lemma rowWeight_singleton (α : ℕ) {p : ℕ} (r : Fin p) :
    rowWeight α ({r} : Finset (Fin p)) = if α = 0 then 0 else r.1 + 1 := by
  by_cases hα : α = 0; · subst hα; simp
  · obtain ⟨α', rfl⟩ : ∃ α', α = α' + 1 := ⟨α - 1, by omega⟩
    have himg : (({r} : Finset (Fin p)).image Fin.val) = {r.1} := by simp
    simp [rowWeight, himg, Finset.sort_singleton]

private lemma rowWeight_eq_sum_map_succ (α : ℕ) {p : ℕ} (S : Finset (Fin p)) :
    rowWeight α S = ((((S.image Fin.val).sort (· ≥ ·)).map (· + 1)).take α).sum := by
  have hlen : ((S.image Fin.val).sort (· ≥ ·)).length = S.card := by
    rw [Finset.length_sort, Finset.card_image_of_injective S Fin.val_injective]
  have hms : ∀ l : List ℕ, (l.map (· + 1)).sum = l.sum + l.length := fun l ↦ by
    induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
  rw [rowWeight_def, ← List.map_take, hms, List.length_take, hlen]

private lemma take_sum_le_of_pairwise_gt : ∀ {l₂ l₁ : List ℕ} (α : ℕ),
    l₁.Pairwise (· > ·) → l₂.Pairwise (· > ·) → (∀ x ∈ l₁, x ∈ l₂) →
      (l₁.take α).sum ≤ (l₂.take α).sum
  | _, [], _, _, _, _ => by simp
  | [], a :: _, _, _, _, hsub => absurd (hsub a (by simp)) (by simp)
  | _ :: _, _ :: _, 0, _, _, _ => by simp
  | b :: l₂', a :: l₁', α + 1, h₁, h₂, hsub => by
    simp only [List.take_succ_cons, List.sum_cons]
    rcases List.mem_cons.1 (hsub a (by simp)) with rfl | ha_tail
    · refine Nat.add_le_add_left (take_sum_le_of_pairwise_gt α (List.Pairwise.of_cons h₁)
        (List.Pairwise.of_cons h₂) fun x hx ↦ (List.mem_cons.1
          (hsub x (List.mem_cons_of_mem a hx))).resolve_left fun hxa ↦ by
          have := List.rel_of_pairwise_cons h₁ hx; omega) a
    · refine Nat.add_le_add (List.rel_of_pairwise_cons h₂ ha_tail).le (take_sum_le_of_pairwise_gt
        α (List.Pairwise.of_cons h₁) (List.Pairwise.of_cons h₂) fun x hx ↦ (List.mem_cons.1
          (hsub x (List.mem_cons_of_mem a hx))).resolve_left fun hxb ↦ by
          have := List.rel_of_pairwise_cons h₁ hx; have := List.rel_of_pairwise_cons h₂ ha_tail
          omega)

private lemma pairwise_gt_map_succ {p : ℕ} (S : Finset (Fin p)) :
    (((S.image Fin.val).sort (· ≥ ·)).map (· + 1)).Pairwise (· > ·) := by
  have hgt : ∀ {L : List ℕ}, L.Pairwise (· ≥ ·) → L.Nodup → L.Pairwise (· > ·) := fun {L} hpw hnd ↦
    by induction L with | nil => exact List.Pairwise.nil | cons _ _ ih =>
      simp only [List.pairwise_cons, List.nodup_cons] at hpw hnd ⊢
      exact ⟨fun x hx ↦ lt_of_le_of_ne (hpw.1 x hx) fun h ↦ hnd.1 (h ▸ hx), ih hpw.2 hnd.2⟩
  exact List.pairwise_map.2
    ((hgt (Finset.pairwise_sort _ _) (Finset.sort_nodup _ _)).imp fun {a b} h ↦ by omega)

/-- Monotonicity of `rowWeight` under subset inclusion. -/
theorem rowWeight_subset (α : ℕ) {p : ℕ} {S₁ S₂ : Finset (Fin p)} (h : S₁ ⊆ S₂) :
    rowWeight α S₁ ≤ rowWeight α S₂ := by
  rw [rowWeight_eq_sum_map_succ, rowWeight_eq_sum_map_succ]
  refine take_sum_le_of_pairwise_gt α (pairwise_gt_map_succ S₁) (pairwise_gt_map_succ S₂)
    fun x hx ↦ ?_
  rcases List.mem_map.1 hx with ⟨y, hy, rfl⟩; rw [Finset.mem_sort] at hy
  rcases Finset.mem_image.1 hy with ⟨r, hr, rfl⟩
  exact List.mem_map_of_mem ((Finset.mem_sort (· ≥ ·)).2 (Finset.mem_image_of_mem _ (h hr)))

/-- Exact bridge between Dick's higher-order weight `QMC.dickWeight 2 α` on `∑ r ∈ S, 2 ^ r.1`
and `rowWeight α S`. -/
theorem dickWeight_sum_two_pow_eq_rowWeight (α : ℕ) {p : ℕ} (S : Finset (Fin p)) :
    QMC.dickWeight 2 α (∑ r ∈ S, 2 ^ r.1) = rowWeight α S := by
  rw [QMC.dickWeight_eq_sum_top_nonzeroDigitPositions (by norm_num : 1 < 2), rowWeight_def]
  have hnz : QMC.nonzeroDigitPositions 2 (∑ r ∈ S, 2 ^ r.1) = S.image Fin.val := by
    let g : ℕ → ℕ := fun i ↦ if i ∈ S.image Fin.val then 1 else 0
    have hg : ∀ i < p, g i < 2 := fun i _ ↦ by dsimp only [g]; split_ifs <;> omega
    have hsum_eq : ∑ r ∈ S, 2 ^ r.1 = ∑ i ∈ Finset.range p, g i * 2 ^ i := by
      have hinj : (∑ r ∈ S, 2 ^ r.1) = ∑ i ∈ S.image Fin.val, 2 ^ i :=
        (Finset.sum_image fun a _ b _ h ↦ Fin.val_injective h).symm
      have hfilt : (Finset.range p).filter (fun i ↦ i ∈ S.image Fin.val) = S.image Fin.val := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image,
          and_iff_right_iff_imp]; rintro ⟨r, _, rfl⟩; exact r.2
      rw [hinj, ← hfilt, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [g]; split_ifs <;> simp
    have hlt : ∑ r ∈ S, 2 ^ r.1 < 2 ^ p := hsum_eq ▸ QMC.sum_lt_pow_of_digits_lt (by norm_num) hg
    ext i; rw [QMC.mem_nonzeroDigitPositions (by norm_num : 1 < 2)]
    by_cases hi : i < p
    · rw [hsum_eq, QMC.digit_sum_mul_pow (by norm_num) hg hi]; simp [g]
    · have h0 := QMC.digit_eq_zero_of_lt
        (hlt.trans_le (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (not_lt.1 hi)))
      have hnot : i ∉ S.image Fin.val := by
        simp only [Finset.mem_image, not_exists, not_and]; rintro r _ rfl; exact hi r.2
      simp [h0, hnot]
  rw [hnz, Finset.card_image_of_injective S Fin.val_injective]

private lemma rowWeight_one_eq_max_succ {p : ℕ} {S : Finset (Fin p)} (hS : S.Nonempty) :
    rowWeight 1 S = (S.max' hS).1 + 1 := by
  set m := S.max' hS; rw [rowWeight_def, min_eq_left (Nat.succ_le_of_lt hS.card_pos)]
  cases hs : (S.image Fin.val).sort (· ≥ ·) with
  | nil =>
    have hlen := congr_arg List.length hs
    rw [Finset.length_sort, Finset.card_image_of_injective S Fin.val_injective] at hlen
    exact absurd hlen (Nat.ne_of_gt hS.card_pos)
  | cons a _ =>
    have ha_mem : a ∈ S.image Fin.val := (Finset.mem_sort (· ≥ ·)).1 (by rw [hs]; simp)
    have hm_mem : m.1 ∈ (S.image Fin.val).sort (· ≥ ·) :=
      (Finset.mem_sort (· ≥ ·)).2 (Finset.mem_image_of_mem _ (Finset.max'_mem S hS))
    rw [hs, List.mem_cons] at hm_mem
    have ha_ge : a ≥ m.1 := hm_mem.elim (fun h ↦ h ▸ le_rfl)
      (List.rel_of_pairwise_cons (hs ▸ Finset.pairwise_sort (S.image Fin.val) (· ≥ ·)))
    have hm_ge : m.1 ≥ a := by
      rcases Finset.mem_image.1 ha_mem with ⟨y, hy, rfl⟩; exact Finset.le_max' S y hy
    simp [le_antisymm hm_ge ha_ge]

private lemma mul_rowWeight_le_rowWeight_mul {p : ℕ} (S : Finset (Fin p))
    {α' α : ℕ} (hα'α : α' ≤ α) : α' * rowWeight α S ≤ α * rowWeight α' S := by
  rw [rowWeight_eq_sum_map_succ, rowWeight_eq_sum_map_succ]
  set M := ((S.image Fin.val).sort (· ≥ ·)).map (· + 1)
  have hM_pw : M.Pairwise (· ≥ ·) := List.pairwise_map.2
    ((Finset.pairwise_sort (S.image Fin.val) (· ≥ ·)).imp fun {a b} h ↦ by omega)
  by_cases hlen : M.length ≤ α'
  · rw [List.take_of_length_le (hlen.trans hα'α), List.take_of_length_le hlen]
    exact Nat.mul_le_mul_right _ hα'α
  · push Not at hlen
    have hsplit : M.take α = M.take α' ++ (M.drop α').take (α - α') := by
      have h := List.take_add (l := M) (i := α') (j := α - α'); rwa [Nat.add_sub_of_le hα'α] at h
    set P := M.take α'; set Q := (M.drop α').take (α - α')
    have hP_len : P.length = α' := List.length_take_of_le hlen.le
    have hrel := (List.pairwise_append.1 ((List.take_append_drop α' M) ▸ hM_pw)).2.2
    have hq_mul : ∀ q ∈ Q, α' * q ≤ P.sum := fun q hq ↦ by
      have h1 : ∀ l : List ℕ, (∀ p ∈ l, q ≤ p) → l.length * q ≤ l.sum := fun l hl ↦ by
        induction l with | nil => simp | cons x xs ih =>
          simp only [List.length_cons, List.sum_cons, Nat.succ_mul]
          linarith [ih fun p hp ↦ hl p (by simp [hp]), hl x (by simp)]
      exact hP_len ▸ h1 P fun p hp ↦ hrel p hp q (List.mem_of_mem_take hq)
    have hQ_sum : α' * Q.sum ≤ (α - α') * P.sum := by
      have h1 : ∀ l : List ℕ, (∀ q ∈ l, α' * q ≤ P.sum) → α' * l.sum ≤ l.length * P.sum :=
        fun l hl ↦ by induction l with | nil => simp | cons q qs ih =>
          simp only [List.sum_cons, List.length_cons, mul_add]
          linarith [hl q (by simp), ih fun q' hq' ↦ hl q' (by simp [hq'])]
      exact (h1 Q hq_mul).trans (Nat.mul_le_mul_right _ (by simp [Q]))
    rw [hsplit, List.sum_append, mul_add]
    calc α' * P.sum + α' * Q.sum ≤ α' * P.sum + (α - α') * P.sum := Nat.add_le_add_left hQ_sum _
      _ = α * P.sum := by rw [← add_mul, Nat.add_sub_of_le hα'α]

/-- Order-$\alpha$ digital $(t, m, d)$-net property over $\mathbb{Z}_2$: any collection of rows
`S j ⊆ Fin p` (`j : Fin d`) with total order-$\alpha$ row weight
`∑ j, rowWeight α (S j) ≤ α * m - t` forms a linearly independent family in `(Fin m → ZMod 2)`. -/
def IsOrderAlphaDigitalNet {p m d : ℕ} (α t : ℕ) (C : DigitalNet p m d) : Prop :=
  1 ≤ α ∧ 1 ≤ m ∧ α * m ≤ p ∧ t ≤ α * m ∧
    ∀ S : Fin d → Finset (Fin p), (∑ j : Fin d, rowWeight α (S j)) ≤ α * m - t →
      LinearIndependent (ZMod 2) fun x : Σ j : Fin d, S j ↦ C x.1 x.2.1

lemma isOrderAlphaDigitalNet_def {p m d : ℕ} (α t : ℕ) (C : DigitalNet p m d) :
    IsOrderAlphaDigitalNet α t C ↔
      1 ≤ α ∧ 1 ≤ m ∧ α * m ≤ p ∧ t ≤ α * m ∧
        ∀ S : Fin d → Finset (Fin p), (∑ j : Fin d, rowWeight α (S j)) ≤ α * m - t →
          LinearIndependent (ZMod 2) fun x : Σ j : Fin d, S j ↦ C x.1 x.2.1 := by rfl

/-- Monotonicity of `IsOrderAlphaDigitalNet` in the quality parameter `t ≤ t' ≤ α * m`. -/
theorem isOrderAlphaDigitalNet_mono {p m d α t t' : ℕ} {C : DigitalNet p m d}
    (hC : IsOrderAlphaDigitalNet α t C) (ht : t ≤ t') (ht' : t' ≤ α * m) :
    IsOrderAlphaDigitalNet α t' C :=
  ⟨hC.1, hC.2.1, hC.2.2.1, ht', fun S hS ↦ hC.2.2.2.2 S (hS.trans (Nat.sub_le_sub_left ht _))⟩

/-- Restriction of a `DigitalNet p m d` to its upper `p' ≤ p` rows. -/
def DigitalNet.restrictRows {p m d : ℕ} (C : DigitalNet p m d) (p' : ℕ) (hp : p' ≤ p) :
    DigitalNet p' m d := fun j r c ↦ C j ⟨r.1, r.2.trans_le hp⟩ c

lemma DigitalNet.restrictRows_def {p m d : ℕ} (C : DigitalNet p m d) (p' : ℕ) (hp : p' ≤ p) :
    C.restrictRows p' hp = fun j r c ↦ C j ⟨r.1, r.2.trans_le hp⟩ c := by rfl

private lemma rowWeight_map_castLE {p p' α : ℕ} (hp : p' ≤ p) (S : Finset (Fin p')) :
    rowWeight α (S.map (Fin.castLEEmb hp)) = rowWeight α S := by
  have himg : (S.map (Fin.castLEEmb hp)).image Fin.val = S.image Fin.val := by
    ext x; simp [Fin.castLEEmb]
  rw [rowWeight_def, rowWeight_def, himg, Finset.card_map]

private lemma linearIndependent_restrictRows {p p' m d : ℕ} {C : DigitalNet p m d} (hp' : p' ≤ p)
    (S : Fin d → Finset (Fin p')) (hli : LinearIndependent (ZMod 2)
      fun x : Σ j : Fin d, (S j).map (Fin.castLEEmb hp') ↦ C x.1 x.2.1) :
    LinearIndependent (ZMod 2) fun x : Σ j : Fin d, S j ↦ C.restrictRows p' hp' x.1 x.2.1 := by
  let f : (Σ j : Fin d, S j) → (Σ j : Fin d, (S j).map (Fin.castLEEmb hp')) :=
    fun x ↦ ⟨x.1, ⟨Fin.castLE hp' x.2.1, Finset.mem_map.2 ⟨x.2.1, x.2.2, rfl⟩⟩⟩
  refine hli.comp f fun ⟨j₁, ⟨r₁, hr₁⟩⟩ ⟨j₂, ⟨r₂, hr₂⟩⟩ hxy ↦ ?_
  have hj : j₁ = j₂ := congr_arg Sigma.fst hxy; subst hj
  have hr : r₁ = r₂ := Fin.ext (by simpa [f] using congr_arg (fun z ↦ z.2.1.1) hxy); subst hr; rfl

/-- Truncating an order-$\alpha$ digital net to `p'` rows (`α * m ≤ p' ≤ p`) preserves the
order-$\alpha$ digital $(t, m, d)$-net property. -/
theorem IsOrderAlphaDigitalNet.restrictRows {p p' m d α t : ℕ} {C : DigitalNet p m d}
    (hC : IsOrderAlphaDigitalNet α t C) (hp' : p' ≤ p) (hp'm : α * m ≤ p') :
    IsOrderAlphaDigitalNet α t (C.restrictRows p' hp') :=
  ⟨hC.1, hC.2.1, hp'm, hC.2.2.2.1, fun S hS ↦ linearIndependent_restrictRows hp' S
    (hC.2.2.2.2 _ (by simpa [rowWeight_map_castLE] using hS))⟩

/-- Helper bound for order reduction: `⌈t * α' / α⌉ ≤ t` for `1 ≤ α' ≤ α`. -/
lemma nat_ceil_mul_div_le {t α' α : ℕ} (hα : 1 ≤ α) (hα'α : α' ≤ α) :
    (t * α' + α - 1) / α ≤ t := by
  have hα0 : 0 < α := by omega
  rw [Nat.div_le_iff_le_mul_add_pred hα0, show t * α' + α - 1 = t * α' + (α - 1) by omega]
  linarith [Nat.mul_le_mul_left t hα'α]

/-- Order-reduction property for digital nets: an order-$\alpha$ digital $(t, m, d)$-net is also
an order-$\alpha'$ digital $(t', m, d)$-net with `t' = ⌈t * α' / α⌉` for any `1 ≤ α' ≤ α`,
restricted to `p'` rows with `α' * m ≤ p' ≤ p`. -/
theorem IsOrderAlphaDigitalNet.of_le {p p' m d α α' t : ℕ} {C : DigitalNet p m d}
    (hC : IsOrderAlphaDigitalNet α t C) (hα'1 : 1 ≤ α') (hα'α : α' ≤ α)
    (hp' : p' ≤ p) (hp'm : α' * m ≤ p') :
    IsOrderAlphaDigitalNet α' ((t * α' + α - 1) / α) (C.restrictRows p' hp') := by
  rcases hC with ⟨hα, hm, _, ht, hli⟩; have hα0 : 0 < α := by omega
  let t' := (t * α' + α - 1) / α
  have ht' : t' ≤ α' * m := by
    rw [show t' = (t * α' + α - 1) / α from rfl, Nat.div_le_iff_le_mul_add_pred hα0,
      show t * α' + α - 1 = t * α' + (α - 1) by omega]
    linarith [show t * α' ≤ (α' * m) * α by nlinarith [Nat.mul_le_mul_right α' ht]]
  have h_ceil_le : t * α' ≤ α * t' := by
    have hlt := Nat.lt_div_mul_add (a := t * α' + α - 1) hα0
    have hmul : t' * α = α * t' := mul_comm t' α; change t * α' + α - 1 < t' * α + α at hlt; omega
  refine ⟨hα'1, hm, hp'm, ht', fun S hS ↦ linearIndependent_restrictRows hp' S ?_⟩
  let S' : Fin d → Finset (Fin p) := fun j ↦ (S j).map (Fin.castLEEmb hp')
  have hmul_sum : α' * ∑ j : Fin d, rowWeight α (S' j) ≤ α * ∑ j : Fin d, rowWeight α' (S j) := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ by
      simpa [S', rowWeight_map_castLE] using mul_rowWeight_le_rowWeight_mul (S j) hα'α
  have htotal : α' * (∑ j : Fin d, rowWeight α (S' j) + t) ≤ α' * (α * m) := by
    calc α' * (∑ j : Fin d, rowWeight α (S' j) + t)
        = α' * ∑ j : Fin d, rowWeight α (S' j) + t * α' := by ring
      _ ≤ α * ∑ j : Fin d, rowWeight α' (S j) + α * t' := Nat.add_le_add hmul_sum h_ceil_le
      _ ≤ α * (α' * m) := by rw [← mul_add]; exact Nat.mul_le_mul_left α (by omega)
      _ = α' * (α * m) := by ring
  exact hli S' (Nat.le_sub_of_add_le (Nat.le_of_mul_le_mul_left htotal (by omega : 0 < α')))

/-- Order-reduction property for digital nets without row truncation. -/
theorem IsOrderAlphaDigitalNet.of_le_self {p m d α α' t : ℕ} {C : DigitalNet p m d}
    (hC : IsOrderAlphaDigitalNet α t C) (hα'1 : 1 ≤ α') (hα'α : α' ≤ α) :
    IsOrderAlphaDigitalNet α' ((t * α' + α - 1) / α) C :=
  IsOrderAlphaDigitalNet.of_le hC hα'1 hα'α le_rfl ((Nat.mul_le_mul_right m hα'α).trans hC.2.2.1)

/-- Order-$\alpha$ digital $(t, d)$-sequence property over $\mathbb{Z}_2$: for every `m > t / α`,
the left upper `(α * m) × m` truncation `C.truncNet (α * m) m` satisfies
`IsOrderAlphaDigitalNet α t`. -/
def IsOrderAlphaDigitalSeq {d : ℕ} (α t : ℕ) (C : DigitalSeqMatrix d) : Prop :=
  1 ≤ α ∧ ∀ m : ℕ, t / α < m → IsOrderAlphaDigitalNet α t (C.truncNet (α * m) m)

lemma isOrderAlphaDigitalSeq_def {d : ℕ} (α t : ℕ) (C : DigitalSeqMatrix d) :
    IsOrderAlphaDigitalSeq α t C ↔
      1 ≤ α ∧ ∀ m : ℕ, t / α < m → IsOrderAlphaDigitalNet α t (C.truncNet (α * m) m) := by rfl

/-- Monotonicity of `IsOrderAlphaDigitalSeq` in the quality parameter `t ≤ t'`. -/
theorem isOrderAlphaDigitalSeq_mono {d α t t' : ℕ} {C : DigitalSeqMatrix d}
    (hC : IsOrderAlphaDigitalSeq α t C) (ht : t ≤ t') : IsOrderAlphaDigitalSeq α t' C := by
  refine ⟨hC.1, fun m hm ↦ ?_⟩
  have htm : t' ≤ α * m := by linarith [(Nat.div_lt_iff_lt_mul hC.1).1 hm]
  exact isOrderAlphaDigitalNet_mono (hC.2 m ((Nat.div_le_div_right ht).trans_lt hm)) ht htm

/-- Order-reduction property for digital sequences: an order-$\alpha$ digital $(t, d)$-sequence
is also an order-$\alpha'$ digital $(t', d)$-sequence with `t' = ⌈t * α' / α⌉ ≤ t` for all
`1 ≤ α' ≤ α`. -/
theorem IsOrderAlphaDigitalSeq.of_le {d α α' t : ℕ} {C : DigitalSeqMatrix d}
    (hC : IsOrderAlphaDigitalSeq α t C) (hα'1 : 1 ≤ α') (hα'α : α' ≤ α) :
    IsOrderAlphaDigitalSeq α' ((t * α' + α - 1) / α) C := by
  refine ⟨hα'1, fun m hm ↦ ?_⟩
  have hm0 : t / α < m := by
    have hdiv := Nat.mul_le_mul_right α' (Nat.div_mul_le_self t α)
    have hα1 : 1 ≤ α := hC.1; have hsub : t * α' ≤ t * α' + α - 1 := by omega
    have heq : (t / α) * α' * α = (t / α) * α * α' := by ring
    exact ((Nat.le_div_iff_mul_le hα'1).2
      ((Nat.le_div_iff_mul_le hC.1).2 (by linarith [hdiv, hsub, heq]))).trans_lt hm
  have hsub : C.truncNet (α' * m) m =
      (C.truncNet (α * m) m).restrictRows (α' * m) (Nat.mul_le_mul_right m hα'α) := by ext; rfl
  rw [hsub]
  exact IsOrderAlphaDigitalNet.of_le (hC.2 m hm0) hα'1 hα'α (Nat.mul_le_mul_right m hα'α) le_rfl

/-! ### 3. Digit Interlacing of Generating Matrices -/

private lemma interlace_mul_add_lt {α d : ℕ} (j : Fin d) (r : Fin α) : α * j.1 + r.1 < α * d := by
  nlinarith [j.2, r.2]

private lemma interlace_div_lt {α d : ℕ} (hα : 0 < α) (idx : Fin (α * d)) : idx.1 / α < d :=
  (Nat.div_lt_iff_lt_mul hα).2 (by rw [Nat.mul_comm d α]; exact idx.2)

/-- Interlacing of `α * d` digital sequence generating matrices into `d` generating matrices of
order `α`: row `k` of matrix `j` is row `k / α` of matrix `α * j + k % α`. -/
def interlaceSeqMatrix {d : ℕ} (α : ℕ) (C : DigitalSeqMatrix (α * d)) : DigitalSeqMatrix d where
  entry j k l :=
    if h : 0 < α then C.entry ⟨α * j.1 + k % α, by nlinarith [j.2, Nat.mod_lt k h]⟩ (k / α) l
    else 0
  col_finite j l := by
    by_cases hα : 0 < α
    · choose K hK using fun r : Fin α ↦ C.col_finite ⟨α * j.1 + r.1, by nlinarith [j.2, r.2]⟩ l
      refine ⟨α * (Finset.univ.sup K + 1), fun k hk ↦ ?_⟩; simp only [hα, ↓reduceDIte]
      have hk_div : Finset.univ.sup K + 1 ≤ k / α := (Nat.le_div_iff_mul_le hα).2 (by linarith)
      exact hK ⟨k % α, Nat.mod_lt k hα⟩ (k / α)
        ((Finset.le_sup (Finset.mem_univ _)).trans (by omega))
    · exact ⟨0, fun k _ ↦ by simp [hα]⟩

lemma interlaceSeqMatrix_entry {d α : ℕ} (hα : 1 ≤ α) (C : DigitalSeqMatrix (α * d))
    (j : Fin d) (k l : ℕ) : (interlaceSeqMatrix α C).entry j k l =
      C.entry ⟨α * j.1 + k % α, by nlinarith [j.2, Nat.mod_lt k (by omega : 0 < α)]⟩
        (k / α) l := by
  change (if h : 0 < α then C.entry ⟨α * j.1 + k % α,
    by nlinarith [j.2, Nat.mod_lt k h]⟩ (k / α) l else 0) = _
  simp [show 0 < α by omega]

/-- Digit interlacing of sequence points equals the digital sequence generated by the interlaced
generating matrices. -/
theorem digitalSeqPoint_interlaceSeqMatrix {d α : ℕ} (hα : 1 ≤ α)
    (C : DigitalSeqMatrix (α * d)) (n : ℕ) :
    digitalSeqPoint (interlaceSeqMatrix α C) n =
      QMC.digitInterlaceMulti 2 α (digitalSeqPoint C n) := by
  ext j; rw [digitalSeqPoint_def, QMC.digitInterlaceMulti_def, QMC.digitInterlace_def]
  simp only [show 0 < α by omega, ↓reduceDIte]
  refine tsum_congr fun t ↦ ?_; congr 2; rw [realDigit_digitalSeqPoint]
  simp [interlaceSeqMatrix_entry hα]

private lemma rowWeight_card_le_sum {p α : ℕ} {R : Finset (Fin p)} (hR : R.card ≤ α) :
    rowWeight α R = ∑ r ∈ R, (r.1 + 1) := by
  rw [rowWeight_eq_sum_map_succ]; set L := (R.image Fin.val).sort (· ≥ ·)
  have hL_len : L.length = R.card := by
    rw [Finset.length_sort, Finset.card_image_of_injective R Fin.val_injective]
  rw [List.take_of_length_le (by rw [List.length_map, hL_len]; exact hR)]
  have hms : ∀ l : List ℕ, (l.map (· + 1)).sum = l.sum + l.length := fun l ↦ by
    induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
  rw [hms, hL_len, ← List.map_id L,
    ← List.sum_toFinset id (Finset.sort_nodup (R.image Fin.val) (· ≥ ·))]
  simp only [Finset.sort_toFinset, id_eq]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.val_injective h), Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul, mul_one]

/-- Interlacing an order-`1` digital `(t', α * d)`-sequence produces an order-`α` digital
`(α * t' + d * α.choose 2, d)`-sequence. -/
theorem interlaceSeqMatrix_isOrderAlpha {d α t' : ℕ} (hα : 1 ≤ α)
    {C : DigitalSeqMatrix (α * d)} (hC : IsOrderAlphaDigitalSeq 1 t' C) :
    IsOrderAlphaDigitalSeq α (α * t' + d * α.choose 2) (interlaceSeqMatrix α C) := by
  have hα0 : 0 < α := by omega
  let t := α * t' + d * α.choose 2; refine ⟨hα, fun m hm ↦ ?_⟩
  have htm : t < α * m := by
    have hlt := (Nat.div_lt_iff_lt_mul hα0).1 hm; change t < m * α at hlt; linarith
  have ht'm : t' < m := Nat.lt_of_mul_lt_mul_left (a := α)
    ((Nat.le_add_right (α * t') (d * α.choose 2)).trans_lt htm)
  rcases hC.2 m (by simpa using ht'm) with ⟨_, hm1, _, _, hli⟩
  refine ⟨hα, hm1, le_rfl, htm.le, fun S hS ↦ ?_⟩
  let e : Fin d × Fin α ≃ Fin (α * d) :=
    ⟨fun p ↦ ⟨α * p.1.1 + p.2.1, interlace_mul_add_lt p.1 p.2⟩,
     fun idx ↦ (⟨idx.1 / α, interlace_div_lt hα0 idx⟩, ⟨idx.1 % α, Nat.mod_lt idx.1 hα0⟩),
     fun p ↦ Prod.ext (Fin.ext (by simp [Nat.mul_add_div hα0, Nat.div_eq_of_lt p.2.2]))
       (Fin.ext (by simp [Nat.mod_eq_of_lt p.2.2])),
     fun idx ↦ Fin.ext (Nat.div_add_mod idx.1 α)⟩
  let T : Fin (α * d) → Finset (Fin m) := fun idx ↦ Finset.univ.filter fun u : Fin m ↦
    (⟨α * u.1 + idx.1 % α, interlace_mul_add_lt u ⟨idx.1 % α, Nat.mod_lt idx.1 hα0⟩⟩ :
      Fin (α * m)) ∈ S ⟨idx.1 / α, interlace_div_lt hα0 idx⟩
  have hT_iff : ∀ (j : Fin d) (r : Fin α) (u : Fin m), u ∈ T (e (j, r)) ↔
      (⟨α * u.1 + r.1, interlace_mul_add_lt u r⟩ : Fin (α * m)) ∈ S j := fun j r u ↦ by
    simp only [T, e, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
    refine iff_of_eq (congrArg₂ (· ∈ ·) (Fin.ext ?_) (congrArg S (Fin.ext ?_)))
    · change α * u.1 + (α * j.1 + r.1) % α = α * u.1 + r.1
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
    · change (α * j.1 + r.1) / α = j.1; rw [Nat.mul_add_div hα0, Nat.div_eq_of_lt r.2, add_zero]
  have hcoord_bound : ∀ j : Fin d,
      α * ∑ r : Fin α, rowWeight 1 (T (e (j, r))) ≤ rowWeight α (S j) + α.choose 2 := fun j ↦ by
    let T_r : Fin α → Finset (Fin m) := fun r ↦ T (e (j, r))
    let V : Finset (Fin α) := Finset.univ.filter fun r ↦ (T_r r).Nonempty
    have hV_sum : ∑ r : Fin α, rowWeight 1 (T_r r) = ∑ r ∈ V, rowWeight 1 (T_r r) := by
      symm; refine Finset.sum_subset (Finset.subset_univ V) fun r _ hr ↦ ?_
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.not_nonempty_iff_eq_empty] at hr; simp [hr]
    let f_r : Fin α → Fin (α * m) := fun r ↦ if hne : (T_r r).Nonempty then
      ⟨α * ((T_r r).max' hne).1 + r.1, interlace_mul_add_lt ((T_r r).max' hne) r⟩
      else ⟨r.1, by nlinarith [r.2]⟩
    have hR_sub : V.image f_r ⊆ S j := fun y hy ↦ by
      rcases Finset.mem_image.1 hy with ⟨r, hr, rfl⟩
      have hne : (T_r r).Nonempty := (Finset.mem_filter.1 hr).2
      simpa only [f_r, hne, ↓reduceDIte] using (hT_iff j r _).1 (Finset.max'_mem _ hne)
    have hfinj : Set.InjOn f_r V := fun r₁ hr₁ r₂ hr₂ heq ↦ by
      have hne1 : (T_r r₁).Nonempty := (Finset.mem_filter.1 hr₁).2
      have hne2 : (T_r r₂).Nonempty := (Finset.mem_filter.1 hr₂).2
      have hval := congr_arg (fun y : Fin (α * m) ↦ y.1 % α) heq
      simp only [f_r, hne1, hne2, ↓reduceDIte, Nat.mul_add_mod, Nat.mod_eq_of_lt r₁.2,
        Nat.mod_eq_of_lt r₂.2] at hval; exact Fin.ext hval
    have hR_weight : rowWeight α (V.image f_r) = ∑ r ∈ V, ((f_r r).1 + 1) := by
      rw [rowWeight_card_le_sum ((Finset.card_image_of_injOn hfinj).le.trans
        ((Finset.card_le_univ V).trans_eq (Fintype.card_fin α))), Finset.sum_image hfinj]
    have hdiff_id : ∑ r ∈ V, ((f_r r).1 + 1) + ∑ r ∈ V, (α - 1 - r.1) =
        α * ∑ r ∈ V, rowWeight 1 (T_r r) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hne : (T_r r).Nonempty := (Finset.mem_filter.1 hr).2
      rw [rowWeight_one_eq_max_succ hne]; simp only [f_r, hne, ↓reduceDIte]
      have hmul : α * (((T_r r).max' hne).1 + 1) = α * ((T_r r).max' hne).1 + α := by ring
      have hrlt : r.1 < α := r.2; omega
    have hgap_le : ∑ r ∈ V, (α - 1 - r.1) ≤ α.choose 2 := by
      calc ∑ r ∈ V, (α - 1 - r.1) ≤ ∑ r : Fin α, (α - 1 - r.1) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ V)
        _ = ∑ w ∈ Finset.range α, w := Finset.sum_nbij' (fun r : Fin α ↦ α - 1 - r.1)
            (fun w ↦ ⟨α - 1 - w, by by_cases hw : w < α <;> omega⟩)
            (fun r _ ↦ Finset.mem_range.2 (by omega)) (fun _ _ ↦ Finset.mem_univ _)
            (fun r _ ↦ Fin.ext (by dsimp only; omega))
            (fun w hw ↦ by rw [Finset.mem_range] at hw; dsimp only; omega) (fun _ _ ↦ rfl)
        _ = α.choose 2 := by rw [Finset.sum_range_id, Nat.choose_two_right]
    have hR_le_S := rowWeight_subset α hR_sub; rw [hV_sum]; omega
  have hT_bound : ∑ idx : Fin (α * d), rowWeight 1 (T idx) ≤ m - t' := by
    have hsum_split : ∑ idx : Fin (α * d), rowWeight 1 (T idx) =
        ∑ j : Fin d, ∑ r : Fin α, rowWeight 1 (T (e (j, r))) := by
      rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hmul_le : α * ∑ idx : Fin (α * d), rowWeight 1 (T idx) ≤ α * (m - t') := by
      calc α * ∑ idx : Fin (α * d), rowWeight 1 (T idx)
          = ∑ j : Fin d, α * ∑ r : Fin α, rowWeight 1 (T (e (j, r))) := by
            rw [hsum_split, Finset.mul_sum]
        _ ≤ ∑ j : Fin d, (rowWeight α (S j) + α.choose 2) :=
            Finset.sum_le_sum fun j _ ↦ hcoord_bound j
        _ = (∑ j : Fin d, rowWeight α (S j)) + d * α.choose 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
        _ ≤ (α * m - t) + d * α.choose 2 := Nat.add_le_add_right hS _
        _ = α * (m - t') := by have := Nat.mul_sub_left_distrib α m t'; dsimp [t] at *; omega
    exact Nat.le_of_mul_le_mul_left hmul_le hα0
  let T₁ : Fin (α * d) → Finset (Fin (1 * m)) :=
    fun idx ↦ (T idx).map (Fin.castOrderIso (one_mul m).symm).toEquiv.toEmbedding
  have hT₁_rw : ∀ idx, rowWeight 1 (T₁ idx) = rowWeight 1 (T idx) := fun idx ↦ by
    have himg : (T₁ idx).image Fin.val = (T idx).image Fin.val := by
      ext x; simp only [T₁, Finset.mem_image, Finset.mem_map, RelIso.coe_fn_toEquiv,
        Equiv.toEmbedding_apply, Fin.castOrderIso_apply]
      exact ⟨by rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩,
        by rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩⟩
    rw [rowWeight_def, rowWeight_def, himg, Finset.card_map]
  have hliT := hli T₁ (by simpa [hT₁_rw] using hT_bound)
  let g : (Σ j : Fin d, S j) → (Σ idx : Fin (α * d), T₁ idx) := fun x ↦
    ⟨e (x.1, ⟨x.2.1.1 % α, Nat.mod_lt _ hα0⟩),
     ⟨⟨x.2.1.1 / α, by rw [one_mul]; exact interlace_div_lt hα0 x.2.1⟩,
      Finset.mem_map.2 ⟨⟨x.2.1.1 / α, interlace_div_lt hα0 x.2.1⟩,
        (hT_iff x.1 ⟨_, Nat.mod_lt x.2.1.1 hα0⟩ _).2 (by
          rw [show (⟨α * (x.2.1.1 / α) + x.2.1.1 % α, _⟩ : Fin (α * m)) = x.2.1 from
            Fin.ext (Nat.div_add_mod _ α)]; exact x.2.2), rfl⟩⟩⟩
  have hginj : Function.Injective g := fun ⟨j₁, ⟨r₁, hr₁⟩⟩ ⟨j₂, ⟨r₂, hr₂⟩⟩ hxy ↦ by
    have h1 := e.injective (Fin.ext (congr_arg (fun z ↦ z.1.1) hxy))
    have h2 : r₁.1 / α = r₂.1 / α := congr_arg (fun z ↦ z.2.1.1) hxy
    have hj : j₁ = j₂ := congr_arg Prod.fst h1
    have hmod : r₁.1 % α = r₂.1 % α := congr_arg (fun p ↦ p.2.1) h1
    have hr : r₁ = r₂ := Fin.ext (by
      rw [← Nat.div_add_mod r₁.1 α, ← Nat.div_add_mod r₂.1 α, h2, hmod])
    subst hj; subst hr; rfl
  have hcomp :
      (fun x : Σ j : Fin d, S j ↦ (interlaceSeqMatrix α C).truncNet (α * m) m x.1 x.2.1) =
        (fun y : Σ idx : Fin (α * d), T₁ idx ↦ C.truncNet (1 * m) m y.1 y.2.1) ∘ g := by
    ext x c; simp [g, e, interlaceSeqMatrix_entry hα]
  rw [hcomp]; exact hliT.comp g hginj

/-! ### 4. Primitive Polynomials, Sobol' Enumeration, and Niederreiter Construction -/

/-- A polynomial `p ∈ (ZMod 2)[X]` is primitive if `1 ≤ p.natDegree`, `p` is monic and
irreducible, and its root in `AdjoinRoot p` has multiplicative order `2 ^ p.natDegree - 1`. -/
def IsPrimitivePoly (p : (ZMod 2)[X]) : Prop :=
  1 ≤ p.natDegree ∧ p.Monic ∧ Irreducible p ∧ orderOf (AdjoinRoot.root p) = 2 ^ p.natDegree - 1

lemma isPrimitivePoly_def (p : (ZMod 2)[X]) : IsPrimitivePoly p ↔
    1 ≤ p.natDegree ∧ p.Monic ∧ Irreducible p ∧
      orderOf (AdjoinRoot.root p) = 2 ^ p.natDegree - 1 := by rfl

/-- Over `ZMod 2`, primitive polynomials exist in every degree `e ≥ 1`. -/
theorem exists_primitivePoly_natDegree (e : ℕ) (he : 1 ≤ e) :
    ∃ p : (ZMod 2)[X], IsPrimitivePoly p ∧ p.natDegree = e := by
  classical
  have : NeZero e := ⟨by omega⟩; let F := GaloisField 2 e; have : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = 2 ^ e := by
    dsimp only [F]; rw [← Nat.card_eq_fintype_card, GaloisField.card 2 e (by omega)]
  have hcardU : Fintype.card Fˣ = 2 ^ e - 1 := by rw [Fintype.card_units, hcardF]
  obtain ⟨u, hu_mem⟩ := Finset.card_pos.1 (show 0 < (Finset.univ.filter
    fun u : Fˣ ↦ orderOf u = Fintype.card Fˣ).card by
      rw [IsCyclic.card_orderOf_eq_totient dvd_rfl, Nat.totient_pos]; exact Fintype.card_pos)
  have hu : orderOf u = 2 ^ e - 1 := by simpa [hcardU] using (Finset.mem_filter.1 hu_mem).2
  let p := minpoly (ZMod 2) (u : F); have hint : IsIntegral (ZMod 2) (u : F) :=
    Algebra.IsIntegral.isIntegral _
  have hirr : Irreducible p := minpoly.irreducible hint; have : Fact (Irreducible p) := ⟨hirr⟩
  let φ : AdjoinRoot p →ₐ[ZMod 2] F :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId (ZMod 2) F) (u : F) (minpoly.aeval (ZMod 2) (u : F))
  have hinj_pow : (Finset.range (orderOf u) : Set ℕ).InjOn (u ^ ·) := by
    simpa [Finset.coe_range, Nat.Iio_eq_range] using pow_injOn_Iio_orderOf (x := u)
  have himg_univ : (Finset.range (orderOf u)).image (u ^ ·) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hinj_pow, Finset.card_range, hu, hcardU]
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    by_cases hy : y = 0; · subst hy; exact ⟨0, map_zero φ⟩
    · obtain ⟨k, _, hku⟩ := Finset.mem_image.1 (himg_univ ▸ Finset.mem_univ (Units.mk0 y hy))
      exact ⟨(AdjoinRoot.root p) ^ k, by
        rw [map_pow, show φ (AdjoinRoot.root p) = (u : F) from AdjoinRoot.liftAlgHom_root _ _ _ _]
        exact congr_arg Units.val hku⟩
  let eφ := AlgEquiv.ofBijective φ ⟨φ.toRingHom.injective, hφ_surj⟩
  have hdeg : p.natDegree = e := by
    have hpb := (AdjoinRoot.powerBasis hirr.ne_zero).finrank
    rw [AdjoinRoot.powerBasis_dim hirr.ne_zero] at hpb
    rw [← hpb, eφ.toLinearEquiv.finrank_eq, GaloisField.finrank 2 (by omega)]
  have hord : orderOf (AdjoinRoot.root p) = 2 ^ p.natDegree - 1 := by
    have heq : eφ.toRingEquiv.toMulEquiv (AdjoinRoot.root p) = (u : F) :=
      AdjoinRoot.liftAlgHom_root p (Algebra.ofId (ZMod 2) F) (u : F)
        (minpoly.aeval (ZMod 2) (u : F))
    rw [← eφ.toRingEquiv.toMulEquiv.orderOf_eq (AdjoinRoot.root p), heq, orderOf_units, hu, hdeg]
  exact ⟨p, ⟨by omega, minpoly.monic hint, hirr, hord⟩, hdeg⟩

/-- Auxiliary monic polynomial over `ZMod 2` of degree `e` encoded by the binary digits of `c`. -/
noncomputable def monicPolyOfCode (e c : ℕ) : (ZMod 2)[X] :=
  Polynomial.X ^ e + ∑ i ∈ Finset.range e, Polynomial.monomial i (QMC.digit 2 c i : ZMod 2)

private lemma monicPolyOfCode_coeff_lt {e c i : ℕ} (hi : i < e) :
    (monicPolyOfCode e c).coeff i = (QMC.digit 2 c i : ZMod 2) := by
  rw [monicPolyOfCode, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    ite_eq_right_iff.2 (by omega), zero_add, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_eq_single i (fun _ _ h ↦ ite_eq_right_iff.2 (fun h' ↦ absurd h' h))
    (fun h ↦ absurd (Finset.mem_range.2 hi) h), ite_eq_left_iff.2 (fun h ↦ absurd rfl h)]

private lemma monicPolyOfCode_coeff_ge {e c i : ℕ} (hi : e ≤ i) :
    (monicPolyOfCode e c).coeff i = if i = e then 1 else 0 := by
  rw [monicPolyOfCode, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Polynomial.coeff_monomial, Finsupp.single_apply,
        ite_eq_right_iff.2 (by have := Finset.mem_range.1 hj; omega)],
    add_zero]

private lemma monicPolyOfCode_injOn (e : ℕ) :
    Set.InjOn (monicPolyOfCode e) (Set.Iio (2 ^ e)) := fun c₁ hc₁ c₂ hc₂ h ↦ by
  rw [← QMC.sum_digit_mul_pow (b := 2) (by norm_num : 1 < 2) hc₁,
    ← QMC.sum_digit_mul_pow (b := 2) (by norm_num : 1 < 2) hc₂]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hc := congr_arg (fun p : (ZMod 2)[X] ↦ (p.coeff i).val) h
  rw [monicPolyOfCode_coeff_lt (Finset.mem_range.1 hi),
    monicPolyOfCode_coeff_lt (Finset.mem_range.1 hi),
    ZMod.val_natCast_of_lt (QMC.digit_lt (by norm_num : 0 < 2) c₁ i),
    ZMod.val_natCast_of_lt (QMC.digit_lt (by norm_num : 0 < 2) c₂ i)] at hc; rw [hc]

private lemma exists_code_of_monic {e : ℕ} {p : (ZMod 2)[X]} (hp : p.Monic)
    (hdeg : p.natDegree = e) : ∃ c < 2 ^ e, monicPolyOfCode e c = p := by
  let c := ∑ i ∈ Finset.range e, (p.coeff i).val * 2 ^ i
  refine ⟨c, QMC.sum_lt_pow_of_digits_lt (by norm_num) fun i _ ↦ ZMod.val_lt _, ?_⟩
  ext i; rcases lt_trichotomy i e with hi | rfl | hi
  · rw [monicPolyOfCode_coeff_lt hi,
      QMC.digit_sum_mul_pow (by norm_num) (fun _ _ ↦ ZMod.val_lt _) hi, ZMod.natCast_zmod_val]
  · rw [monicPolyOfCode_coeff_ge le_rfl, ite_eq_left_iff.2 (fun h ↦ absurd rfl h), ← hdeg,
      ← Polynomial.leadingCoeff, hp.leadingCoeff]
  · rw [monicPolyOfCode_coeff_ge hi.le, ite_eq_right_iff.2 (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- Finite list of all primitive polynomials in `(ZMod 2)[X]` of exact degree `e`. -/
noncomputable def primPolyList (e : ℕ) : List (ZMod 2)[X] := by
  classical
  exact ((List.range (2 ^ e)).map (monicPolyOfCode e)).filter (fun p ↦ decide (IsPrimitivePoly p))

private lemma mem_primPolyList_iff {e : ℕ} {q : (ZMod 2)[X]} :
    q ∈ primPolyList e ↔ IsPrimitivePoly q ∧ q.natDegree = e := by
  classical
  simp only [primPolyList, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  refine ⟨?_, fun ⟨hq, hdeg⟩ ↦
    let ⟨c, hc, hce⟩ := exists_code_of_monic hq.2.1 hdeg; ⟨⟨c, hc, hce⟩, hq⟩⟩
  rintro ⟨⟨c, _, rfl⟩, hq⟩
  have hlt : (∑ i ∈ Finset.range e, Polynomial.monomial i (QMC.digit 2 c i : ZMod 2)).degree <
      (Polynomial.X ^ e : (ZMod 2)[X]).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe e)).2
      fun i hi ↦ ?_)
    by_cases hd : (QMC.digit 2 c i : ZMod 2) = 0; · simp [hd]
    · exact (Polynomial.degree_monomial_le i _).trans_lt
        (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hi))
  exact ⟨hq, by rw [monicPolyOfCode, Polynomial.natDegree_add_eq_left_of_degree_lt hlt,
    Polynomial.natDegree_X_pow]⟩

private lemma nodup_primPolyList (e : ℕ) : (primPolyList e).Nodup := by
  classical
  exact List.Nodup.filter _ (List.Nodup.map_on (fun c₁ hc₁ c₂ hc₂ h ↦
    monicPolyOfCode_injOn e (List.mem_range.1 hc₁) (List.mem_range.1 hc₂) h) List.nodup_range)

/-- List of all primitive polynomials in `(ZMod 2)[X]` of degree `1` through `N`. -/
noncomputable def primPolysBelow (N : ℕ) : List (ZMod 2)[X] :=
  (List.range N).flatMap fun k ↦ primPolyList (k + 1)

private lemma primPolysBelow_append {N M : ℕ} (hNM : N ≤ M) :
    ∃ tail, primPolysBelow M = primPolysBelow N ++ tail := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM
  exact ⟨((List.range k).map (N + ·)).flatMap (fun i ↦ primPolyList (i + 1)),
    by simp only [primPolysBelow, List.range_add, List.flatMap_append]⟩

private lemma primPolysBelow_len_mono {N M : ℕ} (hNM : N ≤ M) :
    (primPolysBelow N).length ≤ (primPolysBelow M).length := by
  obtain ⟨t, ht⟩ := primPolysBelow_append hNM; rw [ht, List.length_append]; omega

lemma length_primPolysBelow_ge (N : ℕ) : N ≤ (primPolysBelow N).length := by
  induction N with | zero => simp [primPolysBelow] | succ N _ =>
    rw [primPolysBelow, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append]
    obtain ⟨p, hp, hdeg⟩ := exists_primitivePoly_natDegree (N + 1) (by omega)
    have hpos : 0 < (primPolyList (N + 1)).length :=
      List.length_pos_of_mem (mem_primPolyList_iff.2 ⟨hp, hdeg⟩)
    change N + 1 ≤ (primPolysBelow N).length + (primPolyList (N + 1)).length; omega

lemma lt_primPolysBelow_len (n : ℕ) : n < (primPolysBelow (n + 1)).length :=
  lt_of_lt_of_le (Nat.lt_succ_self n) (length_primPolysBelow_ge (n + 1))

private lemma getElem_primPolysBelow_eq {n N M : ℕ} (hN : n < (primPolysBelow N).length)
    (hNM : N ≤ M) : (primPolysBelow M)[n]'(lt_of_lt_of_le hN (primPolysBelow_len_mono hNM)) =
      (primPolysBelow N)[n]'hN := by
  obtain ⟨t, ht⟩ := primPolysBelow_append hNM; simp only [ht, List.getElem_append_left hN]

private lemma primPolysBelow_nodup (N : ℕ) : (primPolysBelow N).Nodup := by
  induction N with | zero => simp [primPolysBelow] | succ N ih =>
    simp only [primPolysBelow, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    refine List.Nodup.append ih (nodup_primPolyList (N + 1)) fun q hq1 hq2 ↦ ?_
    have hdeg2 := (mem_primPolyList_iff.1 hq2).2; rw [List.mem_flatMap] at hq1
    rcases hq1 with ⟨k, hk, hqk⟩; have hdeg1 := (mem_primPolyList_iff.1 hqk).2
    rw [List.mem_range] at hk; omega

private lemma primPolysBelow_pairwise_deg (N : ℕ) :
    ((primPolysBelow N).map Polynomial.natDegree).Pairwise (· ≤ ·) := by
  induction N with | zero => simp [primPolysBelow] | succ N ih =>
    simp only [primPolysBelow, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.map_append, List.pairwise_append]
    refine ⟨ih, ?_, fun d₁ hd₁ d₂ hd₂ ↦ ?_⟩
    · have hconst : ∀ d ∈ (primPolyList (N + 1)).map Polynomial.natDegree, d = N + 1 := by
        rintro d hd; rcases List.mem_map.1 hd with ⟨q, hq, rfl⟩; exact (mem_primPolyList_iff.1 hq).2
      rw [List.pairwise_iff_forall_sublist]; intro a b hab
      rw [hconst a (hab.subset (by simp)), hconst b (hab.subset (by simp))]
    · rw [List.mem_map] at hd₁ hd₂; rcases hd₁ with ⟨p₁, hp₁, rfl⟩; rcases hd₂ with ⟨p₂, hp₂, rfl⟩
      have h2 := (mem_primPolyList_iff.1 hp₂).2; rw [List.mem_flatMap] at hp₁
      rcases hp₁ with ⟨k, hk, hpk⟩; have h1 := (mem_primPolyList_iff.1 hpk).2
      rw [List.mem_range] at hk; omega

/-- Canonical enumeration of Sobol' polynomials over `ZMod 2`: `sobolPoly 0 = X`, and
`sobolPoly j` (`j ≥ 1`) enumerates all primitive polynomials in `(ZMod 2)[X]` sorted in
nondecreasing order of degree. -/
noncomputable def sobolPoly : ℕ → (ZMod 2)[X]
  | 0 => Polynomial.X
  | n + 1 => (primPolysBelow (n + 1))[n]'(lt_primPolysBelow_len n)

@[simp] lemma sobolPoly_zero : sobolPoly 0 = Polynomial.X := by rfl

private lemma not_isPrimitivePoly_X : ¬ IsPrimitivePoly (Polynomial.X : (ZMod 2)[X]) := by
  intro ⟨_, _, _, hord⟩
  have : Fact (Irreducible (Polynomial.X : (ZMod 2)[X])) := ⟨Polynomial.irreducible_X⟩
  rw [Polynomial.natDegree_X, show orderOf (AdjoinRoot.root (Polynomial.X : (ZMod 2)[X])) = 0 by
    rw [AdjoinRoot.root, AdjoinRoot.mk_self, orderOf_zero]] at hord; omega

/-- Every `sobolPoly j` for `j ≥ 1` is a primitive polynomial over `ZMod 2`. -/
theorem isPrimitivePoly_sobolPoly {j : ℕ} (hj : 1 ≤ j) : IsPrimitivePoly (sobolPoly j) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have hmem : sobolPoly (n + 1) ∈ primPolysBelow (n + 1) := List.getElem_mem _
  simp only [primPolysBelow, List.mem_flatMap, List.mem_range] at hmem
  rcases hmem with ⟨k, _, hpk⟩; exact (mem_primPolyList_iff.1 hpk).1

/-- The Sobol' polynomial enumeration `sobolPoly` is injective. -/
theorem sobolPoly_injective : Function.Injective sobolPoly := by
  intro a b hab; rcases a with _ | m <;> rcases b with _ | n
  · rfl
  · exfalso; have hp := isPrimitivePoly_sobolPoly (j := n + 1) (by omega)
    rw [← hab, sobolPoly_zero] at hp; exact not_isPrimitivePoly_X hp
  · exfalso; have hp := isPrimitivePoly_sobolPoly (j := m + 1) (by omega)
    rw [hab, sobolPoly_zero] at hp; exact not_isPrimitivePoly_X hp
  · let N := max m n + 1
    have hm := getElem_primPolysBelow_eq (lt_primPolysBelow_len m) (by omega : m + 1 ≤ N)
    have hn := getElem_primPolysBelow_eq (lt_primPolysBelow_len n) (by omega : n + 1 ≤ N)
    have heq := (hm.trans hab).trans hn.symm
    rw [List.Nodup.getElem_inj_iff (primPolysBelow_nodup N)] at heq; omega

/-- Degrees of `sobolPoly (j + 1)` are monotone nondecreasing in `j`. -/
theorem monotone_natDegree_sobolPoly : Monotone (fun j ↦ (sobolPoly (j + 1)).natDegree) := by
  intro a b hab; let N := b + 1
  have haN_lt : a < (primPolysBelow N).length :=
    lt_of_lt_of_le (lt_primPolysBelow_len a) (primPolysBelow_len_mono (by omega : a + 1 ≤ N))
  have haN : (primPolysBelow N)[a]'haN_lt = sobolPoly (a + 1) :=
    getElem_primPolysBelow_eq (lt_primPolysBelow_len a) (by omega : a + 1 ≤ N)
  have hbN : (primPolysBelow N)[b]'(lt_primPolysBelow_len b) = sobolPoly (b + 1) := rfl
  change (sobolPoly (a + 1)).natDegree ≤ (sobolPoly (b + 1)).natDegree
  rw [← haN, ← hbN]; by_cases heq : a = b; · subst heq; exact le_rfl
  · have hpw := (List.pairwise_iff_getElem.1 (primPolysBelow_pairwise_deg N)) a b
      (by simp [haN_lt]) (by rw [List.length_map]; exact lt_primPolysBelow_len b)
      (lt_of_le_of_ne hab heq)
    simpa using hpw

/-- Every primitive polynomial over `ZMod 2` appears at some positive index of `sobolPoly`. -/
theorem sobolPoly_surjective_primitive {q : (ZMod 2)[X]} (hq : IsPrimitivePoly q) :
    ∃ j ≥ 1, sobolPoly j = q := by
  set e := q.natDegree
  have hmem : q ∈ primPolysBelow e := by
    simp only [primPolysBelow, List.mem_flatMap, List.mem_range]
    exact ⟨e - 1, by have := hq.1; omega, by
      rw [Nat.sub_add_cancel hq.1]; exact mem_primPolyList_iff.2 ⟨hq, rfl⟩⟩
  obtain ⟨idx, hidx_lt, hget⟩ := List.mem_iff_getElem.1 hmem
  have h1 := getElem_primPolysBelow_eq hidx_lt (le_max_left e (idx + 1))
  have h2 := getElem_primPolysBelow_eq (lt_primPolysBelow_len idx) (le_max_right e (idx + 1))
  refine ⟨idx + 1, by omega, ?_⟩
  change (primPolysBelow (idx + 1))[idx]'(lt_primPolysBelow_len idx) = q; rw [← h2, h1, hget]

/-- Predicate characterizing any degree-sorted initial segment `p : Fin s → (ZMod 2)[X]` of
Sobol' primitive polynomials. -/
def IsSobolPrimitiveTuple {s : ℕ} (p : Fin s → (ZMod 2)[X]) : Prop :=
  (∀ h : 0 < s, p ⟨0, h⟩ = Polynomial.X) ∧
  (∀ j : Fin s, j.1 ≠ 0 → IsPrimitivePoly (p j)) ∧ Function.Injective p ∧
  (∀ i j : Fin s, 1 ≤ i.1 → i ≤ j → (p i).natDegree ≤ (p j).natDegree) ∧
  (∀ (j : Fin s) (q : (ZMod 2)[X]), j.1 ≠ 0 → IsPrimitivePoly q →
    q.natDegree < (p j).natDegree → ∃ i : Fin s, i < j ∧ p i = q)

lemma isSobolPrimitiveTuple_def {s : ℕ} (p : Fin s → (ZMod 2)[X]) :
    IsSobolPrimitiveTuple p ↔ (∀ h : 0 < s, p ⟨0, h⟩ = Polynomial.X) ∧
      (∀ j : Fin s, j.1 ≠ 0 → IsPrimitivePoly (p j)) ∧ Function.Injective p ∧
      (∀ i j : Fin s, 1 ≤ i.1 → i ≤ j → (p i).natDegree ≤ (p j).natDegree) ∧
      (∀ (j : Fin s) (q : (ZMod 2)[X]), j.1 ≠ 0 → IsPrimitivePoly q →
        q.natDegree < (p j).natDegree → ∃ i : Fin s, i < j ∧ p i = q) := by rfl

/-- The canonical prefix `fun j : Fin s ↦ sobolPoly j.1` satisfies `IsSobolPrimitiveTuple`. -/
theorem sobolPoly_isSobolPrimitiveTuple (s : ℕ) :
    IsSobolPrimitiveTuple (fun j : Fin s ↦ sobolPoly j.1) := by
  refine ⟨fun _ ↦ sobolPoly_zero, fun j hj ↦ isPrimitivePoly_sobolPoly (Nat.pos_of_ne_zero hj),
    fun a b h ↦ Fin.ext (sobolPoly_injective h), ?_, ?_⟩
  · intro i j hi hij; obtain ⟨a, ha⟩ : ∃ a, i.1 = a + 1 := ⟨i.1 - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, j.1 = b + 1 := ⟨j.1 - 1, by omega⟩
    dsimp only; rw [ha, hb]; exact monotone_natDegree_sobolPoly (by omega)
  · intro j q _ hq hdeg; obtain ⟨k, hk1, hkq⟩ := sobolPoly_surjective_primitive hq
    have hk_lt : k < j.1 := by
      by_contra hge; push Not at hge
      obtain ⟨a, ha⟩ : ∃ a, j.1 = a + 1 := ⟨j.1 - 1, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
      have hm := monotone_natDegree_sobolPoly (by omega : a ≤ b)
      change (sobolPoly (a + 1)).natDegree ≤ (sobolPoly (b + 1)).natDegree at hm
      dsimp only at hdeg; rw [← ha, ← hb, hkq] at hm; omega
    exact ⟨⟨k, hk_lt.trans j.2⟩, hk_lt, hkq⟩

private noncomputable def countPrim (e : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 e, (primPolyList d).length

private lemma monotone_countPrim : Monotone countPrim := fun _ _ hab ↦
  Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hab)

private lemma countPrim_pred_le_and_lt {s : ℕ} {p : Fin s → (ZMod 2)[X]}
    (hp : IsSobolPrimitiveTuple p) {j : Fin s} (hj : j.1 ≠ 0) :
    countPrim ((p j).natDegree - 1) ≤ j.1 - 1 ∧ j.1 - 1 < countPrim (p j).natDegree := by
  rcases hp with ⟨hp0, hprim, hinj, hmono, hcomp⟩; set e := (p j).natDegree
  let primFin : ℕ → Finset (ZMod 2)[X] := fun d ↦ (primPolyList d).toFinset
  have hbiUnion_card : ∀ E : ℕ, ((Finset.Icc 1 E).biUnion primFin).card = countPrim E := fun E ↦ by
    rw [countPrim, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun d _ ↦ List.toFinset_card_of_nodup (nodup_primPolyList d)
    · intro d₁ _ d₂ _ hne; change Disjoint (primFin d₁) (primFin d₂); rw [Finset.disjoint_left]
      intro q hq1 hq2; simp only [primFin, List.mem_toFinset] at hq1 hq2
      exact hne ((mem_primPolyList_iff.1 hq1).2.symm.trans (mem_primPolyList_iff.1 hq2).2)
  have hprev_sub : (Finset.Icc 1 (e - 1)).biUnion primFin ⊆
      (Finset.univ.filter fun i : Fin s ↦ 1 ≤ i.1 ∧ i < j).image p := by
    intro q hq; rcases Finset.mem_biUnion.1 hq with ⟨d, hd, hqd⟩
    simp only [primFin, List.mem_toFinset] at hqd
    obtain ⟨hq_prim, hq_deg⟩ := mem_primPolyList_iff.1 hqd
    have hd1 := (Finset.mem_Icc.1 hd).1; have hd2 := (Finset.mem_Icc.1 hd).2
    obtain ⟨i, hij, rfl⟩ := hcomp j q hj hq_prim (by omega)
    have hi0 : i.1 ≠ 0 := fun h0 ↦ by
      rw [show i = ⟨0, j.pos⟩ from Fin.ext h0, hp0 j.pos] at hq_prim
      exact not_isPrimitivePoly_X hq_prim
    exact Finset.mem_image_of_mem p
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hi0, hij⟩)
  have hcard1 : countPrim (e - 1) ≤ j.1 - 1 := by
    rw [← hbiUnion_card (e - 1)]
    have hlt_card : (Finset.univ.filter fun i : Fin s ↦ 1 ≤ i.1 ∧ i < j).card ≤
        (Finset.Ico 1 j.1).card :=
      Finset.card_le_card_of_injOn (fun i : Fin s ↦ i.1) (fun i hi ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_Ico.2 ⟨hi.1, hi.2⟩) (fun _ _ _ _ h ↦ Fin.ext h)
    rw [Nat.card_Ico] at hlt_card
    exact (Finset.card_le_card hprev_sub).trans
      ((Finset.card_image_of_injective _ hinj).le.trans hlt_card)
  have hle_sup : (Finset.univ.filter fun i : Fin s ↦ 1 ≤ i.1 ∧ i ≤ j).image p ⊆
      (Finset.Icc 1 e).biUnion primFin := fun q hq ↦ by
    rcases Finset.mem_image.1 hq with ⟨i, hi, rfl⟩; rw [Finset.mem_filter] at hi
    have hip := hprim i (by omega)
    exact Finset.mem_biUnion.2 ⟨(p i).natDegree, Finset.mem_Icc.2 ⟨hip.1, hmono i j hi.2.1 hi.2.2⟩,
      List.mem_toFinset.2 (mem_primPolyList_iff.2 ⟨hip, rfl⟩)⟩
  have hcard2 : j.1 ≤ countPrim e := by
    rw [← hbiUnion_card e]
    have h1 : (Finset.Icc 1 j.1).card ≤
        (Finset.univ.filter fun i : Fin s ↦ 1 ≤ i.1 ∧ i ≤ j).card :=
      Finset.card_le_card_of_injOn (fun x ↦ if hx : x < s then (⟨x, hx⟩ : Fin s) else ⟨0, j.pos⟩)
        (fun x hx ↦ by
          rw [Finset.mem_coe, Finset.mem_Icc] at hx; have hxs : x < s := hx.2.trans_lt j.2
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hxs, ↓reduceDIte]
          exact ⟨hx.1, Fin.le_def.2 hx.2⟩)
        (fun x hx y hy hxy ↦ by
          rw [Finset.mem_coe, Finset.mem_Icc] at hx hy; have hxs : x < s := hx.2.trans_lt j.2
          have hys : y < s := hy.2.trans_lt j.2
          simp only [hxs, hys, ↓reduceDIte, Fin.mk.injEq] at hxy; exact hxy)
    rw [Nat.card_Icc, show j.1 + 1 - 1 = j.1 by omega] at h1
    exact h1.trans ((Finset.card_image_of_injective _ hinj).symm.trans_le
      (Finset.card_le_card hle_sup))
  exact ⟨hcard1, by omega⟩

/-- All `IsSobolPrimitiveTuple` tuples of length `s` have identical degrees coordinatewise. -/
theorem IsSobolPrimitiveTuple.natDegree_eq {s : ℕ} {p p' : Fin s → (ZMod 2)[X]}
    (hp : IsSobolPrimitiveTuple p) (hp' : IsSobolPrimitiveTuple p') (j : Fin s) :
    (p j).natDegree = (p' j).natDegree := by
  by_cases hj : j.1 = 0
  · rw [show j = ⟨0, j.pos⟩ from Fin.ext hj, hp.1 j.pos, hp'.1 j.pos]
  · obtain ⟨ha1, _⟩ := countPrim_pred_le_and_lt hp hj
    obtain ⟨hb1, _⟩ := countPrim_pred_le_and_lt hp' hj
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := (monotone_countPrim (by omega : (p j).natDegree ≤ (p' j).natDegree - 1)).trans hb1
      omega
    · have := (monotone_countPrim (by omega : (p' j).natDegree ≤ (p j).natDegree - 1)).trans ha1
      omega

/-- All `IsSobolPrimitiveTuple` tuples of length `s` have identical quality-parameter degree sum
`∑ j, ((p j).natDegree - 1)`. -/
theorem IsSobolPrimitiveTuple.sum_natDegree_sub_one_eq {s : ℕ} {p p' : Fin s → (ZMod 2)[X]}
    (hp : IsSobolPrimitiveTuple p) (hp' : IsSobolPrimitiveTuple p') :
    ∑ j : Fin s, ((p j).natDegree - 1) = ∑ j : Fin s, ((p' j).natDegree - 1) :=
  Finset.sum_congr rfl fun j _ ↦ by rw [hp.natDegree_eq hp' j]

/-- Generating matrix entry `c_{j, k, l}` (0-indexed) of Niederreiter's construction associated
to `p : Fin s → (ZMod 2)[X]`. -/
noncomputable def niederreiterEntry {s : ℕ} (p : Fin s → (ZMod 2)[X]) (j : Fin s)
    (k l : ℕ) : ZMod 2 :=
  let e := (p j).natDegree
  if e = 0 then 0
  else QMC.laurentCoeff (p j ^ (k / e + 1)) (Polynomial.X ^ (e - k % e - 1)) (l + 1)

lemma niederreiterEntry_def {s : ℕ} (p : Fin s → (ZMod 2)[X]) (j : Fin s) (k l : ℕ) :
    niederreiterEntry p j k l =
      let e := (p j).natDegree
      if e = 0 then 0
      else QMC.laurentCoeff (p j ^ (k / e + 1)) (Polynomial.X ^ (e - k % e - 1)) (l + 1) := by rfl

/-- The generating matrices in Niederreiter's construction are upper triangular:
`niederreiterEntry p j k l = 0` for all `k > l`. -/
theorem niederreiterEntry_eq_zero_of_gt {s : ℕ} (p : Fin s → (ZMod 2)[X]) (j : Fin s)
    {k l : ℕ} (hkl : l < k) : niederreiterEntry p j k l = 0 := by
  rw [niederreiterEntry_def]; dsimp only; set e := (p j).natDegree
  by_cases he : e = 0; · simp [he]
  · simp only [he, ↓reduceIte]; have hp0 : p j ≠ 0 := fun h0 ↦ he (by simp [e, h0])
    have he1 : 1 ≤ e := Nat.pos_of_ne_zero he; have hrem := Nat.mod_lt k he1
    have hdiv_mod : (k / e) * e + k % e = k := by rw [mul_comm]; exact Nat.div_add_mod k e
    have hmul_e : (k / e + 1) * e = (k / e) * e + e := by ring
    have hdeg_lt : (Polynomial.X ^ (e - k % e - 1) * Polynomial.X ^ (l + 1) :
        (ZMod 2)[X]).degree < (p j ^ (k / e + 1)).degree := by
      have hnum_ne := mul_ne_zero (pow_ne_zero (e - k % e - 1) (X_ne_zero : (Polynomial.X :
        (ZMod 2)[X]) ≠ 0)) (pow_ne_zero (l + 1) X_ne_zero)
      rw [Polynomial.degree_eq_natDegree hnum_ne,
        Polynomial.degree_eq_natDegree (pow_ne_zero _ hp0),
        Polynomial.natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ X_ne_zero),
        Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow, Polynomial.natDegree_pow,
        show (p j).natDegree = e from rfl]
      exact_mod_cast (by omega : (e - k % e - 1) + (l + 1) < (k / e + 1) * e)
    rw [QMC.laurentCoeff_def, (Polynomial.div_eq_zero_iff (pow_ne_zero _ hp0)).2 hdeg_lt,
      Polynomial.coeff_zero]

/-- Infinite digital sequence generating matrix family for Niederreiter's construction. -/
noncomputable def niederreiterSeq {s : ℕ} (p : Fin s → (ZMod 2)[X]) : DigitalSeqMatrix s where
  entry := niederreiterEntry p
  col_finite j l := ⟨l + 1, fun k hk ↦ niederreiterEntry_eq_zero_of_gt p j (by omega)⟩

@[simp] lemma niederreiterSeq_entry {s : ℕ} (p : Fin s → (ZMod 2)[X]) (j : Fin s) (k l : ℕ) :
    (niederreiterSeq p).entry j k l = niederreiterEntry p j k l := by rfl

private lemma laurentCoeff_mul_right {P Q A : (ZMod 2)[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) (ℓ : ℕ) :
    QMC.laurentCoeff (P * Q) (A * Q) ℓ = QMC.laurentCoeff P A ℓ := by
  rw [QMC.laurentCoeff_def, QMC.laurentCoeff_def]
  have h1 := EuclideanDomain.div_add_mod (A * X ^ ℓ) P
  have hmul : A * Q * X ^ ℓ = (P * Q) * ((A * X ^ ℓ) / P) + ((A * X ^ ℓ) % P) * Q := by
    rw [mul_right_comm]; linear_combination (congrArg (· * Q) h1.symm)
  have hdeg : (((A * X ^ ℓ) % P) * Q).degree < (P * Q).degree := by
    by_cases hrem : (A * X ^ ℓ) % P = 0
    · rw [hrem, zero_mul, Polynomial.degree_zero,
        Polynomial.degree_eq_natDegree (mul_ne_zero hP hQ)]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_mul, Polynomial.degree_mul, Polynomial.degree_eq_natDegree hQ]
      exact WithBot.add_lt_add_right (by simp) (EuclideanDomain.mod_lt _ hP)
  have hdiff : (P * Q) * ((A * Q * X ^ ℓ) / (P * Q) - (A * X ^ ℓ) / P) =
      ((A * X ^ ℓ) % P) * Q - (A * Q * X ^ ℓ) % (P * Q) := by
    linear_combination hmul + EuclideanDomain.div_add_mod (A * Q * X ^ ℓ) (P * Q)
  rw [show (A * Q * X ^ ℓ) / (P * Q) = (A * X ^ ℓ) / P from by
    by_contra hne; have hle := Polynomial.degree_le_mul_left (P * Q) (sub_ne_zero.2 hne)
    rw [hdiff] at hle; exact not_lt_of_ge hle (lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
      (max_lt hdeg (EuclideanDomain.mod_lt (A * Q * X ^ ℓ) (mul_ne_zero hP hQ))))]

private lemma zmod2_monic_of_ne_zero {f : (ZMod 2)[X]} (hf : f ≠ 0) : f.Monic :=
  (zmod2_eq_zero_or_one f.leadingCoeff).resolve_left (Polynomial.leadingCoeff_ne_zero.2 hf)

private lemma isCoprime_of_irreducible_ne {p q : (ZMod 2)[X]}
    (hp : Irreducible p) (hq : Irreducible q) (hpq : p ≠ q) : IsCoprime p q := by
  obtain ⟨u, hu⟩ : IsUnit (EuclideanDomain.gcd p q) := by
    rcases hp.dvd_iff.1 (EuclideanDomain.gcd_dvd_left p q) with hu | hassoc
    · exact hu
    · exfalso; rcases hq.dvd_iff.1 (hassoc.dvd.trans (EuclideanDomain.gcd_dvd_right p q)) with
          hpu | hpq'
      · exact hp.not_isUnit hpu
      · exact hpq (Polynomial.eq_of_monic_of_associated (zmod2_monic_of_ne_zero hp.ne_zero)
          (zmod2_monic_of_ne_zero hq.ne_zero) hpq'.symm)
  refine ⟨EuclideanDomain.gcdA p q * (u⁻¹ : (ZMod 2)[X]ˣ),
    EuclideanDomain.gcdB p q * (u⁻¹ : (ZMod 2)[X]ˣ), ?_⟩
  calc (EuclideanDomain.gcdA p q * (u⁻¹ : (ZMod 2)[X]ˣ)) * p +
        (EuclideanDomain.gcdB p q * (u⁻¹ : (ZMod 2)[X]ˣ)) * q
      = (p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q) * (u⁻¹ : (ZMod 2)[X]ˣ) := by
          ring
    _ = (u : (ZMod 2)[X]) * (u⁻¹ : (ZMod 2)[X]ˣ) := by rw [← EuclideanDomain.gcd_eq_gcd_ab, ← hu]
    _ = 1 := Units.mul_inv u

private lemma nederreiter_poly_coeff_zero {e d i : ℕ} (he : 1 ≤ e) (p : (ZMod 2)[X])
    (hp : Irreducible p) (hp_deg : p.natDegree = e) (c : ℕ → ZMod 2)
    (hr_le_i : ∀ r < d, r / e + 1 ≤ i)
    (hB0 : (∑ r ∈ Finset.range d,
      Polynomial.C (c r) * Polynomial.X ^ (e - r % e - 1) * p ^ (i - (r / e + 1))) = 0) :
    ∀ r < d, c r = 0 := by
  subst hp_deg; intro r hr; by_contra hcr
  let active := (Finset.range d).filter (fun r' ↦ c r' ≠ 0)
  let i_max := active.sup (fun r' ↦ r' / p.natDegree + 1)
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := Finset.exists_mem_eq_sup active
    ⟨r, Finset.mem_filter.2 ⟨Finset.mem_range.2 hr, hcr⟩⟩ (fun r' ↦ r' / p.natDegree + 1)
  have hr₀_lt := Finset.mem_range.1 (Finset.mem_filter.1 hr₀_mem).1
  have hi_max_le : i_max ≤ i := by dsimp only [i_max]; rw [hr₀_eq]; exact hr_le_i r₀ hr₀_lt
  let R_part := ∑ r' ∈ Finset.range d, if r' / p.natDegree + 1 < i_max then
    Polynomial.C (c r') * Polynomial.X ^ (p.natDegree - r' % p.natDegree - 1) *
      p ^ (i_max - (r' / p.natDegree + 1) - 1) else 0
  let Q_part := ∑ r' ∈ Finset.range d, if r' / p.natDegree + 1 = i_max then
    Polynomial.C (c r') * Polynomial.X ^ (p.natDegree - r' % p.natDegree - 1) else 0
  have hB_fac : (∑ r' ∈ Finset.range d, Polynomial.C (c r') *
        Polynomial.X ^ (p.natDegree - r' % p.natDegree - 1) * p ^ (i - (r' / p.natDegree + 1))) =
      p ^ (i - i_max) * (p * R_part + Q_part) := by
    dsimp only [R_part, Q_part]; rw [mul_add, ← mul_assoc (p ^ (i - i_max)) p _,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r' hr' ↦ ?_; by_cases hcr' : c r' = 0; · simp [hcr']
    · have hle : r' / p.natDegree + 1 ≤ i_max :=
        Finset.le_sup (f := fun r' ↦ r' / p.natDegree + 1) (Finset.mem_filter.2 ⟨hr', hcr'⟩)
      rcases lt_or_eq_of_le hle with hlt | heq
      · simp only [hlt, ↓reduceIte, show ¬ r' / p.natDegree + 1 = i_max by omega, mul_zero,
          add_zero]
        rw [show p ^ (i - (r' / p.natDegree + 1)) = p ^ (i - i_max) * p *
          p ^ (i_max - (r' / p.natDegree + 1) - 1) by
            rw [mul_assoc, ← pow_succ', ← pow_add]; congr 1; omega]; ring
      · simp only [heq, lt_self_iff_false, ↓reduceIte, mul_zero, zero_add]; ring
  rw [hB_fac, mul_eq_zero] at hB0
  have hQ_dvd : p ∣ Q_part :=
    ⟨-R_part, by linear_combination hB0.resolve_left (pow_ne_zero _ hp.ne_zero)⟩
  have hQ_coeff : Q_part.coeff (p.natDegree - r₀ % p.natDegree - 1) = c r₀ := by
    dsimp only [Q_part]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single r₀]
    · rw [ite_eq_left_iff.2 fun hne ↦ absurd hr₀_eq.symm hne]; simp
    · intro r' _ hne; by_cases heq : r' / p.natDegree + 1 = i_max
      · have h1 := Nat.mod_lt r' he; have h2 := Nat.mod_lt r₀ he
        have hrem : r' % p.natDegree ≠ r₀ % p.natDegree := fun hrem ↦ hne (by
          rw [← Nat.div_add_mod r' p.natDegree, ← Nat.div_add_mod r₀ p.natDegree,
            show r' / p.natDegree = r₀ / p.natDegree by omega, hrem])
        simp only [heq, ↓reduceIte, Polynomial.coeff_C_mul_X_pow]
        exact ite_eq_right_iff.2 fun h ↦ absurd h (by omega)
      · simp [heq]
    · exact fun h ↦ absurd (Finset.mem_range.2 hr₀_lt) h
  have hQ_ne : Q_part ≠ 0 :=
    fun hQ0 ↦ (Finset.mem_filter.1 hr₀_mem).2 (by rw [← hQ_coeff, hQ0, Polynomial.coeff_zero])
  have hQ_deg : Q_part.degree < p.degree := by
    rw [Polynomial.degree_eq_natDegree hp.ne_zero]
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun r' _ ↦ ?_)
    split_ifs
    · by_cases hcr' : c r' = 0; · simp [hcr']
      · rw [Polynomial.degree_eq_natDegree (mul_ne_zero (Polynomial.C_ne_zero.2 hcr')
            (pow_ne_zero _ X_ne_zero)), Polynomial.natDegree_C_mul_X_pow _ _ hcr']
        exact Nat.cast_lt.2 (by have := Nat.mod_lt r' he; omega)
    · simp
  exact not_lt_of_ge (Polynomial.degree_le_of_dvd hQ_dvd hQ_ne) hQ_deg

/-- Niederreiter's theorem: for any pairwise distinct irreducible polynomials
`p : Fin s → (ZMod 2)[X]` of degree `≥ 1`, `niederreiterSeq p` is an order-`1` digital
`(t, s)`-sequence with `t = ∑ j, ((p j).natDegree - 1)`. -/
theorem niederreiterSeq_isOrderOne {s : ℕ} (p : Fin s → (ZMod 2)[X])
    (hp_deg : ∀ j, 1 ≤ (p j).natDegree) (hp_irred : ∀ j, Irreducible (p j))
    (hp_inj : Function.Injective p) :
    IsOrderAlphaDigitalSeq 1 (∑ j : Fin s, ((p j).natDegree - 1)) (niederreiterSeq p) := by
  let t := ∑ j : Fin s, ((p j).natDegree - 1); refine ⟨le_rfl, fun m hm ↦ ?_⟩
  have htm : t < m := by simpa using hm
  have hnet_m : IsOrderAlphaDigitalNet 1 t ((niederreiterSeq p).truncNet m m) := by
    refine ⟨le_rfl, by omega, by rw [one_mul], by rw [one_mul]; exact htm.le, fun S hS ↦ ?_⟩
    rw [one_mul] at hS; rw [Fintype.linearIndependent_iff]; intro a ha
    let d : Fin s → ℕ := fun j ↦ rowWeight 1 (S j)
    let c : Fin s → ℕ → ZMod 2 := fun j r ↦
      if hr : r < m then if hrs : (⟨r, hr⟩ : Fin m) ∈ S j then a ⟨j, ⟨⟨r, hr⟩, hrs⟩⟩ else 0
      else 0
    have hdj_le : ∀ j, d j ≤ m := fun j ↦ by
      by_cases hne : (S j).Nonempty
      · rw [show d j = rowWeight 1 (S j) from rfl, rowWeight_one_eq_max_succ hne]
        exact ((S j).max' hne).2
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [d, hne]
    have hsum_col : ∀ l : Fin m,
        ∑ j : Fin s, ∑ r ∈ Finset.range (d j), c j r * niederreiterEntry p j r l.1 = 0 :=
      fun l ↦ by
        have ha_l : ∑ j : Fin s, ∑ r : S j, a ⟨j, r⟩ * niederreiterEntry p j r.1.1 l.1 = 0 := by
          simpa [Finset.sum_apply, Fintype.sum_sigma] using congr_fun ha l
        rw [← ha_l]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsub : (S j).image Fin.val ⊆ Finset.range (d j) := fun _ hr ↦ by
          rcases Finset.mem_image.1 hr with ⟨r', hr', rfl⟩
          have hw := rowWeight_subset 1 (Finset.singleton_subset_iff.2 hr')
          rw [rowWeight_singleton, ite_eq_right_iff.2 (by omega)] at hw; exact Finset.mem_range.2 hw
        rw [← Finset.sum_subset hsub fun r hr hnot ↦ by
          have hrm := (Finset.mem_range.1 hr).trans_le (hdj_le j)
          simp [c, hrm, show (⟨r, hrm⟩ : Fin m) ∉ S j from
            fun h ↦ hnot (Finset.mem_image_of_mem _ h)],
          Finset.sum_image (fun _ _ _ _ h ↦ Fin.val_injective h), ← Finset.sum_coe_sort (S j)]
        exact Finset.sum_congr rfl fun r _ ↦ by simp [c, r.2, r.1.2]
    let e : Fin s → ℕ := fun j ↦ (p j).natDegree
    let i : Fin s → ℕ := fun j ↦ (d j + e j - 1) / e j
    have hi_deg : ∀ j, i j * e j ≤ d j + (e j - 1) := fun j ↦ by
      have := hp_deg j; have := Nat.div_mul_le_self (d j + e j - 1) (e j); dsimp only [i]; omega
    have hr_le_i : ∀ (j : Fin s) (r : ℕ), r < d j → r / e j + 1 ≤ i j := fun j r hr ↦ by
      rw [show r / e j + 1 = (r + e j) / e j from (Nat.add_div_right r (hp_deg j)).symm]
      exact Nat.div_le_div_right (by omega)
    let B : Fin s → (ZMod 2)[X] := fun j ↦ ∑ r ∈ Finset.range (d j),
      Polynomial.C (c j r) * Polynomial.X ^ (e j - r % e j - 1) * p j ^ (i j - (r / e j + 1))
    have hB_laurent : ∀ (j : Fin s) (l : ℕ), QMC.laurentCoeff (p j ^ i j) (B j) (l + 1) =
        ∑ r ∈ Finset.range (d j), c j r * niederreiterEntry p j r l := fun j l ↦ by
      have hp0 := (hp_irred j).ne_zero; rw [QMC.laurentCoeff_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [niederreiterEntry_def]
      simp only [show (p j).natDegree = e j from rfl,
        show e j ≠ 0 by exact Nat.ne_of_gt (hp_deg j), ↓reduceIte]
      have hpow : p j ^ i j = p j ^ (r / e j + 1) * p j ^ (i j - (r / e j + 1)) := by
        rw [← pow_add, Nat.add_sub_of_le (hr_le_i j r (Finset.mem_range.1 hr))]
      rw [mul_assoc, QMC.laurentCoeff_smul, hpow,
        laurentCoeff_mul_right (pow_ne_zero _ hp0) (pow_ne_zero _ hp0)]
    have hB_deg : ∀ j : Fin s, (B j).degree < (p j ^ i j).degree := fun j ↦ by
      have hp0 := (hp_irred j).ne_zero
      rw [Polynomial.degree_eq_natDegree (pow_ne_zero _ hp0), Polynomial.natDegree_pow]
      refine (Polynomial.degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun r hr ↦ ?_)
      by_cases hcr : c j r = 0
      · rw [hcr, map_zero, zero_mul, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · have hri := hr_le_i j r (Finset.mem_range.1 hr); have he_eq : (p j).natDegree = e j := rfl
        have hi1 : 1 ≤ i j := (Nat.succ_le_succ (Nat.zero_le _)).trans hri
        have h1 := mul_ne_zero (Polynomial.C_ne_zero.2 hcr)
          (pow_ne_zero (e j - r % e j - 1) X_ne_zero)
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero h1 (pow_ne_zero _ hp0)),
          Polynomial.natDegree_mul h1 (pow_ne_zero _ hp0), Polynomial.natDegree_C_mul_X_pow _ _ hcr,
          Polynomial.natDegree_pow, he_eq]
        have hrem := Nat.mod_lt r (hp_deg j); rw [he_eq] at hrem
        have hmul_le := Nat.mul_le_mul_right (e j)
          (Nat.sub_le_sub_left (Nat.succ_le_succ (Nat.zero_le (r / e j))) (i j))
        have h1' : i j * e j = (i j - 1) * e j + e j := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hi1]
        exact Nat.cast_lt.2 (by
          calc (e j - r % e j - 1) + (i j - (r / e j + 1)) * e j
              ≤ (e j - 1) + (i j - 1) * e j := Nat.add_le_add (by omega) hmul_le
            _ < e j + (i j - 1) * e j := by have := hp_deg j; omega
            _ = i j * e j := by rw [add_comm, ← h1'])
    let P_all := ∏ j : Fin s, p j ^ i j
    let Q : Fin s → (ZMod 2)[X] := fun j ↦ ∏ j' ∈ Finset.univ.erase j, p j' ^ i j'
    have hP_ne : P_all ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ ↦ pow_ne_zero _ (hp_irred j).ne_zero
    have hQ_ne : ∀ j, Q j ≠ 0 := fun j ↦
      Finset.prod_ne_zero_iff.2 fun j' _ ↦ pow_ne_zero _ (hp_irred j').ne_zero
    have hPQ : ∀ j, P_all = p j ^ i j * Q j := fun j ↦
      (Finset.mul_prod_erase Finset.univ (fun j' ↦ p j' ^ i j') (Finset.mem_univ j)).symm
    have hP_deg : P_all.natDegree ≤ m := by
      rw [Polynomial.natDegree_prod _ _ fun j _ ↦ pow_ne_zero _ (hp_irred j).ne_zero]
      calc ∑ j : Fin s, (p j ^ i j).natDegree = ∑ j : Fin s, i j * e j :=
            Finset.sum_congr rfl fun j _ ↦ Polynomial.natDegree_pow (p j) (i j)
        _ ≤ ∑ j : Fin s, (d j + (e j - 1)) := Finset.sum_le_sum fun j _ ↦ hi_deg j
        _ ≤ (m - t) + t := by rw [Finset.sum_add_distrib]; exact Nat.add_le_add_right hS t
        _ = m := Nat.sub_add_cancel htm.le
    have hP_dvd : P_all ∣ ∑ j : Fin s, B j * Q j := by
      rw [QMC.dvd_iff_forall_laurentCoeff_eq_zero hP_ne rfl]; intro ℓ hℓ
      have hℓ_lt : ℓ - 1 < m := by have := Finset.mem_Icc.1 hℓ; omega
      have hterm : ∀ j : Fin s, QMC.laurentCoeff P_all (B j * Q j) ((ℓ - 1) + 1) =
          QMC.laurentCoeff (p j ^ i j) (B j) ((ℓ - 1) + 1) := fun j ↦ by
        rw [hPQ j]; exact laurentCoeff_mul_right (pow_ne_zero _ (hp_irred j).ne_zero) (hQ_ne j) _
      rw [show ℓ = (ℓ - 1) + 1 by have := (Finset.mem_Icc.1 hℓ).1; omega, QMC.laurentCoeff_sum]
      simp_rw [hterm, hB_laurent]; exact hsum_col ⟨ℓ - 1, hℓ_lt⟩
    have hB_zero : ∀ j : Fin s, B j = 0 := fun j ↦ by
      have h1 : p j ^ i j ∣ ∑ j : Fin s, B j * Q j := (dvd_mul_right _ (Q j)).trans (hPQ j ▸ hP_dvd)
      have h2 : p j ^ i j ∣ ∑ j' ∈ Finset.univ.erase j, B j' * Q j' := Finset.dvd_sum fun j' hj' ↦
        (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2
          ⟨(Finset.ne_of_mem_erase hj').symm, Finset.mem_univ _⟩)).mul_left _
      have h3 : p j ^ i j ∣ B j * Q j := (dvd_add_left h2).1 (by
        rwa [Finset.add_sum_erase Finset.univ (fun j' ↦ B j' * Q j') (Finset.mem_univ j)])
      have hcop : IsCoprime (p j ^ i j) (Q j) := IsCoprime.prod_right fun j' hj' ↦
        (isCoprime_of_irreducible_ne (hp_irred j) (hp_irred j')
          fun h ↦ (Finset.ne_of_mem_erase hj').symm (hp_inj h)).pow
      by_contra hBne; exact not_lt_of_ge
        (Polynomial.degree_le_of_dvd (hcop.dvd_of_dvd_mul_right h3) hBne) (hB_deg j)
    intro ⟨j, ⟨r, hr⟩⟩
    have hrm : r.1 < d j := by
      have hw := rowWeight_subset 1 (Finset.singleton_subset_iff.2 hr)
      rwa [rowWeight_singleton, ite_eq_right_iff.2 (by omega)] at hw
    simpa [c, r.2, hr] using nederreiter_poly_coeff_zero (hp_deg j) (p j) (hp_irred j) rfl
      (c j) (hr_le_i j) (hB_zero j) r.1 hrm
  rw [show (niederreiterSeq p).truncNet (1 * m) m =
      ((niederreiterSeq p).truncNet m m).restrictRows (1 * m) (one_mul m).le from by ext; rfl]
  exact hnet_m.restrictRows (one_mul m).le le_rfl

/-- Explicit interlaced Sobol' higher-order digital sequence of order `α` in dimension `d`. -/
noncomputable def interlacedSobolSeq (d α : ℕ) : DigitalSeqMatrix d :=
  interlaceSeqMatrix α (niederreiterSeq (fun j : Fin (α * d) ↦ sobolPoly j.1))

/-- Upper-triangular sparsity of the interlaced Niederreiter generating matrices: entries vanish
whenever `k ≥ α * (l + 1)` (i.e. row index exceeds `α` times column index). -/
theorem interlace_niederreiter_entry_eq_zero {d α : ℕ} (hα : 1 ≤ α)
    (p : Fin (α * d) → (ZMod 2)[X]) (j : Fin d) {k l : ℕ} (hkl : α * (l + 1) ≤ k) :
    (interlaceSeqMatrix α (niederreiterSeq p)).entry j k l = 0 := by
  rw [interlaceSeqMatrix_entry hα, niederreiterSeq_entry]
  exact niederreiterEntry_eq_zero_of_gt p _ ((Nat.le_div_iff_mul_le hα).2 (by linarith))

/-- Upper-triangular sparsity for `interlacedSobolSeq`: entries vanish for `k ≥ α * (l + 1)`. -/
theorem interlacedSobolSeq_entry_eq_zero {d α : ℕ} (hα : 1 ≤ α) (j : Fin d) {k l : ℕ}
    (hkl : α * (l + 1) ≤ k) : (interlacedSobolSeq d α).entry j k l = 0 :=
  interlace_niederreiter_entry_eq_zero hα _ j hkl

/-- The interlaced Sobol' sequence `interlacedSobolSeq d α` is an order-`α` digital
`(t, d)`-sequence with
`t = α * (∑ j : Fin (α * d), ((sobolPoly j.1).natDegree - 1)) + d * α.choose 2`. -/
theorem interlacedSobolSeq_isOrderAlpha (d α : ℕ) (hα : 1 ≤ α) :
    IsOrderAlphaDigitalSeq α
      (α * (∑ j : Fin (α * d), ((sobolPoly j.1).natDegree - 1)) + d * α.choose 2)
      (interlacedSobolSeq d α) :=
  interlaceSeqMatrix_isOrderAlpha hα (niederreiterSeq_isOrderOne
    (fun j : Fin (α * d) ↦ sobolPoly j.1)
    (fun j ↦ if hj : j.1 = 0 then by simp [hj]
      else (isPrimitivePoly_sobolPoly (Nat.pos_of_ne_zero hj)).1)
    (fun j ↦ if hj : j.1 = 0 then by simp only [hj, sobolPoly_zero]; exact Polynomial.irreducible_X
      else (isPrimitivePoly_sobolPoly (Nat.pos_of_ne_zero hj)).2.2.1)
    fun a b hab ↦ Fin.ext (sobolPoly_injective hab))

/-! ### 5. Non-Vacuity and Concrete Benchmark Witnesses -/

/-- Witness: `X + 1 ∈ (ZMod 2)[X]` is a primitive polynomial of degree `1`, whereas `X` is not
primitive. -/
theorem isPrimitivePoly_X_add_one :
    IsPrimitivePoly (Polynomial.X + 1 : (ZMod 2)[X]) ∧
      ¬ IsPrimitivePoly (Polynomial.X : (ZMod 2)[X]) := by
  refine ⟨⟨by simp, Polynomial.monic_X_add_C (1 : ZMod 2), ?_, ?_⟩, not_isPrimitivePoly_X⟩
  · rw [show (Polynomial.X + 1 : (ZMod 2)[X]) = Polynomial.X - Polynomial.C (1 : ZMod 2) by
      rw [sub_eq_add_neg, ← map_neg, show -(1 : ZMod 2) = 1 by decide]; rfl]
    exact Polynomial.irreducible_X_sub_C (1 : ZMod 2)
  · have hroot : AdjoinRoot.root (Polynomial.X + 1 : (ZMod 2)[X]) = 1 := by
      have hev := AdjoinRoot.eval₂_root (Polynomial.X + 1 : (ZMod 2)[X])
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_one] at hev
      have h1 : (1 : AdjoinRoot (Polynomial.X + 1 : (ZMod 2)[X])) + 1 = 0 := by
        rw [← map_one (AdjoinRoot.of _), ← map_add, (by decide : (1 : ZMod 2) + 1 = 0), map_zero]
      linear_combination hev - h1
    rw [hroot, orderOf_one, show (Polynomial.X + 1 : (ZMod 2)[X]) =
      Polynomial.X + Polynomial.C 1 from rfl, Polynomial.natDegree_X_add_C]; norm_num

/-- Witness: for the 1D digital `(0, 1, 1)`-net with generating matrix `[1]`, the dual net
predicate `inDualNet` is nontrivial and not universal (`k = 0` belongs, `k = 1` does not). -/
theorem exists_mem_and_not_mem_inDualNet :
    ∃ (C : DigitalNet 1 1 1) (k₁ k₂ : Fin 1 → ℕ),
      inDualNet C k₁ ∧ ¬ inDualNet C k₂ ∧ IsOrderAlphaDigitalNet 1 0 C := by
  let C : DigitalNet 1 1 1 := fun _ _ _ ↦ 1; refine ⟨C, 0, fun _ ↦ 1, zero_inDualNet C, ?_, ?_⟩
  · rw [inDualNet_def]; intro h; have h0 := congr_fun h 0
    rw [Fin.sum_univ_one, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply,
      QMC.digit_def] at h0; norm_num [C] at h0
  · refine ⟨le_rfl, le_rfl, le_rfl, Nat.zero_le _, fun S _ ↦ ?_⟩
    rw [Fintype.linearIndependent_iff]; intro a ha ⟨j, ⟨r, hr⟩⟩
    obtain rfl : j = 0 := Fin.ext (by omega); obtain rfl : r = 0 := Fin.ext (by omega)
    have ha0 := congr_fun ha 0; rw [Fintype.sum_sigma, Fin.sum_univ_one, Finset.sum_apply] at ha0
    rw [Fintype.sum_eq_single ⟨0, hr⟩ fun ⟨y, _⟩ hy ↦
      absurd (Subtype.ext (Fin.ext (by omega))) hy] at ha0; simpa [C] using ha0

/-- Witness: `interlacedSobolSeq 2 5` is an order-`5` digital `(t, 2)`-sequence with
upper-triangular sparsity at `k ≥ 5 * (l + 1)`. -/
theorem interlacedSobolSeq_witness_orderFive :
    (∃ t, IsOrderAlphaDigitalSeq 5 t (interlacedSobolSeq 2 5)) ∧
      (∀ (j : Fin 2) (k l : ℕ), 5 * (l + 1) ≤ k → (interlacedSobolSeq 2 5).entry j k l = 0) :=
  ⟨⟨_, interlacedSobolSeq_isOrderAlpha 2 5 (by omega)⟩,
   fun j _ _ hkl ↦ interlacedSobolSeq_entry_eq_zero (by omega) j hkl⟩

end Papers.arxiv_2212_05747
