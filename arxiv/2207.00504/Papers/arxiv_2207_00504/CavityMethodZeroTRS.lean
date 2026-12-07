module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Braunstein, Louise Budzynski,
   Stefano Crotti, Federico Ricci-Tersenghi, "The closest vector problem and the
   zero-temperature p-spin landscape for lossy compression", arXiv:2207.00504 (v2),
   https://arxiv.org/abs/2207.00504, DOI: https://doi.org/10.1103/PhysRevE.106.054101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2207_00504.AlgorithmicEnsemble
public import Papers.arxiv_2207_00504.BetheEnergy
public import Papers.arxiv_2207_00504.CavityMethodRS
public import Papers.arxiv_2207_00504.Model

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Zero-Temperature Replica-Symmetric Cavity Equations and Bethe Energy

This module formalizes the zero-temperature Replica-Symmetric (RS) distributional cavity
formalism for softened binary XORSAT / closest vector lossy compression (`arXiv:2207.00504v2`,
Appendix B.2, ) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Integer message laws and bit/spin conversion (`IsIntProbOn`, `spinOfBitInt`,
   `zeroTDistortion`)**: Probability laws on finite integer supports and integer spins `±1`.
2. **Zero-`T` RS distributional fixed-point equations (`zeroTRSVarMap`, `zeroTRSFactorMap`,
   `IsZeroTRSFixedPoint`)**: Proves support/normalization preservation on `spVarDomain dMax J`
   and `spDomain J`, as well as parity-symmetry preservation (`p(-z) = p(z)`, `q(-z) = q(z)`).
3. **Convolution representation (`intConv`, `intConvIter`, `zeroTRSVarMap_eq_conv`)**: Rewrites
   the variable update as a mixture of iterated discrete convolutions with the source law
   `p₀ = (δ₁ + δ_{-1}) / 2`.
4. **Tail formula and `u = J` boundary repair (`zeroTRSFactorMap_zero`, `zeroTRSFactorMap_pos_lt`,
   `zeroTRSFactorMap_eq_J`)**: Derives the closed-form cumulative tail formula for symmetric
   factor updates at `u = 0` and `0 < u < J`, and repairs the boundary case `u = J` where all
   `|h_j| ≥ J` accumulate onto `u = J`.
5. **Zero-`T` RS Bethe energy (`eBetheVar`, `eBetheFactorSoft`, `eBetheEdge`, `zeroTRSEnergy`)**:
   Averages the softened Bethe energy terms over `(p, q)`.
6. **Exact `(2, 2)`-regular rational witness and errata refutations**: Exhibits an explicit fixed
   point for `J = 1` with `E^{rs} = -1 / 3` and `D^{rs} = 1 / 3`, and refutes literal `(248)`
   (wrong residual degree indexing) and unclipped `(254)` at `u = J`.

## Source correspondence

* `sections/cavity_method_equations.tex:225-267`: Zero-temperature RS distributional equations
  `(239)-(241)`, convolution identity `(248)`, tail equations `(254)-(255)`, and RS Bethe energy
  `(262)-(264)`.

## Formalization Notes

* `sections/cavity_method_equations.tex:248` writes `∑_{d=1}^{d_{max}} \tilde{λ}_d (...)` using
  total-degree weights `endDegreeResidual` and `d`-fold convolution `q^{⊗ d}` instead of the
  excess-degree weights `excessDegreeResidual` over `d = 0..d_{max}-1` (`(239)`). Refuted by
  `exists_literalEq248_ne_zeroTRSVarMap`.
* `sections/cavity_method_equations.tex:254` applies `[∑_{h ≥ u} p(h)]^k - [∑_{h > u} p(h)]^k`
  for all `u > 0`, failing at the cutoff boundary `u = J` (`zeroTRSFactorMap_eq_J`). Refuted by
  `exists_literalEq254_ne_zeroTRSFactorMap`.
-/

public section

namespace Papers.arxiv_2207_00504

open CodingTheory Finset

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

private lemma zmod2_sum_univ (f : ZMod 2 → ℝ) : ∑ x : ZMod 2, f x = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private lemma neg_mem_spDomain {J : ℕ} {z : ℤ} (hz : z ∈ spDomain J) : -z ∈ spDomain J := by
  rw [mem_spDomain_iff] at hz ⊢; omega

private lemma neg_mem_spVarDomain {dMax J : ℕ} {z : ℤ} (hz : z ∈ spVarDomain dMax J) :
    -z ∈ spVarDomain dMax J := by
  rw [mem_spVarDomain_iff] at hz ⊢; omega

private def negSpDomainEquiv (J : ℕ) : ↥(spDomain J) ≃ ↥(spDomain J) where
  toFun u := ⟨-u.1, neg_mem_spDomain u.2⟩
  invFun u := ⟨-u.1, neg_mem_spDomain u.2⟩
  left_inv u := by ext; simp
  right_inv u := by ext; simp

private def negSpVarDomainEquiv (dMax J : ℕ) :
    ↥(spVarDomain dMax J) ≃ ↥(spVarDomain dMax J) where
  toFun h := ⟨-h.1, neg_mem_spVarDomain h.2⟩
  invFun h := ⟨-h.1, neg_mem_spVarDomain h.2⟩
  left_inv h := by ext; simp
  right_inv h := by ext; simp

private def finConsEquiv (α : Type*) (d : ℕ) : (α × (Fin d → α)) ≃ (Fin (d + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i ↦ f i.succ)
  left_inv p := by ext <;> simp
  right_inv f := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp

private def finOneEquiv (α : Type*) : α ≃ (Fin 1 → α) where
  toFun x _ := x
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := by ext i; rw [Fin.eq_zero i]

private def finTwoEquiv (α : Type*) : (α × α) ≃ (Fin 2 → α) where
  toFun p := ![p.1, p.2]
  invFun f := (f 0, f 1)
  left_inv _ := rfl
  right_inv f := by ext i; fin_cases i <;> rfl

private lemma negSpVarDomainEquiv_apply (dMax J : ℕ) (h : ↥(spVarDomain dMax J)) :
    (negSpVarDomainEquiv dMax J h).1 = -h.1 := rfl

private lemma finConsEquiv_zero {α : Type*} {d : ℕ} (p : α × (Fin d → α)) :
    finConsEquiv α d p 0 = p.1 := rfl

private lemma finConsEquiv_succ {α : Type*} {d : ℕ} (p : α × (Fin d → α)) (a : Fin d) :
    finConsEquiv α d p a.succ = p.2 a := rfl

private lemma finOneEquiv_apply {α : Type*} (x : α) (i : Fin 1) : finOneEquiv α x i = x := rfl

private lemma finTwoEquiv_apply_zero {α : Type*} (p : α × α) : finTwoEquiv α p 0 = p.1 := rfl

private lemma finTwoEquiv_apply_one {α : Type*} (p : α × α) : finTwoEquiv α p 1 = p.2 := rfl

private lemma fin2_inf'_univ (f : Fin 2 → ℝ) (hfin : (Finset.univ : Finset (Fin 2)).Nonempty) :
    (Finset.univ : Finset (Fin 2)).inf' hfin f = min (f 0) (f 1) := by
  refine le_antisymm ?_ ?_
  · exact le_min (Finset.inf'_le f (Finset.mem_univ 0)) (Finset.inf'_le f (Finset.mem_univ 1))
  · refine (Finset.le_inf'_iff hfin f).mpr fun j _ ↦ ?_
    fin_cases j
    · exact min_le_left _ _
    · exact min_le_right _ _

private lemma sum_coe_sort_prod {α : Type*} (S : Finset α) (f : α → α → ℝ) :
    (∑ x : ↥S, ∑ y : ↥S, f x.1 y.1) = ∑ x ∈ S, ∑ y ∈ S, f x y := by
  have hinner : ∀ x : ↥S, (∑ y : ↥S, f x.1 y.1) = ∑ y ∈ S, f x.1 y := fun x ↦
    Finset.sum_coe_sort S (f x.1)
  simp_rw [hinner]
  exact Finset.sum_coe_sort S (fun x ↦ ∑ y ∈ S, f x y)

/-! ### 1. Probability Laws on `ℤ` and Bit/Spin Conversion -/

section IntProbAndSpin

/-- A function `p : ℤ → ℝ` is a probability distribution supported on a finite set `S : Finset ℤ`
when it is everywhere nonnegative, vanishes outside `S`, and sums to `1` on `S`. -/
def IsIntProbOn (S : Finset ℤ) (p : ℤ → ℝ) : Prop :=
  (∀ z, 0 ≤ p z) ∧ (∀ z ∉ S, p z = 0) ∧ ∑ z ∈ S, p z = 1

/-- Definitional unfolding of `IsIntProbOn`. -/
theorem isIntProbOn_def (S : Finset ℤ) (p : ℤ → ℝ) :
    IsIntProbOn S p = ((∀ z, 0 ≤ p z) ∧ (∀ z ∉ S, p z = 0) ∧ ∑ z ∈ S, p z = 1) := by rfl

/-- Characterization of `IsIntProbOn`. -/
@[simp, grind =]
theorem isIntProbOn_iff (S : Finset ℤ) (p : ℤ → ℝ) :
    IsIntProbOn S p ↔ (∀ z, 0 ≤ p z) ∧ (∀ z ∉ S, p z = 0) ∧ ∑ z ∈ S, p z = 1 := by rfl

/-- Pointwise nonnegativity of a probability distribution on `ℤ`. -/
theorem IsIntProbOn.nonneg {S : Finset ℤ} {p : ℤ → ℝ} (hp : IsIntProbOn S p) (z : ℤ) :
    0 ≤ p z :=
  hp.1 z

/-- Vanishing outside the support `S` for a probability distribution on `ℤ`. -/
theorem IsIntProbOn.eq_zero_of_not_mem {S : Finset ℤ} {p : ℤ → ℝ} (hp : IsIntProbOn S p)
    {z : ℤ} (hz : z ∉ S) : p z = 0 :=
  hp.2.1 z hz

/-- Total mass normalization over `S` for a probability distribution on `ℤ`. -/
theorem IsIntProbOn.sum_eq_one {S : Finset ℤ} {p : ℤ → ℝ} (hp : IsIntProbOn S p) :
    ∑ z ∈ S, p z = 1 :=
  hp.2.2

/-- Every point mass of a probability distribution on `ℤ` is at most `1`. -/
theorem IsIntProbOn.le_one {S : Finset ℤ} {p : ℤ → ℝ} (hp : IsIntProbOn S p) (z : ℤ) :
    p z ≤ 1 := by
  by_cases hz : z ∈ S
  · calc p z ≤ ∑ w ∈ S, p w := Finset.single_le_sum (fun w _ ↦ hp.nonneg w) hz
      _ = 1 := hp.sum_eq_one
  · rw [hp.eq_zero_of_not_mem hz]
    norm_num

/-- Convert a binary bit `x : ZMod 2` into an integer Ising spin `±1`. -/
def spinOfBitInt (x : ZMod 2) : ℤ :=
  if x = 0 then 1 else -1

/-- Definitional unfolding of `spinOfBitInt`. -/
theorem spinOfBitInt_def : spinOfBitInt = fun x : ZMod 2 ↦ if x = 0 then (1 : ℤ) else -1 := by
  rfl

/-- Pointwise evaluation of `spinOfBitInt`. -/
@[simp, grind =]
theorem spinOfBitInt_apply (x : ZMod 2) :
    spinOfBitInt x = if x = 0 then 1 else -1 := by rfl

/-- Real coercion of `spinOfBitInt` agrees with `spinOfBit`. -/
theorem spinOfBitInt_cast_eq_spinOfBit (x : ZMod 2) : (spinOfBitInt x : ℝ) = spinOfBit x := by
  rcases zmod2_cases x with rfl | rfl <;> simp

/-- Integer Ising spins satisfy `|spinOfBitInt x| ≤ 1`. -/
theorem abs_spinOfBitInt_le_one (x : ZMod 2) : |spinOfBitInt x| ≤ 1 := by
  rcases zmod2_cases x with rfl | rfl <;> simp

/-- Zero-temperature average Hamming distortion `D = (1 + E) / 2` from average energy `E`. -/
noncomputable def zeroTDistortion (E : ℝ) : ℝ :=
  (1 + E) / 2

/-- Definitional unfolding of `zeroTDistortion`. -/
theorem zeroTDistortion_def : zeroTDistortion = fun E : ℝ ↦ (1 + E) / 2 := by rfl

/-- Pointwise evaluation of `zeroTDistortion`. -/
@[simp, grind =]
theorem zeroTDistortion_apply (E : ℝ) : zeroTDistortion E = (1 + E) / 2 := by rfl

end IntProbAndSpin

/-! ### 2. Zero-Temperature RS Distributional Updates and Fixed Points -/

section ZeroTRSUpdates

/-- Zero-temperature RS distributional update mapping factor-to-variable laws `q` on `[-J, J]`
to variable-to-factor message probabilities `p(h)`. -/
noncomputable def zeroTRSVarMap (lam : ℕ → ℝ) (dMax J : ℕ) (q : ℤ → ℝ) (h : ℤ) : ℝ :=
  ∑ d ∈ Finset.range dMax, excessDegreeResidual lam dMax d * (1 / 2) *
    ∑ y : ZMod 2, ∑ u : Fin d → ↥(spDomain J),
      (∏ a : Fin d, q (u a).1) *
        if h = fVarMSInt (spinOfBitInt y) (fun a ↦ (u a).1) then 1 else 0

/-- Definitional unfolding of `zeroTRSVarMap`. -/
theorem zeroTRSVarMap_def (lam : ℕ → ℝ) (dMax J : ℕ) (q : ℤ → ℝ) :
    zeroTRSVarMap lam dMax J q = fun h ↦
      ∑ d ∈ Finset.range dMax, excessDegreeResidual lam dMax d * (1 / 2) *
        ∑ y : ZMod 2, ∑ u : Fin d → ↥(spDomain J),
          (∏ a : Fin d, q (u a).1) *
            if h = fVarMSInt (spinOfBitInt y) (fun a ↦ (u a).1) then 1 else 0 := by rfl

/-- Pointwise evaluation of `zeroTRSVarMap`. -/
@[simp, grind =]
theorem zeroTRSVarMap_apply (lam : ℕ → ℝ) (dMax J : ℕ) (q : ℤ → ℝ) (h : ℤ) :
    zeroTRSVarMap lam dMax J q h =
      ∑ d ∈ Finset.range dMax, excessDegreeResidual lam dMax d * (1 / 2) *
        ∑ y : ZMod 2, ∑ u : Fin d → ↥(spDomain J),
          (∏ a : Fin d, q (u a).1) *
            if h = fVarMSInt (spinOfBitInt y) (fun a ↦ (u a).1) then 1 else 0 := by rfl

/-- Zero-temperature RS distributional update mapping variable-to-factor laws `p` on
`spVarDomain dMax J` to factor-to-variable message probabilities `q(u)`. -/
noncomputable def zeroTRSFactorMap (pDeg : ℕ → ℝ) (kMax dMax J : ℕ) (p : ℤ → ℝ)
    (u : ℤ) : ℝ :=
  ∑ k ∈ Finset.range kMax, excessDegreeResidual pDeg kMax k *
    ∑ h : Fin k → ↥(spVarDomain dMax J),
      (∏ j : Fin k, p (h j).1) * if u = fFactorMSInt J (fun j ↦ (h j).1) then 1 else 0

/-- Definitional unfolding of `zeroTRSFactorMap`. -/
theorem zeroTRSFactorMap_def (pDeg : ℕ → ℝ) (kMax dMax J : ℕ) (p : ℤ → ℝ) :
    zeroTRSFactorMap pDeg kMax dMax J p = fun u ↦
      ∑ k ∈ Finset.range kMax, excessDegreeResidual pDeg kMax k *
        ∑ h : Fin k → ↥(spVarDomain dMax J),
          (∏ j : Fin k, p (h j).1) *
            if u = fFactorMSInt J (fun j ↦ (h j).1) then 1 else 0 := by rfl

/-- Pointwise evaluation of `zeroTRSFactorMap`. -/
@[simp, grind =]
theorem zeroTRSFactorMap_apply (pDeg : ℕ → ℝ) (kMax dMax J : ℕ) (p : ℤ → ℝ) (u : ℤ) :
    zeroTRSFactorMap pDeg kMax dMax J p u =
      ∑ k ∈ Finset.range kMax, excessDegreeResidual pDeg kMax k *
        ∑ h : Fin k → ↥(spVarDomain dMax J),
          (∏ j : Fin k, p (h j).1) *
            if u = fFactorMSInt J (fun j ↦ (h j).1) then 1 else 0 := by rfl

/-- Zero-temperature RS distributional fixed-point equations `(p, q)`. -/
def IsZeroTRSFixedPoint (dMax kMax J : ℕ) (lam pDeg : ℕ → ℝ) (p q : ℤ → ℝ) : Prop :=
  (∀ h, p h = zeroTRSVarMap lam dMax J q h) ∧
    (∀ u, q u = zeroTRSFactorMap pDeg kMax dMax J p u)

/-- Definitional unfolding of `IsZeroTRSFixedPoint`. -/
theorem isZeroTRSFixedPoint_def (dMax kMax J : ℕ) (lam pDeg : ℕ → ℝ) (p q : ℤ → ℝ) :
    IsZeroTRSFixedPoint dMax kMax J lam pDeg p q =
      ((∀ h, p h = zeroTRSVarMap lam dMax J q h) ∧
        (∀ u, q u = zeroTRSFactorMap pDeg kMax dMax J p u)) := by rfl

/-- Characterization of `IsZeroTRSFixedPoint`. -/
@[simp, grind =]
theorem isZeroTRSFixedPoint_iff (dMax kMax J : ℕ) (lam pDeg : ℕ → ℝ) (p q : ℤ → ℝ) :
    IsZeroTRSFixedPoint dMax kMax J lam pDeg p q ↔
      (∀ h, p h = zeroTRSVarMap lam dMax J q h) ∧
        (∀ u, q u = zeroTRSFactorMap pDeg kMax dMax J p u) := by rfl

/-- `zeroTRSVarMap` preserves probability distributions, mapping laws supported on `spDomain J`
to laws supported on `spVarDomain dMax J`. -/
theorem isIntProbOn_zeroTRSVarMap {lam : ℕ → ℝ} {dMax J : ℕ} {q : ℤ → ℝ}
    (hq : IsIntProbOn (spDomain J) q) (hlam_nn : ∀ d ∈ Finset.Icc 1 dMax, 0 ≤ lam d)
    (havg : 0 < profileAvgDeg lam dMax) :
    IsIntProbOn (spVarDomain dMax J) (zeroTRSVarMap lam dMax J q) := by
  refine (isIntProbOn_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · intro h
    refine Finset.sum_nonneg fun d _ ↦ mul_nonneg (mul_nonneg
      (excessDegreeResidual_nonneg hlam_nn d) (by norm_num)) (Finset.sum_nonneg fun y _ ↦
        Finset.sum_nonneg fun u _ ↦ mul_nonneg (Finset.prod_nonneg fun a _ ↦ hq.nonneg _)
          (by split_ifs <;> norm_num))
  · intro h hh
    rw [zeroTRSVarMap_apply]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hcard : Fintype.card (Fin d) ≤ dMax - 1 := by
      rw [Fintype.card_fin]; exact Nat.le_sub_one_of_lt (Finset.mem_range.mp hd)
    have hinner : ∀ y : ZMod 2, (∑ u : Fin d → ↥(spDomain J), (∏ a : Fin d, q (u a).1) *
        if h = fVarMSInt (spinOfBitInt y) (fun a ↦ (u a).1) then 1 else 0) = 0 := fun y ↦
      Finset.sum_eq_zero fun u _ ↦ by
        have hmem : fVarMSInt (spinOfBitInt y) (fun a ↦ (u a).1) ∈ spVarDomain dMax J :=
          fVarMSInt_mem_spVarDomain (abs_spinOfBitInt_le_one y) (fun a ↦ (u a).2) hcard
        have hne : h ≠ fVarMSInt (spinOfBitInt y) (fun a ↦ (u a).1) := fun heq ↦ hh (heq ▸ hmem)
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hne), mul_zero]
    rw [Finset.sum_eq_zero (fun y _ ↦ hinner y), mul_zero]
  · simp_rw [zeroTRSVarMap_apply]
    rw [Finset.sum_comm]
    have hterm : ∀ d ∈ Finset.range dMax, ∑ h ∈ spVarDomain dMax J,
        excessDegreeResidual lam dMax d * (1 / 2) * ∑ y : ZMod 2, ∑ u : Fin d → ↥(spDomain J),
          (∏ a : Fin d, q (u a).1) *
            (if h = fVarMSInt (spinOfBitInt y) (fun a ↦ (u a).1) then 1 else 0) =
        excessDegreeResidual lam dMax d := fun d hd ↦ by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hcard : Fintype.card (Fin d) ≤ dMax - 1 := by
        rw [Fintype.card_fin]; exact Nat.le_sub_one_of_lt (Finset.mem_range.mp hd)
      have hy : ∀ y : ZMod 2, ∑ h ∈ spVarDomain dMax J, ∑ u : Fin d → ↥(spDomain J),
          (∏ a : Fin d, q (u a).1) *
            (if h = fVarMSInt (spinOfBitInt y) (fun a ↦ (u a).1) then 1 else 0) = 1 := fun y ↦ by
        rw [Finset.sum_comm]
        have hu : ∀ u : Fin d → ↥(spDomain J), ∑ h ∈ spVarDomain dMax J,
            (∏ a : Fin d, q (u a).1) *
              (if h = fVarMSInt (spinOfBitInt y) (fun a ↦ (u a).1) then 1 else 0) =
            ∏ a : Fin d, q (u a).1 := fun u ↦ by
          have hmem : fVarMSInt (spinOfBitInt y) (fun a ↦ (u a).1) ∈ spVarDomain dMax J :=
            fVarMSInt_mem_spVarDomain (abs_spinOfBitInt_le_one y) (fun a ↦ (u a).2) hcard
          rw [← Finset.mul_sum, Finset.sum_ite_eq' _ _ (fun _ ↦ (1 : ℝ)),
            ite_eq_left_iff.mpr (fun hc ↦ absurd hmem hc), mul_one]
        simp_rw [hu, ← Fintype.prod_sum (fun (_ : Fin d) (v : ↥(spDomain J)) ↦ q v.1),
          Finset.sum_coe_sort (spDomain J) q, hq.sum_eq_one, Finset.prod_const_one]
      simp_rw [hy, zmod2_sum_univ]
      ring
    rw [Finset.sum_congr rfl hterm, sum_excessDegreeResidual_eq_one havg]

/-- `zeroTRSFactorMap` preserves probability distributions, mapping laws supported on
`spVarDomain dMax J` to laws supported on `spDomain J`. -/
theorem isIntProbOn_zeroTRSFactorMap {pDeg : ℕ → ℝ} {kMax dMax J : ℕ} {p : ℤ → ℝ}
    (hp : IsIntProbOn (spVarDomain dMax J) p) (hp_nn : ∀ k ∈ Finset.Icc 1 kMax, 0 ≤ pDeg k)
    (havg : 0 < profileAvgDeg pDeg kMax) :
    IsIntProbOn (spDomain J) (zeroTRSFactorMap pDeg kMax dMax J p) := by
  refine (isIntProbOn_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · intro u
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (excessDegreeResidual_nonneg hp_nn k)
      (Finset.sum_nonneg fun h _ ↦ mul_nonneg (Finset.prod_nonneg fun j _ ↦ hp.nonneg _)
        (by split_ifs <;> norm_num))
  · intro u hu
    rw [zeroTRSFactorMap_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hinner : (∑ h : Fin k → ↥(spVarDomain dMax J), (∏ j : Fin k, p (h j).1) *
        if u = fFactorMSInt J (fun j ↦ (h j).1) then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun h _ ↦ by
        have hmem : fFactorMSInt J (fun j ↦ (h j).1) ∈ spDomain J :=
          fFactorMSInt_mem_spDomain J _
        have hne : u ≠ fFactorMSInt J (fun j ↦ (h j).1) := fun heq ↦ hu (heq ▸ hmem)
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hne), mul_zero]
    rw [hinner, mul_zero]
  · simp_rw [zeroTRSFactorMap_apply]
    rw [Finset.sum_comm]
    have hterm : ∀ k ∈ Finset.range kMax, ∑ u ∈ spDomain J,
        excessDegreeResidual pDeg kMax k * ∑ h : Fin k → ↥(spVarDomain dMax J),
          (∏ j : Fin k, p (h j).1) *
            (if u = fFactorMSInt J (fun j ↦ (h j).1) then 1 else 0) =
        excessDegreeResidual pDeg kMax k := fun k _ ↦ by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hh : ∀ h : Fin k → ↥(spVarDomain dMax J), ∑ u ∈ spDomain J,
          (∏ j : Fin k, p (h j).1) *
            (if u = fFactorMSInt J (fun j ↦ (h j).1) then 1 else 0) =
          ∏ j : Fin k, p (h j).1 := fun h ↦ by
        have hmem : fFactorMSInt J (fun j ↦ (h j).1) ∈ spDomain J :=
          fFactorMSInt_mem_spDomain J _
        rw [← Finset.mul_sum, Finset.sum_ite_eq' _ _ (fun _ ↦ (1 : ℝ)),
          ite_eq_left_iff.mpr (fun hc ↦ absurd hmem hc), mul_one]
      simp_rw [hh, ← Fintype.prod_sum (fun (_ : Fin k) (v : ↥(spVarDomain dMax J)) ↦ p v.1),
        Finset.sum_coe_sort (spVarDomain dMax J) p, hp.sum_eq_one, Finset.prod_const_one, mul_one]
    rw [Finset.sum_congr rfl hterm, sum_excessDegreeResidual_eq_one havg]

/-- `zeroTRSVarMap` preserves parity symmetry `q(-z) = q(z)`. -/
theorem zeroTRSVarMap_neg (lam : ℕ → ℝ) (dMax J : ℕ) {q : ℤ → ℝ}
    (hq_sym : ∀ z, q (-z) = q z) (h : ℤ) :
    zeroTRSVarMap lam dMax J q (-h) = zeroTRSVarMap lam dMax J q h := by
  simp_rw [zeroTRSVarMap_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  congr 1
  let eY : ZMod 2 ≃ ZMod 2 := Equiv.addRight 1
  rw [← Equiv.sum_comp eY]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  let eU : (Fin d → ↥(spDomain J)) ≃ (Fin d → ↥(spDomain J)) :=
    Equiv.piCongrRight fun _ ↦ negSpDomainEquiv J
  rw [← Equiv.sum_comp eU]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hprod : (∏ a : Fin d, q (eU u a).1) = ∏ a : Fin d, q (u a).1 :=
    Finset.prod_congr rfl fun a _ ↦ hq_sym (u a).1
  have hspin : spinOfBitInt (eY y) = -spinOfBitInt y := by
    rcases zmod2_cases y with rfl | rfl <;> decide
  have hf : fVarMSInt (spinOfBitInt (eY y)) (fun a ↦ (eU u a).1) =
      -fVarMSInt (spinOfBitInt y) (fun a ↦ (u a).1) := by
    have hsum : (∑ a : Fin d, (eU u a).1) = -∑ a : Fin d, (u a).1 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [eU, negSpDomainEquiv]
    rw [fVarMSInt_apply, fVarMSInt_apply, hspin, hsum]
    ring
  simp only [hprod, hf, neg_inj]

/-- `zeroTRSFactorMap` preserves parity symmetry `p(-z) = p(z)` whenever `pDeg 1 = 0`. -/
theorem zeroTRSFactorMap_neg (pDeg : ℕ → ℝ) (kMax dMax J : ℕ) {p : ℤ → ℝ}
    (hp_sym : ∀ z, p (-z) = p z) (hp1 : pDeg 1 = 0) (u : ℤ) :
    zeroTRSFactorMap pDeg kMax dMax J p (-u) = zeroTRSFactorMap pDeg kMax dMax J p u := by
  simp_rw [zeroTRSFactorMap_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [excessDegreeResidual_apply, endDegreeResidual_apply, hp1]
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    let j₀ : Fin k := ⟨0, hk⟩
    let flip0 : (Fin k → ↥(spVarDomain dMax J)) ≃ (Fin k → ↥(spVarDomain dMax J)) :=
      { toFun := fun h j ↦ if j = j₀ then negSpVarDomainEquiv dMax J (h j) else h j
        invFun := fun h j ↦ if j = j₀ then negSpVarDomainEquiv dMax J (h j) else h j
        left_inv := fun h ↦ by ext j; dsimp; split_ifs <;> simp [negSpVarDomainEquiv]
        right_inv := fun h ↦ by ext j; dsimp; split_ifs <;> simp [negSpVarDomainEquiv] }
    congr 1
    rw [← Equiv.sum_comp flip0]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hprod : (∏ j : Fin k, p (flip0 h j).1) = ∏ j : Fin k, p (h j).1 :=
      Finset.prod_congr rfl fun j _ ↦ by
        dsimp [flip0]; split_ifs
        · exact hp_sym (h j).1
        · rfl
    have hf : fFactorMSInt J (fun j ↦ (flip0 h j).1) = -fFactorMSInt J (fun j ↦ (h j).1) := by
      have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
      simp only [fFactorMSInt_apply, hne, ↓reduceDIte]
      have hval_prod : (∏ j : Fin k, (flip0 h j).1) = -∏ j : Fin k, (h j).1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase Finset.univ (fun j ↦ (h j).1) (Finset.mem_univ j₀)]
        have h0 : (flip0 h j₀).1 = -(h j₀).1 := by simp [flip0, negSpVarDomainEquiv]
        have hrest : (∏ j ∈ Finset.univ.erase j₀, (flip0 h j).1) =
            ∏ j ∈ Finset.univ.erase j₀, (h j).1 :=
          Finset.prod_congr rfl fun j hj ↦ by simp [flip0, (Finset.mem_erase.mp hj).1]
        rw [h0, hrest, neg_mul]
      have habs : (fun j : Fin k ↦ |(flip0 h j).1|) = fun j : Fin k ↦ |(h j).1| := by
        ext j; dsimp [flip0]; split_ifs <;> simp [negSpVarDomainEquiv]
      rw [hval_prod, Int.sign_neg, habs, neg_mul]
    simp only [hprod, hf, neg_inj]

end ZeroTRSUpdates

/-! ### 3. Convolution Identity -/

section ConvolutionIdentity

/-- Kronecker delta `δ₀(z) = 1` at `z = 0` and `0` otherwise. -/
def deltaZero (z : ℤ) : ℝ :=
  if z = 0 then 1 else 0

/-- Definitional unfolding of `deltaZero`. -/
theorem deltaZero_def : deltaZero = fun z : ℤ ↦ if z = 0 then (1 : ℝ) else 0 := by rfl

/-- Pointwise evaluation of `deltaZero`. -/
@[simp, grind =]
theorem deltaZero_apply (z : ℤ) : deltaZero z = if z = 0 then 1 else 0 := by rfl

/-- Symmetric binary source spin distribution `p₀(h) = (δ₁(h) + δ_{-1}(h)) / 2`. -/
noncomputable def zeroTSourceDist (h : ℤ) : ℝ :=
  if h = 1 ∨ h = -1 then 1 / 2 else 0

/-- Definitional unfolding of `zeroTSourceDist`. -/
theorem zeroTSourceDist_def :
    zeroTSourceDist = fun h : ℤ ↦ if h = 1 ∨ h = -1 then (1 / 2 : ℝ) else 0 := by rfl

/-- Pointwise evaluation of `zeroTSourceDist`. -/
@[simp, grind =]
theorem zeroTSourceDist_apply (h : ℤ) :
    zeroTSourceDist h = if h = 1 ∨ h = -1 then 1 / 2 else 0 := by rfl

/-- Discrete convolution `(f ⊛ g)(h) = ∑' u : ℤ, f u * g (h - u)` on `ℤ`. -/
noncomputable def intConv (f g : ℤ → ℝ) (h : ℤ) : ℝ :=
  ∑' u : ℤ, f u * g (h - u)

/-- Definitional unfolding of `intConv`. -/
theorem intConv_def (f g : ℤ → ℝ) :
    intConv f g = fun h : ℤ ↦ ∑' u : ℤ, f u * g (h - u) := by rfl

/-- Pointwise evaluation of `intConv`. -/
@[simp, grind =]
theorem intConv_apply (f g : ℤ → ℝ) (h : ℤ) :
    intConv f g h = ∑' u : ℤ, f u * g (h - u) := by rfl

/-- `d`-fold iterated discrete convolution `q^{⊛ d}` starting at `deltaZero`. -/
noncomputable def intConvIter (q : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0 => deltaZero
  | d + 1 => intConv (intConvIter q d) q

/-- Definitional unfolding of `intConvIter`. -/
theorem intConvIter_def (q : ℤ → ℝ) :
    intConvIter q = Nat.rec deltaZero (fun _ prev ↦ intConv prev q) := by
  funext d
  induction d with
  | zero => rfl
  | succ d ih => simp only [intConvIter, ih]

/-- Base case `intConvIter q 0 = deltaZero`. -/
@[simp, grind =]
theorem intConvIter_zero (q : ℤ → ℝ) : intConvIter q 0 = deltaZero := by rfl

/-- Recursive step `intConvIter q (d + 1) = intConv (intConvIter q d) q`. -/
@[simp, grind =]
theorem intConvIter_succ (q : ℤ → ℝ) (d : ℕ) :
    intConvIter q (d + 1) = intConv (intConvIter q d) q := by rfl

private lemma intConvIter_eq_sum_fin {J : ℕ} {q : ℤ → ℝ} (hq_supp : ∀ z ∉ spDomain J, q z = 0)
    (d : ℕ) (z : ℤ) :
    intConvIter q d z = ∑ u : Fin d → ↥(spDomain J),
      (∏ a : Fin d, q (u a).1) * if z = ∑ a : Fin d, (u a).1 then 1 else 0 := by
  induction d generalizing z with
  | zero => simp [deltaZero_apply]
  | succ d ih =>
    rw [intConvIter_succ, intConv_apply, ← (Equiv.subLeft z).tsum_eq]
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
    have hsupp : ∀ w ∉ spDomain J, intConvIter q d (z - w) * q w = 0 := fun w hw ↦ by
      rw [hq_supp w hw, mul_zero]
    rw [tsum_eq_sum hsupp, ← Finset.sum_coe_sort (spDomain J)]
    simp_rw [ih, Finset.sum_mul]
    rw [← (finConsEquiv ↥(spDomain J) d).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    have hprod : (∏ a : Fin (d + 1), q (finConsEquiv ↥(spDomain J) d (w, u) a).1) =
        (∏ a : Fin d, q (u a).1) * q w.1 := by
      rw [Fin.prod_univ_succ]
      simp only [finConsEquiv_zero, finConsEquiv_succ, mul_comm]
    have hsum : (∑ a : Fin (d + 1), (finConsEquiv ↥(spDomain J) d (w, u) a).1) =
        w.1 + ∑ a : Fin d, (u a).1 := by
      rw [Fin.sum_univ_succ]
      simp only [finConsEquiv_zero, finConsEquiv_succ]
    have hsub : (z - w.1 = ∑ a : Fin d, (u a).1) ↔
        (z = w.1 + ∑ a : Fin d, (u a).1) := by omega
    simp only [hprod, hsum, hsub]
    ring

/-- Convolution representation of `zeroTRSVarMap`: each degree-`d` component equals
`intConv zeroTSourceDist (intConvIter q d) h`. -/
theorem zeroTRSVarMap_eq_conv (lam : ℕ → ℝ) (dMax J : ℕ) {q : ℤ → ℝ}
    (hq : IsIntProbOn (spDomain J) q) (h : ℤ) :
    zeroTRSVarMap lam dMax J q h = ∑ d ∈ Finset.range dMax,
      excessDegreeResidual lam dMax d * intConv zeroTSourceDist (intConvIter q d) h := by
  rw [zeroTRSVarMap_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hconv : intConv zeroTSourceDist (intConvIter q d) h =
      (1 / 2) * ∑ y : ZMod 2, ∑ u : Fin d → ↥(spDomain J),
        (∏ a : Fin d, q (u a).1) *
          if h = fVarMSInt (spinOfBitInt y) (fun a ↦ (u a).1) then 1 else 0 := by
    rw [intConv_apply]
    have hsupp : ∀ s ∉ ({1, -1} : Finset ℤ), zeroTSourceDist s * intConvIter q d (h - s) = 0 :=
      fun s hs ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        simp [zeroTSourceDist_apply, hs.1, hs.2]
    rw [tsum_eq_sum hsupp, Finset.sum_pair (by decide)]
    have hz1 : zeroTSourceDist 1 = 1 / 2 := by simp [zeroTSourceDist_apply]
    have hzm1 : zeroTSourceDist (-1) = 1 / 2 := by simp [zeroTSourceDist_apply]
    have hs0 : spinOfBitInt 0 = 1 := by simp [spinOfBitInt_apply]
    have hs1 : spinOfBitInt 1 = -1 := by simp [spinOfBitInt_apply]
    rw [hz1, hzm1, zmod2_sum_univ, ← mul_add, hs0, hs1]
    congr 1
    simp_rw [intConvIter_eq_sum_fin (fun _ hz ↦ hq.eq_zero_of_not_mem hz), fVarMSInt_apply]
    congr 1 <;> refine Finset.sum_congr rfl fun u _ ↦ ?_ <;>
      simp only [sub_eq_iff_eq_add, add_comm]
  rw [hconv, mul_assoc]

end ConvolutionIdentity

/-! ### 4. Tail Formula for Symmetric Factor Updates and `u = J` Repair -/

section TailFormulas

private lemma sum_range_eq_Icc_of_pDeg_one {pDeg : ℕ → ℝ} (kMax : ℕ) (hp1 : pDeg 1 = 0)
    (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range kMax, excessDegreeResidual pDeg kMax k * f k) =
      ∑ k ∈ Finset.Icc 1 (kMax - 1), excessDegreeResidual pDeg kMax k * f k := by
  rcases eq_or_ne kMax 0 with rfl | hkMax
  · simp
  · have hk1 : 1 ≤ kMax := Nat.pos_of_ne_zero hkMax
    have hset : Finset.range kMax = insert 0 (Finset.Icc 1 (kMax - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hex0 : excessDegreeResidual pDeg kMax 0 = 0 := by
      simp [excessDegreeResidual_apply, endDegreeResidual_apply, hp1]
    rw [hset, Finset.sum_insert (by simp), hex0, zero_mul, zero_add]

private lemma int_sign_eq_zero_iff (z : ℤ) : Int.sign z = 0 ↔ z = 0 := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · simp [Int.sign_eq_neg_one_of_neg h, h.ne]
  · simp
  · simp [Int.sign_eq_one_of_pos h, h.ne']

private lemma sum_tail_ge_helper {dMax J k : ℕ} (hk : 1 ≤ k) {p : ℤ → ℝ}
    (hp_sym : ∀ z, p (-z) = p z) {r : ℤ} (hr : 0 < r) :
    (∑ h : Fin k → ↥(spVarDomain dMax J), (∏ j : Fin k, p (h j).1) *
        if 0 < ∏ j : Fin k, (h j).1 ∧ ∀ j : Fin k, r ≤ |(h j).1| then 1 else 0) =
      2 ^ (k - 1) * (∑ h ∈ (spVarDomain dMax J).filter (r ≤ ·), p h) ^ k := by
  let w : ℤ → ℝ := fun z ↦ if r ≤ |z| then p z else 0
  have hw_neg : ∀ z, w (-z) = w z := fun z ↦ by simp [w, abs_neg, hp_sym z]
  have hterm : ∀ h : Fin k → ↥(spVarDomain dMax J),
      (∏ j : Fin k, p (h j).1) *
        (if 0 < ∏ j : Fin k, (h j).1 ∧ ∀ j : Fin k, r ≤ |(h j).1| then 1 else 0) =
      (1 / 2 : ℝ) * (∏ j : Fin k, w (h j).1) +
        (1 / 2 : ℝ) * (∏ j : Fin k, (Int.sign (h j).1 : ℝ) * w (h j).1) := fun h ↦ by
    by_cases hbound : ∀ j : Fin k, r ≤ |(h j).1|
    · have hprod_w : (∏ j : Fin k, w (h j).1) = ∏ j : Fin k, p (h j).1 :=
        Finset.prod_congr rfl fun j _ ↦ ite_eq_left_iff.mpr fun hc ↦ absurd (hbound j) hc
      have hne0 : ∀ j : Fin k, (h j).1 ≠ 0 := fun j h0 ↦ by
        have := hbound j; rw [h0, abs_zero] at this; omega
      have hprod_ne0 : (∏ j : Fin k, (h j).1) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ hne0 j
      have hsign_prod : (∏ j : Fin k, (Int.sign (h j).1 : ℝ)) =
          ((Int.sign (∏ j : Fin k, (h j).1) : ℤ) : ℝ) := by
        norm_cast
        induction Finset.univ (α := Fin k) using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih => rw [Finset.prod_insert hj, Finset.prod_insert hj, Int.sign_mul, ih]
      rw [Finset.prod_mul_distrib, hprod_w, hsign_prod]
      rcases lt_or_gt_of_ne hprod_ne0 with hneg | hpos
      · have hcond : ¬(0 < ∏ j : Fin k, (h j).1 ∧ ∀ j : Fin k, r ≤ |(h j).1|) :=
          fun hc ↦ not_lt_of_gt hneg hc.1
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hcond), Int.sign_eq_neg_one_of_neg hneg]
        simp only [Int.cast_neg, Int.cast_one]
        ring
      · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd ⟨hpos, hbound⟩ hc), Int.sign_eq_one_of_pos hpos]
        simp only [Int.cast_one]
        ring
    · rw [not_forall] at hbound
      obtain ⟨j₀, hj₀⟩ := hbound
      have hcond : ¬(0 < ∏ j : Fin k, (h j).1 ∧ ∀ j : Fin k, r ≤ |(h j).1|) :=
        fun hc ↦ hj₀ (hc.2 j₀)
      have hw0 : w (h j₀).1 = 0 := ite_eq_right_iff.mpr (fun hc ↦ absurd hc hj₀)
      have hp1 : (∏ j : Fin k, w (h j).1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) hw0
      have hp2 : (∏ j : Fin k, (Int.sign (h j).1 : ℝ) * w (h j).1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hw0, mul_zero])
      simp [hcond, hp1, hp2]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Fintype.prod_sum (fun (_ : Fin k) (v : ↥(spVarDomain dMax J)) ↦ w v.1),
    ← Fintype.prod_sum (fun (_ : Fin k) (v : ↥(spVarDomain dMax J)) ↦
      (Int.sign v.1 : ℝ) * w v.1),
    Finset.prod_const, Finset.card_fin]
  have hodd : (∑ v : ↥(spVarDomain dMax J), (Int.sign v.1 : ℝ) * w v.1) = 0 := by
    let S := ∑ v : ↥(spVarDomain dMax J), (Int.sign v.1 : ℝ) * w v.1
    have heq : S = -S := by
      have hcomp := (negSpVarDomainEquiv dMax J).sum_comp
        (fun v : ↥(spVarDomain dMax J) ↦ (Int.sign v.1 : ℝ) * w v.1)
      conv_lhs => dsimp only [S]; rw [← hcomp]
      conv_rhs => dsimp only [S]; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [negSpVarDomainEquiv, Int.sign_neg, hw_neg]
    linarith
  have heven : (∑ v : ↥(spVarDomain dMax J), w v.1) =
      2 * ∑ h ∈ (spVarDomain dMax J).filter (r ≤ ·), p h := by
    have hsplit : ∀ v : ↥(spVarDomain dMax J),
        w v.1 = (if r ≤ v.1 then p v.1 else 0) + (if r ≤ -v.1 then p (-v.1) else 0) := fun v ↦ by
      dsimp [w]
      rcases lt_trichotomy 0 v.1 with hv | hv | hv
      · have h1 : ¬(r ≤ -v.1) := by omega
        rw [abs_of_pos hv, ite_eq_right_iff.mpr (fun hc ↦ absurd hc h1), add_zero]
      · have h1 : ¬(r ≤ |v.1|) := by rw [← hv, abs_zero]; omega
        have h2 : ¬(r ≤ v.1) := by omega
        have h3 : ¬(r ≤ -v.1) := by omega
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h1),
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc h2),
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc h3), add_zero]
      · have h1 : ¬(r ≤ v.1) := by omega
        rw [abs_of_neg hv, ite_eq_right_iff.mpr (fun hc ↦ absurd hc h1), zero_add, hp_sym]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hneg_sum : (∑ v : ↥(spVarDomain dMax J), if r ≤ -v.1 then p (-v.1) else 0) =
        ∑ v : ↥(spVarDomain dMax J), if r ≤ v.1 then p v.1 else 0 := by
      rw [← (negSpVarDomainEquiv dMax J).sum_comp
        (fun v : ↥(spVarDomain dMax J) ↦ if r ≤ v.1 then p v.1 else 0)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [negSpVarDomainEquiv_apply]
    rw [hneg_sum, ← two_mul,
      Finset.sum_coe_sort (spVarDomain dMax J) (fun z ↦ if r ≤ z then p z else 0),
      Finset.sum_filter]
  rw [hodd, zero_pow (by omega), mul_zero, add_zero, heven, mul_pow]
  have hk_pow : (1 / 2 : ℝ) * 2 ^ k = 2 ^ (k - 1) := by
    have h2 : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    rw [h2]
    ring
  rw [← mul_assoc, hk_pow]

private lemma zeroTRSFactorMap_Icc_congr (pDeg : ℕ → ℝ) (kMax dMax J : ℕ) (p : ℤ → ℝ)
    (hp1 : pDeg 1 = 0) (u : ℤ) (g : ℕ → ℝ)
    (hg : ∀ k, 1 ≤ k →
      (∑ h : Fin k → ↥(spVarDomain dMax J),
        (∏ j : Fin k, p (h j).1) *
          if u = fFactorMSInt J (fun j ↦ (h j).1) then 1 else 0) = g k) :
    zeroTRSFactorMap pDeg kMax dMax J p u =
      ∑ k ∈ Finset.Icc 1 (kMax - 1), excessDegreeResidual pDeg kMax k * g k := by
  rw [zeroTRSFactorMap_apply, sum_range_eq_Icc_of_pDeg_one kMax hp1]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hg k (Finset.mem_Icc.mp hk).1]

private lemma fFactorMSInt_eq_pos_imp {k J : ℕ} (hk : 1 ≤ k) (h : Fin k → ℤ)
    {u : ℤ} (hu : 0 < u) (heq : u = fFactorMSInt J h) :
    0 < ∏ j : Fin k, h j ∧
      min ((Finset.univ : Finset (Fin k)).inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun j ↦ |h j|)
        (J : ℤ) = u := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  simp only [fFactorMSInt_apply, hne, ↓reduceDIte] at heq
  set m := (Finset.univ : Finset (Fin k)).inf' hne fun j ↦ |h j|
  have hm_nn : 0 ≤ m := (Finset.le_inf'_iff hne _).mpr fun j _ ↦ abs_nonneg _
  have hsign1 : Int.sign (∏ j : Fin k, h j) = 1 := by
    rcases lt_trichotomy (∏ j : Fin k, h j) 0 with hneg | h0 | hpos
    · rw [Int.sign_eq_neg_one_of_neg hneg] at heq; omega
    · rw [h0, Int.sign_zero, zero_mul] at heq; omega
    · exact Int.sign_eq_one_of_pos hpos
  rw [hsign1, one_mul] at heq
  exact ⟨Int.sign_eq_one_iff_pos.mp hsign1, heq.symm⟩

/-- Exact zero-temperature RS factor tail formula at `u = 0`. -/
theorem zeroTRSFactorMap_zero (pDeg : ℕ → ℝ) (kMax dMax : ℕ) {J : ℕ} (hJ : 1 ≤ J)
    {p : ℤ → ℝ} (hp : IsIntProbOn (spVarDomain dMax J) p) (hp1 : pDeg 1 = 0) :
    zeroTRSFactorMap pDeg kMax dMax J p 0 =
      ∑ k ∈ Finset.Icc 1 (kMax - 1),
        excessDegreeResidual pDeg kMax k * (1 - (1 - p 0) ^ k) := by
  refine zeroTRSFactorMap_Icc_congr pDeg kMax dMax J p hp1 0 _ fun k hk1 ↦ ?_
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
  have hind : ∀ h : Fin k → ↥(spVarDomain dMax J),
      (if (0 : ℤ) = fFactorMSInt J (fun j ↦ (h j).1) then (1 : ℝ) else 0) =
      1 - ∏ j : Fin k, (if (h j).1 ≠ 0 then (1 : ℝ) else 0) := fun h ↦ by
    have hiff : (0 : ℤ) = fFactorMSInt J (fun j ↦ (h j).1) ↔ ∃ j : Fin k, (h j).1 = 0 := by
      rw [eq_comm]
      simp only [fFactorMSInt_apply, hne, ↓reduceDIte]
      set m := (Finset.univ : Finset (Fin k)).inf' hne fun j ↦ |(h j).1|
      have hm_zero : min m (J : ℤ) = 0 → ∃ j : Fin k, (h j).1 = 0 := by
        intro hmin
        by_contra hne0
        push Not at hne0
        have hm1 : 1 ≤ m := (Finset.le_inf'_iff hne _).mpr fun j _ ↦ by
          rcases lt_or_gt_of_ne (hne0 j) with hlt | hgt
          · rw [abs_of_neg hlt]; omega
          · rw [abs_of_pos hgt]; omega
        have hmin1 : 1 ≤ min m (J : ℤ) := le_min hm1 (by omega)
        omega
      rw [mul_eq_zero, int_sign_eq_zero_iff, Finset.prod_eq_zero_iff]
      constructor
      · rintro (⟨j, _, hj⟩ | hmin)
        · exact ⟨j, hj⟩
        · exact hm_zero hmin
      · rintro ⟨j, hj⟩
        exact Or.inl ⟨j, Finset.mem_univ j, hj⟩
    by_cases hex : ∃ j : Fin k, (h j).1 = 0
    · obtain ⟨j, hj⟩ := hex
      have h0 : fFactorMSInt J (fun i ↦ (h i).1) = 0 := (hiff.mpr ⟨j, hj⟩).symm
      rw [ite_eq_left_iff.mpr (fun hc ↦ absurd h0.symm hc),
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), sub_zero]
    · push Not at hex
      have hne0 : (0 : ℤ) ≠ fFactorMSInt J (fun i ↦ (h i).1) := fun hc ↦ by
        obtain ⟨j, hj⟩ := hiff.mp hc; exact hex j hj
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hne0),
        Finset.prod_eq_one (fun j _ ↦ ite_eq_left_iff.mpr (fun hc ↦ absurd (hex j) hc)), sub_self]
  have htot : (∑ h : Fin k → ↥(spVarDomain dMax J), ∏ j : Fin k, p (h j).1) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin k) (v : ↥(spVarDomain dMax J)) ↦ p v.1),
      Finset.sum_coe_sort (spVarDomain dMax J) p, hp.sum_eq_one, Finset.prod_const_one]
  have hnonzero : (∑ h : Fin k → ↥(spVarDomain dMax J),
      (∏ j : Fin k, p (h j).1) * ∏ j : Fin k, (if (h j).1 ≠ 0 then (1 : ℝ) else 0)) =
      (1 - p 0) ^ k := by
    have hprod_rw : ∀ h : Fin k → ↥(spVarDomain dMax J),
        (∏ j : Fin k, p (h j).1) * ∏ j : Fin k, (if (h j).1 ≠ 0 then (1 : ℝ) else 0) =
        ∏ j : Fin k, (if (h j).1 ≠ 0 then p (h j).1 else 0) := fun h ↦ by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by split_ifs <;> simp
    simp_rw [hprod_rw, ← Fintype.prod_sum (fun (_ : Fin k) (v : ↥(spVarDomain dMax J)) ↦
      if v.1 ≠ 0 then p v.1 else 0), Finset.prod_const, Finset.card_fin]
    have hmem0 : (0 : ℤ) ∈ spVarDomain dMax J := by
      rw [mem_spVarDomain_iff]; have : (0 : ℤ) ≤ (J : ℤ) * ((dMax - 1 : ℕ) : ℤ) := by positivity
      omega
    have hsum0 : (∑ v : ↥(spVarDomain dMax J), if v.1 ≠ 0 then p v.1 else 0) = 1 - p 0 := by
      rw [Finset.sum_coe_sort (spVarDomain dMax J) (fun z ↦ if z ≠ 0 then p z else 0),
        ← Finset.add_sum_erase (spVarDomain dMax J) (fun z ↦ if z ≠ 0 then p z else 0) hmem0]
      have hadd := Finset.add_sum_erase (spVarDomain dMax J) p hmem0
      rw [hp.sum_eq_one] at hadd
      have herase : (∑ z ∈ (spVarDomain dMax J).erase 0, if z ≠ 0 then p z else 0) =
          ∑ z ∈ (spVarDomain dMax J).erase 0, p z :=
        Finset.sum_congr rfl fun z hz ↦
          ite_eq_left_iff.mpr fun hc ↦ absurd (Finset.mem_erase.mp hz).1 hc
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add, herase]
      linarith
    rw [hsum0]
  simp_rw [hind, mul_sub, mul_one, Finset.sum_sub_distrib, htot, hnonzero]

/-- Exact zero-temperature RS factor tail formula `(254)` for `0 < u < J`. -/
theorem zeroTRSFactorMap_pos_lt (pDeg : ℕ → ℝ) (kMax dMax J : ℕ) {p : ℤ → ℝ}
    (hp_sym : ∀ z, p (-z) = p z) (hp1 : pDeg 1 = 0) {u : ℤ} (hu0 : 0 < u)
    (huJ : u < (J : ℤ)) :
    zeroTRSFactorMap pDeg kMax dMax J p u =
      ∑ k ∈ Finset.Icc 1 (kMax - 1), excessDegreeResidual pDeg kMax k * 2 ^ (k - 1) *
        ((∑ h ∈ (spVarDomain dMax J).filter (u ≤ ·), p h) ^ k -
          (∑ h ∈ (spVarDomain dMax J).filter (u < ·), p h) ^ k) := by
  simp_rw [mul_assoc]
  refine zeroTRSFactorMap_Icc_congr pDeg kMax dMax J p hp1 u _ fun k hk1 ↦ ?_
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
  have hind : ∀ h : Fin k → ↥(spVarDomain dMax J),
      (if u = fFactorMSInt J (fun j ↦ (h j).1) then (1 : ℝ) else 0) =
      (if 0 < ∏ j : Fin k, (h j).1 ∧ ∀ j : Fin k, u ≤ |(h j).1| then 1 else 0) -
        (if 0 < ∏ j : Fin k, (h j).1 ∧ ∀ j : Fin k, u + 1 ≤ |(h j).1| then 1 else 0) :=
    fun h ↦ by
      set m := (Finset.univ : Finset (Fin k)).inf' hne fun j ↦ |(h j).1|
      have hm_eq : (Finset.univ : Finset (Fin k)).inf' hne (fun j ↦ |(h j).1|) = m := rfl
      have hm_ge : ∀ r : ℤ, (r ≤ m ↔ ∀ j : Fin k, r ≤ |(h j).1|) := fun r ↦ by
        simp [m, Finset.le_inf'_iff]
      have heq : u = fFactorMSInt J (fun j ↦ (h j).1) ↔
          (0 < ∏ j : Fin k, (h j).1 ∧ ∀ j : Fin k, u ≤ |(h j).1|) ∧
            ¬(0 < ∏ j : Fin k, (h j).1 ∧ ∀ j : Fin k, u + 1 ≤ |(h j).1|) := by
        constructor
        · intro hu_eq
          obtain ⟨hpos, hmin⟩ := fFactorMSInt_eq_pos_imp hk1 _ hu0 hu_eq
          rw [hm_eq] at hmin
          have hmu : m = u := by rw [min_def] at hmin; split_ifs at hmin <;> omega
          exact ⟨⟨hpos, (hm_ge u).mp (le_of_eq hmu.symm)⟩,
            fun hc ↦ by have := (hm_ge (u + 1)).mpr hc.2; omega⟩
        · rintro ⟨⟨hpos, hge⟩, hnot⟩
          have hm_u : m = u := by
            have hge_m : u ≤ m := (hm_ge u).mpr hge
            have hlt_m : ¬(u + 1 ≤ m) := fun hm1 ↦ hnot ⟨hpos, (hm_ge (u + 1)).mp hm1⟩
            omega
          simp only [fFactorMSInt_apply, hne, ↓reduceDIte, hm_eq]
          rw [Int.sign_eq_one_of_pos hpos, one_mul, hm_u, min_eq_left huJ.le]
      by_cases h1 : 0 < ∏ j : Fin k, (h j).1 ∧ ∀ j : Fin k, u ≤ |(h j).1|
      · by_cases h2 : 0 < ∏ j : Fin k, (h j).1 ∧ ∀ j : Fin k, u + 1 ≤ |(h j).1|
        · have hne_u : u ≠ fFactorMSInt J (fun j ↦ (h j).1) := fun hc ↦ (heq.mp hc).2 h2
          rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hne_u),
            ite_eq_left_iff.mpr (fun hc ↦ absurd h1 hc),
            ite_eq_left_iff.mpr (fun hc ↦ absurd h2 hc), sub_self]
        · have heq_u : u = fFactorMSInt J (fun j ↦ (h j).1) := heq.mpr ⟨h1, h2⟩
          rw [ite_eq_left_iff.mpr (fun hc ↦ absurd heq_u hc),
            ite_eq_left_iff.mpr (fun hc ↦ absurd h1 hc),
            ite_eq_right_iff.mpr (fun hc ↦ absurd hc h2), sub_zero]
      · have h2 : ¬(0 < ∏ j : Fin k, (h j).1 ∧ ∀ j : Fin k, u + 1 ≤ |(h j).1|) := fun hc ↦
          h1 ⟨hc.1, fun j ↦ le_trans (by omega) (hc.2 j)⟩
        have hne_u : u ≠ fFactorMSInt J (fun j ↦ (h j).1) := fun hc ↦ h1 (heq.mp hc).1
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hne_u),
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc h1),
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc h2), sub_self]
  simp_rw [hind, mul_sub, Finset.sum_sub_distrib, sum_tail_ge_helper hk1 hp_sym hu0,
    sum_tail_ge_helper hk1 hp_sym (by omega : 0 < u + 1)]
  have hfilter : (spVarDomain dMax J).filter (u + 1 ≤ ·) =
      (spVarDomain dMax J).filter (u < ·) := by
    ext z; simp only [Finset.mem_filter]; exact and_congr_right fun _ ↦ by omega
  rw [hfilter]

/-- Repaired zero-temperature RS factor tail formula at the cutoff boundary `u = J`. -/
theorem zeroTRSFactorMap_eq_J (pDeg : ℕ → ℝ) (kMax dMax : ℕ) {J : ℕ} (hJ : 1 ≤ J)
    {p : ℤ → ℝ} (hp_sym : ∀ z, p (-z) = p z) (hp1 : pDeg 1 = 0) :
    zeroTRSFactorMap pDeg kMax dMax J p (J : ℤ) =
      ∑ k ∈ Finset.Icc 1 (kMax - 1), excessDegreeResidual pDeg kMax k * 2 ^ (k - 1) *
        (∑ h ∈ (spVarDomain dMax J).filter ((J : ℤ) ≤ ·), p h) ^ k := by
  simp_rw [mul_assoc]
  refine zeroTRSFactorMap_Icc_congr pDeg kMax dMax J p hp1 (J : ℤ) _ fun k hk1 ↦ ?_
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
  have hind : ∀ h : Fin k → ↥(spVarDomain dMax J),
      (if (J : ℤ) = fFactorMSInt J (fun j ↦ (h j).1) then (1 : ℝ) else 0) =
      if 0 < ∏ j : Fin k, (h j).1 ∧ ∀ j : Fin k, (J : ℤ) ≤ |(h j).1| then 1 else 0 :=
    fun h ↦ by
      have heq : (J : ℤ) = fFactorMSInt J (fun j ↦ (h j).1) ↔
          0 < ∏ j : Fin k, (h j).1 ∧ ∀ j : Fin k, (J : ℤ) ≤ |(h j).1| := by
        constructor
        · intro hJ_eq
          obtain ⟨hpos, hmin⟩ := fFactorMSInt_eq_pos_imp hk1 _ (by omega) hJ_eq
          have hle : (J : ℤ) ≤ (Finset.univ : Finset (Fin k)).inf' hne fun j ↦ |(h j).1| :=
            hmin ▸ min_le_left _ _
          exact ⟨hpos, fun j ↦ (Finset.le_inf'_iff hne _).mp hle j (Finset.mem_univ j)⟩
        · rintro ⟨hpos, hge⟩
          simp only [fFactorMSInt_apply, hne, ↓reduceDIte]
          rw [Int.sign_eq_one_of_pos hpos, one_mul,
            min_eq_right ((Finset.le_inf'_iff hne _).mpr fun j _ ↦ hge j)]
      by_cases hcond : 0 < ∏ j : Fin k, (h j).1 ∧ ∀ j : Fin k, (J : ℤ) ≤ |(h j).1|
      · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd (heq.mpr hcond) hc),
          ite_eq_left_iff.mpr (fun hc ↦ absurd hcond hc)]
      · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd (heq.mp hc) hcond),
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc hcond)]
  simp_rw [hind, sum_tail_ge_helper hk1 hp_sym (by omega : (0 : ℤ) < (J : ℤ))]

end TailFormulas

/-! ### 5. Zero-Temperature RS Bethe Energy -/

section ZeroTRSEnergy

/-- Variable-node Bethe energy term `E_i(u_1,...,u_d; s) = -|s + ∑ u_a| + ∑ |u_a|` on `ℤ`. -/
def eBetheVar (s : ℤ) {d : ℕ} (u : Fin d → ℤ) : ℝ :=
  -|(s : ℝ) + ∑ a : Fin d, (u a : ℝ)| + ∑ a : Fin d, |(u a : ℝ)|

/-- Definitional unfolding of `eBetheVar`. -/
theorem eBetheVar_def (s : ℤ) {d : ℕ} :
    (eBetheVar s : (Fin d → ℤ) → ℝ) = fun u ↦
      -|(s : ℝ) + ∑ a : Fin d, (u a : ℝ)| + ∑ a : Fin d, |(u a : ℝ)| := by rfl

/-- Pointwise evaluation of `eBetheVar`. -/
@[simp, grind =]
theorem eBetheVar_apply (s : ℤ) {d : ℕ} (u : Fin d → ℤ) :
    eBetheVar s u = -|(s : ℝ) + ∑ a : Fin d, (u a : ℝ)| + ∑ a : Fin d, |(u a : ℝ)| := by rfl

/-- Soft-`J` factor-node Bethe energy term `E_a(h) = 2 min(J, min |h_j|) Θ(-∏ h_j)` on `ℤ`. -/
noncomputable def eBetheFactorSoft (J : ℕ) {k : ℕ} (h : Fin k → ℤ) : ℝ :=
  if hne : (Finset.univ : Finset (Fin k)).Nonempty then
    2 * min (J : ℝ) ((Finset.univ : Finset (Fin k)).inf' hne fun j ↦ |(h j : ℝ)|) *
      heaviside (-∏ j : Fin k, (h j : ℝ))
  else 0

/-- Definitional unfolding of `eBetheFactorSoft`. -/
theorem eBetheFactorSoft_def (J : ℕ) {k : ℕ} :
    (eBetheFactorSoft J : (Fin k → ℤ) → ℝ) = fun h ↦
      if hne : (Finset.univ : Finset (Fin k)).Nonempty then
        2 * min (J : ℝ) ((Finset.univ : Finset (Fin k)).inf' hne fun j ↦ |(h j : ℝ)|) *
          heaviside (-∏ j : Fin k, (h j : ℝ))
      else 0 := by rfl

/-- Pointwise evaluation of `eBetheFactorSoft`. -/
@[simp, grind =]
theorem eBetheFactorSoft_apply (J : ℕ) {k : ℕ} (h : Fin k → ℤ) :
    eBetheFactorSoft J h =
      if hne : (Finset.univ : Finset (Fin k)).Nonempty then
        2 * min (J : ℝ) ((Finset.univ : Finset (Fin k)).inf' hne fun j ↦ |(h j : ℝ)|) *
          heaviside (-∏ j : Fin k, (h j : ℝ))
      else 0 := by rfl

/-- Edge Bethe energy term `E_{ia}(h, u) = -|u + h| + |u| + |h|` on `ℤ`. -/
def eBetheEdge (h u : ℤ) : ℝ :=
  -|(u : ℝ) + (h : ℝ)| + |(u : ℝ)| + |(h : ℝ)|

/-- Definitional unfolding of `eBetheEdge`. -/
theorem eBetheEdge_def :
    eBetheEdge = fun h u : ℤ ↦ -|(u : ℝ) + (h : ℝ)| + |(u : ℝ)| + |(h : ℝ)| := by rfl

/-- Pointwise evaluation of `eBetheEdge`. -/
@[simp, grind =]
theorem eBetheEdge_apply (h u : ℤ) :
    eBetheEdge h u = -|(u : ℝ) + (h : ℝ)| + |(u : ℝ)| + |(h : ℝ)| := by rfl

/-- `eBetheEdge h u` is always nonnegative by the triangle inequality. -/
theorem eBetheEdge_nonneg (h u : ℤ) : 0 ≤ eBetheEdge h u := by
  rw [eBetheEdge_apply]
  linarith [abs_add_le (u : ℝ) (h : ℝ)]

/-- `eBetheFactorSoft J h` is always nonnegative. -/
theorem eBetheFactorSoft_nonneg (J : ℕ) {k : ℕ} (h : Fin k → ℤ) :
    0 ≤ eBetheFactorSoft J h := by
  rw [eBetheFactorSoft_apply]
  split_ifs with hne
  · refine mul_nonneg (mul_nonneg (by norm_num) (le_min (Nat.cast_nonneg J)
      (Finset.le_inf' hne _ fun j _ ↦ abs_nonneg _))) ?_
    rw [heaviside_apply]
    split_ifs <;> norm_num
  · exact le_rfl

/-- `eBetheVar s u` is bounded below by `-|s|`. -/
theorem eBetheVar_ge_neg_abs (s : ℤ) {d : ℕ} (u : Fin d → ℤ) :
    -|(s : ℝ)| ≤ eBetheVar s u := by
  rw [eBetheVar_apply]
  have h1 : |(s : ℝ) + ∑ a : Fin d, (u a : ℝ)| ≤ |(s : ℝ)| + |∑ a : Fin d, (u a : ℝ)| :=
    abs_add_le _ _
  have h2 : |∑ a : Fin d, (u a : ℝ)| ≤ ∑ a : Fin d, |(u a : ℝ)| :=
    Finset.abs_sum_le_sum_abs _ _
  linarith

/-- Zero-temperature RS Bethe minimal energy density `E^{rs}(λ, pDeg, p, q)`. -/
noncomputable def zeroTRSEnergy (lam pDeg : ℕ → ℝ) (dMax kMax J : ℕ)
    (p q : ℤ → ℝ) : ℝ :=
  (1 / 2) * ∑ y : ZMod 2, ∑ d ∈ Finset.Icc 1 dMax, lam d *
      ∑ u : Fin d → ↥(spDomain J),
        (∏ a : Fin d, q (u a).1) * eBetheVar (spinOfBitInt y) (fun a ↦ (u a).1) +
    (profileAvgDeg lam dMax / profileAvgDeg pDeg kMax) * ∑ k ∈ Finset.Icc 1 kMax, pDeg k *
      ∑ h : Fin k → ↥(spVarDomain dMax J),
        (∏ j : Fin k, p (h j).1) * eBetheFactorSoft J (fun j ↦ (h j).1) -
    profileAvgDeg lam dMax * ∑ h ∈ spVarDomain dMax J, ∑ u ∈ spDomain J,
      p h * q u * eBetheEdge h u

/-- Definitional unfolding of `zeroTRSEnergy`. -/
theorem zeroTRSEnergy_def (lam pDeg : ℕ → ℝ) (dMax kMax J : ℕ) :
    zeroTRSEnergy lam pDeg dMax kMax J = fun p q ↦
      (1 / 2) * ∑ y : ZMod 2, ∑ d ∈ Finset.Icc 1 dMax, lam d *
          ∑ u : Fin d → ↥(spDomain J),
            (∏ a : Fin d, q (u a).1) * eBetheVar (spinOfBitInt y) (fun a ↦ (u a).1) +
        (profileAvgDeg lam dMax / profileAvgDeg pDeg kMax) * ∑ k ∈ Finset.Icc 1 kMax, pDeg k *
          ∑ h : Fin k → ↥(spVarDomain dMax J),
            (∏ j : Fin k, p (h j).1) * eBetheFactorSoft J (fun j ↦ (h j).1) -
        profileAvgDeg lam dMax * ∑ h ∈ spVarDomain dMax J, ∑ u ∈ spDomain J,
          p h * q u * eBetheEdge h u := by rfl

/-- Pointwise evaluation of `zeroTRSEnergy`. -/
@[simp, grind =]
theorem zeroTRSEnergy_apply (lam pDeg : ℕ → ℝ) (dMax kMax J : ℕ) (p q : ℤ → ℝ) :
    zeroTRSEnergy lam pDeg dMax kMax J p q =
      (1 / 2) * ∑ y : ZMod 2, ∑ d ∈ Finset.Icc 1 dMax, lam d *
          ∑ u : Fin d → ↥(spDomain J),
            (∏ a : Fin d, q (u a).1) * eBetheVar (spinOfBitInt y) (fun a ↦ (u a).1) +
        (profileAvgDeg lam dMax / profileAvgDeg pDeg kMax) * ∑ k ∈ Finset.Icc 1 kMax, pDeg k *
          ∑ h : Fin k → ↥(spVarDomain dMax J),
            (∏ j : Fin k, p (h j).1) * eBetheFactorSoft J (fun j ↦ (h j).1) -
        profileAvgDeg lam dMax * ∑ h ∈ spVarDomain dMax J, ∑ u ∈ spDomain J,
          p h * q u * eBetheEdge h u := by rfl

end ZeroTRSEnergy

/-! ### 6. Exact `(2, 2)`-Regular Rational Witness and Errata Refutations -/

section WitnessAndErrata

/-- Regular degree-`2` profile weight `1_{n = 2}`. -/
def reg22Profile (n : ℕ) : ℝ :=
  if n = 2 then 1 else 0

/-- Definitional unfolding of `reg22Profile`. -/
theorem reg22Profile_def : reg22Profile = fun n : ℕ ↦ if n = 2 then (1 : ℝ) else 0 := by rfl

/-- Pointwise evaluation of `reg22Profile`. -/
@[simp, grind =]
theorem reg22Profile_apply (n : ℕ) : reg22Profile n = if n = 2 then 1 else 0 := by rfl

/-- Uniform factor-to-variable witness distribution `(1/3, 1/3, 1/3)` on `spDomain 1`. -/
noncomputable def witnessQZeroT (u : ℤ) : ℝ :=
  if u ∈ spDomain 1 then 1 / 3 else 0

/-- Definitional unfolding of `witnessQZeroT`. -/
theorem witnessQZeroT_def :
    witnessQZeroT = fun u : ℤ ↦ if u ∈ spDomain 1 then (1 / 3 : ℝ) else 0 := by rfl

/-- Pointwise evaluation of `witnessQZeroT`. -/
@[simp, grind =]
theorem witnessQZeroT_apply (u : ℤ) :
    witnessQZeroT u = if u ∈ spDomain 1 then 1 / 3 else 0 := by rfl

/-- Exact `(2, 2)`-regular variable-to-factor witness distribution on `[-2, 2]`:
`p(0) = 1/3`, `p(±1) = p(±2) = 1/6`. -/
noncomputable def witnessPZeroT (h : ℤ) : ℝ :=
  if h = 0 then 1 / 3 else if h ∈ spVarDomain 2 1 then 1 / 6 else 0

/-- Definitional unfolding of `witnessPZeroT`. -/
theorem witnessPZeroT_def :
    witnessPZeroT = fun h : ℤ ↦
      if h = 0 then (1 / 3 : ℝ) else if h ∈ spVarDomain 2 1 then 1 / 6 else 0 := by rfl

/-- Pointwise evaluation of `witnessPZeroT`. -/
@[simp, grind =]
theorem witnessPZeroT_apply (h : ℤ) :
    witnessPZeroT h =
      if h = 0 then 1 / 3 else if h ∈ spVarDomain 2 1 then 1 / 6 else 0 := by rfl

private lemma spDomain_one_eq : spDomain 1 = ({-1, 0, 1} : Finset ℤ) := by
  ext z; simp only [mem_spDomain_iff, Finset.mem_insert, Finset.mem_singleton]; omega

private lemma spVarDomain_two_one_eq :
    spVarDomain 2 1 = ({-2, -1, 0, 1, 2} : Finset ℤ) := by
  ext z; simp only [mem_spVarDomain_iff, Finset.mem_insert, Finset.mem_singleton]; omega

/-- `witnessQZeroT` is a probability distribution on `spDomain 1`. -/
theorem isIntProbOn_witnessQZeroT : IsIntProbOn (spDomain 1) witnessQZeroT := by
  refine (isIntProbOn_iff _ _).mpr ⟨fun z ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · rw [witnessQZeroT_apply]; split_ifs <;> norm_num
  · rw [witnessQZeroT_apply, ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hz]
  · rw [spDomain_one_eq]
    norm_num [witnessQZeroT_apply, spDomain_one_eq]

/-- `witnessPZeroT` is a probability distribution on `spVarDomain 2 1`. -/
theorem isIntProbOn_witnessPZeroT : IsIntProbOn (spVarDomain 2 1) witnessPZeroT := by
  refine (isIntProbOn_iff _ _).mpr ⟨fun z ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · rw [witnessPZeroT_apply]; split_ifs <;> norm_num
  · rw [witnessPZeroT_apply, ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hz]
    split_ifs with h0
    · have h0m : (0 : ℤ) ∈ spVarDomain 2 1 := by rw [mem_spVarDomain_iff]; norm_num
      exact absurd (h0 ▸ h0m) hz
    · rfl
  · rw [spVarDomain_two_one_eq]
    norm_num [witnessPZeroT_apply, spVarDomain_two_one_eq]

private lemma profileAvgDeg_reg22 : profileAvgDeg reg22Profile 2 = 2 := by
  rw [profileAvgDeg_apply, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  norm_num [reg22Profile_apply]

private lemma witnessPZeroT_neg (z : ℤ) : witnessPZeroT (-z) = witnessPZeroT z := by
  rw [witnessPZeroT_apply, witnessPZeroT_apply]
  have h0 : (-z = 0) ↔ (z = 0) := by omega
  have hm : (-z ∈ spVarDomain 2 1) ↔ (z ∈ spVarDomain 2 1) := by
    simp only [mem_spVarDomain_iff]; omega
  simp only [h0, hm]

/-- `(witnessPZeroT, witnessQZeroT)` is an exact `(2, 2)`-regular zero-`T` RS fixed point
at `J = 1`. -/
theorem isZeroTRSFixedPoint_witnessZeroT :
    IsZeroTRSFixedPoint 2 2 1 reg22Profile reg22Profile witnessPZeroT witnessQZeroT := by
  have havg : 0 < profileAvgDeg reg22Profile 2 := by rw [profileAvgDeg_reg22]; norm_num
  have hreg_nn : ∀ i ∈ Finset.Icc 1 2, 0 ≤ reg22Profile i := fun i _ ↦ by
    rw [reg22Profile_apply]; split_ifs <;> norm_num
  have hprobV := isIntProbOn_zeroTRSVarMap isIntProbOn_witnessQZeroT hreg_nn havg
  have hprobF := isIntProbOn_zeroTRSFactorMap isIntProbOn_witnessPZeroT hreg_nn havg
  have hex0 : excessDegreeResidual reg22Profile 2 0 = 0 := by
    simp [excessDegreeResidual_apply, endDegreeResidual_apply, reg22Profile_apply]
  have hex1 : excessDegreeResidual reg22Profile 2 1 = 1 := by
    rw [excessDegreeResidual_apply, endDegreeResidual_apply]
    simp [reg22Profile_apply]
  rw [isZeroTRSFixedPoint_iff]
  refine ⟨fun h ↦ ?_, fun u ↦ ?_⟩
  · by_cases hh : h ∈ spVarDomain 2 1
    · rw [zeroTRSVarMap_apply, show Finset.range 2 = {0, 1} by decide,
        Finset.sum_pair (by decide), hex0, zero_mul, zero_mul, zero_add, hex1, one_mul,
        zmod2_sum_univ]
      simp_rw [← (finOneEquiv ↥(spDomain 1)).sum_comp]
      simp only [Fin.prod_univ_one, Fin.sum_univ_one, finOneEquiv_apply, fVarMSInt_apply]
      rw [Finset.sum_coe_sort (spDomain 1) (fun z ↦
          witnessQZeroT z * if h = spinOfBitInt 0 + z then 1 else 0),
        Finset.sum_coe_sort (spDomain 1) (fun z ↦
          witnessQZeroT z * if h = spinOfBitInt 1 + z then 1 else 0)]
      rw [spVarDomain_two_one_eq] at hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl | rfl | rfl <;>
        · simp only [spinOfBitInt_apply, witnessQZeroT_apply, witnessPZeroT_apply,
            spDomain_one_eq, spVarDomain_two_one_eq]
          norm_num [Finset.sum_insert, Finset.sum_singleton]
    · rw [isIntProbOn_witnessPZeroT.eq_zero_of_not_mem hh, hprobV.eq_zero_of_not_mem hh]
  · by_cases hu : u ∈ spDomain 1
    · rw [spDomain_one_eq] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      have h1 : zeroTRSFactorMap reg22Profile 2 2 1 witnessPZeroT 1 = 1 / 3 := by
        change zeroTRSFactorMap reg22Profile 2 2 1 witnessPZeroT ((1 : ℕ) : ℤ) = 1 / 3
        rw [zeroTRSFactorMap_eq_J reg22Profile 2 2 (by norm_num) witnessPZeroT_neg
          (by simp [reg22Profile_apply])]
        simp only [Nat.add_one_sub_one, Finset.Icc_self, Finset.sum_singleton, hex1, one_mul,
          Nat.sub_self, pow_zero, pow_one, Nat.cast_one]
        have hf : (spVarDomain 2 1).filter ((1 : ℤ) ≤ ·) = ({1, 2} : Finset ℤ) := by
          rw [spVarDomain_two_one_eq]
          ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
        rw [hf, Finset.sum_pair (by decide)]
        norm_num [witnessPZeroT_apply, spVarDomain_two_one_eq]
      rcases hu with rfl | rfl | rfl
      · rw [show (-1 : ℤ) = -(1 : ℤ) by rfl, zeroTRSFactorMap_neg reg22Profile 2 2 1
          witnessPZeroT_neg (by simp [reg22Profile_apply]) 1, h1]
        norm_num [witnessQZeroT_apply, spDomain_one_eq]
      · rw [zeroTRSFactorMap_zero reg22Profile 2 2 (by norm_num) isIntProbOn_witnessPZeroT
          (by simp [reg22Profile_apply])]
        simp only [Nat.add_one_sub_one, Finset.Icc_self, Finset.sum_singleton, hex1, one_mul,
          pow_one]
        norm_num [witnessPZeroT_apply, witnessQZeroT_apply, spDomain_one_eq]
      · rw [h1]
        norm_num [witnessQZeroT_apply, spDomain_one_eq]
    · rw [isIntProbOn_witnessQZeroT.eq_zero_of_not_mem hu, hprobF.eq_zero_of_not_mem hu]

/-- Exact zero-temperature RS Bethe minimal energy `E^{rs} = -1 / 3` on the `(2, 2)`-regular
witness at `J = 1`. -/
theorem zeroTRSEnergy_witnessZeroT :
    zeroTRSEnergy reg22Profile reg22Profile 2 2 1 witnessPZeroT witnessQZeroT = -1 / 3 := by
  rw [zeroTRSEnergy_apply, profileAvgDeg_reg22, div_self (by norm_num), one_mul]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc]
  have hvar1 : ∀ s : ZMod 2, (∑ d ∈ ({1, 2} : Finset ℕ), reg22Profile d *
      ∑ u : Fin d → ↥(spDomain 1), (∏ a : Fin d, witnessQZeroT (u a).1) *
        eBetheVar (spinOfBitInt s) (fun a ↦ (u a).1)) = 1 / 9 := fun s ↦ by
    rw [Finset.sum_pair (by decide)]
    have hr1 : reg22Profile 1 = 0 := by simp [reg22Profile_apply]
    have hr2 : reg22Profile 2 = 1 := by simp [reg22Profile_apply]
    rw [hr1, zero_mul, zero_add, hr2, one_mul, ← (finTwoEquiv ↥(spDomain 1)).sum_comp,
      Fintype.sum_prod_type]
    have hterm : ∀ x y : ↥(spDomain 1),
        (∏ a : Fin 2, witnessQZeroT (finTwoEquiv ↥(spDomain 1) (x, y) a).1) *
          eBetheVar (spinOfBitInt s) (fun a ↦ (finTwoEquiv ↥(spDomain 1) (x, y) a).1) =
        witnessQZeroT x.1 * witnessQZeroT y.1 *
          (-|(spinOfBitInt s : ℝ) + ((x.1 : ℝ) + (y.1 : ℝ))| +
            (|(x.1 : ℝ)| + |(y.1 : ℝ)|)) := fun x y ↦ by
      simp only [Fin.prod_univ_two, Fin.sum_univ_two, finTwoEquiv_apply_zero,
        finTwoEquiv_apply_one, eBetheVar_apply]
    simp_rw [hterm]
    rw [sum_coe_sort_prod (spDomain 1) (fun u v ↦ witnessQZeroT u * witnessQZeroT v *
      (-|(spinOfBitInt s : ℝ) + ((u : ℝ) + (v : ℝ))| + (|(u : ℝ)| + |(v : ℝ)|)))]
    rcases zmod2_cases s with rfl | rfl <;>
      · simp only [spinOfBitInt_apply, witnessQZeroT_apply, spDomain_one_eq]
        norm_num [Finset.sum_insert, Finset.sum_singleton]
  have hfac : (∑ k ∈ ({1, 2} : Finset ℕ), reg22Profile k *
      ∑ h : Fin k → ↥(spVarDomain 2 1), (∏ j : Fin k, witnessPZeroT (h j).1) *
        eBetheFactorSoft 1 (fun j ↦ (h j).1)) = 4 / 9 := by
    rw [Finset.sum_pair (by decide)]
    have hr1 : reg22Profile 1 = 0 := by simp [reg22Profile_apply]
    have hr2 : reg22Profile 2 = 1 := by simp [reg22Profile_apply]
    rw [hr1, zero_mul, zero_add, hr2, one_mul, ← (finTwoEquiv ↥(spVarDomain 2 1)).sum_comp,
      Fintype.sum_prod_type]
    have hfin : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    have hterm : ∀ x y : ↥(spVarDomain 2 1),
        (∏ j : Fin 2, witnessPZeroT (finTwoEquiv ↥(spVarDomain 2 1) (x, y) j).1) *
          eBetheFactorSoft 1 (fun j ↦ (finTwoEquiv ↥(spVarDomain 2 1) (x, y) j).1) =
        witnessPZeroT x.1 * witnessPZeroT y.1 *
          (2 * min (1 : ℝ) (min |(x.1 : ℝ)| |(y.1 : ℝ)|) *
            heaviside (-((x.1 : ℝ) * (y.1 : ℝ)))) := fun x y ↦ by
      rw [Fin.prod_univ_two]
      simp only [eBetheFactorSoft_apply, hfin, ↓reduceDIte, Fin.prod_univ_two,
        fin2_inf'_univ, finTwoEquiv_apply_zero, finTwoEquiv_apply_one, Nat.cast_one]
    simp_rw [hterm]
    rw [sum_coe_sort_prod (spVarDomain 2 1) (fun a b ↦ witnessPZeroT a * witnessPZeroT b *
      (2 * min (1 : ℝ) (min |(a : ℝ)| |(b : ℝ)|) * heaviside (-((a : ℝ) * (b : ℝ)))))]
    norm_num [Finset.sum_insert, Finset.sum_singleton, witnessPZeroT_apply, spVarDomain_two_one_eq,
      heaviside_apply]
  have hedge : (∑ h ∈ spVarDomain 2 1, ∑ u ∈ spDomain 1,
      witnessPZeroT h * witnessQZeroT u * eBetheEdge h u) = 4 / 9 := by
    rw [spVarDomain_two_one_eq, spDomain_one_eq]
    norm_num [Finset.sum_insert, Finset.sum_singleton, witnessPZeroT_apply, witnessQZeroT_apply,
      spDomain_one_eq, spVarDomain_two_one_eq, eBetheEdge_apply]
  rw [zmod2_sum_univ, hvar1 0, hvar1 1, hfac, hedge]
  norm_num

/-- Exact zero-temperature RS distortion `D^{rs} = 1 / 3` on the `(2, 2)`-regular witness
at `J = 1`. -/
theorem zeroTDistortion_witnessZeroT :
    zeroTDistortion
      (zeroTRSEnergy reg22Profile reg22Profile 2 2 1 witnessPZeroT witnessQZeroT) = 1 / 3 := by
  rw [zeroTDistortion_apply, zeroTRSEnergy_witnessZeroT]
  norm_num

/-- Counterexample refuting literal `(248)` (`endDegreeResidual` over `1..dMax` instead of
`excessDegreeResidual` over `0..dMax-1`): on `reg22Profile` at `h = 3`, literal `(248)` gives
`1 / 18`, whereas `zeroTRSVarMap` vanishes (`0`). -/
theorem exists_literalEq248_ne_zeroTRSVarMap :
    (∑ d ∈ Finset.Icc 1 2, endDegreeResidual reg22Profile 2 d *
        intConv zeroTSourceDist (intConvIter witnessQZeroT d) 3) = 1 / 18 ∧
      zeroTRSVarMap reg22Profile 2 1 witnessQZeroT 3 = 0 ∧
      (∑ d ∈ Finset.Icc 1 2, endDegreeResidual reg22Profile 2 d *
          intConv zeroTSourceDist (intConvIter witnessQZeroT d) 3) ≠
        zeroTRSVarMap reg22Profile 2 1 witnessQZeroT 3 := by
  have havg : 0 < profileAvgDeg reg22Profile 2 := by rw [profileAvgDeg_reg22]; norm_num
  have hreg_nn : ∀ i ∈ Finset.Icc 1 2, 0 ≤ reg22Profile i := fun i _ ↦ by
    rw [reg22Profile_apply]; split_ifs <;> norm_num
  have hprob := isIntProbOn_zeroTRSVarMap isIntProbOn_witnessQZeroT hreg_nn havg
  have h3_not_mem : (3 : ℤ) ∉ spVarDomain 2 1 := by
    rw [mem_spVarDomain_iff]; norm_num
  have hvar0 : zeroTRSVarMap reg22Profile 2 1 witnessQZeroT 3 = 0 :=
    hprob.eq_zero_of_not_mem h3_not_mem
  have hq2 : ∀ z : ℤ, intConvIter witnessQZeroT 2 z =
      ∑ u ∈ ({-1, 0, 1} : Finset ℤ), ∑ v ∈ ({-1, 0, 1} : Finset ℤ),
        (1 / 9 : ℝ) * if z = u + v then 1 else 0 := fun z ↦ by
    rw [intConvIter_eq_sum_fin (fun _ hz ↦ isIntProbOn_witnessQZeroT.eq_zero_of_not_mem hz),
      ← (finTwoEquiv ↥(spDomain 1)).sum_comp, Fintype.sum_prod_type]
    have hterm : ∀ x y : ↥(spDomain 1),
        (∏ a : Fin 2, witnessQZeroT (finTwoEquiv ↥(spDomain 1) (x, y) a).1) *
          (if z = ∑ a : Fin 2, (finTwoEquiv ↥(spDomain 1) (x, y) a).1 then 1 else 0) =
        witnessQZeroT x.1 * witnessQZeroT y.1 * (if z = x.1 + y.1 then 1 else 0) := fun x y ↦ by
      simp only [Fin.prod_univ_two, Fin.sum_univ_two, finTwoEquiv_apply_zero,
        finTwoEquiv_apply_one]
    simp_rw [hterm]
    rw [sum_coe_sort_prod (spDomain 1) (fun u v ↦
      witnessQZeroT u * witnessQZeroT v * (if z = u + v then 1 else 0)), spDomain_one_eq]
    refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    have hqu : witnessQZeroT u = 1 / 3 := by
      rw [witnessQZeroT_apply, spDomain_one_eq]; simp [hu]
    have hqv : witnessQZeroT v = 1 / 3 := by
      rw [witnessQZeroT_apply, spDomain_one_eq]; simp [hv]
    rw [hqu, hqv]
    ring
  have hconv2 : intConv zeroTSourceDist (intConvIter witnessQZeroT 2) 3 = 1 / 18 := by
    rw [intConv_apply]
    have hsupp : ∀ s ∉ ({1, -1} : Finset ℤ),
        zeroTSourceDist s * intConvIter witnessQZeroT 2 (3 - s) = 0 := fun s hs ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      simp [zeroTSourceDist_apply, hs.1, hs.2]
    rw [tsum_eq_sum hsupp, Finset.sum_pair (by decide)]
    have hz1 : zeroTSourceDist 1 = 1 / 2 := by simp [zeroTSourceDist_apply]
    have hzm1 : zeroTSourceDist (-1) = 1 / 2 := by simp [zeroTSourceDist_apply]
    rw [hz1, hzm1, show (3 - 1 : ℤ) = 2 by norm_num, show (3 - -1 : ℤ) = 4 by norm_num,
      hq2 2, hq2 4]
    norm_num [Finset.sum_insert, Finset.sum_singleton]
  have hlit : (∑ d ∈ Finset.Icc 1 2, endDegreeResidual reg22Profile 2 d *
      intConv zeroTSourceDist (intConvIter witnessQZeroT d) 3) = 1 / 18 := by
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    have he1 : endDegreeResidual reg22Profile 2 1 = 0 := by
      simp [endDegreeResidual_apply, reg22Profile_apply]
    have he2 : endDegreeResidual reg22Profile 2 2 = 1 := by
      rw [endDegreeResidual_apply]
      simp [reg22Profile_apply]
    rw [he1, zero_mul, zero_add, he2, one_mul, hconv2]
  exact ⟨hlit, hvar0, by rw [hlit, hvar0]; norm_num⟩

/-- Counterexample refuting the unclipped tail formula `(254)` at the boundary `u = J = 1`:
subtracting the strict-tail term gives `1 / 6`, whereas `zeroTRSFactorMap` evaluates to `1 / 3`. -/
theorem exists_literalEq254_ne_zeroTRSFactorMap :
    (∑ k ∈ Finset.Icc 1 (2 - 1), excessDegreeResidual reg22Profile 2 k * 2 ^ (k - 1) *
        ((∑ h ∈ (spVarDomain 2 1).filter ((1 : ℤ) ≤ ·), witnessPZeroT h) ^ k -
          (∑ h ∈ (spVarDomain 2 1).filter ((1 : ℤ) < ·), witnessPZeroT h) ^ k)) = 1 / 6 ∧
      zeroTRSFactorMap reg22Profile 2 2 1 witnessPZeroT 1 = 1 / 3 ∧
      (∑ k ∈ Finset.Icc 1 (2 - 1), excessDegreeResidual reg22Profile 2 k * 2 ^ (k - 1) *
          ((∑ h ∈ (spVarDomain 2 1).filter ((1 : ℤ) ≤ ·), witnessPZeroT h) ^ k -
            (∑ h ∈ (spVarDomain 2 1).filter ((1 : ℤ) < ·), witnessPZeroT h) ^ k)) ≠
        zeroTRSFactorMap reg22Profile 2 2 1 witnessPZeroT 1 := by
  have hex1 : excessDegreeResidual reg22Profile 2 1 = 1 := by
    rw [excessDegreeResidual_apply, endDegreeResidual_apply]
    simp [reg22Profile_apply]
  have hge : (spVarDomain 2 1).filter ((1 : ℤ) ≤ ·) = ({1, 2} : Finset ℤ) := by
    rw [spVarDomain_two_one_eq]
    ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
  have hgt : (spVarDomain 2 1).filter ((1 : ℤ) < ·) = ({2} : Finset ℤ) := by
    rw [spVarDomain_two_one_eq]
    ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
  have hunclip : (∑ k ∈ Finset.Icc 1 (2 - 1), excessDegreeResidual reg22Profile 2 k * 2 ^ (k - 1) *
      ((∑ h ∈ (spVarDomain 2 1).filter ((1 : ℤ) ≤ ·), witnessPZeroT h) ^ k -
        (∑ h ∈ (spVarDomain 2 1).filter ((1 : ℤ) < ·), witnessPZeroT h) ^ k)) = 1 / 6 := by
    simp only [Nat.add_one_sub_one, Finset.Icc_self, Finset.sum_singleton, hex1, one_mul,
      Nat.sub_self, pow_zero, pow_one, hge, hgt]
    norm_num [witnessPZeroT_apply, spVarDomain_two_one_eq]
  have htrue : zeroTRSFactorMap reg22Profile 2 2 1 witnessPZeroT 1 = 1 / 3 := by
    change zeroTRSFactorMap reg22Profile 2 2 1 witnessPZeroT ((1 : ℕ) : ℤ) = 1 / 3
    rw [zeroTRSFactorMap_eq_J reg22Profile 2 2 (by norm_num) witnessPZeroT_neg
      (by simp [reg22Profile_apply])]
    simp only [Nat.add_one_sub_one, Finset.Icc_self, Finset.sum_singleton, hex1, one_mul,
      Nat.sub_self, pow_zero, pow_one, Nat.cast_one]
    rw [hge, Finset.sum_pair (by decide)]
    norm_num [witnessPZeroT_apply, spVarDomain_two_one_eq]
  exact ⟨hunclip, htrue, by rw [hunclip, htrue]; norm_num⟩

end WitnessAndErrata

end Papers.arxiv_2207_00504
