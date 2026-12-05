module

/- Source paper attribution (adapted work):
Title: Isometric Embeddings of Bounded Metric Spaces into the Gromov-Hausdorff Class
Authors: Alexander O. Ivanov, Alexey A. Tuzhilin
Source: arXiv:2203.02904 (v1), https://arxiv.org/abs/2203.02904
Copyright: Copyright (c) 2022 Alexander O. Ivanov, Alexey A. Tuzhilin
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2203_02904.MetricCones

import Mathlib.Data.PNat.Basic

/-!
# Cloud-Merging and Infinite-Distortion Counterexamples in Gromov–Hausdorff Geometry

This module formalizes the two counterexamples at the end of Section 2 of Ivanov and Tuzhilin
(`arXiv:2203.02904v1`):

1. **Distinct pair-space clouds projecting into the same $\mathcal{GH}$-cloud** (Section 2,
   Remark 13, lines 354–360): `PosNatSpace` ($\mathbb{N}_{>0} \subseteq \mathbb{R}$) with the
   re-enumeration `posNatOddPowEquiv` sending $2^{k-1} \mapsto 2k - 1$ yields distance vectors in
   distinct clouds of $\mathbb{R}^{\mathcal{N}}$ whose canonical projections coincide.
2. **Finite Gromov–Hausdorff distance with infinite bijection distortion** (Section 2, Example 14,
   lines 364–366): `PowersOfTwoSpace` ($\{2^n\}_{n \in \mathbb{N}}$) and `PowersOfTwoShiftSpace`
   ($\{2^n\} \cup \{2^n + 1\}$) have $d_{\mathrm{GH}} \le 1/2$, while every bijection between
   them has infinite distortion.

## Main declarations

- `PosNatSpace`, `posNatOddPowEquiv`, `edist_posNatReflVec_posNatOddPowVec_eq_top`,
  `coneProj_posNatReflVec_eq_posNatOddPowVec`: distinct clouds in `PairSpace ℕ+` mapping to the
  same element of `GHCard ℵ₀`.
- `PowersOfTwoSpace`, `PowersOfTwoShiftSpace`, `powersOfTwoCorrespondence`,
  `edistortion_powersOfTwoCorrespondence`, `correspondenceEGHDist_powersOfTwo_le_half`,
  `mapEDistortion_equiv_powersOfTwo_eq_top`, `edist_distVec_powersOfTwo_eq_top`: finite
  Gromov–Hausdorff distance with infinite distortion on every bijection.

## Source correspondence

- Section 2 cloud-merging remark on $\mathbb{N}_{>0}$ (lines 354–360):
  `PosNatSpace`, `posNatOddPowEquiv`, `edist_posNatReflVec_posNatOddPowVec_eq_top`,
  `coneProj_posNatReflVec_eq_posNatOddPowVec`.
- Section 2 bijection-distortion example (lines 364–366):
  `PowersOfTwoSpace`, `PowersOfTwoShiftSpace`, `powersOfTwoCorrespondence`,
  `correspondenceEGHDist_powersOfTwo_le_half`, `mapEDistortion_equiv_powersOfTwo_eq_top`,
  `edist_distVec_powersOfTwo_eq_top`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2203_02904

public section

open Metric GromovHausdorff

open scoped ENNReal NNReal Cardinal Topology Pointwise
universe u v


private lemma ennreal_two_mul_le_iff {a b : ℝ≥0∞} : 2 * a ≤ 2 * b ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ mul_le_mul_of_nonneg_left h bot_le⟩
  have hdiv := ENNReal.div_le_div_right h 2
  rwa [mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top,
    mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top] at hdiv

private lemma nat_add_two_le_two_pow_succ (k : ℕ) : k + 2 ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => omega
  | succ _ _ => rw [pow_succ]; omega

/-! ### 4. Distinct Clouds Mapping to the Same $\mathcal{GH}$-Cloud and Infinite Bijection
Distortion -/

section PosNatCloudCounterexample

/-- The subspace $\mathbb{N}_{> 0} = \{1, 2, 3, \dots\} \subseteq \mathbb{R}$ endowed with the
standard Euclidean distance from `ℝ`. -/
@[expose] def PosNatSpace : Set ℝ := {x : ℝ | ∃ k : ℕ, x = (k : ℝ) + 1}
/-- Equational unfolding of `PosNatSpace`. -/
theorem posNatSpace_def : PosNatSpace = {x : ℝ | ∃ k : ℕ, x = (k : ℝ) + 1} := rfl

/-- Canonical bijection between `ℕ+` (`PNat`) and `↥PosNatSpace`. -/
noncomputable def pnatEquivPosNatSpace : ℕ+ ≃ ↥PosNatSpace :=
  Equiv.ofBijective
    (fun m : ℕ+ ↦ ⟨((m : ℕ) : ℝ), (m : ℕ) - 1, by exact_mod_cast (Nat.sub_add_cancel m.pos).symm⟩)
    ⟨fun _ _ h ↦ PNat.eq (Nat.cast_inj.mp (congrArg Subtype.val h)),
     fun ⟨_, k, hx⟩ ↦ ⟨⟨k + 1, Nat.succ_pos k⟩, Subtype.ext ((Nat.cast_succ k).trans hx.symm)⟩⟩
@[simp, grind =] theorem coe_pnatEquivPosNatSpace (m : ℕ+) :
    (pnatEquivPosNatSpace m : ℝ) = ((m : ℕ) : ℝ) :=
  congrArg Subtype.val (Equiv.ofBijective_apply _ _ m)
/-- `↥PosNatSpace` is nonempty (containing $1$). -/
instance instNonemptyPosNatSpace : Nonempty ↥PosNatSpace := ⟨⟨1, 0, by norm_num⟩⟩
/-- `↥PosNatSpace` has countable cardinality `ℵ₀`. -/
theorem cardinalMk_posNatSpace : #↥PosNatSpace = ℵ₀ :=
  pnatEquivPosNatSpace.symm.cardinal_eq.trans Cardinal.mk_pnat

private def pnatPowTwoFn (k : ℕ) : ℕ+ := ⟨2 ^ k, Nat.two_pow_pos k⟩
private def pnatOddFn (k : ℕ) : ℕ+ := ⟨2 * k + 1, Nat.succ_pos _⟩
private abbrev pnatPowTwoSet : Set ℕ+ := Set.range pnatPowTwoFn
private abbrev pnatOddSet : Set ℕ+ := Set.range pnatOddFn
private lemma pnatPowTwoFn_injective : Function.Injective pnatPowTwoFn := fun _ _ h ↦
  Nat.pow_right_injective (by omega) (congrArg Subtype.val h)
private lemma pnatOddFn_injective : Function.Injective pnatOddFn := fun i j h ↦ by
  have hv : 2 * i + 1 = 2 * j + 1 := congrArg Subtype.val h; omega

private lemma cardinalMk_pnatPowTwoCompl : #↥(pnatPowTwoSetᶜ) = ℵ₀ := by
  refine le_antisymm ((Cardinal.mk_subtype_le _).trans_eq Cardinal.mk_pnat) ?_
  let f : ℕ → ↥(pnatPowTwoSetᶜ) := fun j ↦ ⟨⟨2 * j + 3, by omega⟩, by
    rintro ⟨k, hk⟩; have hv : 2 ^ k = 2 * j + 3 := congrArg Subtype.val hk
    cases k with
    | zero => simp at hv
    | succ _ => rw [pow_succ] at hv; omega⟩
  have hf : Function.Injective f := fun i j h ↦ by
    have hv : 2 * i + 3 = 2 * j + 3 := congrArg (fun z ↦ z.1.1) h; omega
  exact Cardinal.mk_nat ▸ Cardinal.mk_le_of_injective hf

private lemma cardinalMk_pnatOddCompl : #↥(pnatOddSetᶜ) = ℵ₀ := by
  refine le_antisymm ((Cardinal.mk_subtype_le _).trans_eq Cardinal.mk_pnat) ?_
  let f : ℕ → ↥(pnatOddSetᶜ) := fun j ↦ ⟨⟨2 * j + 2, by omega⟩, by
    rintro ⟨k, hk⟩; have hv : 2 * k + 1 = 2 * j + 2 := congrArg Subtype.val hk; omega⟩
  have hf : Function.Injective f := fun i j h ↦ by
    have hv : 2 * i + 2 = 2 * j + 2 := congrArg (fun z ↦ z.1.1) h; omega
  exact Cardinal.mk_nat ▸ Cardinal.mk_le_of_injective hf

/-- Self-enumeration $\eta : \mathbb{N}_{> 0} \simeq \mathbb{N}_{> 0}$ on `↥PosNatSpace` mapping
$2^k \mapsto 2k + 1$ for all $k \ge 0$ ($2^{n-1} \mapsto 2n - 1$ for $n \ge 1$) and bijecting the
complement onto the positive even integers. -/
noncomputable def posNatOddPowEquiv : ↥PosNatSpace ≃ ↥PosNatSpace := by
  classical
  let ν : ↥pnatPowTwoSet ≃ ↥pnatOddSet :=
    (Equiv.ofInjective pnatPowTwoFn pnatPowTwoFn_injective).symm.trans
      (Equiv.ofInjective pnatOddFn pnatOddFn_injective)
  let μ : ↥(pnatPowTwoSetᶜ) ≃ ↥(pnatOddSetᶜ) := Classical.choice
    (Cardinal.eq.mp (cardinalMk_pnatPowTwoCompl.trans cardinalMk_pnatOddCompl.symm))
  exact pnatEquivPosNatSpace.symm.trans (((Equiv.Set.sumCompl pnatPowTwoSet).symm.trans
    ((Equiv.sumCongr ν μ).trans (Equiv.Set.sumCompl pnatOddSet))).trans pnatEquivPosNatSpace)

/-- On powers of two, `posNatOddPowEquiv` maps $2^k$ to $2k + 1$. -/
@[simp] theorem coe_posNatOddPowEquiv_pow_two (k : ℕ) :
    (posNatOddPowEquiv (pnatEquivPosNatSpace (⟨2 ^ k, Nat.two_pow_pos k⟩ : ℕ+)) : ℝ) =
      (2 * k + 1 : ℝ) := by
  classical
  set x : ℕ+ := ⟨2 ^ k, Nat.two_pow_pos k⟩
  have hx : x ∈ pnatPowTwoSet := ⟨k, rfl⟩
  rw [posNatOddPowEquiv]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.Set.sumCompl_symm_apply_of_mem hx,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.Set.sumCompl_apply_inl, coe_pnatEquivPosNatSpace]
  have hsymm : (Equiv.ofInjective pnatPowTwoFn pnatPowTwoFn_injective).symm ⟨x, hx⟩ = k :=
    (Equiv.ofInjective pnatPowTwoFn pnatPowTwoFn_injective).injective
      (by rw [Equiv.apply_symm_apply]; rfl)
  rw [hsymm, Equiv.ofInjective_apply]
  change ((2 * k + 1 : ℕ) : ℝ) = 2 * k + 1
  push_cast; rfl

/-- Identity-enumeration distance vector $v = \rho_{\mathbb{N}}^{\mathrm{id}}$ on
`↥PosNatSpace`. -/
@[expose] noncomputable def posNatReflVec : PairSpace ↥PosNatSpace :=
  distVec (Equiv.refl ↥PosNatSpace)
/-- Re-enumerated distance vector $w = \rho_{\mathbb{N}}^\eta$ on `↥PosNatSpace` along
`posNatOddPowEquiv`. -/
@[expose] noncomputable def posNatOddPowVec : PairSpace ↥PosNatSpace := distVec posNatOddPowEquiv

/-- The enumeration distance vectors `posNatReflVec` and `posNatOddPowVec` lie at infinite extended
distance in `PairSpace ↥PosNatSpace`. -/
theorem edist_posNatReflVec_posNatOddPowVec_eq_top :
    edist posNatReflVec posNatOddPowVec = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (r : ℝ) + 2)
  let m₁ : ℕ+ := ⟨2 ^ (k + 1), Nat.two_pow_pos _⟩
  let m₂ : ℕ+ := ⟨2 ^ (k + 2), Nat.two_pow_pos _⟩
  let i : ↥PosNatSpace := pnatEquivPosNatSpace m₁
  let j : ↥PosNatSpace := pnatEquivPosNatSpace m₂
  have hij : i ≠ j := fun h ↦
    (Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : k + 1 < k + 2)).ne
      (congrArg Subtype.val (pnatEquivPosNatSpace.injective h))
  have hvi : posNatReflVec.coord hij = (2 : ℝ) ^ (k + 1) := by
    change |(i : ℝ) - (j : ℝ)| = (2 : ℝ) ^ (k + 1)
    have hi : (i : ℝ) = (2 : ℝ) ^ (k + 1) := by
      rw [coe_pnatEquivPosNatSpace m₁]; exact Nat.cast_pow 2 (k + 1)
    have hj : (j : ℝ) = (2 : ℝ) ^ (k + 2) := by
      rw [coe_pnatEquivPosNatSpace m₂]; exact Nat.cast_pow 2 (k + 2)
    rw [hi, hj, show (2 : ℝ) ^ (k + 1) - (2 : ℝ) ^ (k + 2) = -((2 : ℝ) ^ (k + 1)) by ring,
      abs_neg, abs_of_pos (by positivity)]
  have hwi : posNatOddPowVec.coord hij = 2 := by
    change |(posNatOddPowEquiv i : ℝ) - (posNatOddPowEquiv j : ℝ)| = 2
    rw [coe_posNatOddPowEquiv_pow_two (k + 1), coe_posNatOddPowEquiv_pow_two (k + 2)]
    push_cast
    rw [show (2 * ((k : ℝ) + 1) + 1) - (2 * ((k : ℝ) + 2) + 1) = -2 by ring]; norm_num
  have hpow : (k : ℝ) + 2 ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast nat_add_two_le_two_pow_succ k
  have habs : 2 * (r : ℝ) ≤ |posNatReflVec.coord hij - posNatOddPowVec.coord hij| := by
    rw [hvi, hwi, abs_of_nonneg (by linarith)]; linarith
  have hed : ENNReal.ofReal (2 * (r : ℝ)) ≤ 2 * edist posNatReflVec posNatOddPowVec := calc
    ENNReal.ofReal (2 * (r : ℝ))
      ≤ ENNReal.ofReal |posNatReflVec.coord hij - posNatOddPowVec.coord hij| :=
        ENNReal.ofReal_le_ofReal habs
    _ = edist (posNatReflVec.coord hij) (posNatOddPowVec.coord hij) := by
        rw [edist_dist, Real.dist_eq]
    _ ≤ 2 * edist posNatReflVec posNatOddPowVec := PairSpace.edist_coord_le_two_mul_edist _ _ hij
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal] at hed
  exact ennreal_two_mul_le_iff.mp hed

/-- `posNatReflVec` and `posNatOddPowVec` belong to distinct clouds of `PairSpace ↥PosNatSpace`. -/
theorem cloudOf_posNatReflVec_ne_cloudOf_posNatOddPowVec :
    PairSpace.cloudOf posNatReflVec ≠ PairSpace.cloudOf posNatOddPowVec := by
  rw [Ne, PairSpace.cloudOf_eq_cloudOf_iff, edist_posNatReflVec_posNatOddPowVec_eq_top]; simp

/-- Despite lying in distinct clouds of `PairSpace ↥PosNatSpace`, `posNatReflVec` and
`posNatOddPowVec` map to the same point `toGHCard ↥PosNatSpace _` under `coneProj`. -/
theorem coneProj_posNatReflVec_eq_posNatOddPowVec :
    coneProj cardinalMk_posNatSpace ⟨posNatReflVec, distVec_mem_distanceCone _⟩ =
      coneProj cardinalMk_posNatSpace ⟨posNatOddPowVec, distVec_mem_distanceCone _⟩ := by
  change coneProj cardinalMk_posNatSpace
      ⟨distVec (Equiv.refl ↥PosNatSpace), distVec_mem_distanceCone _⟩ =
    coneProj cardinalMk_posNatSpace ⟨distVec posNatOddPowEquiv, distVec_mem_distanceCone _⟩
  rw [coneProj_distVec cardinalMk_posNatSpace cardinalMk_posNatSpace,
    coneProj_distVec cardinalMk_posNatSpace cardinalMk_posNatSpace]

end PosNatCloudCounterexample

section PowersOfTwoExample

/-- The subspace $X = \{2^n\}_{n \ge 1} \subseteq \mathbb{R}$ of positive integer powers of $2$. -/
@[expose] def PowersOfTwoSpace : Set ℝ := {x : ℝ | ∃ n : ℕ, x = (2 : ℝ) ^ (n + 1)}
/-- Equational unfolding of `PowersOfTwoSpace`. -/
theorem powersOfTwoSpace_def :
    PowersOfTwoSpace = {x : ℝ | ∃ n : ℕ, x = (2 : ℝ) ^ (n + 1)} := rfl
/-- The subspace $Y = X \cup \{2^n + 1\}_{n \ge 1} \subseteq \mathbb{R}$. -/
@[expose] def PowersOfTwoShiftSpace : Set ℝ :=
  PowersOfTwoSpace ∪ {x : ℝ | ∃ n : ℕ, x = (2 : ℝ) ^ (n + 1) + 1}
/-- Equational unfolding of `PowersOfTwoShiftSpace`. -/
theorem powersOfTwoShiftSpace_def :
    PowersOfTwoShiftSpace = PowersOfTwoSpace ∪ {x : ℝ | ∃ n : ℕ, x = (2 : ℝ) ^ (n + 1) + 1} := rfl

private lemma two_pow_succ_ne_two_pow_succ_add_one (n m : ℕ) :
    (2 : ℝ) ^ (n + 1) ≠ (2 : ℝ) ^ (m + 1) + 1 := by
  intro h; have hnat : (2 : ℕ) ^ (n + 1) = (2 : ℕ) ^ (m + 1) + 1 := by exact_mod_cast h
  rw [pow_succ, pow_succ] at hnat; omega
private lemma two_pow_succ_real_eq_iff {n m : ℕ}
    (h : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (m + 1)) : n = m := by
  have hnat : (2 : ℕ) ^ (n + 1) = (2 : ℕ) ^ (m + 1) := by exact_mod_cast h
  have h1 : n + 1 = m + 1 := Nat.pow_right_injective (by omega) hnat; omega

/-- Canonical bijection `ℕ ≃ ↥PowersOfTwoSpace` sending `n` to `2 ^ (n + 1)`. -/
noncomputable def equivPowersOfTwoSpace : ℕ ≃ ↥PowersOfTwoSpace :=
  Equiv.ofBijective (fun n : ℕ ↦ ⟨(2 : ℝ) ^ (n + 1), n, rfl⟩)
    ⟨fun _ _ h ↦ two_pow_succ_real_eq_iff (congrArg Subtype.val h),
     fun ⟨_, n, hx⟩ ↦ ⟨n, Subtype.ext hx.symm⟩⟩
@[simp, grind =] theorem coe_equivPowersOfTwoSpace (n : ℕ) :
    (equivPowersOfTwoSpace n : ℝ) = (2 : ℝ) ^ (n + 1) :=
  congrArg Subtype.val (Equiv.ofBijective_apply _ _ n)

/-- Canonical bijection `ℕ ⊕ ℕ ≃ ↥PowersOfTwoShiftSpace` sending `Sum.inl n` to `2 ^ (n + 1)` and
`Sum.inr n` to `2 ^ (n + 1) + 1`. -/
noncomputable def equivSumPowersOfTwoShiftSpace : ℕ ⊕ ℕ ≃ ↥PowersOfTwoShiftSpace :=
  Equiv.ofBijective
    (Sum.elim (fun n : ℕ ↦ ⟨(2 : ℝ) ^ (n + 1), Or.inl ⟨n, rfl⟩⟩)
      (fun n : ℕ ↦ ⟨(2 : ℝ) ^ (n + 1) + 1, Or.inr ⟨n, rfl⟩⟩))
    ⟨by
      rintro (n | n) (m | m) h
      · exact congrArg Sum.inl (two_pow_succ_real_eq_iff (congrArg Subtype.val h))
      · exact False.elim (two_pow_succ_ne_two_pow_succ_add_one n m (congrArg Subtype.val h))
      · exact False.elim (two_pow_succ_ne_two_pow_succ_add_one m n (congrArg Subtype.val h).symm)
      · have hv : (2 : ℝ) ^ (n + 1) + 1 = (2 : ℝ) ^ (m + 1) + 1 := congrArg Subtype.val h
        exact congrArg Sum.inr (two_pow_succ_real_eq_iff (by linarith)),
     fun ⟨_, hy⟩ ↦ by
      rcases hy with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · exact ⟨Sum.inl n, rfl⟩
      · exact ⟨Sum.inr n, rfl⟩⟩
@[simp, grind =] theorem coe_equivSumPowersOfTwoShiftSpace_inl (n : ℕ) :
    (equivSumPowersOfTwoShiftSpace (Sum.inl n) : ℝ) = (2 : ℝ) ^ (n + 1) :=
  congrArg Subtype.val (Equiv.ofBijective_apply _ _ (Sum.inl n))
@[simp, grind =] theorem coe_equivSumPowersOfTwoShiftSpace_inr (n : ℕ) :
    (equivSumPowersOfTwoShiftSpace (Sum.inr n) : ℝ) = (2 : ℝ) ^ (n + 1) + 1 :=
  congrArg Subtype.val (Equiv.ofBijective_apply _ _ (Sum.inr n))

/-- `↥PowersOfTwoSpace` is nonempty (containing $2$). -/
instance instNonemptyPowersOfTwoSpace : Nonempty ↥PowersOfTwoSpace := ⟨equivPowersOfTwoSpace 0⟩
/-- `↥PowersOfTwoShiftSpace` is nonempty (containing $2$). -/
instance instNonemptyPowersOfTwoShiftSpace : Nonempty ↥PowersOfTwoShiftSpace :=
  ⟨equivSumPowersOfTwoShiftSpace (Sum.inl 0)⟩

/-- `↥PowersOfTwoSpace` has cardinality `ℵ₀`. -/
theorem cardinalMk_powersOfTwoSpace : #↥PowersOfTwoSpace = ℵ₀ :=
  equivPowersOfTwoSpace.symm.cardinal_eq.trans Cardinal.mk_nat
/-- `↥PowersOfTwoShiftSpace` has cardinality `ℵ₀`. -/
theorem cardinalMk_powersOfTwoShiftSpace : #↥PowersOfTwoShiftSpace = ℵ₀ := by
  rw [← equivSumPowersOfTwoShiftSpace.cardinal_eq, Cardinal.mk_sum, Cardinal.mk_nat,
    Cardinal.lift_id, Cardinal.add_eq_self le_rfl]

/-- Correspondence $R = \{(2^n, 2^n), (2^n, 2^n + 1)\}_{n \ge 1}$ between `↥PowersOfTwoSpace` and
`↥PowersOfTwoShiftSpace`. -/
@[expose] def powersOfTwoCorrespondence : Set (↥PowersOfTwoSpace × ↥PowersOfTwoShiftSpace) :=
  {q | ∃ n : ℕ, (q.1 : ℝ) = (2 : ℝ) ^ (n + 1) ∧
    ((q.2 : ℝ) = (2 : ℝ) ^ (n + 1) ∨ (q.2 : ℝ) = (2 : ℝ) ^ (n + 1) + 1)}
/-- Equational unfolding of `powersOfTwoCorrespondence`. -/
theorem powersOfTwoCorrespondence_def :
    powersOfTwoCorrespondence =
      {q | ∃ n : ℕ, (q.1 : ℝ) = (2 : ℝ) ^ (n + 1) ∧
        ((q.2 : ℝ) = (2 : ℝ) ^ (n + 1) ∨ (q.2 : ℝ) = (2 : ℝ) ^ (n + 1) + 1)} := rfl

/-- `powersOfTwoCorrespondence` is a correspondence between `↥PowersOfTwoSpace` and
`↥PowersOfTwoShiftSpace`. -/
theorem isCorrespondence_powersOfTwoCorrespondence :
    IsCorrespondence powersOfTwoCorrespondence := by
  refine ⟨fun ⟨_, n, hx⟩ ↦ ⟨⟨(2 : ℝ) ^ (n + 1), Or.inl ⟨n, rfl⟩⟩, n, hx, Or.inl rfl⟩, ?_⟩
  rintro ⟨_, ⟨n, rfl⟩ | ⟨n, rfl⟩⟩
  · exact ⟨⟨(2 : ℝ) ^ (n + 1), n, rfl⟩, n, rfl, Or.inl rfl⟩
  · exact ⟨⟨(2 : ℝ) ^ (n + 1), n, rfl⟩, n, rfl, Or.inr rfl⟩

/-- The correspondence `powersOfTwoCorrespondence` has exact extended distortion $1$. -/
theorem edistortion_powersOfTwoCorrespondence : edistortion powersOfTwoCorrespondence = 1 := by
  refine le_antisymm (edistortion_le_iff.mpr ?_) ?_
  · rintro ⟨x₁, y₁⟩ ⟨n₁, hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨n₂, hx₂, hy₂⟩
    dsimp only at hx₁ hy₁ hx₂ hy₂ ⊢
    have hδ₁ : 0 ≤ (y₁ : ℝ) - (x₁ : ℝ) ∧ (y₁ : ℝ) - (x₁ : ℝ) ≤ 1 := by
      rcases hy₁ with hy₁ | hy₁ <;> constructor <;> linarith
    have hδ₂ : 0 ≤ (y₂ : ℝ) - (x₂ : ℝ) ∧ (y₂ : ℝ) - (x₂ : ℝ) ≤ 1 := by
      rcases hy₂ with hy₂ | hy₂ <;> constructor <;> linarith
    have habs : |dist x₁ x₂ - dist y₁ y₂| ≤ 1 := by
      rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal habs
  · let p : ↥PowersOfTwoSpace × ↥PowersOfTwoShiftSpace :=
      (equivPowersOfTwoSpace 0, equivSumPowersOfTwoShiftSpace (Sum.inl 0))
    let q : ↥PowersOfTwoSpace × ↥PowersOfTwoShiftSpace :=
      (equivPowersOfTwoSpace 0, equivSumPowersOfTwoShiftSpace (Sum.inr 0))
    have hp : p ∈ powersOfTwoCorrespondence := ⟨0, coe_equivPowersOfTwoSpace 0,
      Or.inl (coe_equivSumPowersOfTwoShiftSpace_inl 0)⟩
    have hq : q ∈ powersOfTwoCorrespondence := ⟨0, coe_equivPowersOfTwoSpace 0,
      Or.inr (coe_equivSumPowersOfTwoShiftSpace_inr 0)⟩
    have hval : edist (dist p.1 q.1) (dist p.2 q.2) = 1 := by
      rw [edist_dist, Real.dist_eq, dist_self, Subtype.dist_eq, Real.dist_eq,
        coe_equivSumPowersOfTwoShiftSpace_inl, coe_equivSumPowersOfTwoShiftSpace_inr]; norm_num
    exact hval ▸ edist_dist_le_edistortion hp hq

/-- `↥PowersOfTwoSpace` and `↥PowersOfTwoShiftSpace` have correspondence Gromov–Hausdorff distance
at most $1 / 2$. -/
theorem correspondenceEGHDist_powersOfTwo_le_half :
    correspondenceEGHDist ↥PowersOfTwoSpace ↥PowersOfTwoShiftSpace ≤ 1 / 2 := by
  rw [correspondenceEGHDist_def]
  exact ENNReal.div_le_div_right
    (iInf₂_le_of_le powersOfTwoCorrespondence isCorrespondence_powersOfTwoCorrespondence
      edistortion_powersOfTwoCorrespondence.le) 2

/-- `↥PowersOfTwoSpace` and `↥PowersOfTwoShiftSpace` lie at finite Gromov–Hausdorff distance. -/
theorem correspondenceEGHDist_powersOfTwo_lt_top :
    correspondenceEGHDist ↥PowersOfTwoSpace ↥PowersOfTwoShiftSpace < ⊤ :=
  correspondenceEGHDist_powersOfTwo_le_half.trans_lt
    (ENNReal.div_lt_top ENNReal.one_ne_top two_ne_zero)

private lemma le_edist_powersOfTwo_of_lt {m p : ℕ} (n : ℕ) {k : ℕ} (hkm : k ≤ m) (hmp : m < p) :
    (k : ℝ≥0∞) ≤ edist
      (dist (equivPowersOfTwoSpace m) (equivPowersOfTwoSpace p))
      (dist (equivSumPowersOfTwoShiftSpace (Sum.inl n))
        (equivSumPowersOfTwoShiftSpace (Sum.inr n))) := by
  have hd_shift : dist (equivSumPowersOfTwoShiftSpace (Sum.inl n))
      (equivSumPowersOfTwoShiftSpace (Sum.inr n)) = 1 := by
    rw [Subtype.dist_eq, Real.dist_eq, coe_equivSumPowersOfTwoShiftSpace_inl,
      coe_equivSumPowersOfTwoShiftSpace_inr,
      show (2 : ℝ) ^ (n + 1) - ((2 : ℝ) ^ (n + 1) + 1) = -1 by ring]; norm_num
  have hle_pow : (2 : ℝ) ^ (m + 2) ≤ (2 : ℝ) ^ (p + 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : m + 2 ≤ p + 1)
  have hpow_m : (m : ℝ) + 2 ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast nat_add_two_le_two_pow_succ m
  have hkm' : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
  have hd_x : (k : ℝ) + 2 ≤ dist (equivPowersOfTwoSpace m) (equivPowersOfTwoSpace p) := by
    rw [Subtype.dist_eq, Real.dist_eq, coe_equivPowersOfTwoSpace, coe_equivPowersOfTwoSpace]
    have h2m : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := by ring
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  rw [hd_shift, edist_dist, Real.dist_eq, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_; rw [abs_of_nonneg (by linarith)]; linarith

private lemma ge_of_apply_gt_sup_fin {k : ℕ} (g : ℕ → ℕ) {m : ℕ}
    (hm : Finset.univ.sup (fun i : Fin k ↦ g i.1) < g m) : k ≤ m := by
  by_contra! hlt
  exact hm.not_ge (Finset.le_sup (f := fun i : Fin k ↦ g i.1) (Finset.mem_univ ⟨m, hlt⟩))

/-- Every bijection between `↥PowersOfTwoSpace` and `↥PowersOfTwoShiftSpace` has infinite extended
map distortion (`mapEDistortion e = ⊤`). -/
theorem mapEDistortion_equiv_powersOfTwo_eq_top
    (e : ↥PowersOfTwoSpace ≃ ↥PowersOfTwoShiftSpace) : mapEDistortion e = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (r : ℝ)
  let idxY : ↥PowersOfTwoShiftSpace → ℕ := Sum.elim id id ∘ equivSumPowersOfTwoShiftSpace.symm
  let g : ℕ → ℕ := fun j ↦ idxY (e (equivPowersOfTwoSpace j))
  let n : ℕ := Finset.univ.sup (fun i : Fin k ↦ g i.1) + 1
  let x₁ : ↥PowersOfTwoSpace := e.symm (equivSumPowersOfTwoShiftSpace (Sum.inl n))
  let x₂ : ↥PowersOfTwoSpace := e.symm (equivSumPowersOfTwoShiftSpace (Sum.inr n))
  let m : ℕ := equivPowersOfTwoSpace.symm x₁
  let p : ℕ := equivPowersOfTwoSpace.symm x₂
  have hx₁ : equivPowersOfTwoSpace m = x₁ := equivPowersOfTwoSpace.apply_symm_apply x₁
  have hx₂ : equivPowersOfTwoSpace p = x₂ := equivPowersOfTwoSpace.apply_symm_apply x₂
  have hex₁ : e x₁ = equivSumPowersOfTwoShiftSpace (Sum.inl n) := e.apply_symm_apply _
  have hex₂ : e x₂ = equivSumPowersOfTwoShiftSpace (Sum.inr n) := e.apply_symm_apply _
  have hkm : k ≤ m := ge_of_apply_gt_sup_fin g (by
    change Finset.univ.sup (fun i : Fin k ↦ g i.1) < idxY (e (equivPowersOfTwoSpace m))
    rw [hx₁, hex₁]; simp [idxY, n])
  have hkp : k ≤ p := ge_of_apply_gt_sup_fin g (by
    change Finset.univ.sup (fun i : Fin k ↦ g i.1) < idxY (e (equivPowersOfTwoSpace p))
    rw [hx₂, hex₂]; simp [idxY, n])
  have hmp_ne : m ≠ p := fun h ↦ Sum.inl_ne_inr <| equivSumPowersOfTwoShiftSpace.injective <| by
    rw [← hex₁, ← hx₁, h, hx₂, hex₂]
  have hkr : (r : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hk.le
  rcases Nat.lt_or_gt_of_ne hmp_ne with hlt | hgt
  · refine hkr.trans ((le_edist_powersOfTwo_of_lt n hkm hlt).trans ?_)
    rw [hx₁, hx₂, ← hex₁, ← hex₂]; exact edist_dist_le_mapEDistortion e x₁ x₂
  · refine hkr.trans ((le_edist_powersOfTwo_of_lt n hkp hgt).trans ?_)
    rw [hx₂, hx₁, ← hex₁, ← hex₂, dist_comm (e x₁) (e x₂)]
    exact edist_dist_le_mapEDistortion e x₂ x₁

/-- For every bijection `e : ↥PowersOfTwoSpace ≃ ↥PowersOfTwoShiftSpace`, its graph correspondence
has infinite extended distortion. -/
theorem edistortion_graph_equiv_powersOfTwo_eq_top
    (e : ↥PowersOfTwoSpace ≃ ↥PowersOfTwoShiftSpace) :
    edistortion {q : ↥PowersOfTwoSpace × ↥PowersOfTwoShiftSpace | q.2 = e q.1} = ⊤ := by
  rw [edistortion_graph_eq_mapEDistortion, mapEDistortion_equiv_powersOfTwo_eq_top]

/-- For every index type `I` and all enumerations `η₁ : I ≃ ↥PowersOfTwoSpace` and
`η₂ : I ≃ ↥PowersOfTwoShiftSpace`, the distance vectors `distVec η₁` and `distVec η₂` lie at
infinite extended distance in `PairSpace I`. -/
theorem edist_distVec_powersOfTwo_eq_top {I : Type u} (η₁ : I ≃ ↥PowersOfTwoSpace)
    (η₂ : I ≃ ↥PowersOfTwoShiftSpace) :
    edist (distVec η₁) (distVec η₂) = ⊤ := by
  rw [edist_distVec_eq_half_mapEDistortion,
    mapEDistortion_equiv_powersOfTwo_eq_top (η₁.symm.trans η₂),
    ENNReal.top_div_of_lt_top ENNReal.ofNat_lt_top]

end PowersOfTwoExample

end

end Papers.arxiv_2203_02904
