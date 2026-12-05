module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Barria, Carlos Martinez-Ranero,
   "Autohomeomorphisms of the finite powers of the double arrow", arXiv:2208.00509,
   https://arxiv.org/abs/2208.00509. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Order.SorgenfreyLine

/-!
# Sorgenfrey Half-Open Unit Interval $[0, 1)_{\mathbb{S}}$

This module defines the Sorgenfrey half-open unit interval $[0, 1)_{\mathbb{S}}$
(`SorgenfreyUnitInterval`) as the subspace $\{x \in \mathbb{S} : 0 \le x < 1\}$ inside
`TopologicalSpace.SorgenfreyLine`, equips it with its linear order, Hausdorff, first-countable,
and order-closed topology instances, and constructs an explicit piecewise-affine homeomorphism
`sorgenfreyUnitIntervalHomeomorph : SorgenfreyUnitInterval ≃ₜ SorgenfreyLine` (`Section 4`).

## Main declarations

- `Papers.arxiv_2208_00509.SorgenfreyUnitInterval`: the subspace $[0, 1)_{\mathbb{S}} \subseteq
  \mathbb{S}$.
- `Papers.arxiv_2208_00509.SorgenfreyUnitInterval.homeomorphSorgenfreyLine`,
  `Papers.arxiv_2208_00509.sorgenfreyUnitIntervalHomeomorph`: explicit homeomorphism
  $[0, 1)_{\mathbb{S}} \simeq_t \mathbb{S}$.

## Source correspondence

- `main.tex` Section 4 (`line 328`): `SorgenfreyUnitInterval`, `sorgenfreyUnitIntervalHomeomorph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_00509

open Filter Set Topology TopologicalSpace

/-! ### Sorgenfrey Half-Open Unit Interval $[0, 1)_{\mathbb{S}}$ (`Section 4`) -/

section SorgenfreyUnit

/-- The Sorgenfrey half-open unit interval $[0, 1)_{\mathbb{S}}$ inside
`TopologicalSpace.SorgenfreyLine`. -/
@[ext]
structure SorgenfreyUnitInterval where
  /-- Underlying point in `TopologicalSpace.SorgenfreyLine`. -/
  toSorgenfreyLine : SorgenfreyLine
  /-- Lower bound $0 \le x$. -/
  zero_le' : (0 : SorgenfreyLine) ≤ toSorgenfreyLine
  /-- Upper bound $x < 1$. -/
  lt_one' : toSorgenfreyLine < SorgenfreyLine.ofReal 1

namespace SorgenfreyUnitInterval

lemma toSorgenfreyLine_injective : Function.Injective toSorgenfreyLine :=
  fun _ _ h ↦ SorgenfreyUnitInterval.ext h

noncomputable instance instLinearOrder : LinearOrder SorgenfreyUnitInterval :=
  LinearOrder.lift' toSorgenfreyLine toSorgenfreyLine_injective

noncomputable instance instTopologicalSpace : TopologicalSpace SorgenfreyUnitInterval :=
  TopologicalSpace.induced toSorgenfreyLine inferInstance

theorem isEmbedding_toSorgenfreyLine : Topology.IsEmbedding toSorgenfreyLine :=
  ⟨⟨rfl⟩, toSorgenfreyLine_injective⟩

instance instT2Space : T2Space SorgenfreyUnitInterval :=
  isEmbedding_toSorgenfreyLine.t2Space

instance instFirstCountableTopology : FirstCountableTopology SorgenfreyUnitInterval :=
  isEmbedding_toSorgenfreyLine.firstCountableTopology

instance instOrderClosedTopology : OrderClosedTopology SorgenfreyUnitInterval where
  isClosed_le' := by
    have hpre : {p : SorgenfreyUnitInterval × SorgenfreyUnitInterval | p.1 ≤ p.2} =
        (fun p : SorgenfreyUnitInterval × SorgenfreyUnitInterval ↦
          (p.1.toSorgenfreyLine.toReal, p.2.toSorgenfreyLine.toReal)) ⁻¹'
          {q : ℝ × ℝ | q.1 ≤ q.2} := rfl
    rw [hpre]
    have hcont : Continuous (fun x : SorgenfreyUnitInterval ↦ x.toSorgenfreyLine.toReal) :=
      SorgenfreyLine.continuous_toReal.comp isEmbedding_toSorgenfreyLine.continuous
    exact isClosed_le (hcont.comp continuous_fst) (hcont.comp continuous_snd)

/-- Underlying real coordinate in $[0, 1)$. -/
@[expose] def toReal (x : SorgenfreyUnitInterval) : ℝ := x.toSorgenfreyLine.toReal

lemma toReal_nonneg (x : SorgenfreyUnitInterval) : 0 ≤ x.toReal := x.zero_le'

lemma toReal_lt_one (x : SorgenfreyUnitInterval) : x.toReal < 1 := x.lt_one'

/-- Construct a point of `SorgenfreyUnitInterval` from $x \in [0, 1)$. -/
@[expose] def ofReal (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) : SorgenfreyUnitInterval where
  toSorgenfreyLine := SorgenfreyLine.ofReal x
  zero_le' := hx0
  lt_one' := hx1

@[simp, grind =] lemma toReal_ofReal (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (ofReal x hx0 hx1).toReal = x := rfl

@[simp, grind =] lemma ofReal_toReal (x : SorgenfreyUnitInterval) :
    ofReal x.toReal x.toReal_nonneg x.toReal_lt_one = x := by
  ext; rfl

theorem ext_toReal {x y : SorgenfreyUnitInterval} (h : x.toReal = y.toReal) : x = y :=
  SorgenfreyUnitInterval.ext (SorgenfreyLine.ext h)

@[simp, grind =]
theorem le_iff {x y : SorgenfreyUnitInterval} : x ≤ y ↔ x.toReal ≤ y.toReal := Iff.rfl

@[simp, grind =]
theorem lt_iff {x y : SorgenfreyUnitInterval} : x < y ↔ x.toReal < y.toReal := Iff.rfl

/-- Sequence of left endpoints partitioning $\mathbb{R}$ into unit half-open intervals
$[c_n, c_n + 1)$ ($n \in \mathbb{N}$): $0, -1, 1, -2, 2, \dots$. -/
private def realBlockLeft : ℕ → ℝ
  | 0 => 0
  | n + 1 => if Even n then -((n / 2 + 1 : ℕ) : ℝ) else ((n / 2 + 1 : ℕ) : ℝ)

private lemma realBlockLeft_injective : Function.Injective realBlockLeft := by
  intro a b hab
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ m =>
      simp only [realBlockLeft] at hab
      have hpos : (1 : ℝ) ≤ ((m / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
      split_ifs at hab <;> linarith
  | succ n =>
    cases b with
    | zero =>
      simp only [realBlockLeft] at hab
      have hpos : (1 : ℝ) ≤ ((n / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
      split_ifs at hab <;> linarith
    | succ m =>
      simp only [realBlockLeft] at hab
      split_ifs at hab with hn hm hm
      · have h1 : n / 2 + 1 = m / 2 + 1 := by
          exact_mod_cast (by linarith : ((n / 2 + 1 : ℕ) : ℝ) = ((m / 2 + 1 : ℕ) : ℝ))
        rcases hn with ⟨k, rfl⟩
        rcases hm with ⟨l, rfl⟩
        omega
      · exfalso
        have h1 : (1 : ℝ) ≤ ((n / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
        have h2 : (1 : ℝ) ≤ ((m / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
        linarith
      · exfalso
        have h1 : (1 : ℝ) ≤ ((n / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
        have h2 : (1 : ℝ) ≤ ((m / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
        linarith
      · have h1 : n / 2 + 1 = m / 2 + 1 := by
          exact_mod_cast (by linarith : ((n / 2 + 1 : ℕ) : ℝ) = ((m / 2 + 1 : ℕ) : ℝ))
        rw [Nat.not_even_iff_odd] at hn hm
        rcases hn with ⟨k, rfl⟩
        rcases hm with ⟨l, rfl⟩
        omega

private noncomputable def realBlockIndex (x : ℝ) : ℕ :=
  let k : ℤ := ⌊x⌋
  if k = 0 then 0
  else if k < 0 then 2 * (-k - 1).toNat + 1
  else 2 * (k - 1).toNat + 2

private lemma realBlockLeft_realBlockIndex (x : ℝ) :
    realBlockLeft (realBlockIndex x) = (⌊x⌋ : ℝ) := by
  simp only [realBlockIndex]
  split_ifs with hk0 hkneg
  · simp [realBlockLeft, hk0]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -⌊x⌋ - 1 by omega)
    have htoNat : (-⌊x⌋ - 1).toNat = m := by omega
    rw [htoNat]
    simp only [realBlockLeft, Nat.even_mul, even_two, true_or, ↓reduceIte]
    have hdiv : 2 * m / 2 = m := Nat.mul_div_right m zero_lt_two
    rw [hdiv]
    have hcast : (⌊x⌋ : ℝ) = -((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌊x⌋ = -(m + 1 : ℤ))
    exact hcast.symm
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ⌊x⌋ - 1 by omega)
    have htoNat : (⌊x⌋ - 1).toNat = m := by omega
    rw [htoNat]
    have hodd : ¬ Even (2 * m + 1) := by simp
    simp only [realBlockLeft, hodd, ↓reduceIte]
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    have hcast : (⌊x⌋ : ℝ) = ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌊x⌋ = (m + 1 : ℤ))
    exact hcast.symm

private lemma mem_realBlock (x : ℝ) :
    x ∈ Set.Ico (realBlockLeft (realBlockIndex x)) (realBlockLeft (realBlockIndex x) + 1) := by
  rw [realBlockLeft_realBlockIndex]
  exact ⟨Int.floor_le x, Int.lt_floor_add_one x⟩

private lemma exists_int_realBlockLeft (n : ℕ) : ∃ k : ℤ, realBlockLeft n = (k : ℝ) := by
  cases n with
  | zero => exact ⟨0, by simp [realBlockLeft]⟩
  | succ m =>
    simp only [realBlockLeft]
    split_ifs
    · exact ⟨-((m / 2 + 1 : ℕ) : ℤ), by push_cast; rfl⟩
    · exact ⟨((m / 2 + 1 : ℕ) : ℤ), by push_cast; rfl⟩

private lemma realBlockIndex_eq_of_mem {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ico (realBlockLeft n) (realBlockLeft n + 1)) :
    realBlockIndex x = n := by
  apply realBlockLeft_injective
  rw [realBlockLeft_realBlockIndex]
  obtain ⟨k, hk⟩ := exists_int_realBlockLeft n
  have hfl : ⌊x⌋ = k := by
    apply le_antisymm
    · exact Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by push_cast; linarith [hx.2, hk]))
    · exact Int.le_floor.mpr (hk ▸ hx.1)
  rw [hfl, hk]

/-- Dyadic left endpoints $1 - 2^{-n}$ partitioning $[0, 1)$ into half-open intervals
$[1 - 2^{-n}, 1 - 2^{-(n+1)})$ ($n \in \mathbb{N}$). -/
private noncomputable def dyadicLeft (n : ℕ) : ℝ :=
  1 - (1 / 2 : ℝ) ^ n

private lemma dyadicLeft_zero : dyadicLeft 0 = 0 := by simp [dyadicLeft]

private lemma dyadicLeft_strictMono : StrictMono dyadicLeft := by
  intro a b hab
  simp only [dyadicLeft]
  have hpow : (1 / 2 : ℝ) ^ b < (1 / 2 : ℝ) ^ a :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hab
  linarith

private lemma exists_dyadicBlock {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ∃ n : ℕ, y ∈ Set.Ico (dyadicLeft n) (dyadicLeft (n + 1)) := by
  have hpos : 0 < 1 - y := sub_pos.mpr hy1
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
  induction n with
  | zero =>
    simp at hn
    linarith
  | succ m ih =>
    by_cases hm : 1 - y ≤ (1 / 2 : ℝ) ^ m
    · refine ⟨m, ?_, ?_⟩
      · simp only [dyadicLeft]; linarith
      · simp only [dyadicLeft]; linarith
    · exact ih (not_le.mp hm)

private noncomputable def dyadicIndex {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) : ℕ :=
  (exists_dyadicBlock hy0 hy1).choose

private lemma mem_dyadicBlock {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    y ∈ Set.Ico (dyadicLeft (dyadicIndex hy0 hy1)) (dyadicLeft (dyadicIndex hy0 hy1 + 1)) :=
  (exists_dyadicBlock hy0 hy1).choose_spec

private lemma dyadicIndex_eq_of_mem {n : ℕ} {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1)
    (hy : y ∈ Set.Ico (dyadicLeft n) (dyadicLeft (n + 1))) :
    dyadicIndex hy0 hy1 = n := by
  have hm := mem_dyadicBlock hy0 hy1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : dyadicIndex hy0 hy1 + 1 ≤ n := hlt
    have h1 := hm.2.trans_le (dyadicLeft_strictMono.monotone hle)
    exact lt_irrefl y (h1.trans_le hy.1)
  · have hle : n + 1 ≤ dyadicIndex hy0 hy1 := hgt
    have h1 := hy.2.trans_le (dyadicLeft_strictMono.monotone hle)
    exact lt_irrefl y (h1.trans_le hm.1)

/-- Explicit homeomorphism between the Sorgenfrey half-open unit interval $[0, 1)_{\mathbb{S}}$
and `TopologicalSpace.SorgenfreyLine`, constructed by piecewise-affine order isomorphisms on
clopen half-open intervals. -/
noncomputable def homeomorphSorgenfreyLine : SorgenfreyUnitInterval ≃ₜ SorgenfreyLine := by
  have hfwd_bounds : ∀ y : SorgenfreyUnitInterval,
      let n := dyadicIndex y.toReal_nonneg y.toReal_lt_one
      realBlockLeft n ≤ realBlockLeft n + (y.toReal - dyadicLeft n) * (2 : ℝ) ^ (n + 1) ∧
      realBlockLeft n + (y.toReal - dyadicLeft n) * (2 : ℝ) ^ (n + 1) < realBlockLeft n + 1 := by
    intro y n
    have hm := mem_dyadicBlock y.toReal_nonneg y.toReal_lt_one
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (y.toReal - dyadicLeft n) * (2 : ℝ) ^ (n + 1) :=
        mul_nonneg (sub_nonneg.mpr hm.1) hpos.le
      linarith
    · have hpow : (1 / 2 : ℝ) ^ n = 2 * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
      have hlt : y.toReal - dyadicLeft n < (1 / 2 : ℝ) ^ (n + 1) := by
        have hm2 := hm.2
        simp only [dyadicLeft] at hm2
        change y.toReal - (1 - (1 / 2 : ℝ) ^ n) < (1 / 2 : ℝ) ^ (n + 1)
        linarith
      have hmul : (y.toReal - dyadicLeft n) * (2 : ℝ) ^ (n + 1) < 1 := by
        calc (y.toReal - dyadicLeft n) * (2 : ℝ) ^ (n + 1)
            < (1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) :=
              mul_lt_mul_of_pos_right hlt hpos
          _ = 1 := by rw [← mul_pow]; norm_num
      linarith
  have hinv_bounds : ∀ x : SorgenfreyLine,
      let n := realBlockIndex x.toReal
      dyadicLeft n ≤ dyadicLeft n + (x.toReal - realBlockLeft n) * (1 / 2 : ℝ) ^ (n + 1) ∧
      dyadicLeft n + (x.toReal - realBlockLeft n) * (1 / 2 : ℝ) ^ (n + 1) < dyadicLeft (n + 1) := by
    intro x n
    have hm := mem_realBlock x.toReal
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (x.toReal - realBlockLeft n) * (1 / 2 : ℝ) ^ (n + 1) :=
        mul_nonneg (sub_nonneg.mpr hm.1) hpos.le
      linarith
    · have hlt : x.toReal - realBlockLeft n < 1 := by linarith [hm.2]
      have hmul : (x.toReal - realBlockLeft n) * (1 / 2 : ℝ) ^ (n + 1) < (1 / 2 : ℝ) ^ (n + 1) :=
        mul_lt_of_lt_one_left hpos hlt
      have hpow : (1 / 2 : ℝ) ^ n = 2 * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
      change 1 - (1 / 2 : ℝ) ^ n + (x.toReal - realBlockLeft n) * (1 / 2 : ℝ) ^ (n + 1) <
        1 - (1 / 2 : ℝ) ^ (n + 1)
      linarith
  have hinv_unit : ∀ x : SorgenfreyLine,
      let n := realBlockIndex x.toReal
      0 ≤ dyadicLeft n + (x.toReal - realBlockLeft n) * (1 / 2 : ℝ) ^ (n + 1) ∧
      dyadicLeft n + (x.toReal - realBlockLeft n) * (1 / 2 : ℝ) ^ (n + 1) < 1 := by
    intro x n
    have hb := hinv_bounds x
    refine ⟨?_, ?_⟩
    · exact (dyadicLeft_zero ▸ dyadicLeft_strictMono.monotone (Nat.zero_le n)).trans hb.1
    · refine hb.2.trans ?_
      change 1 - (1 / 2 : ℝ) ^ (n + 1) < 1
      have : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
      linarith
  let fwd : SorgenfreyUnitInterval → SorgenfreyLine := fun y ↦
    let n := dyadicIndex y.toReal_nonneg y.toReal_lt_one
    SorgenfreyLine.ofReal (realBlockLeft n + (y.toReal - dyadicLeft n) * (2 : ℝ) ^ (n + 1))
  let inv : SorgenfreyLine → SorgenfreyUnitInterval := fun x ↦
    let n := realBlockIndex x.toReal
    ofReal (dyadicLeft n + (x.toReal - realBlockLeft n) * (1 / 2 : ℝ) ^ (n + 1))
      (hinv_unit x).1 (hinv_unit x).2
  have hleft : Function.LeftInverse inv fwd := by
    intro y
    ext
    change dyadicLeft (realBlockIndex
        (realBlockLeft (dyadicIndex y.toReal_nonneg y.toReal_lt_one) +
          (y.toReal - dyadicLeft (dyadicIndex y.toReal_nonneg y.toReal_lt_one)) *
            (2 : ℝ) ^ (dyadicIndex y.toReal_nonneg y.toReal_lt_one + 1))) +
      (realBlockLeft (dyadicIndex y.toReal_nonneg y.toReal_lt_one) +
        (y.toReal - dyadicLeft (dyadicIndex y.toReal_nonneg y.toReal_lt_one)) *
          (2 : ℝ) ^ (dyadicIndex y.toReal_nonneg y.toReal_lt_one + 1) -
        realBlockLeft (realBlockIndex
          (realBlockLeft (dyadicIndex y.toReal_nonneg y.toReal_lt_one) +
            (y.toReal - dyadicLeft (dyadicIndex y.toReal_nonneg y.toReal_lt_one)) *
              (2 : ℝ) ^ (dyadicIndex y.toReal_nonneg y.toReal_lt_one + 1)))) *
        (1 / 2 : ℝ) ^ (realBlockIndex
          (realBlockLeft (dyadicIndex y.toReal_nonneg y.toReal_lt_one) +
            (y.toReal - dyadicLeft (dyadicIndex y.toReal_nonneg y.toReal_lt_one)) *
              (2 : ℝ) ^ (dyadicIndex y.toReal_nonneg y.toReal_lt_one + 1)) + 1) = y.toReal
    set n := dyadicIndex y.toReal_nonneg y.toReal_lt_one
    have hn : realBlockIndex (realBlockLeft n + (y.toReal - dyadicLeft n) * (2 : ℝ) ^ (n + 1)) =
        n := realBlockIndex_eq_of_mem (hfwd_bounds y)
    rw [hn]
    have hsub : realBlockLeft n + (y.toReal - dyadicLeft n) * (2 : ℝ) ^ (n + 1) - realBlockLeft n =
        (y.toReal - dyadicLeft n) * (2 : ℝ) ^ (n + 1) := add_sub_cancel_left _ _
    rw [hsub, mul_assoc, ← mul_pow]
    norm_num
  have hright : Function.RightInverse inv fwd := by
    intro x
    ext
    change realBlockLeft (dyadicIndex (hinv_unit x).1 (hinv_unit x).2) +
      (dyadicLeft (realBlockIndex x.toReal) +
        (x.toReal - realBlockLeft (realBlockIndex x.toReal)) *
          (1 / 2 : ℝ) ^ (realBlockIndex x.toReal + 1) -
        dyadicLeft (dyadicIndex (hinv_unit x).1 (hinv_unit x).2)) *
        (2 : ℝ) ^ (dyadicIndex (hinv_unit x).1 (hinv_unit x).2 + 1) = x.toReal
    set n := realBlockIndex x.toReal
    have hn : dyadicIndex (hinv_unit x).1 (hinv_unit x).2 = n :=
      dyadicIndex_eq_of_mem (hinv_unit x).1 (hinv_unit x).2 (hinv_bounds x)
    rw [hn]
    have hsub : dyadicLeft n + (x.toReal - realBlockLeft n) * (1 / 2 : ℝ) ^ (n + 1) - dyadicLeft n =
        (x.toReal - realBlockLeft n) * (1 / 2 : ℝ) ^ (n + 1) := add_sub_cancel_left _ _
    rw [hsub, mul_assoc, ← mul_pow]
    norm_num
  refine {
    toFun := fwd
    invFun := inv
    left_inv := hleft
    right_inv := hright
    continuous_toFun := ?_
    continuous_invFun := ?_
  }
  · rw [continuous_iff_continuousAt]
    intro y
    set n := dyadicIndex y.toReal_nonneg y.toReal_lt_one
    let U : Set SorgenfreyUnitInterval :=
      {z | z.toReal ∈ Set.Ico (dyadicLeft n) (dyadicLeft (n + 1))}
    have hUopen : IsOpen U := by
      have hpre : toSorgenfreyLine ⁻¹'
          Set.Ico (SorgenfreyLine.ofReal (dyadicLeft n))
            (SorgenfreyLine.ofReal (dyadicLeft (n + 1))) = U := by
        ext z; rfl
      rw [← hpre]
      exact (SorgenfreyLine.isOpen_Ico _ _).preimage isEmbedding_toSorgenfreyLine.continuous
    have hyU : y ∈ U := mem_dyadicBlock y.toReal_nonneg y.toReal_lt_one
    refine ContinuousOn.continuousAt ?_ (hUopen.mem_nhds hyU)
    rw [continuousOn_iff_continuous_domRestrict]
    rw [SorgenfreyLine.isTopologicalBasis_sorgenfreyBasis.continuous_iff]
    rintro _ ⟨a, b, hab, rfl⟩
    rw [isOpen_induced_iff]
    let a' : ℝ :=
      max (dyadicLeft n) (dyadicLeft n + (a.toReal - realBlockLeft n) * (1 / 2 : ℝ) ^ (n + 1))
    let b' : ℝ :=
      min (dyadicLeft (n + 1)) (dyadicLeft n + (b.toReal - realBlockLeft n) * (1 / 2 : ℝ) ^ (n + 1))
    refine ⟨toSorgenfreyLine ⁻¹'
        Set.Ico (SorgenfreyLine.ofReal a') (SorgenfreyLine.ofReal b'),
      (SorgenfreyLine.isOpen_Ico _ _).preimage isEmbedding_toSorgenfreyLine.continuous, ?_⟩
    ext ⟨z, hzU⟩
    have hzn : dyadicIndex z.toReal_nonneg z.toReal_lt_one = n :=
      dyadicIndex_eq_of_mem z.toReal_nonneg z.toReal_lt_one hzU
    simp only [Set.mem_preimage, Set.domRestrict_apply, fwd, hzn, Set.mem_Ico]
    change (a' ≤ z.toReal ∧ z.toReal < b') ↔
      (a.toReal ≤ realBlockLeft n + (z.toReal - dyadicLeft n) * (2 : ℝ) ^ (n + 1) ∧
        realBlockLeft n + (z.toReal - dyadicLeft n) * (2 : ℝ) ^ (n + 1) < b.toReal)
    simp only [a', b', max_le_iff, lt_min_iff]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    have hpos' : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    have hcancel : (1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) = 1 := by
      rw [← mul_pow]; norm_num
    constructor
    · rintro ⟨⟨_, ha2⟩, ⟨_, hb2⟩⟩
      constructor
      · have h1 : (a.toReal - realBlockLeft n) * (1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) ≤
            (z.toReal - dyadicLeft n) * (2 : ℝ) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos.le
        rw [mul_assoc, hcancel, mul_one] at h1
        linarith
      · have h1 : (z.toReal - dyadicLeft n) * (2 : ℝ) ^ (n + 1) <
            (b.toReal - realBlockLeft n) * (1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) :=
          mul_lt_mul_of_pos_right (by linarith) hpos
        rw [mul_assoc, hcancel, mul_one] at h1
        linarith
    · rintro ⟨ha1, hb1⟩
      refine ⟨⟨hzU.1, ?_⟩, ⟨hzU.2, ?_⟩⟩
      · have h1 : (a.toReal - realBlockLeft n) * (1 / 2 : ℝ) ^ (n + 1) ≤
            (z.toReal - dyadicLeft n) * (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos'.le
        rw [mul_assoc, mul_comm ((2 : ℝ) ^ (n + 1)), hcancel, mul_one] at h1
        linarith
      · have h1 : (z.toReal - dyadicLeft n) * (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) <
            (b.toReal - realBlockLeft n) * (1 / 2 : ℝ) ^ (n + 1) :=
          mul_lt_mul_of_pos_right (by linarith) hpos'
        rw [mul_assoc, mul_comm ((2 : ℝ) ^ (n + 1)), hcancel, mul_one] at h1
        linarith
  · rw [continuous_iff_continuousAt]
    intro x
    set n := realBlockIndex x.toReal
    let U : Set SorgenfreyLine :=
      Set.Ico (SorgenfreyLine.ofReal (realBlockLeft n))
        (SorgenfreyLine.ofReal (realBlockLeft n + 1))
    have hUopen : IsOpen U := SorgenfreyLine.isOpen_Ico _ _
    have hxU : x ∈ U := mem_realBlock x.toReal
    refine ContinuousOn.continuousAt ?_ (hUopen.mem_nhds hxU)
    rw [continuousOn_iff_continuous_domRestrict]
    rw [isEmbedding_toSorgenfreyLine.continuous_iff]
    rw [SorgenfreyLine.isTopologicalBasis_sorgenfreyBasis.continuous_iff]
    rintro _ ⟨a, b, hab, rfl⟩
    rw [isOpen_induced_iff]
    let a' : ℝ :=
      max (realBlockLeft n) (realBlockLeft n + (a.toReal - dyadicLeft n) * (2 : ℝ) ^ (n + 1))
    let b' : ℝ :=
      min (realBlockLeft n + 1) (realBlockLeft n + (b.toReal - dyadicLeft n) * (2 : ℝ) ^ (n + 1))
    refine ⟨Set.Ico (SorgenfreyLine.ofReal a') (SorgenfreyLine.ofReal b'),
      SorgenfreyLine.isOpen_Ico _ _, ?_⟩
    ext ⟨z, hzU⟩
    have hzn : realBlockIndex z.toReal = n := realBlockIndex_eq_of_mem hzU
    simp only [Set.mem_preimage, Function.comp_apply, Set.domRestrict_apply, inv, hzn, Set.mem_Ico]
    change (a' ≤ z.toReal ∧ z.toReal < b') ↔
      (a.toReal ≤ dyadicLeft n + (z.toReal - realBlockLeft n) * (1 / 2 : ℝ) ^ (n + 1) ∧
        dyadicLeft n + (z.toReal - realBlockLeft n) * (1 / 2 : ℝ) ^ (n + 1) < b.toReal)
    simp only [a', b', max_le_iff, lt_min_iff]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    have hpos' : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    have hcancel : (1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) = 1 := by
      rw [← mul_pow]; norm_num
    constructor
    · rintro ⟨⟨_, ha2⟩, ⟨_, hb2⟩⟩
      constructor
      · have h1 : (a.toReal - dyadicLeft n) * (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) ≤
            (z.toReal - realBlockLeft n) * (1 / 2 : ℝ) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos'.le
        rw [mul_assoc, mul_comm ((2 : ℝ) ^ (n + 1)), hcancel, mul_one] at h1
        linarith
      · have h1 : (z.toReal - realBlockLeft n) * (1 / 2 : ℝ) ^ (n + 1) <
            (b.toReal - dyadicLeft n) * (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) :=
          mul_lt_mul_of_pos_right (by linarith) hpos'
        rw [mul_assoc, mul_comm ((2 : ℝ) ^ (n + 1)), hcancel, mul_one] at h1
        linarith
    · rintro ⟨ha1, hb1⟩
      refine ⟨⟨hzU.1, ?_⟩, ⟨hzU.2, ?_⟩⟩
      · have h1 : (a.toReal - dyadicLeft n) * (2 : ℝ) ^ (n + 1) ≤
            (z.toReal - realBlockLeft n) * (1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos.le
        rw [mul_assoc, hcancel, mul_one] at h1
        linarith
      · have h1 : (z.toReal - realBlockLeft n) * (1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) <
            (b.toReal - dyadicLeft n) * (2 : ℝ) ^ (n + 1) :=
          mul_lt_mul_of_pos_right (by linarith) hpos
        rw [mul_assoc, hcancel, mul_one] at h1
        linarith

end SorgenfreyUnitInterval

/-- Canonical homeomorphism `SorgenfreyUnitInterval ≃ₜ SorgenfreyLine` (`Section 4`). -/
noncomputable abbrev sorgenfreyUnitIntervalHomeomorph :
    SorgenfreyUnitInterval ≃ₜ SorgenfreyLine :=
  SorgenfreyUnitInterval.homeomorphSorgenfreyLine

end SorgenfreyUnit

end Papers.arxiv_2208_00509
