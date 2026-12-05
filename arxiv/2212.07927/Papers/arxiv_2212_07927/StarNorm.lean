/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshuai Wu, Meng Zhang, Dimos V.
   Dimarogonas, "On Disturbance Propagation in Vehicular Platoons with Different Communication
   Ranges", arXiv:2212.07927 (v1), https://arxiv.org/abs/2212.07927. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Block Partition and Composite `(ℓ^∞, D-ℓ^2)` Norm Carrier

Formalizes the communication-range block partition and the composite vector norm
`|a|_* = (∑_{p=1}^m (q_p |a^p|_∞)^2)^{1/2}` (`\eqref{eq:normstar}`) of Wu, Zhang, and
Dimarogonas (`arXiv:2212.07927v1`, Section 4).

## Main declarations

* `numBlocks`, `numBlocks_pos`, `numBlocks_eq_ceil`: block count `m = ⌈n / r⌉ = (n + r - 1) / r`.
* `blockOf`, `blockIndices`, `blockIndices_nonempty`, `mem_blockIndices_bounds`,
  `blockIndices_card_le`: contiguous partition of `Fin n` into `m` blocks of cardinality at most
  `r`.
* `ValidStarWeights`, `blockLInfNorm`, `StarNormSpace`, `toStarNorm`, `ofStarNorm`,
  `starNormCLM`: normed vector space carrier equipped with `|·|_*`.
* `norm_toStarNorm_le_sqrt_mul_top`, `mul_abs_le_norm_toStarNorm`: norm comparison inequalities
  between `|·|_*` and `|·|_∞`.

## Source correspondence

* `platoon.tex`, Section 4 (, Corollary 1).
-/

public section

open Finset Matrix
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2212_07927

section BlockPartition

/-- Number of communication-range blocks `m = ⌈n / r⌉ = (n + r - 1) / r`. -/
@[expose] def numBlocks (n r : ℕ) : ℕ :=
  (n + r - 1) / r

theorem numBlocks_pos {n r : ℕ} [NeZero n] (hr : 1 ≤ r) : 1 ≤ numBlocks n r := by
  have hn : 1 ≤ n := NeZero.pos n
  simp only [numBlocks]
  exact Nat.div_pos (by omega) (by omega)

scoped instance instNeZeroNumBlocks {n r : ℕ} [NeZero n] [Fact (1 ≤ r)] :
    NeZero (numBlocks n r) :=
  ⟨Nat.ne_of_gt (numBlocks_pos Fact.out)⟩

theorem numBlocks_eq_ceil (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (numBlocks n r : ℤ) = ⌈(n : ℝ) / r⌉ := by
  symm
  rw [Int.ceil_eq_iff]
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  simp only [numBlocks]
  constructor
  · rw [sub_lt_iff_lt_add, div_add_one hr_pos.ne', lt_div_iff₀ hr_pos]
    have hnat : ((n + r - 1) / r) * r < n + r := by
      have hle := Nat.div_mul_le_self (n + r - 1) r
      omega
    have hcast : ((((n + r - 1) / r) * r : ℕ) : ℝ) < ((n + r : ℕ) : ℝ) := Nat.cast_lt.mpr hnat
    push_cast at hcast
    simp only [Int.cast_natCast] at *
    linarith
  · rw [div_le_iff₀ hr_pos]
    have hnat : n ≤ ((n + r - 1) / r) * r := by
      have hlt := Nat.lt_mul_div_succ (n + r - 1) (by omega : 0 < r)
      have hmul_comm : r * ((n + r - 1) / r + 1) = ((n + r - 1) / r) * r + r := by ring
      omega
    have hcast : (n : ℝ) ≤ ((((n + r - 1) / r) * r : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hcast
    simp only [Int.cast_natCast] at *
    exact hcast

theorem div_lt_numBlocks {n r : ℕ} (hr : 1 ≤ r) (i : Fin n) :
    i.1 / r < numBlocks n r := by
  refine Nat.div_lt_of_lt_mul ?_
  have hlt := Nat.lt_mul_div_succ (n + r - 1) (by omega : 0 < r)
  have hdist : r * ((n + r - 1) / r + 1) = r * ((n + r - 1) / r) + r := by ring
  have hi : i.1 < n := i.isLt
  simp only [numBlocks]
  omega

/-- Block index `p = ⌊i / r⌋` of vehicle `i : Fin n`. -/
@[expose] def blockOf {n r : ℕ} (hr : 1 ≤ r) (i : Fin n) : Fin (numBlocks n r) :=
  ⟨i.1 / r, div_lt_numBlocks hr i⟩

/-- Set of vehicle indices in `Fin n` belonging to block `p : Fin (numBlocks n r)`. -/
@[expose] def blockIndices (n r : ℕ) (p : Fin (numBlocks n r)) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ i.1 / r = p.1)

theorem blockIndices_def (n r : ℕ) (p : Fin (numBlocks n r)) :
    blockIndices n r p = Finset.univ.filter (fun i : Fin n ↦ i.1 / r = p.1) := rfl

theorem blockIndices_nonempty {n r : ℕ} (hr : 1 ≤ r) (p : Fin (numBlocks n r)) :
    (blockIndices n r p).Nonempty := by
  have hp : p.1 < (n + r - 1) / r := p.isLt
  have hmul : (p.1 + 1) * r ≤ n + r - 1 := Nat.mul_le_of_le_div _ _ _ (Nat.succ_le_of_lt hp)
  have hpn : p.1 * r < n := by
    have : p.1 * r + r = (p.1 + 1) * r := by ring
    omega
  refine ⟨⟨p.1 * r, hpn⟩, ?_⟩
  simp only [blockIndices, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Nat.mul_div_cancel _ (by omega)

theorem mem_blockIndices_bounds {n r : ℕ} (hr : 1 ≤ r) {p : Fin (numBlocks n r)} {i : Fin n}
    (hi : i ∈ blockIndices n r p) :
    p.1 * r ≤ i.1 ∧ i.1 < (p.1 + 1) * r := by
  simp only [blockIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  refine ⟨?_, ?_⟩
  · rw [← hi]; exact Nat.div_mul_le_self i.1 r
  · have hlt := Nat.lt_mul_div_succ i.1 (by omega : 0 < r)
    rw [hi, mul_comm] at hlt
    exact hlt

theorem blockIndices_card_le {n r : ℕ} (hr : 1 ≤ r) (p : Fin (numBlocks n r)) :
    (blockIndices n r p).card ≤ r := by
  let f : Fin r → Fin n := fun k ↦ ⟨min (p.1 * r + k.1) (n - 1), by
    obtain ⟨i₀, _⟩ := blockIndices_nonempty hr p
    have := i₀.isLt; omega⟩
  have hsub : blockIndices n r p ⊆ Finset.univ.image f := by
    intro i hi
    obtain ⟨hlo, hhi⟩ := mem_blockIndices_bounds hr hi
    have hdist : (p.1 + 1) * r = p.1 * r + r := by ring
    refine Finset.mem_image.mpr ⟨⟨i.1 - p.1 * r, by omega⟩, Finset.mem_univ _, ?_⟩
    ext
    dsimp [f]
    have := i.isLt
    simp only [Nat.min_def]
    split_ifs <;> omega
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_image_le).trans (by simp))

end BlockPartition

section StarNormCarrier

/-- Validity predicate for block `(ℓ^∞, D-ℓ^2)` weights: `1 ≤ r` and `q p > 0` for all `p`. -/
@[expose] def ValidStarWeights (n r : ℕ) (q : Fin (numBlocks n r) → ℝ) : Prop :=
  1 ≤ r ∧ ∀ p : Fin (numBlocks n r), 0 < q p

/-- Block `ℓ^∞` norm `|a^p|_∞ = max_{i ∈ block p} |a_i|`. -/
@[expose] def blockLInfNorm (n r : ℕ) (hr : 1 ≤ r) (a : Fin n → ℝ)
    (p : Fin (numBlocks n r)) : ℝ :=
  (blockIndices n r p).sup' (blockIndices_nonempty hr p) fun i ↦ |a i|

theorem blockLInfNorm_nonneg {n r : ℕ} (hr : 1 ≤ r) (a : Fin n → ℝ) (p : Fin (numBlocks n r)) :
    0 ≤ blockLInfNorm n r hr a p := by
  obtain ⟨i, hi⟩ := blockIndices_nonempty hr p
  exact (abs_nonneg (a i)).trans (Finset.le_sup' (fun j ↦ |a j|) hi)

theorem abs_apply_le_blockLInfNorm {n r : ℕ} (hr : 1 ≤ r) (a : Fin n → ℝ) (i : Fin n) :
    |a i| ≤ blockLInfNorm n r hr a (blockOf hr i) := by
  refine Finset.le_sup' (fun j ↦ |a j|) ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩

theorem blockLInfNorm_add_le {n r : ℕ} (hr : 1 ≤ r) (a b : Fin n → ℝ) (p : Fin (numBlocks n r)) :
    blockLInfNorm n r hr (a + b) p ≤ blockLInfNorm n r hr a p + blockLInfNorm n r hr b p := by
  refine Finset.sup'_le (blockIndices_nonempty hr p) _ fun i hi ↦ ?_
  calc |a i + b i| ≤ |a i| + |b i| := abs_add_le _ _
    _ ≤ blockLInfNorm n r hr a p + blockLInfNorm n r hr b p :=
      add_le_add (Finset.le_sup' (fun j ↦ |a j|) hi) (Finset.le_sup' (fun j ↦ |b j|) hi)

theorem blockLInfNorm_smul {n r : ℕ} (hr : 1 ≤ r) (c : ℝ) (a : Fin n → ℝ)
    (p : Fin (numBlocks n r)) :
    blockLInfNorm n r hr (c • a) p = |c| * blockLInfNorm n r hr a p := by
  apply le_antisymm
  · refine Finset.sup'_le (blockIndices_nonempty hr p) _ fun i hi ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ |a j|) hi) (abs_nonneg c)
  · rcases eq_or_lt_of_le (abs_nonneg c) with hc0 | hc_pos
    · rw [← hc0, zero_mul]; exact blockLInfNorm_nonneg hr _ p
    · rw [← le_div_iff₀' hc_pos]
      refine Finset.sup'_le (blockIndices_nonempty hr p) _ fun i hi ↦ ?_
      rw [le_div_iff₀' hc_pos]
      have hle : |(c • a) i| ≤ blockLInfNorm n r hr (c • a) p :=
        Finset.le_sup' (fun j ↦ |(c • a) j|) hi
      simpa [Pi.smul_apply, smul_eq_mul, abs_mul] using hle

/-- Vector space carrier over `Fin n → ℝ` equipped with the block `(ℓ^∞, D-ℓ^2)` norm `|·|_*`
(`\eqref{eq:normstar}`). -/
@[ext]
structure StarNormSpace (n r : ℕ) (q : Fin (numBlocks n r) → ℝ) where
  /-- Underlying coordinate vector in `Fin n → ℝ`. -/
  val : Fin n → ℝ

/-- Zero element on `StarNormSpace n r q`. -/
scoped instance instZeroStarNormSpace {n r : ℕ} {q : Fin (numBlocks n r) → ℝ} :
    Zero (StarNormSpace n r q) := ⟨⟨0⟩⟩
/-- Addition on `StarNormSpace n r q`. -/
scoped instance instAddStarNormSpace {n r : ℕ} {q : Fin (numBlocks n r) → ℝ} :
    Add (StarNormSpace n r q) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
/-- Negation on `StarNormSpace n r q`. -/
scoped instance instNegStarNormSpace {n r : ℕ} {q : Fin (numBlocks n r) → ℝ} :
    Neg (StarNormSpace n r q) := ⟨fun x ↦ ⟨-x.val⟩⟩
/-- Subtraction on `StarNormSpace n r q`. -/
scoped instance instSubStarNormSpace {n r : ℕ} {q : Fin (numBlocks n r) → ℝ} :
    Sub (StarNormSpace n r q) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
/-- Scalar multiplication on `StarNormSpace n r q`. -/
scoped instance instSMulStarNormSpace {n r : ℕ} {q : Fin (numBlocks n r) → ℝ}
    {R : Type*} [SMul R (Fin n → ℝ)] : SMul R (StarNormSpace n r q) := ⟨fun c x ↦ ⟨c • x.val⟩⟩

/-- Additive commutative group structure on `StarNormSpace n r q`. -/
scoped instance instAddCommGroupStarNormSpace {n r : ℕ} {q : Fin (numBlocks n r) → ℝ} :
    AddCommGroup (StarNormSpace n r q) :=
  Function.Injective.addCommGroup StarNormSpace.val
    (fun _ _ ↦ StarNormSpace.ext) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `StarNormSpace n r q`. -/
scoped instance instModuleStarNormSpace {n r : ℕ} {q : Fin (numBlocks n r) → ℝ} :
    Module ℝ (StarNormSpace n r q) :=
  Function.Injective.module ℝ
    { toFun := StarNormSpace.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ StarNormSpace.ext) (fun _ _ ↦ rfl)

scoped instance instNontrivialStarNormSpace {n r : ℕ} [NeZero n] {q : Fin (numBlocks n r) → ℝ} :
    Nontrivial (StarNormSpace n r q) :=
  ⟨⟨0, ⟨fun _ ↦ 1⟩, fun h ↦
    one_ne_zero (congrFun (congrArg StarNormSpace.val h) ⟨0, NeZero.pos n⟩).symm⟩⟩

/-- Canonical `ℝ`-linear equivalence from `Fin n → ℝ` onto `StarNormSpace n r q`. -/
@[expose] def toStarNorm {n r : ℕ} (q : Fin (numBlocks n r) → ℝ) :
    (Fin n → ℝ) ≃ₗ[ℝ] StarNormSpace n r q where
  toFun v := ⟨v⟩
  invFun x := x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem toStarNorm_apply {n r : ℕ} (q : Fin (numBlocks n r) → ℝ) (v : Fin n → ℝ) :
    (toStarNorm q v).val = v := rfl

/-- Canonical `ℝ`-linear equivalence from `StarNormSpace n r q` onto `Fin n → ℝ`. -/
@[expose] def ofStarNorm {n r : ℕ} (q : Fin (numBlocks n r) → ℝ) :
    StarNormSpace n r q ≃ₗ[ℝ] (Fin n → ℝ) :=
  (toStarNorm q).symm

@[simp]
theorem ofStarNorm_apply {n r : ℕ} (q : Fin (numBlocks n r) → ℝ) (x : StarNormSpace n r q) :
    ofStarNorm q x = x.val := rfl

/-- Composite `(ℓ^∞, D-ℓ^2)` norm `|·|_*` on `StarNormSpace n r q`. -/
noncomputable scoped instance instNormStarNormSpace {n r : ℕ} {q : Fin (numBlocks n r) → ℝ}
    [hq : Fact (ValidStarWeights n r q)] : Norm (StarNormSpace n r q) where
  norm x := Real.sqrt (∑ p : Fin (numBlocks n r), (q p * blockLInfNorm n r hq.out.1 x.val p) ^ 2)

theorem norm_starNormSpace_def {n r : ℕ} {q : Fin (numBlocks n r) → ℝ}
    [hq : Fact (ValidStarWeights n r q)] (x : StarNormSpace n r q) :
    ‖x‖ = Real.sqrt (∑ p : Fin (numBlocks n r), (q p * blockLInfNorm n r hq.out.1 x.val p) ^ 2) :=
  rfl

theorem norm_starNormSpace_eq_zero_iff {n r : ℕ} {q : Fin (numBlocks n r) → ℝ}
    [hq : Fact (ValidStarWeights n r q)] (x : StarNormSpace n r q) : ‖x‖ = 0 ↔ x = 0 := by
  rw [norm_starNormSpace_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h
    ext i
    have hp := h (blockOf hq.out.1 i) (Finset.mem_univ _)
    rw [sq_eq_zero_iff, mul_eq_zero] at hp
    rcases hp with hq0 | hb0
    · exact absurd hq0 (hq.out.2 _).ne'
    · have habs : |x.val i| ≤ 0 := hb0 ▸ abs_apply_le_blockLInfNorm hq.out.1 x.val i
      exact abs_nonpos_iff.mp habs
  · rintro rfl p _
    have hb0 : blockLInfNorm n r hq.out.1 (0 : StarNormSpace n r q).val p = 0 := by
      apply le_antisymm _ (blockLInfNorm_nonneg _ _ _)
      refine Finset.sup'_le (blockIndices_nonempty hq.out.1 p) _ fun i _ ↦ ?_
      change |(0 : Fin n → ℝ) i| ≤ 0
      simp
    rw [hb0]
    ring

theorem norm_starNormSpace_add_le {n r : ℕ} {q : Fin (numBlocks n r) → ℝ}
    [hq : Fact (ValidStarWeights n r q)] (x y : StarNormSpace n r q) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := by
  let u : EuclideanSpace ℝ (Fin (numBlocks n r)) :=
    WithLp.toLp 2 fun p ↦ q p * blockLInfNorm n r hq.out.1 x.val p
  let v : EuclideanSpace ℝ (Fin (numBlocks n r)) :=
    WithLp.toLp 2 fun p ↦ q p * blockLInfNorm n r hq.out.1 y.val p
  have hu : ‖u‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, norm_starNormSpace_def]
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [u, Real.norm_eq_abs, sq_abs]
  have hv : ‖v‖ = ‖y‖ := by
    rw [EuclideanSpace.norm_eq, norm_starNormSpace_def]
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [v, Real.norm_eq_abs, sq_abs]
  have huv_norm : ‖u + v‖ = Real.sqrt (∑ p, (u.ofLp p + v.ofLp p) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [WithLp.ofLp_add, Pi.add_apply, Real.norm_eq_abs, sq_abs]
  have hsum_le : (∑ p : Fin (numBlocks n r),
      (q p * blockLInfNorm n r hq.out.1 (x + y).val p) ^ 2) ≤
      ∑ p : Fin (numBlocks n r), (u.ofLp p + v.ofLp p) ^ 2 := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have h0 : 0 ≤ q p * blockLInfNorm n r hq.out.1 (x + y).val p :=
      mul_nonneg (hq.out.2 p).le (blockLInfNorm_nonneg _ _ _)
    have hle : q p * blockLInfNorm n r hq.out.1 (x + y).val p ≤ u.ofLp p + v.ofLp p := by
      dsimp [u, v]
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (blockLInfNorm_add_le hq.out.1 x.val y.val p) (hq.out.2 p).le
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg h0, abs_of_nonneg (h0.trans hle)])
  calc ‖x + y‖ = Real.sqrt (∑ p, (q p * blockLInfNorm n r hq.out.1 (x + y).val p) ^ 2) := rfl
    _ ≤ Real.sqrt (∑ p, (u.ofLp p + v.ofLp p) ^ 2) := Real.sqrt_le_sqrt hsum_le
    _ = ‖u + v‖ := huv_norm.symm
    _ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    _ = ‖x‖ + ‖y‖ := by rw [hu, hv]

theorem norm_starNormSpace_smul {n r : ℕ} {q : Fin (numBlocks n r) → ℝ}
    [hq : Fact (ValidStarWeights n r q)] (c : ℝ) (x : StarNormSpace n r q) :
    ‖c • x‖ = |c| * ‖x‖ := by
  rw [norm_starNormSpace_def, norm_starNormSpace_def]
  have hsum : (∑ p : Fin (numBlocks n r),
      (q p * blockLInfNorm n r hq.out.1 (c • x).val p) ^ 2) =
      |c| ^ 2 * ∑ p : Fin (numBlocks n r), (q p * blockLInfNorm n r hq.out.1 x.val p) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsm : blockLInfNorm n r hq.out.1 (c • x).val p =
        |c| * blockLInfNorm n r hq.out.1 x.val p :=
      blockLInfNorm_smul hq.out.1 c x.val p
    rw [hsm]; ring
  rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg c)]

/-- Seminormed additive commutative group structure on `StarNormSpace n r q`. -/
noncomputable scoped instance instSeminormedAddCommGroupStarNormSpace {n r : ℕ}
    {q : Fin (numBlocks n r) → ℝ} [Fact (ValidStarWeights n r q)] :
    SeminormedAddCommGroup (StarNormSpace n r q) where
  dist x y := ‖x - y‖
  dist_self x := by
    rw [sub_self]
    exact (norm_starNormSpace_eq_zero_iff 0).mpr rfl
  dist_comm x y := by
    have h := norm_starNormSpace_smul (-1 : ℝ) (y - x)
    have hneg : (-1 : ℝ) • (y - x) = x - y := by
      ext i; change (-1 : ℝ) * (y.val i - x.val i) = x.val i - y.val i; ring
    rw [hneg, abs_neg, abs_one, one_mul] at h
    exact h
  dist_triangle x y z := by
    have hsub : x - z = (x - y) + (y - z) := (sub_add_sub_cancel x y z).symm
    rw [hsub]
    exact norm_starNormSpace_add_le (x - y) (y - z)
  edist_dist _ _ := rfl
  dist_eq x y := by
    change ‖x - y‖ = ‖-x + y‖
    have h := norm_starNormSpace_smul (-1 : ℝ) (x - y)
    have hneg : (-1 : ℝ) • (x - y) = -x + y := by
      ext i; change (-1 : ℝ) * (x.val i - y.val i) = -x.val i + y.val i; ring
    rw [hneg, abs_neg, abs_one, one_mul] at h
    exact h.symm

/-- Normed additive commutative group structure on `StarNormSpace n r q`. -/
noncomputable scoped instance instNormedAddCommGroupStarNormSpace {n r : ℕ}
    {q : Fin (numBlocks n r) → ℝ} [Fact (ValidStarWeights n r q)] :
    NormedAddCommGroup (StarNormSpace n r q) where
  dist_eq x y := by
    change ‖x - y‖ = ‖-x + y‖
    have h := norm_starNormSpace_smul (-1 : ℝ) (x - y)
    have hneg : (-1 : ℝ) • (x - y) = -x + y := by
      ext i; change (-1 : ℝ) * (x.val i - y.val i) = -x.val i + y.val i; ring
    rw [hneg, abs_neg, abs_one, one_mul] at h
    exact h.symm
  eq_of_dist_eq_zero {x y} h := by
    change ‖x - y‖ = 0 at h
    exact sub_eq_zero.mp ((norm_starNormSpace_eq_zero_iff (x - y)).mp h)

/-- Normed real vector space structure on `StarNormSpace n r q`. -/
scoped instance instNormedSpaceStarNormSpace {n r : ℕ} {q : Fin (numBlocks n r) → ℝ}
    [Fact (ValidStarWeights n r q)] :
    NormedSpace ℝ (StarNormSpace n r q) where
  toModule := instModuleStarNormSpace
  norm_smul_le c x := by
    change ‖c • x‖ ≤ |c| * ‖x‖
    exact (norm_starNormSpace_smul c x).le

scoped instance instFiniteDimensionalStarNormSpace {n r : ℕ} {q : Fin (numBlocks n r) → ℝ} :
    FiniteDimensional ℝ (StarNormSpace n r q) :=
  (toStarNorm q).finiteDimensional

/-- Linear endomorphism of `StarNormSpace n r q` induced by `M : Matrix (Fin n) (Fin n) ℝ`. -/
@[expose] noncomputable def starNormCLM (n r : ℕ) (q : Fin (numBlocks n r) → ℝ)
    [Fact (ValidStarWeights n r q)] (M : Matrix (Fin n) (Fin n) ℝ) :
    StarNormSpace n r q →L[ℝ] StarNormSpace n r q :=
  ((toStarNorm q).toLinearMap.comp
    ((Matrix.toLin' M).comp (ofStarNorm q).toLinearMap)).toContinuousLinearMap

theorem starNormCLM_apply {n r : ℕ} {q : Fin (numBlocks n r) → ℝ}
    [Fact (ValidStarWeights n r q)] (M : Matrix (Fin n) (Fin n) ℝ) (x : StarNormSpace n r q) :
    starNormCLM n r q M x = toStarNorm q (M *ᵥ ofStarNorm q x) := by
  ext i
  simp [starNormCLM]

/-- Comparison between `|a|_*` and `|a|_∞`: `|a|_* ≤ √⌈n / r⌉ · (max_p q_p) · |a|_∞`
(used in Corollary 1). -/
theorem norm_toStarNorm_le_sqrt_mul_top {n r : ℕ} [NeZero n] {q : Fin (numBlocks n r) → ℝ}
    [hq : Fact (ValidStarWeights n r q)] (a : Fin n → ℝ) :
    ‖toStarNorm q a‖ ≤
      Real.sqrt (numBlocks n r) *
        (Finset.univ.sup' ⟨⟨0, numBlocks_pos hq.out.1⟩, Finset.mem_univ _⟩ q) *
        ‖WithLp.toLp ⊤ a‖ := by
  let hne : Finset.univ.Nonempty (α := Fin (numBlocks n r)) :=
    ⟨⟨0, numBlocks_pos hq.out.1⟩, Finset.mem_univ _⟩
  let qMax := Finset.univ.sup' hne q
  have hqMax_nonneg : 0 ≤ qMax :=
    le_trans (hq.out.2 ⟨0, numBlocks_pos hq.out.1⟩).le (Finset.le_sup' q (Finset.mem_univ _))
  have hsum : (∑ p : Fin (numBlocks n r),
      (q p * blockLInfNorm n r hq.out.1 a p) ^ 2) ≤
      (numBlocks n r : ℝ) * (qMax * ‖WithLp.toLp ⊤ a‖) ^ 2 := by
    calc (∑ p : Fin (numBlocks n r), (q p * blockLInfNorm n r hq.out.1 a p) ^ 2)
        ≤ ∑ _p : Fin (numBlocks n r), (qMax * ‖WithLp.toLp ⊤ a‖) ^ 2 := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have hb_le : blockLInfNorm n r hq.out.1 a p ≤ ‖WithLp.toLp ⊤ a‖ := by
            refine Finset.sup'_le (blockIndices_nonempty hq.out.1 p) _ fun i _ ↦ ?_
            simpa [Pi.norm_def] using norm_le_pi_norm a i
          have h0 : 0 ≤ q p * blockLInfNorm n r hq.out.1 a p :=
            mul_nonneg (hq.out.2 p).le (blockLInfNorm_nonneg _ _ _)
          have hle : q p * blockLInfNorm n r hq.out.1 a p ≤ qMax * ‖WithLp.toLp ⊤ a‖ :=
            mul_le_mul (Finset.le_sup' q (Finset.mem_univ p)) hb_le
              (blockLInfNorm_nonneg _ _ _) hqMax_nonneg
          exact sq_le_sq.mpr (by rwa [abs_of_nonneg h0, abs_of_nonneg (h0.trans hle)])
      _ = (numBlocks n r : ℝ) * (qMax * ‖WithLp.toLp ⊤ a‖) ^ 2 := by simp
  rw [norm_starNormSpace_def]
  calc Real.sqrt (∑ p, (q p * blockLInfNorm n r hq.out.1 a p) ^ 2)
      ≤ Real.sqrt ((numBlocks n r : ℝ) * (qMax * ‖WithLp.toLp ⊤ a‖) ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (numBlocks n r) * (qMax * ‖WithLp.toLp ⊤ a‖) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _),
          Real.sqrt_sq (mul_nonneg hqMax_nonneg (norm_nonneg _))]
    _ = Real.sqrt (numBlocks n r) * qMax * ‖WithLp.toLp ⊤ a‖ := by ring

/-- Lower entrywise bound `q_{block(i)} * |a_i| ≤ |a|_*`. -/
theorem mul_abs_le_norm_toStarNorm {n r : ℕ} {q : Fin (numBlocks n r) → ℝ}
    [hq : Fact (ValidStarWeights n r q)] (a : Fin n → ℝ) (i : Fin n) :
    q (blockOf hq.out.1 i) * |a i| ≤ ‖toStarNorm q a‖ := by
  let p := blockOf hq.out.1 i
  have h1 : 0 ≤ q p * |a i| := mul_nonneg (hq.out.2 p).le (abs_nonneg _)
  have h2 : q p * |a i| ≤ q p * blockLInfNorm n r hq.out.1 a p :=
    mul_le_mul_of_nonneg_left (abs_apply_le_blockLInfNorm hq.out.1 a i) (hq.out.2 p).le
  have hsq : (q p * |a i|) ^ 2 ≤
      ∑ b : Fin (numBlocks n r), (q b * blockLInfNorm n r hq.out.1 a b) ^ 2 :=
    (sq_le_sq.mpr (by rwa [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)])).trans
      (Finset.single_le_sum (fun b _ ↦ sq_nonneg _) (Finset.mem_univ p))
  rw [norm_starNormSpace_def]
  exact Real.le_sqrt_of_sq_le hsq

end StarNormCarrier

end Papers.arxiv_2212_07927
