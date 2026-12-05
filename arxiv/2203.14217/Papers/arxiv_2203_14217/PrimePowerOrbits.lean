module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rameez Raja, Samir Ahmad Wagay,
   "Realization of zero-divisor graphs of finite commutative rings as threshold graphs",
   arXiv:2203.14217v1, https://arxiv.org/abs/2203.14217. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BeckZeroDivisor
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.NumberTheory.PseudoCographsPolar.ZeroDivisorGraph
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Defs

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Prime-Power Strata, Generalized Joins, and Automorphism Orbits of `Γ(ℤ_{p^α})`

Formalization of Section 2.2 (L254–304) and the `Aut(Γ(ℤ_{p^α}))` orbit claims (Abstract L179,
Section 1 L204, Section 2 L254) of Rameez Raja and Samir Ahmad Wagay, *Realization of
zero-divisor graphs of finite commutative rings as threshold graphs* (`arXiv:2203.14217v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2203_14217

/-! ### 1. Prime-Power Strata, Partitions, Cardinalities, and Adjacency -/

/-- The `p^i`-stratum `O_{α, p^i} = {p^i b (mod p^α) | b ∈ ℤ, gcd(b, p) = 1}`, with `{0}` at
`i = α`. -/
@[expose] def primePowStratum (p α i : ℕ) : Set (ZMod (p ^ α)) :=
  {x | ∃ b : ℤ, IsCoprime b (p : ℤ) ∧ x = ((p ^ i : ℕ) : ZMod (p ^ α)) * (b : ZMod (p ^ α))}

/-- Definitional expansion of `primePowStratum`. -/
theorem primePowStratum_def (p α i : ℕ) :
    primePowStratum p α i = {x | ∃ b : ℤ, IsCoprime b (p : ℤ) ∧
      x = ((p ^ i : ℕ) : ZMod (p ^ α)) * (b : ZMod (p ^ α))} := rfl

/-- Membership characterization for `primePowStratum`. -/
@[simp, grind =]
theorem mem_primePowStratum_iff {p α i : ℕ} {x : ZMod (p ^ α)} :
    x ∈ primePowStratum p α i ↔ ∃ b : ℤ, IsCoprime b (p : ℤ) ∧
      x = ((p ^ i : ℕ) : ZMod (p ^ α)) * (b : ZMod (p ^ α)) := Iff.rfl

/-- At `i = α`, `primePowStratum p α α` is the singleton `{0}`. -/
@[simp]
theorem primePowStratum_self (p α : ℕ) : primePowStratum p α α = {0} := by
  ext x; simp only [mem_primePowStratum_iff, ZMod.natCast_self, zero_mul, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, hx⟩ ↦ hx, fun hx ↦ ⟨1, isCoprime_one_left, hx⟩⟩

/-- Every power `(p ^ i : ZMod (p ^ α))` represents `primePowStratum p α i`. -/
theorem pow_mem_primePowStratum (p α i : ℕ) :
    ((p ^ i : ℕ) : ZMod (p ^ α)) ∈ primePowStratum p α i := ⟨1, isCoprime_one_left, by simp⟩

/-- Every stratum `primePowStratum p α i` is nonempty. -/
theorem primePowStratum_nonempty (p α i : ℕ) : (primePowStratum p α i).Nonempty :=
  ⟨_, pow_mem_primePowStratum p α i⟩

private lemma isUnit_intCast_zmod_pow {p α : ℕ} (b : ℤ) (hb : IsCoprime b (p : ℤ)) :
    IsUnit (b : ZMod (p ^ α)) := by
  obtain ⟨u, v, huv⟩ := hb.pow_right (n := α)
  have hp0 : (((p : ℤ) ^ α : ℤ) : ZMod (p ^ α)) = 0 := by norm_cast; exact ZMod.natCast_self _
  exact IsUnit.of_mul_eq_one (u : ZMod (p ^ α))
    (by simpa [mul_comm, hp0] using congrArg (Int.cast (R := ZMod (p ^ α))) huv)

private lemma coprime_val_of_isCoprime {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α) {b : ℤ}
    (hb : IsCoprime b (p : ℤ)) : Nat.Coprime (b : ZMod (p ^ α)).val p := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have hu : IsUnit ((b : ZMod (p ^ α)).val : ZMod (p ^ α)) := by
    rw [ZMod.natCast_zmod_val]; exact isUnit_intCast_zmod_pow b hb
  exact (ZMod.isUnit_iff_coprime _ _).mp hu |>.coprime_dvd_right (dvd_pow_self p (by omega))

/-- For `p` prime, `1 ≤ α`, `i ≤ α`: `x ∈ primePowStratum p α i` iff `gcd x.val (p^α) = p^i`. -/
theorem mem_primePowStratum_iff_gcd {p α i : ℕ} (hp : p.Prime) (hα : 1 ≤ α) (hi : i ≤ α)
    {x : ZMod (p ^ α)} : x ∈ primePowStratum p α i ↔ Nat.gcd x.val (p ^ α) = p ^ i := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  refine ⟨fun ⟨b, hb, hx⟩ ↦ ?_, fun hgcd ↦ ?_⟩
  · have hcop := (coprime_val_of_isCoprime hp hα hb).pow_right (α - i)
    have hxval : x.val = (p ^ i * (b : ZMod (p ^ α)).val) % p ^ α := by
      rw [show x = ((p ^ i * (b : ZMod (p ^ α)).val : ℕ) : ZMod (p ^ α)) by
        rw [hx, Nat.cast_mul, ZMod.natCast_zmod_val], ZMod.val_natCast]
    calc Nat.gcd x.val (p ^ α)
        = Nat.gcd (p ^ α) (p ^ i * (b : ZMod (p ^ α)).val) := by rw [hxval, ← Nat.gcd_rec]
      _ = Nat.gcd (p ^ i * p ^ (α - i)) (p ^ i * (b : ZMod (p ^ α)).val) := by
          rw [← pow_add, Nat.add_sub_of_le hi]
      _ = p ^ i := by rw [Nat.gcd_mul_left, Nat.gcd_comm, hcop.gcd_eq_one, mul_one]
  · rcases hi.eq_or_lt with hia | _
    · have hdvd : p ^ α ∣ x.val :=
        (congrArg (· ∣ x.val) (congrArg (p ^ ·) hia)).mp (hgcd ▸ Nat.gcd_dvd_left x.val (p ^ α))
      rw [hia, (ZMod.val_eq_zero x).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt x)),
        primePowStratum_self]; rfl
    · have hdvd : p ^ i ∣ x.val := hgcd ▸ Nat.gcd_dvd_left x.val (p ^ α)
      let b : ℕ := x.val / p ^ i
      have hcop : Nat.Coprime b (p ^ (α - i)) := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i)
        (by rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hdvd, ← pow_add, Nat.add_sub_of_le hi,
          hgcd, mul_one])
      refine ⟨(b : ℤ), Nat.isCoprime_iff_coprime.mpr
        (hcop.coprime_dvd_right (dvd_pow_self p (by omega))), ?_⟩
      calc x = (x.val : ZMod (p ^ α)) := (ZMod.natCast_zmod_val x).symm
        _ = ((p ^ i * b : ℕ) : ZMod (p ^ α)) := by rw [Nat.mul_div_cancel' hdvd]
        _ = ((p ^ i : ℕ) : ZMod (p ^ α)) * ((b : ℤ) : ZMod (p ^ α)) := by push_cast; rfl

/-- For `p` prime, `i < α`: `x ∈ primePowStratum p α i` iff `x ≠ 0 ∧ x.val.factorization p = i`.
-/
theorem mem_primePowStratum_iff_factorization {p α i : ℕ} (hp : p.Prime) (hi : i < α)
    {x : ZMod (p ^ α)} :
    x ∈ primePowStratum p α i ↔ x ≠ 0 ∧ x.val.factorization p = i := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  rw [mem_primePowStratum_iff_gcd hp (by omega) hi.le]
  refine ⟨fun hgcd ↦ ?_, fun ⟨hx0, hfac⟩ ↦ ?_⟩
  · have hx0 : x ≠ 0 := fun h ↦ by
      rw [h, ZMod.val_zero, Nat.gcd_zero_left] at hgcd
      exact absurd (Nat.pow_right_injective hp.two_le hgcd) (by omega)
    have hxv0 : x.val ≠ 0 := fun h ↦ hx0 ((ZMod.val_eq_zero x).mp h)
    have hle := (hp.pow_dvd_iff_le_factorization hxv0).mp (hgcd ▸ Nat.gcd_dvd_left x.val (p ^ α))
    have hlt : x.val.factorization p < i + 1 := by
      by_contra hge; push Not at hge
      have h1 : p ^ (i + 1) ∣ Nat.gcd x.val (p ^ α) := Nat.dvd_gcd
        ((hp.pow_dvd_iff_le_factorization hxv0).mpr hge) (Nat.pow_dvd_pow p (by omega))
      rw [hgcd, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h1; omega
    exact ⟨hx0, by omega⟩
  · have hxv0 : x.val ≠ 0 := fun h ↦ hx0 ((ZMod.val_eq_zero x).mp h)
    obtain ⟨k, _, hgcd⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right x.val (p ^ α))
    have hki : i ≤ k := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hgcd ▸ Nat.dvd_gcd
      ((hp.pow_dvd_iff_le_factorization hxv0).mpr hfac.symm.le) (Nat.pow_dvd_pow p hi.le))
    have hki' : k < i + 1 := by
      by_contra hkge; push Not at hkge
      have := (hp.pow_dvd_iff_le_factorization hxv0).mp
        ((Nat.pow_dvd_pow p hkge).trans (hgcd ▸ Nat.gcd_dvd_left x.val (p ^ α))); omega
    rw [hgcd, (by omega : k = i)]

/-- For `0 < i < α`, `primePowStratum p α i` equals the image of `ZMod.zeroDivisorStratum`. -/
theorem primePowStratum_eq_image_zeroDivisorStratum {p α i : ℕ} (hp : p.Prime)
    [NeZero (p ^ α)] (hi0 : 0 < i) (hiα : i < α) :
    primePowStratum p α i = Subtype.val '' ZMod.zeroDivisorStratum (p ^ α) (p ^ i) := by
  ext x; simp only [Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right,
    mem_primePowStratum_iff_gcd hp (by omega) hiα.le]
  exact ⟨fun hgcd ↦ ⟨ZMod.mem_nonZeroZeroDivisors_iff_gcd.mpr
    ⟨hgcd ▸ one_lt_pow₀ hp.one_lt hi0.ne', hgcd ▸ Nat.pow_lt_pow_right hp.one_lt hiα⟩, hgcd⟩,
    fun ⟨_, hgcd⟩ ↦ hgcd⟩

/-- Distinct strata `i ≠ j` in `[0, α]` are disjoint. -/
theorem primePowStratum_disjoint {p α i j : ℕ} (hp : p.Prime) (hα : 1 ≤ α)
    (hi : i ≤ α) (hj : j ≤ α) (hij : i ≠ j) :
    Disjoint (primePowStratum p α i) (primePowStratum p α j) := by
  rw [Set.disjoint_left]; intro x hxi hxj
  rw [mem_primePowStratum_iff_gcd hp hα hi] at hxi
  rw [mem_primePowStratum_iff_gcd hp hα hj] at hxj
  exact hij ((Nat.pow_right_injective hp.two_le) (hxi.symm.trans hxj))

/-- The strata `primePowStratum p α i` for `i : Fin (α + 1)` cover `ZMod (p ^ α)`. -/
theorem iUnion_primePowStratum_eq_univ {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α) :
    (⋃ i : Fin (α + 1), primePowStratum p α i.1) = Set.univ := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨k, hk, hgcd⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right x.val (p ^ α))
  exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, (mem_primePowStratum_iff_gcd hp hα hk).mpr hgcd⟩

private lemma exists_stratum_of_primePow {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α)
    (x : ZMod (p ^ α)) : ∃ i : Fin (α + 1), x ∈ primePowStratum p α i.1 :=
  Set.mem_iUnion.mp (iUnion_primePowStratum_eq_univ hp hα ▸ Set.mem_univ x)

/-- Cardinality of each stratum: `Nat.card (primePowStratum p α i) = (p ^ (α - i)).totient`. -/
theorem card_primePowStratum {p α i : ℕ} (hp : p.Prime) (hα : 1 ≤ α) (hi : i ≤ α) :
    Nat.card (primePowStratum p α i) = (p ^ (α - i)).totient := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · let e : primePowStratum p α 0 ≃
        {u : ℕ // u ∈ (Finset.range (p ^ α)).filter (p ^ α).Coprime} :=
      { toFun := fun x ↦ ⟨x.1.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _),
          Nat.coprime_iff_gcd_eq_one.mpr
            (Nat.gcd_comm _ _ ▸ (mem_primePowStratum_iff_gcd hp hα (Nat.zero_le α)).mp x.2)⟩⟩
        invFun := fun u ↦ ⟨(u.1 : ZMod (p ^ α)), by
          obtain ⟨hr, hc⟩ := Finset.mem_filter.mp u.2
          rw [mem_primePowStratum_iff_gcd hp hα (Nat.zero_le α),
            ZMod.val_natCast_of_lt (Finset.mem_range.mp hr), pow_zero, Nat.gcd_comm]
          exact hc.gcd_eq_one⟩
        left_inv := fun _ ↦ by ext1; simp
        right_inv := fun u ↦ by
          ext1; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp u.2).1) }
    rw [Nat.sub_zero, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
      ← Nat.totient_eq_card_coprime]
  rcases hi.eq_or_lt with hia | hiα
  · subst hia; simp [primePowStratum_self]
  rw [primePowStratum_eq_image_zeroDivisorStratum hp hi0 hiα,
    Nat.card_image_of_injective Subtype.val_injective _, ZMod.card_zeroDivisorStratum
      (Nat.pow_dvd_pow p hi) (one_lt_pow₀ hp.one_lt hi0.ne') (Nat.pow_lt_pow_right hp.one_lt hiα),
    Nat.pow_div hi hp.pos]

private lemma sum_totient_prime_pow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (p ^ m).totient = p ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.totient_prime_pow_succ hp k]
    calc p ^ k + p ^ k * (p - 1) = p ^ k * (1 + (p - 1)) := by ring
      _ = p ^ (k + 1) := by rw [Nat.add_sub_cancel' hp.one_le, ← pow_succ]

/-- Sum of stratum cardinalities: `∑ i ∈ Finset.range (α + 1), (p ^ (α - i)).totient = p ^ α`. -/
theorem sum_card_primePowStratum {p : ℕ} (hp : p.Prime) (α : ℕ) :
    ∑ i ∈ Finset.range (α + 1), (p ^ (α - i)).totient = p ^ α := by
  rw [← sum_totient_prime_pow hp α, ← Finset.sum_range_reflect (fun m ↦ (p ^ m).totient) (α + 1)]
  exact Finset.sum_congr rfl fun i hi ↦ by
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); rw [show α + 1 - 1 - i = α - i by omega]

/-! ### 2. Lemma 2 and Adjacency Rules -/

/-- For `p` prime, distinct `x ∈ O_{α, p^i}` and `y ∈ O_{α, p^j}` are adj iff `α ≤ i + j`. -/
theorem lemma2_adj_iff_le_add_all {p α i j : ℕ} (hp : p.Prime) {x y : ZMod (p ^ α)}
    (hx : x ∈ primePowStratum p α i) (hy : y ∈ primePowStratum p α j) (hxy : x ≠ y) :
    (SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))).Adj x y ↔ α ≤ i + j := by
  rcases hx with ⟨b, hb, rfl⟩; rcases hy with ⟨b', hb', rfl⟩
  rw [SimpleGraph.beckZeroDivisorGraph_adj, and_iff_right hxy]
  have hu := (isUnit_intCast_zmod_pow (α := α) b hb).mul (isUnit_intCast_zmod_pow b' hb')
  have hmul : (((p ^ i : ℕ) : ZMod (p ^ α)) * (b : ZMod (p ^ α))) *
      (((p ^ j : ℕ) : ZMod (p ^ α)) * (b' : ZMod (p ^ α))) =
      ((p ^ (i + j) : ℕ) : ZMod (p ^ α)) * ((b : ZMod (p ^ α)) * (b' : ZMod (p ^ α))) := by
    rw [pow_add, Nat.cast_mul]; ring
  rw [hmul, hu.mul_left_eq_zero, ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right hp.one_lt]

/-- For `p` prime and `i, j < α`, distinct `x ∈ O_{α, p^i}` and `y ∈ O_{α, p^j}` are adjacent
iff `α ≤ i + j`. -/
theorem lemma2_adj_iff_le_add {p α i j : ℕ} (hp : p.Prime) (_hi : i < α) (_hj : j < α)
    {x y : ZMod (p ^ α)} (hx : x ∈ primePowStratum p α i) (hy : y ∈ primePowStratum p α j)
    (hxy : x ≠ y) :
    (SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))).Adj x y ↔ α ≤ i + j :=
  lemma2_adj_iff_le_add_all hp hx hy hxy

/-- In `beckZeroDivisorGraph (ZMod (p ^ α))`, `0` is adjacent to every nonzero vertex. -/
theorem beckZDG_zero_adj_iff (p α : ℕ) (y : ZMod (p ^ α)) :
    (SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))).Adj 0 y ↔ y ≠ 0 := by
  simp [SimpleGraph.beckZeroDivisorGraph_adj, eq_comm]

/-- Elements of `O_{α, 1}` are adjacent only to `0` in `beckZeroDivisorGraph (ZMod (p ^ α))`. -/
theorem beckZDG_adj_of_mem_zero_stratum {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α)
    {x y : ZMod (p ^ α)} (hx : x ∈ primePowStratum p α 0) :
    (SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))).Adj x y ↔ y = 0 := by
  have hx0 : x ≠ 0 := fun h ↦ Set.disjoint_left.mp
    (primePowStratum_disjoint hp hα (Nat.zero_le α) le_rfl (by omega))
    hx (h ▸ (primePowStratum_self p α ▸ Set.mem_singleton 0))
  refine ⟨fun hadj ↦ ?_, fun hy0 ↦ SimpleGraph.beckZeroDivisorGraph_adj.mpr
    ⟨hy0 ▸ hx0, by simp [hy0]⟩⟩
  obtain ⟨j, hj⟩ := exists_stratum_of_primePow hp hα y
  have hle := (lemma2_adj_iff_le_add_all hp hx hj hadj.ne).mp hadj
  rw [show j.1 = α by omega] at hj; rwa [primePowStratum_self, Set.mem_singleton_iff] at hj

/-- Adjacency characterization for `x ∈ primePowStratum p α i` (`i < α`). -/
theorem beckZDG_adj_of_mem_primePowStratum {p α i : ℕ} (hp : p.Prime) (hα : 1 ≤ α) (hi : i < α)
    {x y : ZMod (p ^ α)} (hx : x ∈ primePowStratum p α i) :
    (SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))).Adj x y ↔
      y ≠ x ∧ (y = 0 ∨ ∃ j, α - i ≤ j ∧ j < α ∧ y ∈ primePowStratum p α j) := by
  refine ⟨fun hadj ↦ ⟨hadj.ne.symm, ?_⟩, fun ⟨hyx, h⟩ ↦ ?_⟩
  · obtain ⟨j, hj⟩ := exists_stratum_of_primePow hp hα y
    have hle := (lemma2_adj_iff_le_add_all hp hx hj hadj.ne).mp hadj
    rcases (Nat.lt_succ_iff.mp j.2).eq_or_lt with hjα | hjlt
    · left; rw [hjα] at hj; simpa [primePowStratum_self] using hj
    · right; exact ⟨j.1, by omega, hjlt, hj⟩
  · rcases h with rfl | ⟨j, _, _, hj⟩
    · exact SimpleGraph.beckZeroDivisorGraph_adj.mpr ⟨hyx.symm, mul_zero x⟩
    · exact (lemma2_adj_iff_le_add_all hp hx hj hyx.symm).mpr (by omega)

/-- For `α = 2k` or `2k - 1`, `⋃ i < k, O_{α, p^i}` is an independent set. -/
theorem union_lower_primePowStratum_isIndepSet {p α k : ℕ} (hp : p.Prime)
    (hα : α = 2 * k ∨ α = 2 * k - 1) :
    (SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))).IsIndepSet
      (⋃ i : Fin k, primePowStratum p α i.1) := by
  intro x hx y hy hxy hadj
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
  have := (lemma2_adj_iff_le_add_all hp hi hj hxy).mp hadj; omega

/-- For `α = 2k` or `2k - 1`, `⋃ i ∈ [k, α], O_{α, p^i}` is a clique. -/
theorem union_upper_primePowStratum_isClique {p α k : ℕ} (hp : p.Prime)
    (hα : α = 2 * k ∨ α = 2 * k - 1) :
    (SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))).IsClique
      (⋃ i ∈ {i : ℕ | k ≤ i ∧ i ≤ α}, primePowStratum p α i) := by
  intro x hx y hy hxy
  obtain ⟨i, ⟨_, _⟩, hxi⟩ := Set.mem_iUnion₂.mp hx; obtain ⟨j, ⟨_, _⟩, hyj⟩ := Set.mem_iUnion₂.mp hy
  exact (lemma2_adj_iff_le_add_all hp hxi hyj hxy).mpr (by omega)

/-! ### 3. Lemma 3, `(2, 1)` Erratum Counterexample, and Sharp Repair -/

/-- When `α ≤ 2 * i`, `primePowStratum p α i` induces a complete graph `⊤`. -/
theorem lemma3_induce_eq_top_of_le {p α i : ℕ} (hp : p.Prime) (h2i : α ≤ 2 * i) :
    (SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))).induce (primePowStratum p α i) = ⊤ := by
  rw [SimpleGraph.induce_eq_top]
  exact fun _ hx _ hy hxy ↦ (lemma2_adj_iff_le_add_all hp hx hy hxy).mpr (by omega)

/-- When `2 * i < α`, `primePowStratum p α i` induces an edgeless graph `⊥`. -/
theorem lemma3_induce_eq_bot_of_lt {p α i : ℕ} (hp : p.Prime) (h2i : 2 * i < α) :
    (SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))).induce (primePowStratum p α i) = ⊥ := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, SimpleGraph.bot_adj, iff_false]
  intro hadj; have := (lemma2_adj_iff_le_add_all hp hx hy hadj.ne).mp hadj; omega

/-- For `p` prime and `0 ≤ i < α`, `Γ(O_{α, p^i})` is isomorphic to `K_{φ(p^{α-i})}` or
`\overline{K}_{φ(p^{α-i})}`. -/
theorem lemma3_induce_eq_top_or_bot {p α i : ℕ} (hp : p.Prime) (hi : i < α) :
    let G := SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))
    let S := primePowStratum p α i
    (G.induce S = ⊤ ∧ Nonempty (G.induce S ≃g (⊤ : SimpleGraph (Fin (p ^ (α - i)).totient)))) ∨
    (G.induce S = ⊥ ∧
      Nonempty (G.induce S ≃g (⊥ : SimpleGraph (Fin (p ^ (α - i)).totient)))) := by
  classical
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have hc : Fintype.card (primePowStratum p α i) = (p ^ (α - i)).totient := by
    rw [← Nat.card_eq_fintype_card, card_primePowStratum hp (by omega) hi.le]
  let e := Fintype.equivFinOfCardEq hc
  by_cases h2i : α ≤ 2 * i
  · left; exact ⟨lemma3_induce_eq_top_of_le hp h2i,
      ⟨by rw [lemma3_induce_eq_top_of_le hp h2i]; exact ⟨e, by simp⟩⟩⟩
  · right; exact ⟨lemma3_induce_eq_bot_of_lt hp (by omega),
      ⟨by rw [lemma3_induce_eq_bot_of_lt hp (by omega)]; exact ⟨e, by simp⟩⟩⟩

/-- For `i = α`, `Γ(O_{α, p^α})` is isomorphic to `K_1`. -/
theorem lemma3_induce_self_iso_top (p α : ℕ) :
    Nonempty ((SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))).induce (primePowStratum p α α) ≃g
      (⊤ : SimpleGraph (Fin 1))) := by
  have : Subsingleton (primePowStratum p α α) := by rw [primePowStratum_self]; infer_instance
  exact ⟨⟨⟨fun _ ↦ 0, fun _ ↦ ⟨0, primePowStratum_self p α ▸ Set.mem_singleton 0⟩,
    fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩,
    fun {a b} ↦ by simp [Subsingleton.elim a b]⟩⟩

/-- Counterexample at `(p, α) = (2, 1)`: `k = 1`, `α = 2 * k - 1`, `i = 0 < k`, yet
`Γ(O_{1, 1})` on `{1}` is `⊤` (`K_1`), refuting `IsComplete ↔ k ≤ i`. -/
theorem lemma3_counterexample_two_one :
    Nat.Prime 2 ∧ (1 : ℕ) = 2 * 1 - 1 ∧ (0 : ℕ) < 1 ∧
      (SimpleGraph.beckZeroDivisorGraph (ZMod (2 ^ 1))).induce (primePowStratum 2 1 0) = ⊤ ∧
      ¬ ((1 : ℕ) ≤ 0) ∧ ¬ ((1 : ℕ) ≤ 2 * 0) := by
  refine ⟨Nat.prime_two, rfl, Nat.zero_lt_one, ?_, by omega, by omega⟩
  have h1 : ∀ z : ZMod (2 ^ 1), Nat.gcd z.val (2 ^ 1) = 2 ^ 0 → z = 1 := by decide
  rw [SimpleGraph.induce_eq_top]; intro x hx y hy hxy
  have hgcd := @mem_primePowStratum_iff_gcd 2 1 0 Nat.prime_two le_rfl (Nat.zero_le 1)
  exact absurd ((h1 x (hgcd.mp hx)).trans (h1 y (hgcd.mp hy)).symm) hxy

/-- Repaired completeness biconditional: for `p` prime, `α ≥ 1`, `(p, α) ≠ (2, 1)`, and `i < α`,
`Γ(O_{α, p^i}) = ⊤` iff `α ≤ 2 * i`. -/
theorem lemma3_iff_repaired {p α i : ℕ} (hp : p.Prime) (hα : 1 ≤ α) (hne : (p, α) ≠ (2, 1))
    (hi : i < α) :
    (SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))).induce (primePowStratum p α i) = ⊤ ↔
      α ≤ 2 * i := by
  classical
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  refine ⟨fun htop ↦ ?_, fun h2i ↦ lemma3_induce_eq_top_of_le hp h2i⟩
  by_contra hlt
  have hbot := lemma3_induce_eq_bot_of_lt hp (p := p) (α := α) (i := i) (by omega)
  have hcard_gt : 1 < Nat.card (primePowStratum p α i) := by
    rw [card_primePowStratum hp hα hi.le]
    have hpos := Nat.totient_pos.mpr (pow_pos hp.pos (α - i))
    have hne1 : (p ^ (α - i)).totient ≠ 1 := fun h1 ↦ by
      rw [Nat.totient_prime_pow hp (by omega)] at h1
      have hp2 : p = 2 := by
        have hsub : p - 1 = 1 := Nat.dvd_one.mp ⟨p ^ (α - i - 1), by linarith⟩
        have := hp.two_le; omega
      have hexp : α - i - 1 = 0 := by
        by_contra hpos'
        have := Nat.pow_le_pow_right hp.pos (Nat.pos_of_ne_zero hpos'); rw [pow_one] at this
        have : p ^ (α - i - 1) = 1 := Nat.dvd_one.mp ⟨p - 1, h1.symm⟩; omega
      exact hne (Prod.ext hp2 (by omega))
    omega
  have : Nontrivial (primePowStratum p α i) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card]; exact hcard_gt
  obtain ⟨u, v, huv⟩ := exists_pair_ne (primePowStratum p α i)
  have hadj : (⊤ : SimpleGraph (primePowStratum p α i)).Adj u v := huv
  rw [← htop, hbot] at hadj; exact (SimpleGraph.bot_adj u v).mp hadj

/-- Repaired completeness biconditional (`k`-form): for `p` prime, `k ≥ 1`, `α = 2k` or `2k - 1`,
`(p, α) ≠ (2, 1)`, and `i < α`, `Γ(O_{α, p^i}) = ⊤` iff `k ≤ i`. -/
theorem lemma3_iff_repaired_k {p α k i : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hα : α = 2 * k ∨ α = 2 * k - 1) (hne : (p, α) ≠ (2, 1)) (hi : i < α) :
    (SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))).induce (primePowStratum p α i) = ⊤ ↔
      k ≤ i := by
  rw [lemma3_iff_repaired hp (by omega) hne hi]; omega

/-! ### 4. Observation 2.1 and Example 4 / Figure 2 (`ZMod 27`) -/

/-- Quotient graph on exponent indices `Fin (α + 1)`: distinct `i ≠ j` iff `α ≤ i.1 + j.1`. -/
@[expose] def primePowQuotient (α : ℕ) : SimpleGraph (Fin (α + 1)) where
  Adj i j := i ≠ j ∧ α ≤ i.1 + j.1
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, Nat.add_comm _ _ ▸ h⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `primePowQuotient`. -/
theorem primePowQuotient_def (α : ℕ) (i j : Fin (α + 1)) :
    (primePowQuotient α).Adj i j = (i ≠ j ∧ α ≤ i.1 + j.1) := rfl

/-- Logical characterization of adjacency in `primePowQuotient`. -/
@[simp, grind =]
theorem primePowQuotient_adj {α : ℕ} {i j : Fin (α + 1)} :
    (primePowQuotient α).Adj i j ↔ i ≠ j ∧ α ≤ i.1 + j.1 := Iff.rfl

/-- Decidable adjacency instance for `primePowQuotient`. -/
instance instDecidableRelPrimePowQuotientAdj (α : ℕ) :
    DecidableRel (primePowQuotient α).Adj :=
  fun _ _ ↦ decidable_of_iff _ primePowQuotient_adj.symm

/-- The prime-power strata `i ↦ O_{α, p^i}` form a modular partition of `Γ(ℤ_{p^α})`. -/
theorem primePowStratum_isModularPartition {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α) :
    (SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))).IsModularPartition
      (fun i : Fin (α + 1) ↦ primePowStratum p α i.1) := by
  refine ⟨fun i ↦ primePowStratum_nonempty p α i.1, fun i j hij ↦
    primePowStratum_disjoint hp hα (Nat.lt_succ_iff.mp i.2) (Nat.lt_succ_iff.mp j.2)
      (Fin.val_ne_of_ne hij), iUnion_primePowStratum_eq_univ hp hα, fun i x hx u v hu hv ↦ ?_⟩
  obtain ⟨j, hj⟩ := exists_stratum_of_primePow hp hα x
  have hdis := primePowStratum_disjoint hp hα (Nat.lt_succ_iff.mp j.2) (Nat.lt_succ_iff.mp i.2)
    (Fin.val_ne_of_ne fun h ↦ hx (h ▸ hj))
  rw [lemma2_adj_iff_le_add_all hp hj hu (fun h ↦ Set.disjoint_left.mp hdis hj (h ▸ hu)),
    lemma2_adj_iff_le_add_all hp hj hv (fun h ↦ Set.disjoint_left.mp hdis hj (h ▸ hv))]

/-- The modular quotient of `Γ(ℤ_{p^α})` by its prime-power strata is `primePowQuotient α`. -/
theorem modularQuotient_primePowStratum_eq {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α) :
    (SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))).modularQuotient
      (fun i : Fin (α + 1) ↦ primePowStratum p α i.1) = primePowQuotient α := by
  have hP := primePowStratum_isModularPartition hp hα
  ext i j; rcases eq_or_ne i j with rfl | hij
  · simp
  rw [hP.modularQuotient_adj_iff_forall hij, primePowQuotient_adj, and_iff_right hij]
  obtain ⟨u, hu⟩ := hP.nonempty i; obtain ⟨v, hv⟩ := hP.nonempty j
  exact ⟨fun hall ↦ (lemma2_adj_iff_le_add_all hp hu hv
      (hP.ne_of_mem_of_ne hij hu hv)).mp (hall u hu v hv),
    fun hle x hx y hy ↦ (lemma2_adj_iff_le_add_all hp hx hy
      (hP.ne_of_mem_of_ne hij hx hy)).mpr hle⟩

/-- Generalized join decomposition of `Γ(ℤ_{p^α})` over `primePowQuotient α` with parts
`Γ(O_{α, p^i})`. -/
noncomputable def obs2_1_generalizedJoin_iso {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α) :
    (primePowQuotient α).subst
        (fun i : Fin (α + 1) ↦
          (SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))).induce (primePowStratum p α i.1)) ≃g
      SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α)) :=
  let hP := primePowStratum_isModularPartition hp hα
  { toEquiv := hP.substIso.toEquiv
    map_rel_iff' := by
      rintro ⟨i, ⟨u, hu⟩⟩ ⟨j, ⟨v, hv⟩⟩
      change (SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))).Adj u v ↔
        ((primePowQuotient α).subst (fun k : Fin (α + 1) ↦
          (SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))).induce
            (primePowStratum p α k.1))).Adj ⟨i, ⟨u, hu⟩⟩ ⟨j, ⟨v, hv⟩⟩
      rcases eq_or_ne i j with rfl | hij
      · simp
      · rw [SimpleGraph.subst_adj_mk_of_ne hij, primePowQuotient_adj, and_iff_right hij]
        exact lemma2_adj_iff_le_add_all hp hu hv (hP.ne_of_mem_of_ne hij hu hv) }

/-- Exact prime-power stratum cardinalities `18, 6, 2, 1` in `ZMod 27`. -/
theorem ex4_card_strata :
    Nat.card (primePowStratum 3 3 0) = 18 ∧ Nat.card (primePowStratum 3 3 1) = 6 ∧
      Nat.card (primePowStratum 3 3 2) = 2 ∧ Nat.card (primePowStratum 3 3 3) = 1 := by
  have hp : Nat.Prime 3 := by decide
  rw [card_primePowStratum hp (by omega) (by omega), card_primePowStratum hp (by omega) (by omega),
    card_primePowStratum hp (by omega) (by omega), card_primePowStratum hp (by omega) (by omega)]
  decide

/-- Explicit prime-power strata and induced subgraphs (`Kbar_18`, `Kbar_6`, `K_2`, `K_1`) in
`ZMod 27`. -/
theorem ex4_strata_induce :
    primePowStratum 3 3 1 = ({3, 6, 12, 15, 21, 24} : Set (ZMod 27)) ∧
      primePowStratum 3 3 2 = ({9, 18} : Set (ZMod 27)) ∧
      primePowStratum 3 3 3 = ({0} : Set (ZMod 27)) ∧
      (SimpleGraph.beckZeroDivisorGraph (ZMod 27)).induce (primePowStratum 3 3 0) = ⊥ ∧
      (SimpleGraph.beckZeroDivisorGraph (ZMod 27)).induce (primePowStratum 3 3 1) = ⊥ ∧
      (SimpleGraph.beckZeroDivisorGraph (ZMod 27)).induce (primePowStratum 3 3 2) = ⊤ ∧
      (SimpleGraph.beckZeroDivisorGraph (ZMod 27)).induce (primePowStratum 3 3 3) = ⊤ := by
  have hp : Nat.Prime 3 := by decide
  have h1 : ∀ x : ZMod 27, Nat.gcd x.val 27 = 3 ↔
      (x = 3 ∨ x = 6 ∨ x = 12 ∨ x = 15 ∨ x = 21 ∨ x = 24) := by decide
  have h2 : ∀ x : ZMod 27, Nat.gcd x.val 27 = 9 ↔ (x = 9 ∨ x = 18) := by decide
  refine ⟨?_, ?_, primePowStratum_self 3 3,
    lemma3_induce_eq_bot_of_lt hp (by omega), lemma3_induce_eq_bot_of_lt hp (by omega),
    lemma3_induce_eq_top_of_le hp (by omega), ?_⟩
  · ext x; rw [mem_primePowStratum_iff_gcd hp (by omega) (by omega)]
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using h1 x
  · ext x; rw [mem_primePowStratum_iff_gcd hp (by omega) (by omega)]
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using h2 x
  · rw [primePowStratum_self, SimpleGraph.induce_eq_top]; exact SimpleGraph.isClique_singleton 0

private noncomputable def isoFinGraphOfEq {V : Type*} {n : ℕ} {G : SimpleGraph V}
    {H : SimpleGraph (Fin n)} [Fintype V] (hcard : Nat.card V = n)
    (hgt : (G = ⊥ ∧ H = ⊥) ∨ (G = ⊤ ∧ H = ⊤)) : H ≃g G := by
  refine ⟨(Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hcard)).symm, ?_⟩
  intro a b; rcases hgt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Explicit generalized-join graph isomorphism `[Kbar_18, Kbar_6, K_2, K_1] ≃g Γ(ℤ₂₇)`. -/
theorem ex4_zmod27_generalizedJoin_iso :
    Nonempty ((primePowQuotient 3).subst
        (fun i : Fin 4 ↦
          if i.1 < 2 then (⊥ : SimpleGraph (Fin (![18, 6, 2, 1] i))) else ⊤) ≃g
      SimpleGraph.beckZeroDivisorGraph (ZMod 27)) := by
  classical
  have hp : Nat.Prime 3 := by decide
  have hcards := ex4_card_strata; have hind := ex4_strata_induce
  have eH : ∀ i : Fin 4,
      (if i.1 < 2 then (⊥ : SimpleGraph (Fin (![18, 6, 2, 1] i))) else ⊤) ≃g
        (SimpleGraph.beckZeroDivisorGraph (ZMod 27)).induce (primePowStratum 3 3 i.1) := by
    rintro ⟨_ | _ | _ | _ | i, hi⟩ <;> dsimp only
    · rw [ite_eq_left_iff.mpr (by omega)]; exact isoFinGraphOfEq hcards.1 (.inl ⟨hind.2.2.2.1, rfl⟩)
    · rw [ite_eq_left_iff.mpr (by omega)]
      exact isoFinGraphOfEq hcards.2.1 (.inl ⟨hind.2.2.2.2.1, rfl⟩)
    · rw [ite_eq_right_iff.mpr (by omega)]
      exact isoFinGraphOfEq hcards.2.2.1 (.inr ⟨hind.2.2.2.2.2.1, rfl⟩)
    · rw [ite_eq_right_iff.mpr (by omega)]
      exact isoFinGraphOfEq hcards.2.2.2 (.inr ⟨hind.2.2.2.2.2.2, rfl⟩)
    · omega
  let isoFib : (primePowQuotient 3).subst
        (fun i : Fin 4 ↦
          if i.1 < 2 then (⊥ : SimpleGraph (Fin (![18, 6, 2, 1] i))) else ⊤) ≃g
      (primePowQuotient 3).subst
        (fun i : Fin 4 ↦
          (SimpleGraph.beckZeroDivisorGraph (ZMod 27)).induce (primePowStratum 3 3 i.1)) :=
    { toEquiv := Equiv.sigmaCongrRight (fun i ↦ (eH i).toEquiv)
      map_rel_iff' := by
        rintro ⟨i, u⟩ ⟨j, v⟩; simp only [Equiv.sigmaCongrRight_apply]
        rcases eq_or_ne i j with rfl | hij
        · rw [SimpleGraph.subst_adj_mk_same, SimpleGraph.subst_adj_mk_same]
          exact (eH i).map_rel_iff'
        · simp [SimpleGraph.subst_adj_mk_of_ne hij] }
  exact ⟨isoFib.trans (obs2_1_generalizedJoin_iso hp (by omega))⟩

/-! ### 5. Automorphism Group Action, Orbits, Counterexamples, and Sharp Repair -/

/-- The automorphism group `Aut(G)` of a simple graph `G` as a subgroup of `Equiv.Perm V`. -/
@[expose] def graphAutSubgroup {V : Type*} (G : SimpleGraph V) : Subgroup (Equiv.Perm V) where
  carrier := {σ | ∀ {x y : V}, G.Adj (σ x) (σ y) ↔ G.Adj x y}
  mul_mem' {a b} ha hb := by intro x y; exact (ha (x := b x) (y := b y)).trans hb
  one_mem' := by intro x y; rfl
  inv_mem' {a} ha := by intro x y; simpa using (ha (x := a⁻¹ x) (y := a⁻¹ y)).symm

/-- Definitional expansion of `graphAutSubgroup`. -/
theorem graphAutSubgroup_def {V : Type*} (G : SimpleGraph V) :
    (graphAutSubgroup G : Set (Equiv.Perm V)) =
      {σ | ∀ {x y : V}, G.Adj (σ x) (σ y) ↔ G.Adj x y} := rfl

/-- Membership characterization for `graphAutSubgroup`. -/
@[simp, grind =]
theorem mem_graphAutSubgroup_iff {V : Type*} (G : SimpleGraph V) (σ : Equiv.Perm V) :
    σ ∈ graphAutSubgroup G ↔ ∀ {x y : V}, G.Adj (σ x) (σ y) ↔ G.Adj x y := Iff.rfl

/-- Canonical equivalence between `graphAutSubgroup G` and `G ≃g G`. -/
def graphAutSubgroupEquivIso {V : Type*} (G : SimpleGraph V) :
    graphAutSubgroup G ≃ (G ≃g G) where
  toFun σ := ⟨σ.1, (mem_graphAutSubgroup_iff G σ.1).mp σ.2⟩
  invFun φ := ⟨φ.toEquiv, (mem_graphAutSubgroup_iff G φ.toEquiv).mpr φ.map_rel_iff'⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Two vertices `x, y` lie in the same `graphAutSubgroup G`-orbit iff `∃ σ : G ≃g G, σ x = y`. -/
theorem mem_orbit_graphAutSubgroup_iff {V : Type*} (G : SimpleGraph V) (x y : V) :
    y ∈ MulAction.orbit (graphAutSubgroup G) x ↔ ∃ σ : G ≃g G, σ x = y :=
  ⟨fun ⟨σ, hσ⟩ ↦ ⟨graphAutSubgroupEquivIso G σ,
      by simpa [graphAutSubgroupEquivIso, Subgroup.smul_def, Equiv.Perm.smul_def] using hσ⟩,
   fun ⟨σ, hσ⟩ ↦ ⟨(graphAutSubgroupEquivIso G).symm σ,
      by simpa [graphAutSubgroupEquivIso, Subgroup.smul_def, Equiv.Perm.smul_def] using hσ⟩⟩

/-- Automorphism-orbit counterexample at `(p, α) = (2, 1)`: `Aut(Γ(ℤ₂))` swaps `0` and `1`,
merging `O_{1, 1} = {1}` and `O_{1, 2} = {0}` into one orbit. -/
theorem orbit_counterexample_two_one :
    Nat.Prime 2 ∧ 1 ≤ (1 : ℕ) ∧
      (∃ σ : SimpleGraph.beckZeroDivisorGraph (ZMod (2 ^ 1)) ≃g
        SimpleGraph.beckZeroDivisorGraph (ZMod (2 ^ 1)), σ 0 = 1 ∧ σ 1 = 0) ∧
      (1 : ZMod (2 ^ 1)) ∈ primePowStratum 2 1 0 ∧
      (0 : ZMod (2 ^ 1)) ∈ primePowStratum 2 1 1 ∧
      (0 : ZMod (2 ^ 1)) ∉ primePowStratum 2 1 0 ∧
      MulAction.orbit (graphAutSubgroup (SimpleGraph.beckZeroDivisorGraph (ZMod (2 ^ 1)))) 1 ≠
        primePowStratum 2 1 0 := by
  let σ : SimpleGraph.beckZeroDivisorGraph (ZMod (2 ^ 1)) ≃g
      SimpleGraph.beckZeroDivisorGraph (ZMod (2 ^ 1)) :=
    ⟨Equiv.swap (0 : ZMod (2 ^ 1)) 1, fun {x y} ↦ by revert x y; decide⟩
  have h1 : (1 : ZMod (2 ^ 1)) ∈ primePowStratum 2 1 0 := by
    simpa using pow_mem_primePowStratum 2 1 0
  have h0 : (0 : ZMod (2 ^ 1)) ∈ primePowStratum 2 1 1 := by simp
  have h0not : (0 : ZMod (2 ^ 1)) ∉ primePowStratum 2 1 0 := fun h ↦ Set.disjoint_left.mp
    (primePowStratum_disjoint Nat.prime_two le_rfl (Nat.zero_le 1) le_rfl (by omega)) h h0
  exact ⟨Nat.prime_two, le_rfl, ⟨σ, by simp [σ], by simp [σ]⟩, h1, h0, h0not,
    fun heq ↦ h0not (heq ▸ (mem_orbit_graphAutSubgroup_iff _ 1 0).mpr ⟨σ, by simp [σ]⟩)⟩

/-- Automorphism-orbit counterexample at `(p, α) = (2, 2)`: `Aut(Γ(ℤ₄))` swaps `1` and `2`,
merging `O_{2, 1} = {1, 3}` and `O_{2, 2} = {2}` into one orbit. -/
theorem orbit_counterexample_two_two :
    Nat.Prime 2 ∧ 1 ≤ (2 : ℕ) ∧
      (∃ σ : SimpleGraph.beckZeroDivisorGraph (ZMod (2 ^ 2)) ≃g
        SimpleGraph.beckZeroDivisorGraph (ZMod (2 ^ 2)), σ 1 = 2 ∧ σ 2 = 1) ∧
      (1 : ZMod (2 ^ 2)) ∈ primePowStratum 2 2 0 ∧
      (2 : ZMod (2 ^ 2)) ∈ primePowStratum 2 2 1 ∧
      (2 : ZMod (2 ^ 2)) ∉ primePowStratum 2 2 0 ∧
      MulAction.orbit (graphAutSubgroup (SimpleGraph.beckZeroDivisorGraph (ZMod (2 ^ 2)))) 1 ≠
        primePowStratum 2 2 0 ∧
      MulAction.orbit (graphAutSubgroup (SimpleGraph.beckZeroDivisorGraph (ZMod (2 ^ 2)))) 2 ≠
        primePowStratum 2 2 1 := by
  let σ : SimpleGraph.beckZeroDivisorGraph (ZMod (2 ^ 2)) ≃g
      SimpleGraph.beckZeroDivisorGraph (ZMod (2 ^ 2)) :=
    ⟨Equiv.swap (1 : ZMod (2 ^ 2)) 2, fun {x y} ↦ by revert x y; decide⟩
  have h1 : (1 : ZMod (2 ^ 2)) ∈ primePowStratum 2 2 0 := by
    simpa using pow_mem_primePowStratum 2 2 0
  have h2 : (2 : ZMod (2 ^ 2)) ∈ primePowStratum 2 2 1 := by
    simpa using pow_mem_primePowStratum 2 2 1
  have hdis := primePowStratum_disjoint (p := 2) (α := 2) (i := 0) (j := 1)
    Nat.prime_two (by omega) (Nat.zero_le 2) (by omega) (by omega)
  have h2not : (2 : ZMod (2 ^ 2)) ∉ primePowStratum 2 2 0 := fun h ↦ Set.disjoint_left.mp hdis h h2
  have h1not : (1 : ZMod (2 ^ 2)) ∉ primePowStratum 2 2 1 := fun h ↦ Set.disjoint_left.mp hdis h1 h
  exact ⟨Nat.prime_two, by omega, ⟨σ, by simp [σ], by simp [σ]⟩, h1, h2, h2not,
    fun heq ↦ h2not (heq ▸ (mem_orbit_graphAutSubgroup_iff _ 1 2).mpr ⟨σ, by simp [σ]⟩),
    fun heq ↦ h1not (heq ▸ (mem_orbit_graphAutSubgroup_iff _ 2 1).mpr ⟨σ, by simp [σ]⟩)⟩

/-- Exact vertex degree on each stratum `primePowStratum p α i` in `Γ(ℤ_{p^α})`. -/
theorem beckZDG_degree_primePowStratum {p α i : ℕ} (hp : p.Prime) [NeZero (p ^ α)]
    (hα : 1 ≤ α) (hi : i ≤ α) {x : ZMod (p ^ α)} (hx : x ∈ primePowStratum p α i) :
    (SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))).degree x =
      if 2 * i < α then p ^ i else p ^ i - 1 := by
  classical
  let G := SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))
  let A : Finset (Fin (α + 1)) := Finset.univ.filter (fun j : Fin (α + 1) ↦ α ≤ i + j.1)
  let F : Fin (α + 1) → Finset (ZMod (p ^ α)) :=
    fun j ↦ Finset.univ.filter (fun y ↦ y ∈ primePowStratum p α j.1)
  have hF_disj : Set.PairwiseDisjoint (A : Set (Fin (α + 1))) F := fun j _ k _ hjk ↦ by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y hyj hyk
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hyj hyk
    exact Set.disjoint_left.mp (primePowStratum_disjoint hp hα
      (Nat.lt_succ_iff.mp j.2) (Nat.lt_succ_iff.mp k.2) (Fin.val_ne_of_ne hjk)) hyj hyk
  have hsum : (A.biUnion F).card = p ^ i := by
    rw [Finset.card_biUnion hF_disj]
    have hF_card : ∀ j : Fin (α + 1), (F j).card = (p ^ (α - j.1)).totient := fun j ↦ by
      rw [← card_primePowStratum hp hα (Nat.lt_succ_iff.mp j.2), Nat.card_eq_fintype_card,
        Fintype.card_subtype]
    simp_rw [hF_card]
    have hbij : ∑ j ∈ A, (p ^ (α - j.1)).totient =
        ∑ m ∈ Finset.range (i + 1), (p ^ m).totient :=
      Finset.sum_bij (fun j _ ↦ α - j.1)
        (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
        (fun j₁ _ j₂ _ heq ↦ Fin.ext (by have := j₁.2; have := j₂.2; omega))
        (fun m hm ↦ ⟨⟨α - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by have := Finset.mem_range.mp hm; dsimp; omega⟩,
          by have := Finset.mem_range.mp hm; dsimp; omega⟩) (fun _ _ ↦ rfl)
    rw [hbij, sum_totient_prime_pow hp i]
  have hmem_U : ∀ {y : ZMod (p ^ α)},
      y ∈ A.biUnion F ↔ ∃ j : Fin (α + 1), α ≤ i + j.1 ∧ y ∈ primePowStratum p α j.1 :=
    fun {_} ↦ by simp only [Finset.mem_biUnion, A, F, Finset.mem_filter, Finset.mem_univ, true_and]
  have hy_adj_iff : ∀ {y : ZMod (p ^ α)}, G.Adj x y ↔ y ≠ x ∧ y ∈ A.biUnion F := fun {y} ↦ by
    rw [hmem_U]; refine ⟨fun hadj ↦ ⟨hadj.ne.symm, ?_⟩, fun ⟨hyx, j, hle, hj⟩ ↦ ?_⟩
    · obtain ⟨j, hj⟩ := exists_stratum_of_primePow hp hα y
      exact ⟨j, (lemma2_adj_iff_le_add_all hp hx hj hadj.ne).mp hadj, hj⟩
    · exact (lemma2_adj_iff_le_add_all hp hx hj hyx.symm).mpr hle
  by_cases h2i : 2 * i < α
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2i h), ← G.card_neighborFinset_eq_degree]
    have hnf : G.neighborFinset x = A.biUnion F := by
      ext y; rw [SimpleGraph.mem_neighborFinset, hy_adj_iff]
      refine ⟨fun h ↦ h.2, fun hy ↦ ⟨fun heq ↦ ?_, hy⟩⟩
      obtain ⟨j, _, hj⟩ := hmem_U.mp hy
      have hji : j.1 = i := by
        by_contra hne
        exact Set.disjoint_left.mp (primePowStratum_disjoint hp hα
          (Nat.lt_succ_iff.mp j.2) hi hne) hj (heq ▸ hx)
      omega
    rw [hnf, hsum]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2i), ← G.card_neighborFinset_eq_degree]
    have hxU : x ∈ A.biUnion F :=
      hmem_U.mpr ⟨⟨i, Nat.lt_succ_of_le hi⟩, show α ≤ i + i by omega, hx⟩
    have hnf : G.neighborFinset x = (A.biUnion F).erase x := by
      ext y; rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, hy_adj_iff]
    rw [hnf, Finset.card_erase_of_mem hxU, hsum]

private lemma degree_map_eq {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : G ≃g G) (v : V) : G.degree (σ v) = G.degree v := by
  rw [← G.card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree]
  exact Fintype.card_congr (σ.mapNeighborSet v).symm

private lemma degree_primePowStratum_strictMono {p α i j : ℕ} (hp : p.Prime) (hα : 1 ≤ α)
    (hne1 : (p, α) ≠ (2, 1)) (hne2 : (p, α) ≠ (2, 2)) (_hj : j ≤ α) (hij : i < j) :
    (if 2 * i < α then p ^ i else p ^ i - 1) < if 2 * j < α then p ^ j else p ^ j - 1 := by
  have hpow := Nat.pow_lt_pow_right hp.one_lt hij
  by_cases hi2 : 2 * i < α <;> by_cases hj2 : 2 * j < α
  · simpa [hi2, hj2] using hpow
  · simp only [hi2, ↓reduceIte, hj2]
    have hjump : p ^ i + 2 ≤ p ^ j := by
      have h4 : p ^ (i + 1) ≤ p ^ j := Nat.pow_le_pow_right hp.pos (by omega)
      rw [pow_succ'] at h4
      by_cases hp3 : 3 ≤ p
      · have := Nat.one_le_pow i p hp.pos
        have := Nat.mul_le_mul_right (p ^ i) hp3; omega
      · have hp2 : p = 2 := by have := hp.two_le; omega
        subst hp2
        have hα3 : 3 ≤ α := by
          rcases (by omega : α = 1 ∨ α = 2 ∨ 3 ≤ α) with rfl | rfl | h
          · exact absurd rfl hne1
          · exact absurd rfl hne2
          · exact h
        rcases Nat.eq_zero_or_pos i with rfl | hi_pos
        · have : 4 ≤ 2 ^ j := by
            simpa using Nat.pow_le_pow_right (n := 2) (by omega) (by omega : 2 ≤ j)
          omega
        · have : 2 ≤ 2 ^ i := by simpa using Nat.pow_le_pow_right (n := 2) (by omega) hi_pos
          omega
    omega
  · omega
  · simp only [hi2, ↓reduceIte, hj2]; have := Nat.one_le_pow i p hp.pos; omega

/-- **Automorphism Stabilization**: for `(p, α) ≠ (2, 1), (2, 2)`, every automorphism of
`Γ(ℤ_{p^α})` stabilizes every stratum `primePowStratum p α i` (`0 ≤ i ≤ α`). -/
theorem aut_stabilizes_primePowStratum {p α i : ℕ} (hp : p.Prime) (hα : 1 ≤ α)
    (hne1 : (p, α) ≠ (2, 1)) (hne2 : (p, α) ≠ (2, 2)) (hi : i ≤ α)
    (σ : SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α)) ≃g
      SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))) :
    (∀ x : ZMod (p ^ α), σ x ∈ primePowStratum p α i ↔ x ∈ primePowStratum p α i) ∧
      σ '' primePowStratum p α i = primePowStratum p α i := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have hmem : ∀ (τ : SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α)) ≃g
      SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))) (j : ℕ) (hj : j ≤ α)
      {x : ZMod (p ^ α)}, x ∈ primePowStratum p α j → τ x ∈ primePowStratum p α j := by
    intro τ j hj x hx
    obtain ⟨k, hk⟩ := exists_stratum_of_primePow hp hα (τ x)
    have hk_le : k.1 ≤ α := Nat.lt_succ_iff.mp k.2
    have hdeg : (if 2 * k.1 < α then p ^ k.1 else p ^ k.1 - 1) =
        if 2 * j < α then p ^ j else p ^ j - 1 := by
      rw [← beckZDG_degree_primePowStratum hp hα hk_le hk,
        ← beckZDG_degree_primePowStratum hp hα hj hx, degree_map_eq τ x]
    have hkj : k.1 = j := by
      rcases lt_trichotomy k.1 j with hlt | heq | hgt
      · exact absurd hdeg (degree_primePowStratum_strictMono hp hα hne1 hne2 hj hlt).ne
      · exact heq
      · exact absurd hdeg.symm (degree_primePowStratum_strictMono hp hα hne1 hne2 hk_le hgt).ne
    exact hkj ▸ hk
  have hiff : ∀ x : ZMod (p ^ α), σ x ∈ primePowStratum p α i ↔ x ∈ primePowStratum p α i :=
    fun x ↦ ⟨fun h ↦ by simpa using hmem σ.symm i hi h, fun h ↦ hmem σ i hi h⟩
  exact ⟨hiff, Set.ext fun y ↦ ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (hiff x).mpr hx,
    fun hy ↦ ⟨σ.symm y, (hiff (σ.symm y)).mp (by simpa using hy), σ.apply_symm_apply y⟩⟩⟩

private lemma swap_iso_of_isModule {V : Type*} (G : SimpleGraph V) {M : Set V}
    (hmod : G.IsModule M) (hcl : G.IsClique M ∨ G.IsIndepSet M) {x y : V}
    (hx : x ∈ M) (hy : y ∈ M) : ∃ σ : G ≃g G, σ x = y := by
  classical
  let τ : Equiv.Perm V := Equiv.swap x y
  have hτ_mem : ∀ z, z ∈ M → τ z ∈ M := fun z hz ↦ by
    dsimp [τ]; rw [Equiv.swap_apply_def]; split_ifs <;> assumption
  have hτ_not : ∀ z, z ∉ M → τ z = z := fun z hz ↦ by
    apply Equiv.swap_apply_of_ne_of_ne <;> (rintro rfl; exact hz ‹_›)
  have hfwd : ∀ u v, G.Adj u v → G.Adj (τ u) (τ v) := fun u v huv ↦ by
    by_cases hu : u ∈ M <;> by_cases hv : v ∈ M
    · rcases hcl with hc | hi
      · exact hc (hτ_mem u hu) (hτ_mem v hv) (τ.injective.ne huv.ne)
      · exact absurd huv (hi hu hv huv.ne)
    · rw [hτ_not v hv]; exact ((hmod.adj_iff hv hu (hτ_mem u hu)).mp huv.symm).symm
    · rw [hτ_not u hu]; exact (hmod.adj_iff hu hv (hτ_mem v hv)).mp huv
    · rwa [hτ_not u hu, hτ_not v hv]
  refine ⟨⟨τ, fun {u v} ↦ ⟨fun h ↦ ?_, hfwd u v⟩⟩, Equiv.swap_apply_left x y⟩
  simpa [τ] using hfwd (τ u) (τ v) h

/-- **Automorphism Transitivity**: `Aut(Γ(ℤ_{p^α}))` acts transitively on every stratum
`primePowStratum p α i` (`0 ≤ i ≤ α`). -/
theorem aut_transitive_on_primePowStratum {p α i : ℕ} (hp : p.Prime) (hα : 1 ≤ α) (hi : i ≤ α)
    {x y : ZMod (p ^ α)} (hx : x ∈ primePowStratum p α i) (hy : y ∈ primePowStratum p α i) :
    ∃ σ : SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α)) ≃g
      SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α)), σ x = y := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have hmod := (primePowStratum_isModularPartition hp hα).isModule ⟨i, Nat.lt_succ_of_le hi⟩
  have hcl : (SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))).IsClique (primePowStratum p α i) ∨
      (SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α))).IsIndepSet (primePowStratum p α i) := by
    by_cases h2i : α ≤ 2 * i
    · exact Or.inl (SimpleGraph.induce_eq_top.mp (lemma3_induce_eq_top_of_le hp h2i))
    · exact Or.inr fun u hu v hv huv hadj ↦ by
        have := (lemma2_adj_iff_le_add_all hp hu hv huv).mp hadj; omega
  exact swap_iso_of_isModule _ hmod hcl hx hy

/-- **Sharp Repair of the `Aut(Γ(ℤ_{p^α}))` Orbit Characterization**: for `p` prime, `α ≥ 1`,
and `(p, α) ≠ (2, 1), (2, 2)`, two vertices lie in the same orbit iff they share a stratum. -/
theorem aut_orbits_primePow_iff {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α)
    (hne1 : (p, α) ≠ (2, 1)) (hne2 : (p, α) ≠ (2, 2)) (x y : ZMod (p ^ α)) :
    (∃ σ : SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α)) ≃g
        SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α)), σ x = y) ↔
      ∃ i ≤ α, x ∈ primePowStratum p α i ∧ y ∈ primePowStratum p α i := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_,
    fun ⟨i, hi, hx, hy⟩ ↦ aut_transitive_on_primePowStratum hp hα hi hx hy⟩
  obtain ⟨i, hi⟩ := exists_stratum_of_primePow hp hα x
  have hi_le : i.1 ≤ α := Nat.lt_succ_iff.mp i.2
  refine ⟨i.1, hi_le, hi,
    hσ ▸ (aut_stabilizes_primePowStratum hp hα hne1 hne2 hi_le σ).1 x |>.mpr hi⟩

/-- Exact group-action orbit identity for `graphAutSubgroup`: for `p` prime, `α ≥ 1`,
`(p, α) ≠ (2, 1), (2, 2)`, and `x ∈ O_{α, p^i}`, the orbit of `x` equals `primePowStratum p α i`.
-/
theorem orbit_graphAutSubgroup_eq_primePowStratum {p α i : ℕ} (hp : p.Prime) (hα : 1 ≤ α)
    (hne1 : (p, α) ≠ (2, 1)) (hne2 : (p, α) ≠ (2, 2)) (hi : i ≤ α) {x : ZMod (p ^ α)}
    (hx : x ∈ primePowStratum p α i) :
    MulAction.orbit (graphAutSubgroup (SimpleGraph.beckZeroDivisorGraph (ZMod (p ^ α)))) x =
      primePowStratum p α i := by
  ext y; rw [mem_orbit_graphAutSubgroup_iff, aut_orbits_primePow_iff hp hα hne1 hne2]
  refine ⟨fun ⟨j, hj, hxj, hyj⟩ ↦ ?_, fun hy ↦ ⟨i, hi, hx, hy⟩⟩
  have hji : j = i := by
    by_contra hne
    exact Set.disjoint_left.mp (primePowStratum_disjoint hp hα hj hi hne) hxj hx
  exact hji ▸ hyj

end Papers.arxiv_2203_14217
