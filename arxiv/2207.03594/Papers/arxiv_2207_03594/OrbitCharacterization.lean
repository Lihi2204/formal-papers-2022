module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yee Ern Tan, "Counting rotational subsets
   of the circle $\mathbb{R}/\mathbb{Z}$ under the angle multiplying map $t\mapsto dt$",
   arXiv:2207.03594, https://arxiv.org/abs/2207.03594. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03594.Defs
public import Papers.arxiv_2207_03594.InterlacedOrbits
public import Papers.arxiv_2207_03594.SupportingLemmas

/-!
# Orbit Characterization via Interlaced Base-$d$ Digit Sequences (Theorem 3.1 and Corollary 3.1)

Formalizes the main characterization theorem (Theorem 3.1) and its single-orbit
specialization (Corollary 3.1) from Section 3 of Yee Ern Tan,
*Counting rotational subsets of the circle $\mathbb{R}/\mathbb{Z}$ under the angle-multiplying
map $t \mapsto dt$*, arXiv:2207.03594 (`main.tex`,
`\date{June 24, 2023}`).

## Main declarations

- `Papers.arxiv_2207_03594.interlacedTupleSeq`,
  `Papers.arxiv_2207_03594.interlacedTupleSeq_mk`: interlaced length-$nq$ digit sequence from
  Eq..
- `Papers.arxiv_2207_03594.theorem_3_1_interlaced_orbits_iff`: Theorem 3.1,
  necessary and sufficient $d$-sequence + strict-jump condition for a union of $n$ distinct
  size-$q$ orbits to be $\sigma_d$-rotational with rotation number $p/q$ in lowest terms and
  for each $t_i$ to be the least element of its orbit.
- `corollary_3_1_single_orbit_iff`: Corollary 3.1, characterization of the least element of a
  single $\sigma_d$-rotational orbit
  with rotation number $p/q$ in lowest terms (without assuming $|\mathcal{O}| = q$ a priori).

## Source correspondence

- `main.tex` (Section 3, lines 127–178):
  - Theorem 3.1 (`\label{thm}`, Eqs. `\label{thmmat}`, lines 127–143, 151–178):
    `interlacedTupleSeq`,
    `theorem_3_1_interlaced_orbits_iff`.
  - Corollary 3.1 (`\label{cor}`, Eq. `\label{ss}`, lines 145–150):
    `corollary_3_1_single_orbit_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_03594

open Dynamics Function Set
open scoped Combinatorics

/-! ### Interlaced digit sequence definition and modular arithmetic helpers -/

section InterlacedTupleSeq

/-- The interlaced length-`n * q` digit sequence
$a_0^{(1)}, \dots, a_0^{(n)}, a_{p^*}^{(1)}, \dots, a_{p^*}^{(n)}, \dots, a_{(q-1)p^*}^{(n)}$
from Eq. in Theorem 3.1. -/
def interlacedTupleSeq (d p q n : ℕ) (a : Fin n → ZMod q → Fin d) :
    Fin (n * q) → Fin d :=
  fun m ↦
    have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by
      rw [h, zero_mul] at m
      exact Fin.elim0 m
    a ⟨m.val % n, Nat.mod_lt _ hn⟩ (((m.val / n : ℕ) : ZMod q) * (p : ZMod q)⁻¹)

/-- Definitional equality for `interlacedTupleSeq`. -/
lemma interlacedTupleSeq_def (d p q n : ℕ) (a : Fin n → ZMod q → Fin d) (m : Fin (n * q)) :
    interlacedTupleSeq d p q n a m =
      a ⟨m.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h ↦ by
          rw [h, zero_mul] at m; exact Fin.elim0 m)⟩
        (((m.val / n : ℕ) : ZMod q) * (p : ZMod q)⁻¹) := by
  rfl

/-- Index bound `k.val * n + i.val < n * q` for `k : Fin q` and `i : Fin n`. -/
lemma block_row_lt_mul {q n : ℕ} (k : Fin q) (i : Fin n) :
    k.val * n + i.val < n * q := by
  have h1 : (k.val + 1) * n ≤ q * n := Nat.mul_le_mul_right n k.isLt
  calc k.val * n + i.val
      < k.val * n + n := Nat.add_lt_add_left i.isLt _
    _ = (k.val + 1) * n := by ring
    _ ≤ q * n := h1
    _ = n * q := mul_comm q n

/-- Evaluation of `interlacedTupleSeq` at block `k : Fin q` and row `i : Fin n`. -/
@[simp, grind =]
theorem interlacedTupleSeq_mk (d p q n : ℕ) (a : Fin n → ZMod q → Fin d)
    (k : Fin q) (i : Fin n) :
    interlacedTupleSeq d p q n a ⟨k.val * n + i.val, block_row_lt_mul k i⟩ =
      a i ((k.val : ZMod q) * (p : ZMod q)⁻¹) := by
  have hn : 0 < n := i.pos
  rw [interlacedTupleSeq_def]
  have hmod : (k.val * n + i.val) % n = i.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  have hdiv : (k.val * n + i.val) / n = k.val := by
    rw [mul_comm k.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt i.isLt, add_zero]
  simp only [hmod, hdiv, Fin.eta]

private lemma zmod_mul_inv_eq_one {p q : ℕ} (hpq : Nat.Coprime p q) :
    (p : ZMod q) * (p : ZMod q)⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one p hpq

private lemma zmod_inv_mul_eq_one {p q : ℕ} (hpq : Nat.Coprime p q) :
    (p : ZMod q)⁻¹ * (p : ZMod q) = 1 := by
  rw [mul_comm]
  exact zmod_mul_inv_eq_one hpq

private lemma zmod_sub_natCast_mul_inv {p q : ℕ} (hpq_le : p ≤ q) :
    ((q - p : ℕ) : ZMod q) * (p : ZMod q)⁻¹ = -((p : ZMod q) * (p : ZMod q)⁻¹) := by
  have hsub : ((q - p : ℕ) : ZMod q) = -(p : ZMod q) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add, Nat.sub_add_cancel hpq_le, ZMod.natCast_self]
  rw [hsub, neg_mul]

private lemma zmod_sub_sub_one_natCast_mul_inv {p q : ℕ} (hpq_lt : p < q) :
    ((q - p - 1 : ℕ) : ZMod q) * (p : ZMod q)⁻¹ =
      -(((p : ZMod q) + 1) * (p : ZMod q)⁻¹) := by
  have hsub : ((q - p - 1 : ℕ) : ZMod q) = -((p : ZMod q) + 1) := by
    apply eq_neg_of_add_eq_zero_left
    have hadd : q - p - 1 + (p + 1) = q := by omega
    calc ((q - p - 1 : ℕ) : ZMod q) + ((p : ZMod q) + 1)
        = ((q - p - 1 + (p + 1) : ℕ) : ZMod q) := by push_cast; ring
      _ = (q : ZMod q) := by rw [hadd]
      _ = 0 := ZMod.natCast_self q
  rw [hsub, neg_mul]

private lemma zmod_q_sub_one_eq_neg_one {q : ℕ} [NeZero q] :
    ((q - 1 : ℕ) : ZMod q) = -1 := by
  apply eq_neg_of_add_eq_zero_left
  calc ((q - 1 : ℕ) : ZMod q) + 1
      = ((q - 1 + 1 : ℕ) : ZMod q) := by push_cast; rfl
    _ = (q : ZMod q) := by rw [Nat.sub_add_cancel (NeZero.pos q)]
    _ = 0 := ZMod.natCast_self q

private lemma zmod_neg_p_add_one_mul_inv_add_one {p q : ℕ} (hpq : Nat.Coprime p q) [NeZero q] :
    -(((p : ZMod q) + 1) * (p : ZMod q)⁻¹) + 1 = ((q - 1 : ℕ) : ZMod q) * (p : ZMod q)⁻¹ := by
  have h1 : (p : ZMod q) * (p : ZMod q)⁻¹ = 1 := zmod_mul_inv_eq_one hpq
  rw [zmod_q_sub_one_eq_neg_one]
  calc -(((p : ZMod q) + 1) * (p : ZMod q)⁻¹) + 1
      = -((p : ZMod q) * (p : ZMod q)⁻¹) - (p : ZMod q)⁻¹ + 1 := by ring
    _ = -1 - (p : ZMod q)⁻¹ + 1 := by rw [h1]
    _ = (-1) * (p : ZMod q)⁻¹ := by ring

private lemma zmod_neg_p_mul_inv_add_one {p q : ℕ} (hpq : Nat.Coprime p q) :
    -((p : ZMod q) * (p : ZMod q)⁻¹) + 1 = 0 := by
  rw [zmod_mul_inv_eq_one hpq, neg_add_cancel]

private lemma periodicTuple_ne_zero_of_orbit_card {d q : ℕ} (hq : 2 ≤ q)
    {a : ZMod q → Fin d} (hcard : (circleMulOrbitFinset d q (periodicTuple d q a)).card = q) :
    periodicTuple d q a ≠ 0 := by
  intro hz
  have hsub : circleMulOrbitFinset d q (0 : UnitAddCircle) ⊆ {0} := by
    intro x hx
    rw [Finset.mem_singleton]
    obtain ⟨k, -, rfl⟩ := (mem_circleMulOrbitFinset_iff).mp hx
    clear hx hcard
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, circleMulMap_zero]
  rw [hz] at hcard
  have hle : (circleMulOrbitFinset d q (0 : UnitAddCircle)).card ≤ 1 :=
    (Finset.card_le_card hsub).trans (by simp)
  omega

private lemma exists_digit_lt_shift {d q : ℕ}
    {a : ZMod q → Fin d} (ha : ∃ i : ZMod q, (a i : ℕ) < d - 1) (c : ZMod q) :
    ∃ i : ZMod q, (a (i + c) : ℕ) < d - 1 := by
  obtain ⟨i, hi⟩ := ha
  exact ⟨i - c, by simpa only [sub_add_cancel] using hi⟩

private lemma strictMono_fin_eq_id {n : ℕ} (g : Fin n → Fin n) (hg : StrictMono g) :
    g = id := by
  have hge : ∀ k : ℕ, ∀ hk : k < n, k ≤ (g ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hlt : (g ⟨k, Nat.lt_of_succ_lt hk⟩).val < (g ⟨k + 1, hk⟩).val :=
        hg (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have hk_le := ih (Nat.lt_of_succ_lt hk)
      omega
  have hle : ∀ d : ℕ, ∀ (i : Fin n), n - 1 - i.val = d → (g i).val ≤ i.val := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have h1 : i.val = n - 1 := by omega
      have h2 : (g i).val < n := (g i).isLt
      omega
    | succ d ih =>
      intro i hi
      have hi1 : i.val + 1 < n := by omega
      have hlt : (g i).val < (g ⟨i.val + 1, hi1⟩).val :=
        hg (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))
      have hnext : (g ⟨i.val + 1, hi1⟩).val ≤ i.val + 1 :=
        ih ⟨i.val + 1, hi1⟩ (by dsimp only; omega)
      omega
  funext i
  exact Fin.ext (le_antisymm (hle (n - 1 - i.val) i rfl) (hge i.val i.isLt))

private lemma circleFinsetSorted_rotationalSuborbit {d p q : ℕ} {A : Finset UnitAddCircle}
    (hA : IsRotationalWith d p q A) (r : Fin (Nat.gcd p q))
    (k : Fin (rotationalSuborbit p q A hA.card_eq r).card) :
    circleFinsetSorted (rotationalSuborbit p q A hA.card_eq r) k =
      circleFinsetSorted A
        ⟨k.val * Nat.gcd p q + r.val,
          rotationalSuborbit_idx_lt hA.card_eq r
            (lt_of_lt_of_eq k.isLt (card_rotationalSuborbit p q A hA.card_eq r))⟩ := by
  let n := Nat.gcd p q
  let m := q / n
  let f : Fin m → UnitAddCircle := fun j ↦
    circleFinsetSorted A ⟨j.val * n + r.val, rotationalSuborbit_idx_lt hA.card_eq r j.isLt⟩
  have hf_mono : StrictMono (unitCircleRep ∘ f) := by
    intro j₁ j₂ hj
    refine unitCircleRep_circleFinsetSorted_strictMono A ?_
    change j₁.val * n + r.val < j₂.val * n + r.val
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hj r.pos) r.val
  have hf_range : Set.range f = (rotationalSuborbit p q A hA.card_eq r : Set UnitAddCircle) := by
    ext x
    rw [Set.mem_range, Finset.mem_coe, mem_rotationalSuborbit_iff]
  obtain ⟨hcard, hExt⟩ := circleFinsetSorted_ext hf_mono hf_range
  let k' : Fin m := ⟨k.val, lt_of_lt_of_eq k.isLt hcard.symm⟩
  have hk := hExt k'
  simpa only [f, k'] using hk.symm

end InterlacedTupleSeq

/-! ### Theorem 3.1 and Corollary 3.1 -/

section Theorem31

/-- Core step of the converse proof of Theorem 3.1: under the $d$-sequence and strict-jump
conditions on `a`, shifting from block `k` (row `n - 1`) to block `k + 1` (row `0`) strictly
increases the circle point in `[0, 1)` order. -/
private lemma theorem_3_1_block_step_lt {d p q n : ℕ}
    (hd : 2 ≤ d) (hpq : Nat.Coprime p q) (hn : 1 ≤ n)
    [NeZero q] (a : Fin n → ZMod q → Fin d)
    (hmono_seq : Monotone (interlacedTupleSeq d p q n a))
    (hjump : a ⟨n - 1, by omega⟩ (-(((p : ZMod q) + 1) * (p : ZMod q)⁻¹)) <
      a ⟨0, hn⟩ (-((p : ZMod q) * (p : ZMod q)⁻¹)))
    (hb0 : ∃ j : ZMod q, (a ⟨0, hn⟩ j : ℕ) < d - 1)
    {k : ℕ} (hk : k + 1 < q) :
    unitCircleLt
      (periodicTuple d q fun r ↦ a ⟨n - 1, by omega⟩ (r + (k : ZMod q) * (p : ZMod q)⁻¹))
      (periodicTuple d q fun r ↦ a ⟨0, hn⟩ (r + ((k + 1 : ℕ) : ZMod q) * (p : ZMod q)⁻¹)) := by
  let pStar : ZMod q := (p : ZMod q)⁻¹
  have hp_mul : (p : ZMod q) * pStar = 1 := zmod_mul_inv_eq_one hpq
  have hpStar_mul : pStar * (p : ZMod q) = 1 := zmod_inv_mul_eq_one hpq
  let m₀ : ZMod q := ((q - 1 - k : ℕ) : ZMod q) * pStar
  have hm₀_ne : m₀ ≠ 0 := by
    intro h0
    have hmul := congrArg (· * (p : ZMod q)) h0
    simp only [m₀, mul_assoc, hpStar_mul, mul_one, zero_mul] at hmul
    have hval := congrArg ZMod.val hmul
    rw [ZMod.val_natCast_of_lt (by omega : q - 1 - k < q), ZMod.val_zero] at hval
    omega
  have hm₀_eq : (k : ZMod q) + m₀ * (p : ZMod q) = ((q - 1 : ℕ) : ZMod q) := by
    dsimp only [m₀]
    rw [mul_assoc, hpStar_mul, mul_one, ← Nat.cast_add, show k + (q - 1 - k) = q - 1 by omega]
  have hle : ∀ i : ZMod q, i ≠ m₀ →
      a ⟨n - 1, by omega⟩ (i + (k : ZMod q) * pStar) ≤
        a ⟨0, hn⟩ (i + ((k + 1 : ℕ) : ZMod q) * pStar) := by
    intro i hi
    let c : ZMod q := (k : ZMod q) + i * (p : ZMod q)
    have hc_ne : c ≠ ((q - 1 : ℕ) : ZMod q) := by
      intro hc
      apply hi
      have heq : i * (p : ZMod q) = m₀ * (p : ZMod q) :=
        add_left_cancel (hc.trans hm₀_eq.symm)
      have hmul := congrArg (· * pStar) heq
      simpa only [mul_assoc, hp_mul, mul_one] using hmul
    have hc_lt : c.val + 1 < q := by
      have hlt : c.val < q := ZMod.val_lt c
      by_contra hge
      have hval : c.val = q - 1 := by omega
      apply hc_ne
      rw [← ZMod.natCast_zmod_val c, hval]
    have hidx_lt : c.val * n + (n - 1) ≤ (c.val + 1) * n + 0 := by
      rw [add_mul, one_mul]
      omega
    let k1 : Fin q := ⟨c.val, ZMod.val_lt c⟩
    let k2 : Fin q := ⟨c.val + 1, hc_lt⟩
    have hstep := hmono_seq (show (⟨k1.val * n + (n - 1),
        block_row_lt_mul k1 ⟨n - 1, by omega⟩⟩ : Fin (n * q)) ≤
        ⟨k2.val * n + 0, block_row_lt_mul k2 ⟨0, hn⟩⟩ from Fin.mk_le_mk.mpr hidx_lt)
    rw [interlacedTupleSeq_mk d p q n a k1 ⟨n - 1, by omega⟩,
      interlacedTupleSeq_mk d p q n a k2 ⟨0, hn⟩] at hstep
    have hc1 : (k1.val : ZMod q) * pStar = i + (k : ZMod q) * pStar := by
      change (c.val : ZMod q) * pStar = i + (k : ZMod q) * pStar
      rw [ZMod.natCast_zmod_val]
      dsimp only [c]
      calc ((k : ZMod q) + i * (p : ZMod q)) * pStar
          = (k : ZMod q) * pStar + i * ((p : ZMod q) * pStar) := by ring
        _ = (k : ZMod q) * pStar + i := by rw [hp_mul, mul_one]
        _ = i + (k : ZMod q) * pStar := add_comm _ _
    have hc2 : (k2.val : ZMod q) * pStar = i + ((k + 1 : ℕ) : ZMod q) * pStar := by
      change ((c.val + 1 : ℕ) : ZMod q) * pStar = i + ((k + 1 : ℕ) : ZMod q) * pStar
      push_cast
      rw [ZMod.natCast_zmod_val]
      dsimp only [c]
      calc ((k : ZMod q) + i * (p : ZMod q) + 1) * pStar
          = ((k : ZMod q) + 1) * pStar + i * ((p : ZMod q) * pStar) := by ring
        _ = ((k : ZMod q) + 1) * pStar + i := by rw [hp_mul, mul_one]
        _ = i + ((k : ZMod q) + 1) * pStar := add_comm _ _
    rwa [hc1, hc2] at hstep
  have hlt : a ⟨n - 1, by omega⟩ ((m₀ - 1) + (k : ZMod q) * pStar) <
      a ⟨0, hn⟩ ((m₀ - 1) + ((k + 1 : ℕ) : ZMod q) * pStar) := by
    have hq1 : ((q - 1 : ℕ) : ZMod q) = -1 := zmod_q_sub_one_eq_neg_one
    have h1 : (m₀ - 1) + (k : ZMod q) * pStar = -(((p : ZMod q) + 1) * pStar) := by
      have hm₀_val : (k : ZMod q) * pStar + m₀ = -pStar := by
        calc (k : ZMod q) * pStar + m₀
            = (k : ZMod q) * pStar + m₀ * ((p : ZMod q) * pStar) := by rw [hp_mul, mul_one]
          _ = ((k : ZMod q) + m₀ * (p : ZMod q)) * pStar := by ring
          _ = ((q - 1 : ℕ) : ZMod q) * pStar := by rw [hm₀_eq]
          _ = -pStar := by rw [hq1, neg_one_mul]
      calc (m₀ - 1) + (k : ZMod q) * pStar
          = ((k : ZMod q) * pStar + m₀) - (p : ZMod q) * pStar := by rw [hp_mul]; ring
        _ = -pStar - (p : ZMod q) * pStar := by rw [hm₀_val]
        _ = -(((p : ZMod q) + 1) * pStar) := by ring
    have h2 : (m₀ - 1) + ((k + 1 : ℕ) : ZMod q) * pStar = -((p : ZMod q) * pStar) := by
      push_cast
      calc (m₀ - 1) + ((k : ZMod q) + 1) * pStar
          = ((m₀ - 1) + (k : ZMod q) * pStar) + pStar := by ring
        _ = -(((p : ZMod q) + 1) * pStar) + pStar := by rw [h1]
        _ = -((p : ZMod q) * pStar) := by ring
    rwa [h1, h2]
  exact lemma_2_3_periodicTuple_lt hd (exists_digit_lt_shift hb0 _) hm₀_ne hle hlt

/-- Core converse engine of Theorem 3.1: given `n` distinct tuples `a i` (not necessarily
pre-assumed to have orbit size `q` or be ordered), if `interlacedTupleSeq` is monotone with
the strict jump `a_{-(p+1)p*}^{(n-1)} < a_{-pp*}^{(0)}`, then the `n * q` shifted points
`(k, i) ↦ σ_d^{k p*}(t_i)` are strictly increasing in `[0, 1)` order, each `t_i` is the least
element of its size-`q` orbit, the orbits are pairwise disjoint, and their union is
`σ_d`-rotational with parameters `(n * p, n * q)`. -/
theorem theorem_3_1_converse_core {d p q n : ℕ}
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q) (hpq : Nat.Coprime p q) (hn : 1 ≤ n)
    (a : Fin n → ZMod q → Fin d)
    (hinj : Function.Injective a)
    (hmono_seq : Monotone (interlacedTupleSeq d p q n a))
    (hjump : a ⟨n - 1, by omega⟩ (-(((p : ZMod q) + 1) * (p : ZMod q)⁻¹)) <
      a ⟨0, hn⟩ (-((p : ZMod q) * (p : ZMod q)⁻¹))) :
    let A := Finset.univ.biUnion fun i : Fin n ↦
      circleMulOrbitFinset d q (periodicTuple d q (a i))
    (∀ i : Fin n, (circleMulOrbitFinset d q (periodicTuple d q (a i))).card = q) ∧
    StrictMono (fun i : Fin n ↦ unitCircleRep (periodicTuple d q (a i))) ∧
    (Pairwise fun i j : Fin n ↦
      Disjoint (circleMulOrbitFinset d q (periodicTuple d q (a i)))
        (circleMulOrbitFinset d q (periodicTuple d q (a j)))) ∧
    (∀ i : Fin n, ∀ x ∈ circleMulOrbitFinset d q (periodicTuple d q (a i)),
      unitCircleRep (periodicTuple d q (a i)) ≤ unitCircleRep x) ∧
    IsRotationalWith d (n * p) (n * q) A := by
  have hq2 : 2 ≤ q := by omega
  have hne_q : NeZero q := ⟨by omega⟩
  let pStar : ZMod q := (p : ZMod q)⁻¹
  have hp_mul : (p : ZMod q) * pStar = 1 := zmod_mul_inv_eq_one hpq
  have hpStar_val : (zmodInvNat p q : ZMod q) = pStar := by
    rw [zmodInvNat_def, ZMod.natCast_zmod_val]
  -- Every row `a i` has a digit strictly less than `d - 1` (using monotonicity + strict jump)
  have hrow_le : ∀ {i j : Fin n}, i ≤ j → ∀ r : ZMod q, a i r ≤ a j r := by
    intro i j hij r
    let l : ZMod q := r * (p : ZMod q)
    let k : Fin q := ⟨l.val, ZMod.val_lt l⟩
    have hk_eq : (k.val : ZMod q) * pStar = r := by
      change (l.val : ZMod q) * pStar = r
      rw [ZMod.natCast_zmod_val]
      dsimp only [l]
      rw [mul_assoc, hp_mul, mul_one]
    have hstep := hmono_seq (show (⟨k.val * n + i.val, block_row_lt_mul k i⟩ : Fin (n * q)) ≤
      ⟨k.val * n + j.val, block_row_lt_mul k j⟩ from Fin.mk_le_mk.mpr (Nat.add_le_add_left hij _))
    rw [interlacedTupleSeq_mk d p q n a k i, interlacedTupleSeq_mk d p q n a k j, hk_eq] at hstep
    exact hstep
  have hlt_max : ∀ i : Fin n, ∃ r : ZMod q, (a i r : ℕ) < d - 1 := by
    intro i
    refine ⟨-(((p : ZMod q) + 1) * pStar), ?_⟩
    have h1 : a i (-(((p : ZMod q) + 1) * pStar)) ≤
        a ⟨n - 1, by omega⟩ (-(((p : ZMod q) + 1) * pStar)) :=
      hrow_le (Fin.mk_le_mk.mpr (by omega)) _
    have h2 : (a ⟨n - 1, by omega⟩ (-(((p : ZMod q) + 1) * pStar)) : ℕ) <
        (a ⟨0, hn⟩ (-((p : ZMod q) * pStar)) : ℕ) := hjump
    have h3 : (a ⟨0, hn⟩ (-((p : ZMod q) * pStar)) : ℕ) < d := (a _ _).isLt
    have h1' : (a i (-(((p : ZMod q) + 1) * pStar)) : ℕ) ≤
        (a ⟨n - 1, by omega⟩ (-(((p : ZMod q) + 1) * pStar)) : ℕ) := h1
    omega
  -- Define the candidate sorted enumeration `f : Fin (n * q) → UnitAddCircle`
  let f : Fin (n * q) → UnitAddCircle := fun m ↦
    (circleMulMap d)^[(m.val / n) * zmodInvNat p q]
      (periodicTuple d q (a ⟨m.val % n, Nat.mod_lt _ hn⟩))
  have hf_tuple : ∀ (k : Fin q) (i : Fin n),
      f ⟨k.val * n + i.val, block_row_lt_mul k i⟩ =
        periodicTuple d q (fun r ↦ a i (r + (k.val : ZMod q) * pStar)) := by
    intro k i
    dsimp only [f]
    have hmod : (k.val * n + i.val) % n = i.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    have hdiv : (k.val * n + i.val) / n = k.val := by
      rw [mul_comm k.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt i.isLt, add_zero]
    simp only [hmod, hdiv, Fin.eta]
    refine eq_1_shift_periodicTuple hd (a i) ?_
    push_cast
    rw [hpStar_val]
  -- Adjacent elements of `f` are strictly increasing in `[0, 1)` order
  have hf_adj : ∀ m : ℕ, (hm : m + 1 < n * q) →
      unitCircleLt (f ⟨m, Nat.lt_of_succ_lt hm⟩) (f ⟨m + 1, hm⟩) := by
    intro m hm
    have hk_lt : m / n < q := Nat.div_lt_of_lt_mul (Nat.lt_of_succ_lt hm)
    let k : Fin q := ⟨m / n, hk_lt⟩
    let i : Fin n := ⟨m % n, Nat.mod_lt _ hn⟩
    have hm_eq : k.val * n + i.val = m := by
      dsimp only [k, i]; rw [mul_comm]; exact Nat.div_add_mod m n
    by_cases hi : i.val + 1 < n
    · -- Same block `k`, adjacent rows `i` and `i + 1`
      let i' : Fin n := ⟨i.val + 1, hi⟩
      have hm1_eq : k.val * n + i'.val = m + 1 := by dsimp only [i']; omega
      have hf1 : f ⟨m, Nat.lt_of_succ_lt hm⟩ =
          periodicTuple d q (fun r ↦ a i (r + (k.val : ZMod q) * pStar)) := by
        simpa only [hm_eq] using hf_tuple k i
      have hf2 : f ⟨m + 1, hm⟩ =
          periodicTuple d q (fun r ↦ a i' (r + (k.val : ZMod q) * pStar)) := by
        simpa only [hm1_eq] using hf_tuple k i'
      rw [hf1, hf2]
      have hle_all : ∀ r : ZMod q,
          a i (r + (k.val : ZMod q) * pStar) ≤ a i' (r + (k.val : ZMod q) * pStar) :=
        fun r ↦ hrow_le (Fin.mk_le_mk.mpr (Nat.le_succ i.val)) _
      have hne_fn : (fun r ↦ a i (r + (k.val : ZMod q) * pStar)) ≠
          (fun r ↦ a i' (r + (k.val : ZMod q) * pStar)) := by
        intro heq
        have hai : a i = a i' := by
          funext r
          have h := congrFun heq (r - (k.val : ZMod q) * pStar)
          simpa only [sub_add_cancel] using h
        have hval := congrArg Fin.val (hinj hai)
        dsimp only [i'] at hval
        omega
      have hex_diff : ∃ j : Fin q,
          a i ((j.val : ZMod q) + (k.val : ZMod q) * pStar) <
            a i' ((j.val : ZMod q) + (k.val : ZMod q) * pStar) := by
        by_contra hno
        push Not at hno
        apply hne_fn
        funext r
        have h1 := hle_all r
        have h2 := hno ⟨r.val, ZMod.val_lt r⟩
        rw [ZMod.natCast_zmod_val] at h2
        exact le_antisymm h1 h2
      let S : Finset (Fin q) := Finset.univ.filter fun j : Fin q ↦
        a i ((j.val : ZMod q) + (k.val : ZMod q) * pStar) <
          a i' ((j.val : ZMod q) + (k.val : ZMod q) * pStar)
      obtain ⟨j₀, hj₀⟩ := hex_diff
      have hS_ne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
      let j : Fin q := S.min' hS_ne
      have hj_mem := Finset.min'_mem S hS_ne
      have hj_lt := (Finset.mem_filter.mp hj_mem).2
      refine unitCircleLt_periodicTuple_of_lex hd (exists_digit_lt_shift (hlt_max i') _)
        ⟨j, fun r hr ↦ ?_, hj_lt⟩
      have hle_r := hle_all (r.val : ZMod q)
      have hnot_lt : ¬ a i ((r.val : ZMod q) + (k.val : ZMod q) * pStar) <
          a i' ((r.val : ZMod q) + (k.val : ZMod q) * pStar) := fun hlt ↦
        (not_le_of_gt hr) (Finset.min'_le S r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
      exact le_antisymm hle_r (not_lt.mp hnot_lt)
    · -- End of block `k` (row `n - 1`) to start of block `k + 1` (row `0`)
      have hi_eq : i.val = n - 1 := by omega
      have hk1_lt : k.val + 1 < q := by
        by_contra hge
        have hk_eq : k.val = q - 1 := by omega
        have hk_mul : k.val * n = (q - 1) * n := by rw [hk_eq]
        have hmul_eq : (q - 1) * n + n = n * q := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), mul_comm]
        omega
      let k' : Fin q := ⟨k.val + 1, hk1_lt⟩
      have hm1_eq : k'.val * n + 0 = m + 1 := by
        dsimp only [k']
        calc (k.val + 1) * n + 0 = k.val * n + n := by ring
          _ = k.val * n + i.val + 1 := by omega
          _ = m + 1 := by rw [hm_eq]
      have hf1 : f ⟨m, Nat.lt_of_succ_lt hm⟩ =
          periodicTuple d q (fun r ↦ a ⟨n - 1, by omega⟩ (r + (k.val : ZMod q) * pStar)) := by
        have hm_eq' : k.val * n + (n - 1) = m := by rw [← hi_eq, hm_eq]
        simpa only [hm_eq'] using hf_tuple k ⟨n - 1, by omega⟩
      have hf2 : f ⟨m + 1, hm⟩ =
          periodicTuple d q (fun r ↦ a ⟨0, hn⟩ (r + ((k.val + 1 : ℕ) : ZMod q) * pStar)) := by
        simpa only [hm1_eq] using hf_tuple k' ⟨0, hn⟩
      rw [hf1, hf2]
      exact theorem_3_1_block_step_lt hd hpq hn a hmono_seq hjump (hlt_max ⟨0, hn⟩) hk1_lt
  have hf_mono : StrictMono (unitCircleRep ∘ f) := by
    intro x y hxy
    have hstep : ∀ d : ℕ, ∀ m : ℕ, (hm : m + d < n * q) → 0 < d →
        unitCircleRep (f ⟨m, by omega⟩) < unitCircleRep (f ⟨m + d, hm⟩) := by
      intro step
      induction step with
      | zero => intro _ _ h0; omega
      | succ step ih =>
        intro m hm _
        cases step with
        | zero => exact (unitCircleLt_iff _ _).mp (hf_adj m hm)
        | succ step' =>
          have h1 := ih m (by omega) (Nat.succ_pos _)
          have h2 := (unitCircleLt_iff _ _).mp (hf_adj (m + (step' + 1)) (by omega))
          exact h1.trans h2
    have hres := hstep (y.val - x.val) x.val (by omega) (Nat.sub_pos_of_lt hxy)
    have hx_eq : (⟨x.val, by omega⟩ : Fin (n * q)) = x := Fin.ext rfl
    have hy_eq : (⟨x.val + (y.val - x.val), by omega⟩ : Fin (n * q)) = y :=
      Fin.ext (Nat.add_sub_cancel' hxy.le)
    rw [hx_eq, hy_eq] at hres
    exact hres
  have hf_inj : Function.Injective f := fun x y hxy ↦
    hf_mono.injective (congrArg unitCircleRep hxy)
  -- Show `Set.range f = (A : Set UnitAddCircle)` and `circleMulMap d` acts by `+ n * p mod n * q`
  set A : Finset UnitAddCircle := Finset.univ.biUnion fun i : Fin n ↦
    circleMulOrbitFinset d q (periodicTuple d q (a i))
  have hf_mem_orbit : ∀ (k : Fin q) (i : Fin n),
      f ⟨k.val * n + i.val, block_row_lt_mul k i⟩ ∈
        circleMulOrbitFinset d q (periodicTuple d q (a i)) := by
    intro k i
    rw [hf_tuple k i, mem_circleMulOrbitFinset_iff]
    refine ⟨(((k.val : ZMod q) * pStar).val), ZMod.val_lt _, ?_⟩
    exact eq_1_shift_periodicTuple_val hd (a i) _
  have hf_range : Set.range f = (A : Set UnitAddCircle) := by
    ext x
    rw [Set.mem_range, Finset.mem_coe, Finset.mem_biUnion]
    constructor
    · rintro ⟨m, rfl⟩
      let k : Fin q := ⟨m.val / n, Nat.div_lt_of_lt_mul m.isLt⟩
      let i : Fin n := ⟨m.val % n, Nat.mod_lt _ hn⟩
      have hm_eq : (⟨k.val * n + i.val, block_row_lt_mul k i⟩ : Fin (n * q)) = m :=
        Fin.ext (by dsimp only [k, i]; rw [mul_comm]; exact Nat.div_add_mod m.val n)
      refine ⟨i, Finset.mem_univ i, hm_eq ▸ hf_mem_orbit k i⟩
    · rintro ⟨i, -, hx⟩
      obtain ⟨r, -, rfl⟩ := (mem_circleMulOrbitFinset_iff).mp hx
      let l : ZMod q := (r : ZMod q) * (p : ZMod q)
      let k : Fin q := ⟨l.val, ZMod.val_lt l⟩
      refine ⟨⟨k.val * n + i.val, block_row_lt_mul k i⟩, ?_⟩
      rw [hf_tuple k i]
      have hl_eq : (k.val : ZMod q) * pStar = (r : ZMod q) := by
        change (l.val : ZMod q) * pStar = (r : ZMod q)
        rw [ZMod.natCast_zmod_val]
        dsimp only [l]
        rw [mul_assoc, hp_mul, mul_one]
      rw [hl_eq]
      exact (eq_1_shift_periodicTuple hd (a i) rfl).symm
  have hf_map : ∀ m : Fin (n * q),
      circleMulMap d (f m) = f ⟨(m.val + n * p) % (n * q), Nat.mod_lt _ (by positivity)⟩ := by
    intro m
    let k : Fin q := ⟨m.val / n, Nat.div_lt_of_lt_mul m.isLt⟩
    let i : Fin n := ⟨m.val % n, Nat.mod_lt _ hn⟩
    have hm_eq : (⟨k.val * n + i.val, block_row_lt_mul k i⟩ : Fin (n * q)) = m :=
      Fin.ext (by dsimp only [k, i]; rw [mul_comm]; exact Nat.div_add_mod m.val n)
    let k' : Fin q := ⟨(k.val + p) % q, Nat.mod_lt _ (by omega)⟩
    have hidx : (⟨k'.val * n + i.val, block_row_lt_mul k' i⟩ : Fin (n * q)) =
        ⟨(m.val + n * p) % (n * q), Nat.mod_lt _ (by positivity)⟩ := by
      refine Fin.ext ?_
      dsimp only [k']
      have hm_val : m.val = k.val * n + i.val := congrArg Fin.val hm_eq.symm
      have hnum : m.val + n * p =
          ((k.val + p) / q) * (n * q) + (((k.val + p) % q) * n + i.val) := by
        have hdm := Nat.div_add_mod (k.val + p) q
        calc m.val + n * p
            = k.val * n + i.val + n * p := by rw [hm_val]
          _ = (k.val + p) * n + i.val := by ring
          _ = (q * ((k.val + p) / q) + (k.val + p) % q) * n + i.val := by rw [hdm]
          _ = ((k.val + p) / q) * (n * q) + (((k.val + p) % q) * n + i.val) := by ring
      have hlt : ((k.val + p) % q) * n + i.val < n * q := block_row_lt_mul k' i
      rw [hnum, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
    rw [← hidx, ← hm_eq, hf_tuple k i, hf_tuple k' i, circleMulMap_periodicTuple hd]
    congr 1
    funext r
    congr 1
    have hk' : (k'.val : ZMod q) * pStar = (k.val : ZMod q) * pStar + 1 := by
      dsimp only [k']
      rw [ZMod.natCast_mod]
      push_cast
      rw [add_mul, hp_mul]
    rw [hk']
    ring
  have hrot : IsRotationalWith d (n * p) (n * q) A :=
    isRotationalWith_of_finVec hd (by nlinarith) (Nat.mul_lt_mul_of_pos_left hpq_lt hn)
      f hf_mono hf_range hf_map
  -- Every orbit `O_i` has cardinality `q` and is disjoint from `O_j` for `i ≠ j`
  have hcard_i : ∀ i : Fin n, (circleMulOrbitFinset d q (periodicTuple d q (a i))).card = q := by
    intro i
    let g : Fin q → UnitAddCircle := fun k ↦ f ⟨k.val * n + i.val, block_row_lt_mul k i⟩
    have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ by
      have hval := congrArg Fin.val (hf_inj h)
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hn (Nat.add_right_cancel hval))
    have hsub : Finset.univ.image g ⊆ circleMulOrbitFinset d q (periodicTuple d q (a i)) := by
      intro x hx
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
      exact hf_mem_orbit k i
    have hge : q ≤ (circleMulOrbitFinset d q (periodicTuple d q (a i))).card := by
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hg_inj, Finset.card_fin] at hc
    have hle : (circleMulOrbitFinset d q (periodicTuple d q (a i))).card ≤ q := by
      rw [circleMulOrbitFinset_def]
      exact Finset.card_image_le.trans (by rw [Finset.card_range])
    exact le_antisymm hle hge
  have hdisj : Pairwise fun i j : Fin n ↦
      Disjoint (circleMulOrbitFinset d q (periodicTuple d q (a i)))
        (circleMulOrbitFinset d q (periodicTuple d q (a j))) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun x hxi hxj ↦ hij ?_
    obtain ⟨r₁, -, rfl⟩ := (mem_circleMulOrbitFinset_iff).mp hxi
    obtain ⟨r₂, -, hr₂⟩ := (mem_circleMulOrbitFinset_iff).mp hxj
    let k₁ : Fin q := ⟨((r₁ : ZMod q) * (p : ZMod q)).val, ZMod.val_lt _⟩
    let k₂ : Fin q := ⟨((r₂ : ZMod q) * (p : ZMod q)).val, ZMod.val_lt _⟩
    have h1 : f ⟨k₁.val * n + i.val, block_row_lt_mul k₁ i⟩ =
        (circleMulMap d)^[r₁] (periodicTuple d q (a i)) := by
      rw [hf_tuple k₁ i]
      have hl : (k₁.val : ZMod q) * pStar = (r₁ : ZMod q) := by
        dsimp only [k₁]; rw [ZMod.natCast_zmod_val, mul_assoc, hp_mul, mul_one]
      rw [hl]
      exact (eq_1_shift_periodicTuple hd (a i) rfl).symm
    have h2 : f ⟨k₂.val * n + j.val, block_row_lt_mul k₂ j⟩ =
        (circleMulMap d)^[r₂] (periodicTuple d q (a j)) := by
      rw [hf_tuple k₂ j]
      have hl : (k₂.val : ZMod q) * pStar = (r₂ : ZMod q) := by
        dsimp only [k₂]; rw [ZMod.natCast_zmod_val, mul_assoc, hp_mul, mul_one]
      rw [hl]
      exact (eq_1_shift_periodicTuple hd (a j) rfl).symm
    have heq := congrArg Fin.val (hf_inj (h1.trans (hr₂.symm.trans h2.symm)))
    have hmod := congrArg (· % n) heq
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt,
      Nat.mod_eq_of_lt j.isLt] at hmod
    exact Fin.ext hmod
  have hmono_t : StrictMono (fun i : Fin n ↦ unitCircleRep (periodicTuple d q (a i))) := by
    intro i j hij
    dsimp only
    have hi : periodicTuple d q (a i) = f ⟨0 * n + i.val, block_row_lt_mul ⟨0, by omega⟩ i⟩ := by
      rw [hf_tuple ⟨0, by omega⟩ i]
      simp
    have hj : periodicTuple d q (a j) = f ⟨0 * n + j.val, block_row_lt_mul ⟨0, by omega⟩ j⟩ := by
      rw [hf_tuple ⟨0, by omega⟩ j]
      simp
    rw [hi, hj]
    exact hf_mono (Fin.mk_lt_mk.mpr (by simpa only [zero_mul, zero_add] using Fin.lt_def.mp hij))
  have hleast : ∀ i : Fin n, ∀ x ∈ circleMulOrbitFinset d q (periodicTuple d q (a i)),
      unitCircleRep (periodicTuple d q (a i)) ≤ unitCircleRep x := by
    intro i x hx
    obtain ⟨r, -, rfl⟩ := (mem_circleMulOrbitFinset_iff).mp hx
    let k : Fin q := ⟨((r : ZMod q) * (p : ZMod q)).val, ZMod.val_lt _⟩
    have h0 : periodicTuple d q (a i) = f ⟨0 * n + i.val, block_row_lt_mul ⟨0, by omega⟩ i⟩ := by
      rw [hf_tuple ⟨0, by omega⟩ i]; simp
    have hk : (circleMulMap d)^[r] (periodicTuple d q (a i)) =
        f ⟨k.val * n + i.val, block_row_lt_mul k i⟩ := by
      rw [hf_tuple k i]
      have hl : (k.val : ZMod q) * pStar = (r : ZMod q) := by
        dsimp only [k]; rw [ZMod.natCast_zmod_val, mul_assoc, hp_mul, mul_one]
      rw [hl]
      exact eq_1_shift_periodicTuple hd (a i) rfl
    rw [hk, h0]
    exact hf_mono.monotone (Fin.mk_le_mk.mpr (by simp))
  exact ⟨hcard_i, hmono_t, hdisj, hleast, hrot⟩

/-- Theorem 3.1: for `n ≥ 1` distinct `σ_d`-orbits `O_i` of size `q` generated by
`t_i = periodicTuple d q (a i)` with `t_0 < t_1 < … < t_{n-1}` in `[0, 1)` order, each `t_i` is
the least element of `O_i` and `A = ⋃ i, O_i` is `σ_d`-rotational with rotation number `p / q`
in lowest terms if and only if `interlacedTupleSeq d p q n a` is nondecreasing and satisfies
`a (n - 1) (-(p + 1) * p*) < a 0 (-p * p*)`. -/
theorem theorem_3_1_interlaced_orbits_iff {d p q n : ℕ}
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q) (hpq : Nat.Coprime p q) (hn : 1 ≤ n)
    (a : Fin n → ZMod q → Fin d)
    (hcard : ∀ i : Fin n,
      (circleMulOrbitFinset d q (periodicTuple d q (a i))).card = q)
    (hmono : StrictMono (fun i : Fin n ↦ unitCircleRep (periodicTuple d q (a i))))
    (hdist : Pairwise fun i j : Fin n ↦
      circleMulOrbitFinset d q (periodicTuple d q (a i)) ≠
        circleMulOrbitFinset d q (periodicTuple d q (a j))) :
    ((∀ i : Fin n, ∀ x ∈ circleMulOrbitFinset d q (periodicTuple d q (a i)),
        unitCircleRep (periodicTuple d q (a i)) ≤ unitCircleRep x) ∧
      IsRotationalWith d (n * p) (n * q)
        (Finset.univ.biUnion fun i : Fin n ↦
          circleMulOrbitFinset d q (periodicTuple d q (a i)))) ↔
      (Monotone (interlacedTupleSeq d p q n a) ∧
        a ⟨n - 1, by omega⟩ (-(((p : ZMod q) + 1) * (p : ZMod q)⁻¹)) <
          a ⟨0, hn⟩ (-((p : ZMod q) * (p : ZMod q)⁻¹))) := by
  have hq2 : 2 ≤ q := by omega
  have hne_q : NeZero q := ⟨by omega⟩
  let pStar : ZMod q := (p : ZMod q)⁻¹
  have hp_mul : (p : ZMod q) * pStar = 1 := zmod_mul_inv_eq_one hpq
  have hpStar_val : (zmodInvNat p q : ZMod q) = pStar := by
    rw [zmodInvNat_def, ZMod.natCast_zmod_val]
  constructor
  · rintro ⟨hleast, hrot⟩
    set A : Finset UnitAddCircle := Finset.univ.biUnion fun i : Fin n ↦
      circleMulOrbitFinset d q (periodicTuple d q (a i))
    have hgcd : Nat.gcd (n * p) (n * q) = n := by
      rw [Nat.gcd_mul_left, hpq.gcd_eq_one, mul_one]
    -- Identify each orbit `O_i` with the `i`-th rotational suborbit of `A`
    have horb_match : ∀ i : Fin n, ∃ r : Fin (Nat.gcd (n * p) (n * q)),
        circleMulOrbitFinset d q (periodicTuple d q (a i)) =
          rotationalSuborbit (n * p) (n * q) A hrot.card_eq r ∧
        periodicTuple d q (a i) =
          circleFinsetSorted A ⟨r.val, rotationalSuborbit_head_lt hrot r⟩ := by
      intro i
      have ht_mem_A : periodicTuple d q (a i) ∈ A :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          (mem_circleMulOrbitFinset_iff).mpr ⟨0, by omega, rfl⟩⟩
      have hbi := biUnion_rotationalSuborbit_eq (p := n * p) (by positivity : 0 < n * q)
        hrot.card_eq
      rw [← hbi, Finset.mem_biUnion] at ht_mem_A
      obtain ⟨r, -, ht_in_r⟩ := ht_mem_A
      have hsub_orb := coe_rotationalSuborbit_eq_circleMulOrbitSet hrot r
      have ht_in_set : periodicTuple d q (a i) ∈ circleMulOrbitSet d
          (circleFinsetSorted A ⟨r.val, rotationalSuborbit_head_lt hrot r⟩) := by
        rw [← hsub_orb]; exact Finset.mem_coe.mpr ht_in_r
      have hhead_per : (circleMulMap d)^[n * q]
          (circleFinsetSorted A ⟨r.val, rotationalSuborbit_head_lt hrot r⟩) =
          circleFinsetSorted A ⟨r.val, rotationalSuborbit_head_lt hrot r⟩ :=
        hrot.iterate_q_eq_self (circleFinsetSorted_mem A _)
      have hset_eq : circleMulOrbitSet d (periodicTuple d q (a i)) =
          (rotationalSuborbit (n * p) (n * q) A hrot.card_eq r : Set UnitAddCircle) := by
        rw [hsub_orb]
        exact circleMulOrbitSet_eq_of_mem_of_iterate_eq (by positivity) hhead_per ht_in_set
      have hfin_eq : circleMulOrbitFinset d q (periodicTuple d q (a i)) =
          rotationalSuborbit (n * p) (n * q) A hrot.card_eq r :=
        Finset.coe_injective (by
          rw [coe_circleMulOrbitFinset_eq_circleMulOrbitSet
            (iterate_q_circleMulMap_periodicTuple hd (a i)), hset_eq])
      have hhead_mem : circleFinsetSorted A ⟨r.val, rotationalSuborbit_head_lt hrot r⟩ ∈
          rotationalSuborbit (n * p) (n * q) A hrot.card_eq r := by
        refine (mem_rotationalSuborbit_iff hrot.card_eq r).mpr
          ⟨⟨0, Nat.div_pos (Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_right _ _)) r.pos⟩, ?_⟩
        simp
      have hle1 : unitCircleRep (periodicTuple d q (a i)) ≤
          unitCircleRep (circleFinsetSorted A ⟨r.val, rotationalSuborbit_head_lt hrot r⟩) :=
        hleast i _ (hfin_eq.symm ▸ hhead_mem)
      have hle2 : unitCircleRep (circleFinsetSorted A ⟨r.val, rotationalSuborbit_head_lt hrot r⟩) ≤
          unitCircleRep (periodicTuple d q (a i)) := by
        obtain ⟨j, hj⟩ := (mem_rotationalSuborbit_iff hrot.card_eq r).mp ht_in_r
        rw [← hj]
        exact (unitCircleRep_circleFinsetSorted_strictMono A).monotone
          (Fin.mk_le_mk.mpr (Nat.le_add_left _ _))
      exact ⟨r, hfin_eq, unitCircleRep_injective (le_antisymm hle1 hle2)⟩
    choose r_fn hr_orb hr_head using horb_match
    let g : Fin n → Fin n := fun i ↦ ⟨(r_fn i).val, lt_of_lt_of_eq (r_fn i).isLt hgcd⟩
    have hg_mono : StrictMono g := by
      intro i j hij
      have hlt : unitCircleRep (circleFinsetSorted A ⟨(r_fn i).val,
            rotationalSuborbit_head_lt hrot (r_fn i)⟩) <
          unitCircleRep (circleFinsetSorted A ⟨(r_fn j).val,
            rotationalSuborbit_head_lt hrot (r_fn j)⟩) := by
        rw [← hr_head i, ← hr_head j]
        exact hmono hij
      exact Fin.mk_lt_mk.mpr
        ((unitCircleRep_circleFinsetSorted_strictMono A).lt_iff_lt.mp hlt)
    have hg_id : g = id := strictMono_fin_eq_id g hg_mono
    have hr_val : ∀ i : Fin n, (r_fn i).val = i.val := fun i ↦
      congrArg Fin.val (congrFun hg_id i)
    -- Express every element of `A` via `circleFinsetSorted A` and shifted `a i`
    have hsorted_eq : ∀ (k : Fin q) (i : Fin n),
        circleFinsetSorted A ⟨k.val * n + i.val, hrot.card_eq.symm ▸ block_row_lt_mul k i⟩ =
          periodicTuple d q (fun r ↦ a i (r + (k.val : ZMod q) * pStar)) := by
      intro k i
      have hsub := isRotationalOrbitWith_rotationalSuborbit hrot (r_fn i)
      have hdiv_p : (n * p) / Nat.gcd (n * p) (n * q) = p := by
        rw [hgcd, Nat.mul_div_cancel_left p hn]
      have hdiv_q : (n * q) / Nat.gcd (n * p) (n * q) = q := by
        rw [hgcd, Nat.mul_div_cancel_left q hn]
      have hsub_rot : IsRotationalOrbitWith d p q
          (rotationalSuborbit (n * p) (n * q) A hrot.card_eq (r_fn i)) := by
        simpa only [hdiv_p, hdiv_q] using hsub.1
      have hsub_card : (rotationalSuborbit (n * p) (n * q) A hrot.card_eq (r_fn i)).card = q := by
        rw [card_rotationalSuborbit, hdiv_q]
      have hsub_step : ∀ j : Fin (rotationalSuborbit (n * p) (n * q) A hrot.card_eq (r_fn i)).card,
          (circleMulMap d)^[zmodInvNat p q]
            (circleFinsetSorted (rotationalSuborbit (n * p) (n * q) A hrot.card_eq (r_fn i)) j) =
          circleFinsetSorted (rotationalSuborbit (n * p) (n * q) A hrot.card_eq (r_fn i))
            ⟨(j.val + 1) % (rotationalSuborbit (n * p) (n * q) A hrot.card_eq (r_fn i)).card,
              Nat.mod_lt _ j.pos⟩ :=
        (lemma_2_1_rotational_orbit_iff hd hp hpq_lt hpq hsub_card
          ((isRotationalOrbitWith_iff).mp hsub_rot).2).mp hsub_rot
      have hiter_step : ∀ (t : ℕ) (ht : t < q),
          (circleMulMap d)^[t * zmodInvNat p q] (periodicTuple d q (a i)) =
            circleFinsetSorted (rotationalSuborbit (n * p) (n * q) A hrot.card_eq (r_fn i))
              ⟨t, hsub_card.symm ▸ ht⟩ := by
        intro t
        induction t with
        | zero =>
          intro ht
          simp only [zero_mul, Function.iterate_zero_apply]
          rw [circleFinsetSorted_rotationalSuborbit hrot (r_fn i)]
          simpa only [zero_mul, zero_add] using hr_head i
        | succ t ih =>
          intro ht
          rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih (Nat.lt_of_succ_lt ht),
            hsub_step]
          congr 1
          refine Fin.ext ?_
          dsimp only
          rw [hsub_card, Nat.mod_eq_of_lt ht]
      have h1 := hiter_step k.val k.isLt
      rw [circleFinsetSorted_rotationalSuborbit hrot (r_fn i)] at h1
      have h2 : (circleMulMap d)^[k.val * zmodInvNat p q] (periodicTuple d q (a i)) =
          periodicTuple d q (fun r ↦ a i (r + (k.val : ZMod q) * pStar)) := by
        refine eq_1_shift_periodicTuple hd (a i) ?_
        push_cast
        rw [hpStar_val]
      rw [← h2, h1]
      congr 1
      refine Fin.ext ?_
      simp only [hgcd, hr_val i]
    have ha_lt : ∀ i : Fin n, ∃ r : ZMod q, (a i r : ℕ) < d - 1 := fun i ↦
      exists_digit_lt_of_periodicTuple_ne_zero hd
        (periodicTuple_ne_zero_of_orbit_card hq2 (hcard i))
    have hd_pos : (0 : ℝ) < d := by positivity
    -- (1) Monotonicity of `interlacedTupleSeq d p q n a`
    have hmono_out : Monotone (interlacedTupleSeq d p q n a) := by
      intro m₁ m₂ hm
      let k₁ : Fin q := ⟨m₁.val / n, Nat.div_lt_of_lt_mul m₁.isLt⟩
      let i₁ : Fin n := ⟨m₁.val % n, Nat.mod_lt _ hn⟩
      let k₂ : Fin q := ⟨m₂.val / n, Nat.div_lt_of_lt_mul m₂.isLt⟩
      let i₂ : Fin n := ⟨m₂.val % n, Nat.mod_lt _ hn⟩
      have hm₁ : (⟨k₁.val * n + i₁.val, block_row_lt_mul k₁ i₁⟩ : Fin (n * q)) = m₁ :=
        Fin.ext (by dsimp only [k₁, i₁]; rw [mul_comm]; exact Nat.div_add_mod m₁.val n)
      have hm₂ : (⟨k₂.val * n + i₂.val, block_row_lt_mul k₂ i₂⟩ : Fin (n * q)) = m₂ :=
        Fin.ext (by dsimp only [k₂, i₂]; rw [mul_comm]; exact Nat.div_add_mod m₂.val n)
      rw [← hm₁, ← hm₂, interlacedTupleSeq_mk, interlacedTupleSeq_mk]
      have hle_rep : unitCircleRep
            (periodicTuple d q (fun r ↦ a i₁ (r + (k₁.val : ZMod q) * pStar))) ≤
          unitCircleRep
            (periodicTuple d q (fun r ↦ a i₂ (r + (k₂.val : ZMod q) * pStar))) := by
        rw [← hsorted_eq k₁ i₁, ← hsorted_eq k₂ i₂]
        refine (unitCircleRep_circleFinsetSorted_strictMono A).monotone (Fin.mk_le_mk.mpr ?_)
        have h1 : k₁.val * n + i₁.val = m₁.val := congrArg Fin.val hm₁
        have h2 : k₂.val * n + i₂.val = m₂.val := congrArg Fin.val hm₂
        omega
      rw [unitCircleRep_periodicTuple hd (exists_digit_lt_shift (ha_lt i₁) _),
        unitCircleRep_periodicTuple hd (exists_digit_lt_shift (ha_lt i₂) _)] at hle_rep
      have hb1 := periodicTupleReal_mem_Ico hd
        (exists_digit_lt_shift (ha_lt i₁) ((k₁.val : ZMod q) * pStar))
      have hb2 := periodicTupleReal_mem_Ico hd
        (exists_digit_lt_shift (ha_lt i₂) ((k₂.val : ZMod q) * pStar))
      simp only [zero_add] at hb1 hb2
      have hlt_real : ((a i₁ ((k₁.val : ZMod q) * pStar) : ℕ) : ℝ) / d <
          ((a i₂ ((k₂.val : ZMod q) * pStar) : ℕ) + 1 : ℝ) / d :=
        lt_of_le_of_lt (hb1.1.trans hle_rep) hb2.2
      have hlt_num : ((a i₁ ((k₁.val : ZMod q) * pStar) : ℕ) : ℝ) <
          ((a i₂ ((k₂.val : ZMod q) * pStar) : ℕ) : ℝ) + 1 :=
        (div_lt_div_iff_of_pos_right hd_pos).mp hlt_real
      have hlt_nat : (a i₁ ((k₁.val : ZMod q) * pStar) : ℕ) <
          (a i₂ ((k₂.val : ZMod q) * pStar) : ℕ) + 1 := by exact_mod_cast hlt_num
      exact Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp hlt_nat)
    -- (2) Strict jump `a_{-(p+1)p*}^{(n-1)} < a_{-pp*}^{(0)}` via `periodicTupleReal_mul_cast`
    have hjump_out : a ⟨n - 1, by omega⟩ (-(((p : ZMod q) + 1) * pStar)) <
        a ⟨0, hn⟩ (-((p : ZMod q) * pStar)) := by
      let k₁ : Fin q := ⟨q - p - 1, by omega⟩
      let k₂ : Fin q := ⟨q - p, by omega⟩
      let i_last : Fin n := ⟨n - 1, by omega⟩
      let i_first : Fin n := ⟨0, hn⟩
      have hidx_lt : k₁.val * n + i_last.val < k₂.val * n + i_first.val := by
        dsimp only [k₁, k₂, i_last, i_first]
        have hstep_n : (q - p - 1) * n + n = (q - p) * n := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        omega
      have hs_lt_u : unitCircleRep
            (periodicTuple d q (fun r ↦ a i_last (r + (k₁.val : ZMod q) * pStar))) <
          unitCircleRep
            (periodicTuple d q (fun r ↦ a i_first (r + (k₂.val : ZMod q) * pStar))) := by
        rw [← hsorted_eq k₁ i_last, ← hsorted_eq k₂ i_first]
        exact unitCircleRep_circleFinsetSorted_strictMono A (Fin.mk_lt_mk.mpr hidx_lt)
      have hk1_eq : (k₁.val : ZMod q) * pStar = -(((p : ZMod q) + 1) * pStar) :=
        zmod_sub_sub_one_natCast_mul_inv hpq_lt
      have hk2_eq : (k₂.val : ZMod q) * pStar = -((p : ZMod q) * pStar) :=
        zmod_sub_natCast_mul_inv hpq_lt.le
      have hmax_gt_min : unitCircleRep
            (periodicTuple d q (fun r ↦ a i_first (r + ((k₂.val : ZMod q) * pStar + 1)))) <
          unitCircleRep
            (periodicTuple d q (fun r ↦ a i_last (r + ((k₁.val : ZMod q) * pStar + 1)))) := by
        have hmin_eq : (fun r ↦ a i_first (r + ((k₂.val : ZMod q) * pStar + 1))) =
            (fun r ↦ a i_first (r + ((⟨0, by omega⟩ : Fin q).val : ZMod q) * pStar)) := by
          funext r
          congr 1
          rw [hk2_eq, zmod_neg_p_mul_inv_add_one hpq]
          simp
        have hmax_eq : (fun r ↦ a i_last (r + ((k₁.val : ZMod q) * pStar + 1))) =
            (fun r ↦ a i_last (r + ((⟨q - 1, by omega⟩ : Fin q).val : ZMod q) * pStar)) := by
          funext r
          congr 1
          rw [hk1_eq, zmod_neg_p_add_one_mul_inv_add_one hpq]
        rw [hmin_eq, hmax_eq, ← hsorted_eq ⟨0, by omega⟩ i_first,
          ← hsorted_eq ⟨q - 1, by omega⟩ i_last]
        refine unitCircleRep_circleFinsetSorted_strictMono A (Fin.mk_lt_mk.mpr ?_)
        dsimp only [i_first, i_last]
        have : 1 ≤ (q - 1) * n := Nat.mul_pos (by omega) hn
        omega
      rw [unitCircleRep_periodicTuple hd (exists_digit_lt_shift (ha_lt i_last) _),
        unitCircleRep_periodicTuple hd (exists_digit_lt_shift (ha_lt i_first) _)] at hs_lt_u
      rw [unitCircleRep_periodicTuple hd (exists_digit_lt_shift (ha_lt i_first) _),
        unitCircleRep_periodicTuple hd (exists_digit_lt_shift (ha_lt i_last) _)] at hmax_gt_min
      have hmul1 := periodicTupleReal_mul_cast hd
        (fun r ↦ a i_last (r + (k₁.val : ZMod q) * pStar))
      have hmul2 := periodicTupleReal_mul_cast hd
        (fun r ↦ a i_first (r + (k₂.val : ZMod q) * pStar))
      have hmul_lt : (d : ℝ) * periodicTupleReal d q
            (fun r ↦ a i_last (r + (k₁.val : ZMod q) * pStar)) <
          (d : ℝ) * periodicTupleReal d q
            (fun r ↦ a i_first (r + (k₂.val : ZMod q) * pStar)) :=
        mul_lt_mul_of_pos_left hs_lt_u hd_pos
      rw [hmul1, hmul2] at hmul_lt
      have hshift_last : (fun i ↦ a i_last (i + 1 + (k₁.val : ZMod q) * pStar)) =
          (fun r ↦ a i_last (r + ((k₁.val : ZMod q) * pStar + 1))) :=
        funext fun r ↦ by congr 1; ring
      have hshift_first : (fun i ↦ a i_first (i + 1 + (k₂.val : ZMod q) * pStar)) =
          (fun r ↦ a i_first (r + ((k₂.val : ZMod q) * pStar + 1))) :=
        funext fun r ↦ by congr 1; ring
      rw [zero_add, zero_add, hshift_last, hshift_first] at hmul_lt
      have hlt_real : ((a i_last ((k₁.val : ZMod q) * pStar) : ℕ) : ℝ) <
          ((a i_first ((k₂.val : ZMod q) * pStar) : ℕ) : ℝ) := by linarith
      have hlt_nat : (a i_last ((k₁.val : ZMod q) * pStar) : ℕ) <
          (a i_first ((k₂.val : ZMod q) * pStar) : ℕ) := by exact_mod_cast hlt_real
      simpa only [hk1_eq, hk2_eq] using Fin.lt_def.mpr hlt_nat
    exact ⟨hmono_out, hjump_out⟩
  · rintro ⟨hmono_seq, hjump⟩
    have hinj : Function.Injective a := fun i j hij ↦ by
      by_contra hne
      exact hdist hne (by rw [hij])
    obtain ⟨-, -, -, hleast, hrot⟩ :=
      theorem_3_1_converse_core hd hp hpq_lt hpq hn a hinj hmono_seq hjump
    exact ⟨hleast, hrot⟩

/-- Corollary 3.1 (`\label{cor}`, Eq. `\label{ss}`): for a base-$d$ periodic $q$-tuple
`a : ZMod q → Fin d` (`2 ≤ d`, `1 ≤ p < q`, `Nat.Coprime p q`), `t = periodicTuple d q a` is the
least element of a `σ_d`-rotational orbit of rotation number `p / q` in lowest terms if and only
if `k ↦ a (k * p*)` is nondecreasing on `Fin q` with `a (-(p + 1) * p*) < a (-p * p*)`. -/
theorem corollary_3_1_single_orbit_iff {d p q : ℕ}
    (hd : 2 ≤ d) (hp : 1 ≤ p) (hpq_lt : p < q) (hpq : Nat.Coprime p q)
    (a : ZMod q → Fin d) :
    (IsRotationalOrbitWith d p q (circleMulOrbitFinset d q (periodicTuple d q a)) ∧
      ∀ x ∈ circleMulOrbitFinset d q (periodicTuple d q a),
        unitCircleRep (periodicTuple d q a) ≤ unitCircleRep x) ↔
      (Monotone (fun k : Fin q ↦ a ((k.val : ZMod q) * (p : ZMod q)⁻¹)) ∧
        a (-(((p : ZMod q) + 1) * (p : ZMod q)⁻¹)) < a (-((p : ZMod q) * (p : ZMod q)⁻¹))) := by
  have hne_q : NeZero q := ⟨by omega⟩
  let a₁ : Fin 1 → ZMod q → Fin d := fun _ ↦ a
  have hbiUnion : (Finset.univ.biUnion fun i : Fin 1 ↦
      circleMulOrbitFinset d q (periodicTuple d q (a₁ i))) =
      circleMulOrbitFinset d q (periodicTuple d q a) := by
    ext x; simp [a₁]
  have hmono_iff : Monotone (interlacedTupleSeq d p q 1 a₁) ↔
      Monotone (fun k : Fin q ↦ a ((k.val : ZMod q) * (p : ZMod q)⁻¹)) := by
    constructor
    · intro hm k₁ k₂ hk
      have hstep := hm (show (⟨k₁.val * 1 + (0 : Fin 1).val,
          block_row_lt_mul k₁ (0 : Fin 1)⟩ : Fin (1 * q)) ≤
        ⟨k₂.val * 1 + (0 : Fin 1).val, block_row_lt_mul k₂ (0 : Fin 1)⟩ from
          Fin.mk_le_mk.mpr (by simpa only [mul_one, Fin.val_zero, add_zero] using
            Fin.le_iff_val_le_val.mp hk))
      simpa only [interlacedTupleSeq_mk, a₁] using hstep
    · intro hm m₁ m₂ hle
      let k₁ : Fin q := ⟨m₁.val, by simpa only [one_mul] using m₁.isLt⟩
      let k₂ : Fin q := ⟨m₂.val, by simpa only [one_mul] using m₂.isLt⟩
      have h1 : (⟨k₁.val * 1 + (0 : Fin 1).val, block_row_lt_mul k₁ 0⟩ : Fin (1 * q)) = m₁ :=
        Fin.ext (by simp [k₁])
      have h2 : (⟨k₂.val * 1 + (0 : Fin 1).val, block_row_lt_mul k₂ 0⟩ : Fin (1 * q)) = m₂ :=
        Fin.ext (by simp [k₂])
      rw [← h1, ← h2, interlacedTupleSeq_mk, interlacedTupleSeq_mk]
      exact hm (Fin.mk_le_mk.mpr hle)
  constructor
  · rintro ⟨horb, hleast⟩
    have hrot_1 : IsRotationalWith d (1 * p) (1 * q)
        (Finset.univ.biUnion fun i : Fin 1 ↦
          circleMulOrbitFinset d q (periodicTuple d q (a₁ i))) := by
      simpa only [one_mul, hbiUnion] using ((isRotationalOrbitWith_iff).mp horb).1
    have hcard_1 : ∀ i : Fin 1,
        (circleMulOrbitFinset d q (periodicTuple d q (a₁ i))).card = q := fun i ↦ by
      simpa only [a₁] using ((isRotationalOrbitWith_iff).mp horb).1.card_eq
    have hmono_1 : StrictMono (fun i : Fin 1 ↦ unitCircleRep (periodicTuple d q (a₁ i))) :=
      fun i j h ↦ absurd h (by omega)
    have hdist_1 : Pairwise fun i j : Fin 1 ↦
        circleMulOrbitFinset d q (periodicTuple d q (a₁ i)) ≠
          circleMulOrbitFinset d q (periodicTuple d q (a₁ j)) :=
      fun i j h ↦ absurd (Subsingleton.elim i j) h
    have hres := (theorem_3_1_interlaced_orbits_iff hd hp hpq_lt hpq le_rfl a₁
      hcard_1 hmono_1 hdist_1).mp ⟨fun _ ↦ hleast, hrot_1⟩
    exact ⟨hmono_iff.mp hres.1, hres.2⟩
  · rintro ⟨hmono, hjump⟩
    have hinj_1 : Function.Injective a₁ := fun i j _ ↦ Subsingleton.elim i j
    obtain ⟨-, -, -, hleast, hrot⟩ := theorem_3_1_converse_core hd hp hpq_lt hpq le_rfl a₁
      hinj_1 (hmono_iff.mpr hmono) hjump
    rw [one_mul, one_mul, hbiUnion] at hrot
    refine ⟨(isRotationalOrbitWith_iff_coprime).mpr ⟨hrot, hpq⟩, hleast 0⟩

end Theorem31

end Papers.arxiv_2207_03594
