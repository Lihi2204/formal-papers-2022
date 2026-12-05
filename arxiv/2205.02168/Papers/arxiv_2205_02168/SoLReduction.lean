module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Separations in Proof
   Complexity and TFNP", arXiv:2205.02168, https://arxiv.org/abs/2205.02168, DOI:
   https://doi.org/10.1145/3663758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Monad
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.GridCNFs
public import Papers.arxiv_2205_02168.NullstellensatzDesign
public import Papers.arxiv_2205_02168.PHPDesign

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Explicit `SoL` CNF and Characteristic-Independent `F`-NS Lower Bound

This module provides shared Nullstellensatz substitution helpers (`Clause.toBoolPoly_append`,
`totalDegree_bind₁_le`, `nsDesign_orthog_bit_filter`, `nsDesign_orthog_all_false`), defines the
explicit `O(log n)`-width CNF contradiction `solCNF n` for `SoL_n`, and proves the
characteristic-independent `Ω(√n)` `R`-Nullstellensatz degree lower bound `solCNF_not_ns_refutable`
by pulling back the `fPHP_{n-1}^n` design of `PHPDesign` (`main.tex:815`).
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL

public section

/-! ## Common substitution and `blockNeClause` polynomial helpers -/

public theorem Clause.toBoolPoly_append {V R : Type*} [CommRing R] (c₁ c₂ : Clause V) :
    (c₁ ++ c₂).toBoolPoly R = c₁.toBoolPoly R * c₂.toBoolPoly R := by
  induction c₁ with
  | nil => simp
  | cons l cs ih => simp [Clause.toBoolPoly_cons, ih, mul_assoc]

/-- Total degree of a finite sum of polynomials is bounded by the `Finset.sup` of total degrees. -/
public theorem totalDegree_sum_le {V R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial V R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i => (f i).totalDegree) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le_max le_rfl ih)

/-- Total degree of a finite product of polynomials is bounded by the sum of total degrees. -/
public theorem totalDegree_prod_le {V R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial V R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

/-- Degree bound under polynomial substitution `MvPolynomial.bind₁ f`. -/
public theorem totalDegree_bind₁_le {V W R : Type*} [CommSemiring R]
    (f : V → MvPolynomial W R) {c : ℕ} (hf : ∀ v, (f v).totalDegree ≤ c)
    (p : MvPolynomial V R) :
    (MvPolynomial.bind₁ f p).totalDegree ≤ c * p.totalDegree := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  refine le_trans (totalDegree_sum_le _ _) ?_
  rw [Finset.sup_le_iff]
  intro m hm
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, Finsupp.prod, map_prod]
  have h1 := MvPolynomial.totalDegree_mul
    (MvPolynomial.C (p.coeff m) : MvPolynomial W R)
    (∏ v ∈ m.support, MvPolynomial.bind₁ f (MvPolynomial.X v ^ m v))
  have hC : (MvPolynomial.C (p.coeff m) : MvPolynomial W R).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  have hprod :
      (∏ v ∈ m.support, MvPolynomial.bind₁ f (MvPolynomial.X v ^ m v)).totalDegree ≤
      ∑ v ∈ m.support, (MvPolynomial.bind₁ f (MvPolynomial.X v ^ m v)).totalDegree :=
    totalDegree_prod_le _ _
  have hterm : ∀ v ∈ m.support,
      (MvPolynomial.bind₁ f (MvPolynomial.X v ^ m v)).totalDegree ≤ c * m v := by
    intro v _
    rw [map_pow, MvPolynomial.bind₁_X_right]
    exact le_trans (MvPolynomial.totalDegree_pow _ _)
      (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (m v) (hf v))
  have hsum : (∑ v ∈ m.support, c * m v) = c * m.sum (fun _ e => e) := by
    rw [Finsupp.sum, ← Finset.mul_sum]
  have hmle : m.sum (fun _ e => e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hm
  have h2 : (∑ v ∈ m.support, (MvPolynomial.bind₁ f (MvPolynomial.X v ^ m v)).totalDegree) ≤
      c * p.totalDegree := by
    calc _ ≤ ∑ v ∈ m.support, c * m v := Finset.sum_le_sum hterm
      _ = c * m.sum (fun _ e => e) := hsum
      _ ≤ c * p.totalDegree := Nat.mul_le_mul_left c hmle
  omega

/-- Product formula for `blockNeClause` as a polynomial. -/
public theorem toBoolPoly_blockNeClause {V R : Type*} [CommRing R] {k : ℕ}
    (var : Fin k → V) (val : ℕ) :
    (blockNeClause var val).toBoolPoly R =
      ((List.finRange k).map fun t =>
        if bitOfNat k val t then MvPolynomial.X (var t) else 1 - MvPolynomial.X (var t)).prod := by
  simp only [blockNeClause_eq_map]
  suffices ∀ (ls : List (Fin k)),
      Clause.toBoolPoly R (ls.map fun t => (var t, !(bitOfNat k val t))) =
      (ls.map fun t =>
        if bitOfNat k val t then MvPolynomial.X (var t) else 1 - MvPolynomial.X (var t)).prod from
    this (List.finRange k)
  intro ls
  induction ls with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, Clause.toBoolPoly_cons, List.prod_cons, ih]
    congr 1
    cases hb : bitOfNat k val t <;> simp [Literal.truthPoly]

/-- General bit-filtering lemma for a family of mutually orthogonal idempotents `e : ι → P`
modulo an `NSDesign φ (D + 1)`: if `∑_{a ∈ A} e a` is a partial sum of idempotents with `deg ≤ d₀`
and `g t = ∑_{a ∈ S, bit_t(val a)} e a`, then multiplying by `∏_{t ∈ ts} (if bit_t(w) then g t else
1 - g t)` filters `A` down to `{a ∈ A : ∀ t ∈ ts, bit_t(val a) = bit_t(w)}` modulo `φ`. -/
public theorem nsDesign_orthog_bit_filter {W R ι : Type*} [CommRing R]
    {F : List (MvPolynomial W R)} {D : ℕ} (φ : NSDesign F (D + 1))
    {S : Finset ι} {e : ι → MvPolynomial W R} {d₀ : ℕ}
    (hdeg_e : ∀ a ∈ S, (e a).totalDegree ≤ d₀)
    (hidem : ∀ a ∈ S, ∀ m : MvPolynomial W R,
      m.totalDegree + d₀ + d₀ ≤ D → φ.lin (m * (e a * e a - e a)) = 0)
    (horth : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ m : MvPolynomial W R,
      m.totalDegree + d₀ + d₀ ≤ D → φ.lin (m * (e a * e b)) = 0)
    {k : ℕ} (val : ι → ℕ) (w : ℕ) (ts : List (Fin k))
    (A : Finset ι) (hAS : A ⊆ S) (m : MvPolynomial W R)
    (hdeg : m.totalDegree + ts.length * d₀ + d₀ + d₀ ≤ D) :
    let g : Fin k → MvPolynomial W R :=
      fun t => ∑ a ∈ S.filter (fun a => bitOfNat k (val a) t), e a
    let prod : MvPolynomial W R :=
      (ts.map fun t => if bitOfNat k w t then g t else 1 - g t).prod
    let A' : Finset ι := A.filter fun a => ∀ t ∈ ts, bitOfNat k (val a) t = bitOfNat k w t
    φ.lin (m * ((∑ a ∈ A, e a) * prod - ∑ a ∈ A', e a)) = 0 := by
  classical
  induction ts generalizing A m with
  | nil =>
    intro g prod A'
    have hA' : A' = A := by ext a; simp [A']
    simp [prod, hA']
  | cons t ts ih =>
    intro g prod A'
    have hdeg_g : (g t).totalDegree ≤ d₀ := by
      refine le_trans (totalDegree_sum_le _ _) ?_
      rw [Finset.sup_le_iff]
      intro a ha
      exact hdeg_e a (Finset.mem_filter.mp ha).1
    let lit : MvPolynomial W R := if bitOfNat k w t then g t else 1 - g t
    have hdeg_lit : lit.totalDegree ≤ d₀ := by
      dsimp only [lit]
      split_ifs
      · exact hdeg_g
      · refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
        simp only [MvPolynomial.totalDegree_one]
        exact max_le (Nat.zero_le _) hdeg_g
    let A₁ : Finset ι := A.filter fun a => bitOfNat k (val a) t = bitOfNat k w t
    have hA₁S : A₁ ⊆ S := Finset.Subset.trans (Finset.filter_subset _ _) hAS
    have hA'eq : A' = A₁.filter (fun a => ∀ t' ∈ ts, bitOfNat k (val a) t' = bitOfNat k w t') := by
      ext a
      simp [A', A₁, and_assoc]
    let prodTail : MvPolynomial W R :=
      (ts.map fun t' => if bitOfNat k w t' then g t' else 1 - g t').prod
    have hdeg_tail : prodTail.totalDegree ≤ ts.length * d₀ := by
      dsimp only [prodTail]
      clear ih hdeg hA'eq
      induction ts with
      | nil => simp
      | cons t' ts' iht =>
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        have hgt' : (g t').totalDegree ≤ d₀ := by
          refine le_trans (totalDegree_sum_le _ _) ?_
          rw [Finset.sup_le_iff]
          intro a ha
          exact hdeg_e a (Finset.mem_filter.mp ha).1
        have hlt' : (if bitOfNat k w t' then g t' else 1 - g t').totalDegree ≤ d₀ := by
          split_ifs
          · exact hgt'
          · refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
            simp only [MvPolynomial.totalDegree_one]
            exact max_le (Nat.zero_le _) hgt'
        have hmul := MvPolynomial.totalDegree_mul
          (if bitOfNat k w t' then g t' else 1 - g t')
          ((ts'.map fun t'' => if bitOfNat k w t'' then g t'' else 1 - g t'').prod)
        have : (ts'.length + 1) * d₀ = ts'.length * d₀ + d₀ := Nat.succ_mul _ _
        omega
    -- Step 1: (∑_{a ∈ A} e a) * lit ≡ ∑_{a ∈ A₁} e a under φ.lin (m * prodTail * ·)
    have hstep1 :
        φ.lin ((m * prodTail) * ((∑ a ∈ A, e a) * lit - ∑ a ∈ A₁, e a)) = 0 := by
      have hm_deg : (m * prodTail).totalDegree + d₀ + d₀ ≤ D := by
        have := MvPolynomial.totalDegree_mul m prodTail
        simp only [List.length_cons] at hdeg
        have : (ts.length + 1) * d₀ = ts.length * d₀ + d₀ := Nat.succ_mul _ _
        omega
      have hmul_g :
          φ.lin ((m * prodTail) *
            ((∑ a ∈ A, e a) * g t - ∑ a ∈ A.filter (fun a => bitOfNat k (val a) t = true), e a)) =
          0 := by
        have heq : (∑ a ∈ A, e a) * g t -
              ∑ a ∈ A.filter (fun a => bitOfNat k (val a) t = true), e a =
            ∑ a ∈ A, (∑ b ∈ S.filter (fun b => bitOfNat k (val b) t),
              if b = a then e a * e a - e a else e a * e b) := by
          dsimp only [g]
          rw [Finset.sum_mul]
          have hfilt_sum :
              (∑ a ∈ A.filter (fun a => bitOfNat k (val a) t = true), e a) =
              ∑ a ∈ A, ∑ b ∈ S.filter (fun b => bitOfNat k (val b) t),
                if b = a then e a else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun a ha => ?_
            by_cases hb : bitOfNat k (val a) t = true
            · rw [ite_eq_left_iff.mpr (fun h => (h hb).elim)]
              symm
              rw [Finset.sum_eq_single a]
              · simp
              · intro b _ hba; simp [hba]
              · intro hnot
                exact absurd (Finset.mem_filter.mpr ⟨hAS ha, hb⟩) hnot
            · rw [ite_eq_right_iff.mpr (fun h => (hb h).elim)]
              symm
              refine Finset.sum_eq_zero fun b hbS => ?_
              have hne : b ≠ a := fun h => hb (h ▸ (Finset.mem_filter.mp hbS).2)
              simp [hne]
          rw [hfilt_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs with hba
          · subst hba; rfl
          · simp
        rw [heq, Finset.mul_sum, map_sum]
        refine Finset.sum_eq_zero fun a ha => ?_
        rw [Finset.mul_sum, map_sum]
        refine Finset.sum_eq_zero fun b hb => ?_
        split_ifs with hba
        · exact hidem a (hAS ha) (m * prodTail) hm_deg
        · exact horth a (hAS ha) b (Finset.mem_filter.mp hb).1 (Ne.symm hba) (m * prodTail) hm_deg
      dsimp only [lit]
      cases hbw : bitOfNat k w t with
      | true =>
        simpa [A₁, hbw] using hmul_g
      | false =>
        have hcomp :
            (∑ a ∈ A, e a) * (1 - g t) - ∑ a ∈ A₁, e a =
            -((∑ a ∈ A, e a) * g t -
              ∑ a ∈ A.filter (fun a => bitOfNat k (val a) t = true), e a) := by
          have hpart :
              (∑ a ∈ A.filter (fun a => bitOfNat k (val a) t = true), e a) +
              (∑ a ∈ A₁, e a) = ∑ a ∈ A, e a := by
            have hA1' : A₁ = A.filter (fun a => ¬ (bitOfNat k (val a) t = true)) := by
              ext a; simp [A₁, hbw]
            rw [hA1']
            exact Finset.sum_filter_add_sum_filter_not A (fun a => bitOfNat k (val a) t = true) e
          have : (∑ a ∈ A, e a) - ∑ a ∈ A₁, e a =
              ∑ a ∈ A.filter (fun a => bitOfNat k (val a) t = true), e a :=
            sub_eq_of_eq_add hpart.symm
          calc (∑ a ∈ A, e a) * (1 - g t) - ∑ a ∈ A₁, e a
              = ((∑ a ∈ A, e a) - ∑ a ∈ A₁, e a) - (∑ a ∈ A, e a) * g t := by ring
            _ = (∑ a ∈ A.filter (fun a => bitOfNat k (val a) t = true), e a) -
                (∑ a ∈ A, e a) * g t := by rw [this]
            _ = -((∑ a ∈ A, e a) * g t -
                ∑ a ∈ A.filter (fun a => bitOfNat k (val a) t = true), e a) := by ring
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hcomp, mul_neg, map_neg, hmul_g, neg_zero]
    -- Step 2: apply IH to A₁ with multiplier m
    have hstep2 := ih A₁ hA₁S m (by
      simp only [List.length_cons] at hdeg
      have : (ts.length + 1) * d₀ = ts.length * d₀ + d₀ := Nat.succ_mul _ _
      omega)
    have hprod_eq : prod = lit * prodTail := rfl
    have hdecomp :
        m * ((∑ a ∈ A, e a) * prod - ∑ a ∈ A', e a) =
        (m * prodTail) * ((∑ a ∈ A, e a) * lit - ∑ a ∈ A₁, e a) +
        m * ((∑ a ∈ A₁, e a) * prodTail - ∑ a ∈ A', e a) := by
      rw [hprod_eq]
      ring
    rw [hdecomp, map_add, hstep1, zero_add]
    simpa [← hA'eq] using hstep2

/-- `1 - ∑_{a ∈ S} e a` annihilated by `g t` when `bit_t(w) = false` across a list `ts`:
`∏_{t ∈ ts} (1 - g t) ≡ 1 - ∑_{a ∈ S, ∃ t ∈ ts, bit_t(val a)} e a`. -/
public theorem nsDesign_orthog_all_false {W R ι : Type*} [CommRing R]
    {F : List (MvPolynomial W R)} {D : ℕ} (φ : NSDesign F (D + 1))
    {S : Finset ι} {e : ι → MvPolynomial W R} {d₀ : ℕ}
    (hdeg_e : ∀ a ∈ S, (e a).totalDegree ≤ d₀)
    (hidem : ∀ a ∈ S, ∀ m : MvPolynomial W R,
      m.totalDegree + d₀ + d₀ ≤ D → φ.lin (m * (e a * e a - e a)) = 0)
    (horth : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ m : MvPolynomial W R,
      m.totalDegree + d₀ + d₀ ≤ D → φ.lin (m * (e a * e b)) = 0)
    {k : ℕ} (val : ι → ℕ) (ts : List (Fin k)) (m : MvPolynomial W R)
    (hdeg : m.totalDegree + ts.length * d₀ + d₀ + d₀ ≤ D) :
    let g : Fin k → MvPolynomial W R :=
      fun t => ∑ a ∈ S.filter (fun a => bitOfNat k (val a) t), e a
    let prod : MvPolynomial W R := (ts.map fun t => 1 - g t).prod
    let hit : Finset ι := S.filter fun a => ∃ t ∈ ts, bitOfNat k (val a) t = true
    φ.lin (m * (prod - (1 - ∑ a ∈ hit, e a))) = 0 := by
  classical
  induction ts generalizing m with
  | nil =>
    intro g prod hit
    have hhit : hit = ∅ := by ext a; simp [hit]
    simp [prod, hhit]
  | cons t ts ih =>
    intro g prod hit
    let hitTail : Finset ι := S.filter fun a => ∃ t' ∈ ts, bitOfNat k (val a) t' = true
    let prodTail : MvPolynomial W R := (ts.map fun t' => 1 - g t').prod
    have hdeg_g : (g t).totalDegree ≤ d₀ := by
      refine le_trans (totalDegree_sum_le _ _) ?_
      rw [Finset.sup_le_iff]
      intro a ha
      exact hdeg_e a (Finset.mem_filter.mp ha).1
    have hdeg_lit : (1 - g t).totalDegree ≤ d₀ := by
      refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
      simp only [MvPolynomial.totalDegree_one]
      exact max_le (Nat.zero_le _) hdeg_g
    have h1 := ih (m * (1 - g t)) (by
      have := MvPolynomial.totalDegree_mul m (1 - g t)
      simp only [List.length_cons] at hdeg
      have : (ts.length + 1) * d₀ = ts.length * d₀ + d₀ := Nat.succ_mul _ _
      omega)
    -- Now reduce (1 - g t) * (1 - ∑_{a ∈ hitTail} e a) - (1 - ∑_{a ∈ hit} e a)
    -- = (∑_{a ∈ hitTail} e a) * g t - ∑_{a ∈ hitTail ∩ S_t} e a !
    have hstep2 :
        φ.lin (m * ((1 - g t) * (1 - ∑ a ∈ hitTail, e a) - (1 - ∑ a ∈ hit, e a))) = 0 := by
      have hset :
          (∑ a ∈ hit, e a) + (∑ a ∈ hitTail.filter (fun a => bitOfNat k (val a) t = true), e a) =
          (∑ a ∈ hitTail, e a) + g t := by
        dsimp only [g]
        have hu : hit = hitTail ∪ S.filter (fun a => bitOfNat k (val a) t = true) := by
          ext a
          simp only [hit, hitTail, Finset.mem_union, Finset.mem_filter, List.mem_cons]
          constructor
          · rintro ⟨haS, ⟨t', rfl | ht', hb⟩⟩
            · exact Or.inr ⟨haS, hb⟩
            · exact Or.inl ⟨haS, ⟨t', ht', hb⟩⟩
          · rintro (⟨haS, ⟨t', ht', hb⟩⟩ | ⟨haS, hb⟩)
            · exact ⟨haS, ⟨t', Or.inr ht', hb⟩⟩
            · exact ⟨haS, ⟨t, Or.inl rfl, hb⟩⟩
        have hi : hitTail.filter (fun a => bitOfNat k (val a) t = true) =
            hitTail ∩ S.filter (fun a => bitOfNat k (val a) t = true) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_inter, hitTail]
          tauto
        rw [hu, hi]
        exact Finset.sum_union_inter
      have halg :
          (1 - g t) * (1 - ∑ a ∈ hitTail, e a) - (1 - ∑ a ∈ hit, e a) =
          (∑ a ∈ hitTail, e a) * g t -
            ∑ a ∈ hitTail.filter (fun a => bitOfNat k (val a) t = true), e a := by
        have hsub : (∑ a ∈ hit, e a) - (∑ a ∈ hitTail, e a) - g t =
            -(∑ a ∈ hitTail.filter (fun a => bitOfNat k (val a) t = true), e a) := by
          have := eq_sub_of_add_eq hset
          rw [this]; ring
        calc (1 - g t) * (1 - ∑ a ∈ hitTail, e a) - (1 - ∑ a ∈ hit, e a)
            = (∑ a ∈ hitTail, e a) * g t + ((∑ a ∈ hit, e a) - (∑ a ∈ hitTail, e a) - g t) := by
                ring
          _ = (∑ a ∈ hitTail, e a) * g t -
                ∑ a ∈ hitTail.filter (fun a => bitOfNat k (val a) t = true), e a := by
                rw [hsub]; ring
      rw [halg]
      have hbf := nsDesign_orthog_bit_filter φ hdeg_e hidem horth val (2 ^ k - 1) [t] hitTail
        (Finset.filter_subset _ _) m
        (by
          simp only [List.length_cons, List.length_nil] at hdeg ⊢
          have : (ts.length + 1) * d₀ = ts.length * d₀ + d₀ := Nat.succ_mul _ _
          have : (0 + 1) * d₀ = d₀ := by simp
          omega)
      have hbt : bitOfNat k (2 ^ k - 1) t = true := by
        simp only [bitOfNat_apply]
        rw [Nat.testBit_two_pow_sub_one]
        exact decide_eq_true t.isLt
      simpa [hbt, mul_one] using hbf
    have hdecomp :
        m * (prod - (1 - ∑ a ∈ hit, e a)) =
        (m * (1 - g t)) * (prodTail - (1 - ∑ a ∈ hitTail, e a)) +
        m * ((1 - g t) * (1 - ∑ a ∈ hitTail, e a) - (1 - ∑ a ∈ hit, e a)) := by
      have hp : prod = (1 - g t) * prodTail := rfl
      rw [hp]
      ring
    rw [hdecomp, map_add, h1, hstep2, add_zero]

/-! ## Explicit CNF encoding `solCNF` and `Ω(√n)` `F`-NS lower bound -/

/-- Successor variable accessor for `LineVar n`. -/
@[expose] public def lineSuccVar {n : ℕ} (u : Fin n) : Fin (finBits n) → LineVar n :=
  fun t => (false, u, t)

public theorem lineSuccVar_apply {n : ℕ} (u : Fin n) (t : Fin (finBits n)) :
    lineSuccVar u t = (false, u, t) := rfl

/-- Predecessor variable accessor for `LineVar n`. -/
@[expose] public def linePredVar {n : ℕ} (u : Fin n) : Fin (finBits n) → LineVar n :=
  fun t => (true, u, t)

public theorem linePredVar_apply {n : ℕ} (u : Fin n) (t : Fin (finBits n)) :
    linePredVar u t = (true, u, t) := rfl

/-- Values `w < 2 ^ finBits n` that decode to `0` under `decodeFin n`. -/
@[expose] public def lineZeroVals (n : ℕ) : List ℕ :=
  0 :: (List.range (2 ^ finBits n)).filter (fun v => n ≤ v)

public theorem lineZeroVals_eq_cons (n : ℕ) :
    lineZeroVals n = 0 :: (List.range (2 ^ finBits n)).filter (fun v => n ≤ v) := rfl

/-- Values `w < 2 ^ finBits n` that decode to `u` under `decodeFin n`. -/
@[expose] public def lineEqVals (n : ℕ) (u : Fin n) : List ℕ :=
  if u.val = 0 then lineZeroVals n else [u.val]

public theorem lineEqVals_eq_ite (n : ℕ) (u : Fin n) :
    lineEqVals n u = if u.val = 0 then lineZeroVals n else [u.val] := rfl

/-- Values `w < 2 ^ finBits n` that decode to a value `≠ u` under `decodeFin n`. -/
@[expose] public def lineNeVals (n : ℕ) (u : Fin n) : List ℕ :=
  (List.range (2 ^ finBits n)).filter fun w =>
    if u.val = 0 then 0 < w ∧ w < n else w ≠ u.val

public theorem lineNeVals_eq_filter (n : ℕ) (u : Fin n) :
    lineNeVals n u = (List.range (2 ^ finBits n)).filter fun w =>
      if u.val = 0 then 0 < w ∧ w < n else w ≠ u.val := rfl

private theorem eval_blockNeClause_decodeFin_ne_zero {n : ℕ} [NeZero n]
    (var : Fin (finBits n) → LineVar n) (x : LineVar n → Bool) :
    (∀ w ∈ lineZeroVals n, (blockNeClause var w).eval x = true) ↔
      (decodeFin n (fun t => x (var t))).val ≠ 0 := by
  set b : Fin (finBits n) → Bool := fun t => x (var t)
  have hlt : decodeNat b < 2 ^ finBits n := decodeNat_lt b
  constructor
  · intro hall h0
    simp only [decodeFin_eq_dite] at h0
    split_ifs at h0 with hlt_n
    · have hzero : decodeNat b = 0 := h0
      have hcl := hall 0 (by simp [lineZeroVals])
      rw [eval_blockNeClause_iff] at hcl
      exact hcl ((decodeNat_eq_iff b (Nat.two_pow_pos _)).mp hzero)
    · have hw : decodeNat b ∈ lineZeroVals n := by
        refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_range.mpr hlt, ?_⟩)
        exact decide_eq_true (by omega)
      have hcl := hall (decodeNat b) hw
      rw [eval_blockNeClause_iff] at hcl
      exact hcl ((decodeNat_eq_iff b hlt).mp rfl)
  · intro hne0 w hw
    rw [eval_blockNeClause_iff]
    intro hbit
    have hwlt : w < 2 ^ finBits n := by
      simp only [lineZeroVals, List.mem_cons, List.mem_filter, List.mem_range] at hw
      rcases hw with rfl | ⟨h1, _⟩
      · exact Nat.two_pow_pos _
      · exact h1
    have hdec : decodeNat b = w := (decodeNat_eq_iff b hwlt).mpr hbit
    apply hne0
    simp only [decodeFin_eq_dite]
    rw [hdec]
    simp only [lineZeroVals, List.mem_cons, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hw
    rcases hw with rfl | ⟨_, hge⟩
    · split_ifs <;> rfl
    · have hnotlt : ¬ w < n := by omega
      simp [hnotlt]

private theorem eval_blockNeClause_decodeFin_eq_pos {n : ℕ} [NeZero n]
    (var : Fin (finBits n) → LineVar n) {v : Fin n} (hv : 0 < v.val) (x : LineVar n → Bool) :
    (blockNeClause var v.val).eval x = true ↔ decodeFin n (fun t => x (var t)) ≠ v := by
  set b : Fin (finBits n) → Bool := fun t => x (var t)
  have hvl : v.val < 2 ^ finBits n := lt_of_lt_of_le v.isLt (le_two_pow_finBits n)
  rw [eval_blockNeClause_iff, ne_eq, ne_eq]
  constructor
  · intro hne heq
    apply hne
    have hdec : decodeNat b = v.val := by
      simp only [decodeFin_eq_dite] at heq
      split_ifs at heq with hlt
      · exact congrArg Fin.val heq
      · have := congrArg Fin.val heq
        dsimp at this
        omega
    exact (decodeNat_eq_iff b hvl).mp hdec
  · intro hne hbit
    apply hne
    have hdec : decodeNat b = v.val := (decodeNat_eq_iff b hvl).mpr hbit
    simp only [decodeFin_eq_dite]
    rw [hdec]
    simp only [v.isLt, ↓reduceDIte]

private theorem exists_mem_lineEqVals_eval_false {n : ℕ} [NeZero n]
    (var : Fin (finBits n) → LineVar n) (u : Fin n) (x : LineVar n → Bool)
    (heq : decodeFin n (fun t => x (var t)) = u) :
    ∃ w ∈ lineEqVals n u, (blockNeClause var w).eval x = false := by
  set b : Fin (finBits n) → Bool := fun t => x (var t)
  have hlt : decodeNat b < 2 ^ finBits n := decodeNat_lt b
  unfold lineEqVals
  by_cases hu0 : u.val = 0
  · simp only [hu0, ↓reduceIte]
    refine ⟨decodeNat b, ?_, ?_⟩
    · simp only [decodeFin_eq_dite] at heq
      split_ifs at heq with hbn
      · have h0 : decodeNat b = 0 := by have := congrArg Fin.val heq; dsimp at this; omega
        rw [h0]; simp [lineZeroVals]
      · refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_range.mpr hlt, ?_⟩)
        exact decide_eq_true (by omega)
    · rw [← Bool.not_eq_true, eval_blockNeClause_iff, not_not]
      exact (decodeNat_eq_iff b hlt).mp rfl
  · simp only [hu0, ↓reduceIte]
    refine ⟨u.val, List.mem_singleton_self _, ?_⟩
    rw [← Bool.not_eq_true, eval_blockNeClause_decodeFin_eq_pos var (Nat.pos_of_ne_zero hu0),
      not_not]
    exact heq

private theorem eval_blockNeClause_lineNeVals_iff {n : ℕ} [NeZero n]
    (var : Fin (finBits n) → LineVar n) (u : Fin n) (x : LineVar n → Bool) :
    (∀ w ∈ lineNeVals n u, (blockNeClause var w).eval x = true) ↔
      decodeFin n (fun t => x (var t)) = u := by
  set b : Fin (finBits n) → Bool := fun t => x (var t)
  have hlt : decodeNat b < 2 ^ finBits n := decodeNat_lt b
  constructor
  · intro hall
    by_contra hne
    have hmem : decodeNat b ∈ lineNeVals n u := by
      unfold lineNeVals
      refine List.mem_filter.mpr ⟨List.mem_range.mpr hlt, ?_⟩
      by_cases hu0 : u.val = 0
      · simp only [hu0, ↓reduceIte, decide_eq_true_eq]
        simp only [decodeFin_eq_dite] at hne
        split_ifs at hne with hbn
        · refine ⟨?_, hbn⟩
          have : decodeNat b ≠ 0 := fun h0 => hne (Fin.ext (by dsimp; omega))
          omega
        · exact (hne (Fin.ext (by dsimp; omega))).elim
      · simp only [hu0, ↓reduceIte, decide_eq_true_eq]
        intro heq
        apply hne
        simp only [decodeFin_eq_dite]
        rw [heq]
        simp only [u.isLt, ↓reduceDIte]
    have hcl := hall (decodeNat b) hmem
    rw [eval_blockNeClause_iff] at hcl
    exact hcl ((decodeNat_eq_iff b hlt).mp rfl)
  · intro heq w hw
    rw [eval_blockNeClause_iff]
    intro hbit
    unfold lineNeVals at hw
    rw [List.mem_filter, List.mem_range] at hw
    have hdec : decodeNat b = w := (decodeNat_eq_iff b hw.1).mpr hbit
    simp only [decodeFin_eq_dite] at heq
    rw [hdec] at heq
    by_cases hu0 : u.val = 0
    · simp only [hu0, ↓reduceIte, decide_eq_true_eq] at hw
      simp only [hw.2.2, ↓reduceDIte] at heq
      have := congrArg Fin.val heq
      dsimp at this
      omega
    · simp only [hu0, ↓reduceIte, decide_eq_true_eq] at hw
      split_ifs at heq with hwn
      · exact hw.2 (congrArg Fin.val heq)
      · have := congrArg Fin.val heq
        dsimp at this
        exact hu0 this.symm

/-- Explicit `O(log n)`-width CNF encoding `solCNF n` of `SoL_n` (`main.tex:815`). -/
@[expose] public def solCNF (n : ℕ) [NeZero n] : CNF (LineVar n) :=
  let hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let z : Fin n := ⟨0, hn⟩
  let posNodes : List (Fin n) := (List.finRange n).filter (fun v => 0 < v.val)
  let srcNonZero : CNF (LineVar n) :=
    (lineZeroVals n).map fun w => blockNeClause (lineSuccVar z) w
  let srcMatch : CNF (LineVar n) :=
    posNodes.flatMap fun v =>
      (lineNeVals n z).map fun w =>
        blockNeClause (lineSuccVar z) v.val ++ blockNeClause (linePredVar v) w
  let sinkNonZero : CNF (LineVar n) :=
    posNodes.flatMap fun v =>
      (List.finRange n).flatMap fun u =>
        (lineEqVals n u).flatMap fun uRaw =>
          (lineZeroVals n).map fun w =>
            blockNeClause (lineSuccVar u) v.val ++
            blockNeClause (linePredVar v) uRaw ++
            blockNeClause (lineSuccVar v) w
  let sinkMatch : CNF (LineVar n) :=
    posNodes.flatMap fun v =>
      (List.finRange n).flatMap fun u =>
        (lineEqVals n u).flatMap fun uRaw =>
          posNodes.flatMap fun v' =>
            (lineNeVals n v).map fun w =>
              blockNeClause (lineSuccVar u) v.val ++
              blockNeClause (linePredVar v) uRaw ++
              blockNeClause (lineSuccVar v) v'.val ++
              blockNeClause (linePredVar v') w
  srcNonZero ++ srcMatch ++ sinkNonZero ++ sinkMatch

public theorem mem_solCNF_srcNonZero (n : ℕ) [NeZero n] {w : ℕ} (hw : w ∈ lineZeroVals n) :
    blockNeClause (lineSuccVar ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) w ∈ solCNF n := by
  unfold solCNF; simp only [List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl ⟨w, hw, rfl⟩))

public theorem mem_solCNF_srcMatch (n : ℕ) [NeZero n] {v : Fin n} (hv : 0 < v.val)
    {w : ℕ} (hw : w ∈ lineNeVals n ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) :
    blockNeClause (lineSuccVar ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) v.val ++
      blockNeClause (linePredVar v) w ∈ solCNF n := by
  unfold solCNF
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, decide_eq_true_eq, true_and]
  exact Or.inl (Or.inl (Or.inr ⟨v, hv, w, hw, rfl⟩))

public theorem mem_solCNF_sinkNonZero (n : ℕ) [NeZero n] {v u : Fin n} (hv : 0 < v.val)
    {uRaw w : ℕ} (hu : uRaw ∈ lineEqVals n u) (hw : w ∈ lineZeroVals n) :
    blockNeClause (lineSuccVar u) v.val ++ blockNeClause (linePredVar v) uRaw ++
      blockNeClause (lineSuccVar v) w ∈ solCNF n := by
  unfold solCNF
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, decide_eq_true_eq, true_and]
  exact Or.inl (Or.inr ⟨v, hv, u, uRaw, hu, w, hw, rfl⟩)

public theorem mem_solCNF_sinkMatch (n : ℕ) [NeZero n] {v u v' : Fin n} (hv : 0 < v.val)
    (hv' : 0 < v'.val) {uRaw w : ℕ} (hu : uRaw ∈ lineEqVals n u) (hw : w ∈ lineNeVals n v) :
    blockNeClause (lineSuccVar u) v.val ++ blockNeClause (linePredVar v) uRaw ++
      blockNeClause (lineSuccVar v) v'.val ++ blockNeClause (linePredVar v') w ∈ solCNF n := by
  unfold solCNF
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, decide_eq_true_eq, true_and]
  exact Or.inr ⟨v, hv, u, uRaw, hu, v', hv', w, hw, rfl⟩

public theorem solCNF_width_le (n : ℕ) [NeZero n] {c : Clause (LineVar n)}
    (hc : c ∈ solCNF n) :
    c.length ≤ 4 * finBits n := by
  unfold solCNF at hc
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and] at hc
  rcases hc with ((⟨w, _, rfl⟩ | ⟨v, _, w, _, rfl⟩) | ⟨v, _, u, uRaw, _, w, _, rfl⟩) |
      ⟨v, _, u, uRaw, _, v', _, w, _, rfl⟩ <;>
    simp [length_blockNeClause] <;> omega

/-- A Boolean input satisfies `solCNF n` iff it has no `SoL_n` solution. -/
public theorem eval_solCNF_eq_true_iff (n : ℕ) [NeZero n] (x : LineVar n → Bool) :
    (solCNF n).eval x = true ↔ ∀ v : Fin n, ¬ solRel x v := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let z : Fin n := ⟨0, hn⟩
  constructor
  · intro hsat v hsol
    rw [CNF.eval_eq_true_iff] at hsat
    rcases hsol with ⟨hv0, hnout⟩ | ⟨hvne, ⟨_, hsu⟩, hnout⟩
    · have hvz : v = z := Fin.ext hv0
      subst hvz
      apply hnout
      have hs0 : (lineSucc x z).val ≠ 0 := by
        change (decodeFin n (fun t => x (lineSuccVar z t))).val ≠ 0
        rw [← eval_blockNeClause_decodeFin_ne_zero (lineSuccVar z)]
        intro w hw
        apply hsat
        unfold solCNF
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨w, hw, rfl⟩)))
      refine ⟨hs0, ?_⟩
      change decodeFin n (fun t => x (linePredVar (lineSucc x z) t)) = z
      rw [← eval_blockNeClause_lineNeVals_iff (linePredVar (lineSucc x z)) z]
      intro w hw
      have hmem :
          blockNeClause (lineSuccVar z) (lineSucc x z).val ++
            blockNeClause (linePredVar (lineSucc x z)) w ∈ solCNF n := by
        unfold solCNF
        simp only [List.mem_append]
        refine Or.inl (Or.inl (Or.inr ?_))
        simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
          decide_eq_true_eq, true_and]
        exact ⟨lineSucc x z, Nat.pos_of_ne_zero hs0, w, hw, rfl⟩
      have hev := hsat _ hmem
      rw [Clause.eval_eq_true_iff] at hev
      rcases hev with ⟨l, hl, hxl⟩
      rcases List.mem_append.mp hl with hl | hl
      · have hne : (blockNeClause (lineSuccVar z) (lineSucc x z).val).eval x = true :=
          (Clause.eval_eq_true_iff x _).mpr ⟨l, hl, hxl⟩
        rw [eval_blockNeClause_decodeFin_eq_pos (lineSuccVar z) (Nat.pos_of_ne_zero hs0)] at hne
        exact (hne rfl).elim
      · exact (Clause.eval_eq_true_iff x _).mpr ⟨l, hl, hxl⟩
    · apply hnout
      let u := linePred x v
      have hvpos : 0 < v.val := Nat.pos_of_ne_zero hvne
      obtain ⟨uRaw, huRaw_mem, huRaw_false⟩ :=
        exists_mem_lineEqVals_eval_false (linePredVar v) u x rfl
      have hsu_false : (blockNeClause (lineSuccVar u) v.val).eval x = false := by
        rw [← Bool.not_eq_true, eval_blockNeClause_decodeFin_eq_pos (lineSuccVar u) hvpos, not_not]
        exact hsu
      have hsv0 : (lineSucc x v).val ≠ 0 := by
        change (decodeFin n (fun t => x (lineSuccVar v t))).val ≠ 0
        rw [← eval_blockNeClause_decodeFin_ne_zero (lineSuccVar v)]
        intro w hw
        have hmem :
            blockNeClause (lineSuccVar u) v.val ++
              blockNeClause (linePredVar v) uRaw ++
              blockNeClause (lineSuccVar v) w ∈ solCNF n := by
          unfold solCNF
          simp only [List.mem_append]
          refine Or.inl (Or.inr ?_)
          simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
            decide_eq_true_eq, true_and]
          exact ⟨v, hvpos, u, uRaw, huRaw_mem, w, hw, rfl⟩
        have hev := hsat _ hmem
        rw [Clause.eval_eq_true_iff] at hev
        rcases hev with ⟨l, hl, hxl⟩
        simp only [List.mem_append] at hl
        rcases hl with (hl | hl) | hl
        · have ht : (blockNeClause (lineSuccVar u) v.val).eval x = true :=
            (Clause.eval_eq_true_iff x _).mpr ⟨l, hl, hxl⟩
          rw [hsu_false] at ht; exact Bool.false_ne_true ht |>.elim
        · have ht : (blockNeClause (linePredVar v) uRaw).eval x = true :=
            (Clause.eval_eq_true_iff x _).mpr ⟨l, hl, hxl⟩
          rw [huRaw_false] at ht; exact Bool.false_ne_true ht |>.elim
        · exact (Clause.eval_eq_true_iff x _).mpr ⟨l, hl, hxl⟩
      refine ⟨hsv0, ?_⟩
      change decodeFin n (fun t => x (linePredVar (lineSucc x v) t)) = v
      rw [← eval_blockNeClause_lineNeVals_iff (linePredVar (lineSucc x v)) v]
      intro w hw
      have hmem :
          blockNeClause (lineSuccVar u) v.val ++
            blockNeClause (linePredVar v) uRaw ++
            blockNeClause (lineSuccVar v) (lineSucc x v).val ++
            blockNeClause (linePredVar (lineSucc x v)) w ∈ solCNF n := by
        unfold solCNF
        simp only [List.mem_append]
        refine Or.inr ?_
        simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
          decide_eq_true_eq, true_and]
        exact ⟨v, hvpos, u, uRaw, huRaw_mem, lineSucc x v, Nat.pos_of_ne_zero hsv0, w, hw, rfl⟩
      have hev := hsat _ hmem
      rw [Clause.eval_eq_true_iff] at hev
      rcases hev with ⟨l, hl, hxl⟩
      simp only [List.mem_append] at hl
      rcases hl with ((hl | hl) | hl) | hl
      · have ht : (blockNeClause (lineSuccVar u) v.val).eval x = true :=
          (Clause.eval_eq_true_iff x _).mpr ⟨l, hl, hxl⟩
        rw [hsu_false] at ht; exact Bool.false_ne_true ht |>.elim
      · have ht : (blockNeClause (linePredVar v) uRaw).eval x = true :=
          (Clause.eval_eq_true_iff x _).mpr ⟨l, hl, hxl⟩
        rw [huRaw_false] at ht; exact Bool.false_ne_true ht |>.elim
      · have ht : (blockNeClause (lineSuccVar v) (lineSucc x v).val).eval x = true :=
          (Clause.eval_eq_true_iff x _).mpr ⟨l, hl, hxl⟩
        rw [eval_blockNeClause_decodeFin_eq_pos (lineSuccVar v) (Nat.pos_of_ne_zero hsv0)] at ht
        exact (ht rfl).elim
      · exact (Clause.eval_eq_true_iff x _).mpr ⟨l, hl, hxl⟩
  · intro hno
    exfalso
    rcases exists_solRel x with ⟨v, hv⟩
    exact hno v hv

/-- Degree-1 polynomial substitution embedding `fPHP_{n-1}^n` into `solCNF n`. -/
public noncomputable def solSubstVar (R : Type*) [CommRing R] (n : ℕ) :
    LineVar n → MvPolynomial (Fin n × Fin (n - 1)) R
  | (false, u, t) =>
    ∑ h ∈ Finset.univ.filter (fun h : Fin (n - 1) => bitOfNat (finBits n) (h.val + 1) t),
      MvPolynomial.X (u, h)
  | (true, v, t) =>
    if hv : 0 < v.val then
      let h : Fin (n - 1) := ⟨v.val - 1, by omega⟩
      ∑ u ∈ Finset.univ.filter (fun u : Fin n => bitOfNat (finBits n) u.val t),
        MvPolynomial.X (u, h)
    else 0

private theorem totalDegree_solSubstVar_le (R : Type*) [CommRing R] (n : ℕ) (v : LineVar n) :
    (solSubstVar R n v).totalDegree ≤ 1 := by
  rcases v with ⟨isPred, u, t⟩
  cases isPred with
  | false =>
    dsimp only [solSubstVar]
    refine le_trans (totalDegree_sum_le _ _) ?_
    rw [Finset.sup_le_iff]
    intro h _
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
  | true =>
    dsimp only [solSubstVar]
    split_ifs
    · refine le_trans (totalDegree_sum_le _ _) ?_
      rw [Finset.sup_le_iff]
      intro a _
      exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
    · simp

/-- Pullback of `fphpDesign` to `solCNF n`: universal `(d + 1)`-design whenever
`d + 4 * finBits n + 2 ≤ D` and `triNum D ≤ n - 1` (`n ≥ 2`). -/
public noncomputable def solCNFDesign (R : Type*) [CommRing R] (n d D : ℕ) [NeZero n]
    (hD1 : 1 ≤ D) (hDtri : triNum D ≤ n - 1) (hdD : d + 4 * finBits n + 2 ≤ D) :
    NSDesign ((solCNF n).toBoolPolys R ++ Algebraic.boolAxioms (LineVar n) R) (d + 1) := by
  classical
  let φ : NSDesign (fphpPolys R n (n - 1)) (D + 1) := fphpDesign R n (n - 1) D hD1 hDtri
  let sub : MvPolynomial (LineVar n) R →ₐ[R] MvPolynomial (Fin n × Fin (n - 1)) R :=
    MvPolynomial.bind₁ (solSubstVar R n)
  have hsub_deg : ∀ p : MvPolynomial (LineVar n) R, (sub p).totalDegree ≤ p.totalDegree := by
    intro p
    simpa [one_mul] using totalDegree_bind₁_le (solSubstVar R n) (totalDegree_solSubstVar_le R n) p
  -- Helper lemmas showing fphp axioms vanish under φ.lin
  have hbool_zero : ∀ (v : Fin n × Fin (n - 1)) (m : MvPolynomial (Fin n × Fin (n - 1)) R),
      m.totalDegree + 2 ≤ D →
      φ.lin (m * (MvPolynomial.X v * MvPolynomial.X v - MvPolynomial.X v)) = 0 := by
    intro v m hm
    have hmem : Algebraic.boolAxiom (R := R) v ∈ fphpPolys R n (n - 1) := by
      simp only [fphpPolys_eq_append]
      simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Algebraic.boolAxiom_mem_boolAxioms v)))
    have hax : MvPolynomial.X v * MvPolynomial.X v - MvPolynomial.X v =
        Algebraic.boolAxiom (R := R) v := by simp [Algebraic.boolAxiom, sq]
    rw [hax]
    have hdeg_ax : (Algebraic.boolAxiom (R := R) v).totalDegree ≤ 2 := by
      unfold Algebraic.boolAxiom
      refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
      · rw [sq]
        have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.X v : MvPolynomial _ R)
          (MvPolynomial.X v)
        have hX : (MvPolynomial.X v : MvPolynomial (Fin n × Fin (n - 1)) R).totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
        omega
      · exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
    exact φ.map_mul_axiom _ hmem m (by omega)
  have hfunc_zero : ∀ (u : Fin n) {h₁ h₂ : Fin (n - 1)}, h₁ ≠ h₂ →
      ∀ m : MvPolynomial (Fin n × Fin (n - 1)) R, m.totalDegree + 2 ≤ D →
      φ.lin (m * (MvPolynomial.X (u, h₁) * MvPolynomial.X (u, h₂))) = 0 := by
    intro u h₁ h₂ hne m hm
    have hmem : MvPolynomial.X (u, h₁) * MvPolynomial.X (u, h₂) ∈ fphpPolys R n (n - 1) := by
      simp only [fphpPolys_eq_append]
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and]
      exact Or.inl (Or.inr ⟨u, h₁, h₂, decide_eq_true hne.symm, rfl⟩)
    have hdeg_ax : (MvPolynomial.X (u, h₁) * MvPolynomial.X (u, h₂) :
        MvPolynomial (Fin n × Fin (n - 1)) R).totalDegree ≤ 2 := by
      have h1 := MvPolynomial.totalDegree_mul
        (MvPolynomial.X (u, h₁) : MvPolynomial (Fin n × Fin (n - 1)) R) (MvPolynomial.X (u, h₂))
      have hX1 : (MvPolynomial.X (u, h₁) : MvPolynomial (Fin n × Fin (n - 1)) R).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
      have hX2 : (MvPolynomial.X (u, h₂) : MvPolynomial (Fin n × Fin (n - 1)) R).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
      omega
    exact φ.map_mul_axiom _ hmem m (by omega)
  have hinj_zero : ∀ (h : Fin (n - 1)) {u₁ u₂ : Fin n}, u₁ ≠ u₂ →
      ∀ m : MvPolynomial (Fin n × Fin (n - 1)) R, m.totalDegree + 2 ≤ D →
      φ.lin (m * (MvPolynomial.X (u₁, h) * MvPolynomial.X (u₂, h))) = 0 := by
    intro h u₁ u₂ hne m hm
    have hmem : MvPolynomial.X (u₁, h) * MvPolynomial.X (u₂, h) ∈ fphpPolys R n (n - 1) := by
      simp only [fphpPolys_eq_append]
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and]
      exact Or.inr ⟨h, u₁, u₂, decide_eq_true hne.symm, rfl⟩
    have hdeg_ax : (MvPolynomial.X (u₁, h) * MvPolynomial.X (u₂, h) :
        MvPolynomial (Fin n × Fin (n - 1)) R).totalDegree ≤ 2 := by
      have h1 := MvPolynomial.totalDegree_mul
        (MvPolynomial.X (u₁, h) : MvPolynomial (Fin n × Fin (n - 1)) R) (MvPolynomial.X (u₂, h))
      have hX1 : (MvPolynomial.X (u₁, h) : MvPolynomial (Fin n × Fin (n - 1)) R).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
      have hX2 : (MvPolynomial.X (u₂, h) : MvPolynomial (Fin n × Fin (n - 1)) R).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
      omega
    exact φ.map_mul_axiom _ hmem m (by omega)
  have hpig_zero : ∀ (u : Fin n) (m : MvPolynomial (Fin n × Fin (n - 1)) R),
      m.totalDegree + 1 ≤ D →
      φ.lin (m * (1 - ∑ h : Fin (n - 1), MvPolynomial.X (u, h))) = 0 := by
    intro u m hm
    have hmem : (1 - ∑ h : Fin (n - 1), MvPolynomial.X (u, h) :
        MvPolynomial (Fin n × Fin (n - 1)) R) ∈ fphpPolys R n (n - 1) := by
      simp only [fphpPolys_eq_append]
      simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
      exact Or.inl (Or.inl (Or.inr ⟨u, rfl⟩))
    have hdeg_ax : (1 - ∑ h : Fin (n - 1), MvPolynomial.X (u, h) :
        MvPolynomial (Fin n × Fin (n - 1)) R).totalDegree ≤ 1 := by
      refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) ?_)
      refine le_trans (totalDegree_sum_le _ _) ?_
      rw [Finset.sup_le_iff]
      intro h _
      exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
    exact φ.map_mul_axiom _ hmem m (by omega)
  -- Block reduction for s_u: sub (blockNeClause (lineSuccVar u) w) ≡ ∑_{h: h+1=w} X(u,h)
  have hsucc_block : ∀ (u : Fin n) (w : ℕ) (hw : w < 2 ^ finBits n)
      (m : MvPolynomial (Fin n × Fin (n - 1)) R),
      m.totalDegree + finBits n + 2 ≤ D →
      φ.lin (m * (sub ((blockNeClause (lineSuccVar u) w).toBoolPoly R) -
        ∑ h ∈ Finset.univ.filter (fun h : Fin (n - 1) => h.val + 1 = w),
          MvPolynomial.X (u, h))) = 0 := by
    intro u w hw m hm
    have hprod :
        sub ((blockNeClause (lineSuccVar u) w).toBoolPoly R) =
        ((List.finRange (finBits n)).map fun t =>
          if bitOfNat (finBits n) w t then solSubstVar R n (lineSuccVar u t)
          else 1 - solSubstVar R n (lineSuccVar u t)).prod := by
      rw [toBoolPoly_blockNeClause, map_list_prod, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      dsimp only [Function.comp_def]
      split_ifs <;> simp [sub, MvPolynomial.bind₁_X_right]
    rw [hprod]
    let prod := ((List.finRange (finBits n)).map fun t =>
      if bitOfNat (finBits n) w t then solSubstVar R n (lineSuccVar u t)
      else 1 - solSubstVar R n (lineSuccVar u t)).prod
    have hprod_deg : prod.totalDegree ≤ finBits n := by
      have h1 := hsub_deg ((blockNeClause (lineSuccVar u) w).toBoolPoly R)
      have h2 := Clause.totalDegree_toBoolPoly_le (R := R) (blockNeClause (lineSuccVar u) w)
      rw [length_blockNeClause] at h2
      dsimp only [prod]
      rw [← hprod]
      exact le_trans h1 h2
    have h1 := hpig_zero u (m * prod) (by
      have := MvPolynomial.totalDegree_mul m prod; omega)
    have h2 := nsDesign_orthog_bit_filter φ (S := Finset.univ)
      (e := fun h : Fin (n - 1) => (MvPolynomial.X (u, h) : MvPolynomial (Fin n × Fin (n - 1)) R))
      (d₀ := 1)
      (fun h _ => (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp))
      (fun h _ m' hm' => hbool_zero (u, h) m' (by omega))
      (fun h₁ _ h₂ _ hne m' hm' => hfunc_zero u hne m' (by omega))
      (fun h : Fin (n - 1) => h.val + 1) w (List.finRange (finBits n)) Finset.univ le_rfl m
      (by simp only [List.length_finRange]; omega)
    have hfilt_eq :
        Finset.univ.filter (fun h : Fin (n - 1) =>
          ∀ t ∈ List.finRange (finBits n),
            bitOfNat (finBits n) (h.val + 1) t = bitOfNat (finBits n) w t) =
        Finset.univ.filter (fun h : Fin (n - 1) => h.val + 1 = w) := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_finRange, true_implies]
      have hhlt : h.val + 1 < 2 ^ finBits n :=
        lt_of_lt_of_le (show h.val + 1 < n by omega) (le_two_pow_finBits n)
      constructor
      · intro hbits
        have heq : bitOfNat (finBits n) (h.val + 1) = bitOfNat (finBits n) w := funext hbits
        have := congrArg decodeNat heq
        rwa [decodeNat_bitOfNat hhlt, decodeNat_bitOfNat hw] at this
      · intro heq t; rw [heq]
    rw [hfilt_eq] at h2
    have hdecomp :
        m * (prod - ∑ h ∈ Finset.univ.filter (fun h : Fin (n - 1) => h.val + 1 = w),
          MvPolynomial.X (u, h)) =
        (m * prod) * (1 - ∑ h : Fin (n - 1), MvPolynomial.X (u, h)) +
        m * ((∑ h : Fin (n - 1), MvPolynomial.X (u, h)) * prod -
          ∑ h ∈ Finset.univ.filter (fun h : Fin (n - 1) => h.val + 1 = w),
            MvPolynomial.X (u, h)) := by ring
    rw [hdecomp, map_add, h1, zero_add]
    exact h2
  -- Block reduction for p_v (v > 0, h = v - 1):
  -- For w > 0: sub (blockNeClause (linePredVar v) w) ≡ ∑_{u: u.val = w} X(u, h)
  -- For w = 0: sub (blockNeClause (linePredVar v) 0) ≡ 1 - ∑_{u: u.val ≠ 0} X(u, h)
  have hpred_block_pos : ∀ (v : Fin n) (hv : 0 < v.val) (w : ℕ) (hw0 : 0 < w)
      (hw : w < 2 ^ finBits n) (m : MvPolynomial (Fin n × Fin (n - 1)) R),
      m.totalDegree + finBits n + 2 ≤ D →
      let h : Fin (n - 1) := ⟨v.val - 1, by omega⟩
      φ.lin (m * (sub ((blockNeClause (linePredVar v) w).toBoolPoly R) -
        ∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val = w), MvPolynomial.X (u, h))) = 0 := by
    intro v hv w hw0 hw m hm h
    have hex_bit : ∃ t₀ : Fin (finBits n), bitOfNat (finBits n) w t₀ = true := by
      by_contra hno
      push Not at hno
      have hall0 : bitOfNat (finBits n) w = fun _ => false := by
        funext t
        exact Bool.eq_false_iff.mpr (hno t)
      have hdec := decodeNat_bitOfNat hw
      rw [hall0] at hdec
      simp [decodeNat_eq_sum] at hdec
      omega
    rcases hex_bit with ⟨t₀, ht₀⟩
    have hprod_perm :
        sub ((blockNeClause (linePredVar v) w).toBoolPoly R) =
        solSubstVar R n (linePredVar v t₀) *
          (((List.finRange (finBits n)).erase t₀).map fun t =>
            if bitOfNat (finBits n) w t then solSubstVar R n (linePredVar v t)
            else 1 - solSubstVar R n (linePredVar v t)).prod := by
      rw [toBoolPoly_blockNeClause, map_list_prod, List.map_map]
      have hperm : (List.finRange (finBits n)).Perm (t₀ :: (List.finRange (finBits n)).erase t₀) :=
        List.perm_cons_erase (List.mem_finRange t₀)
      rw [(hperm.map _).prod_eq, List.map_cons, List.prod_cons]
      congr 1
      · simp [ht₀, sub, MvPolynomial.bind₁_X_right]
      · refine congrArg List.prod (List.map_congr_left fun t _ => ?_)
        dsimp only [Function.comp_def]
        split_ifs <;> simp [sub, MvPolynomial.bind₁_X_right]
    rw [hprod_perm]
    let A₀ : Finset (Fin n) := Finset.univ.filter fun u : Fin n => bitOfNat (finBits n) u.val t₀
    have hsub_t0 : solSubstVar R n (linePredVar v t₀) = ∑ u ∈ A₀, MvPolynomial.X (u, h) := by
      simp [solSubstVar, linePredVar, hv, A₀, h]
    rw [hsub_t0]
    have hlen_er : ((List.finRange (finBits n)).erase t₀).length = finBits n - 1 := by
      rw [List.length_erase_of_mem (List.mem_finRange t₀), List.length_finRange]
    have hbf := nsDesign_orthog_bit_filter φ (S := Finset.univ)
      (e := fun u : Fin n => (MvPolynomial.X (u, h) : MvPolynomial (Fin n × Fin (n - 1)) R))
      (d₀ := 1)
      (fun u _ => (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp))
      (fun u _ m' hm' => hbool_zero (u, h) m' (by omega))
      (fun u₁ _ u₂ _ hne m' hm' => hinj_zero h hne m' (by omega))
      (fun u : Fin n => u.val) w ((List.finRange (finBits n)).erase t₀) A₀
      (Finset.filter_subset _ _) m (by rw [hlen_er]; omega)
    have hfilt_eq :
        A₀.filter (fun u : Fin n =>
          ∀ t ∈ (List.finRange (finBits n)).erase t₀,
            bitOfNat (finBits n) u.val t = bitOfNat (finBits n) w t) =
        Finset.univ.filter (fun u : Fin n => u.val = w) := by
      ext u
      simp only [A₀, Finset.mem_filter, Finset.mem_univ, true_and]
      have hult : u.val < 2 ^ finBits n := lt_of_lt_of_le u.isLt (le_two_pow_finBits n)
      constructor
      · rintro ⟨hbt0, hrest⟩
        have heq : bitOfNat (finBits n) u.val = bitOfNat (finBits n) w := by
          funext t
          by_cases htt : t = t₀
          · subst htt; rw [hbt0, ht₀]
          · exact hrest t ((List.mem_erase_of_ne htt).mpr (List.mem_finRange t))
        have := congrArg decodeNat heq
        rwa [decodeNat_bitOfNat hult, decodeNat_bitOfNat hw] at this
      · intro heq
        refine ⟨by rw [heq, ht₀], fun t _ => by rw [heq]⟩
    rw [hfilt_eq] at hbf
    have hmap_eq :
        (((List.finRange (finBits n)).erase t₀).map fun t =>
          if bitOfNat (finBits n) w t then solSubstVar R n (linePredVar v t)
          else 1 - solSubstVar R n (linePredVar v t)) =
        (((List.finRange (finBits n)).erase t₀).map fun t =>
          if bitOfNat (finBits n) w t then
            ∑ a ∈ Finset.univ.filter (fun a : Fin n => bitOfNat (finBits n) a.val t),
              MvPolynomial.X (a, h)
          else
            1 - ∑ a ∈ Finset.univ.filter (fun a : Fin n => bitOfNat (finBits n) a.val t),
              MvPolynomial.X (a, h)) := by
      refine List.map_congr_left fun t _ => ?_
      simp [solSubstVar, linePredVar, hv, h]
    rw [hmap_eq]
    exact hbf
  have hpred_block_zero : ∀ (v : Fin n) (hv : 0 < v.val)
      (m : MvPolynomial (Fin n × Fin (n - 1)) R),
      m.totalDegree + finBits n + 2 ≤ D →
      let h : Fin (n - 1) := ⟨v.val - 1, by omega⟩
      φ.lin (m * (sub ((blockNeClause (linePredVar v) 0).toBoolPoly R) -
        (1 - ∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val ≠ 0),
          MvPolynomial.X (u, h)))) = 0 := by
    intro v hv m hm h
    have hprod :
        sub ((blockNeClause (linePredVar v) 0).toBoolPoly R) =
        ((List.finRange (finBits n)).map fun t =>
          1 - ∑ a ∈ Finset.univ.filter (fun a : Fin n => bitOfNat (finBits n) a.val t),
            MvPolynomial.X (a, h)).prod := by
      rw [toBoolPoly_blockNeClause, map_list_prod, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      have hb0 : bitOfNat (finBits n) 0 t = false := by simp [bitOfNat_apply]
      simp [hb0, sub, MvPolynomial.bind₁_X_right, solSubstVar, linePredVar, hv, h]
    rw [hprod]
    have haf := nsDesign_orthog_all_false φ (S := Finset.univ)
      (e := fun u : Fin n => (MvPolynomial.X (u, h) : MvPolynomial (Fin n × Fin (n - 1)) R))
      (d₀ := 1)
      (fun u _ => (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp))
      (fun u _ m' hm' => hbool_zero (u, h) m' (by omega))
      (fun u₁ _ u₂ _ hne m' hm' => hinj_zero h hne m' (by omega))
      (fun u : Fin n => u.val) (List.finRange (finBits n)) m
      (by simp only [List.length_finRange]; omega)
    have hhit_eq :
        Finset.univ.filter (fun u : Fin n =>
          ∃ t ∈ List.finRange (finBits n), bitOfNat (finBits n) u.val t = true) =
        Finset.univ.filter (fun u : Fin n => u.val ≠ 0) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_finRange]
      have hult : u.val < 2 ^ finBits n := lt_of_lt_of_le u.isLt (le_two_pow_finBits n)
      constructor
      · rintro ⟨t, ht⟩ hu0
        rw [hu0] at ht
        simp [bitOfNat_apply] at ht
      · intro hne0
        by_contra hno
        push Not at hno
        have hall0 : bitOfNat (finBits n) u.val = fun _ => false := by
          funext t
          exact Bool.eq_false_iff.mpr (hno t)
        have hdec := decodeNat_bitOfNat hult
        rw [hall0] at hdec
        simp [decodeNat_eq_sum] at hdec
        exact hne0 hdec.symm
    rw [hhit_eq] at haf
    exact haf
  -- Key consequence: for any v : Fin n, any "not lineHasOut v" suffix vanishes!
  have hzero_suffix : ∀ (v : Fin n) (w : ℕ) (hw : w ∈ lineZeroVals n)
      (m : MvPolynomial (Fin n × Fin (n - 1)) R),
      m.totalDegree + finBits n + 2 ≤ D →
      φ.lin (m * sub ((blockNeClause (lineSuccVar v) w).toBoolPoly R)) = 0 := by
    intro v w hw m hm
    have hwlt : w < 2 ^ finBits n := by
      simp only [lineZeroVals, List.mem_cons, List.mem_filter, List.mem_range] at hw
      rcases hw with rfl | ⟨h1, _⟩
      · exact Nat.two_pow_pos _
      · exact h1
    have hempty : Finset.univ.filter (fun h : Fin (n - 1) => h.val + 1 = w) = ∅ := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      simp only [lineZeroVals, List.mem_cons, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hw
      rcases hw with rfl | ⟨_, hge⟩ <;> omega
    have hsb := hsucc_block v w hwlt m hm
    rw [hempty, Finset.sum_empty, sub_zero] at hsb
    exact hsb
  have hmatch_suffix : ∀ (v v' : Fin n) (hv' : 0 < v'.val) (w : ℕ) (hw : w ∈ lineNeVals n v)
      (m : MvPolynomial (Fin n × Fin (n - 1)) R),
      m.totalDegree + 2 * finBits n + 2 ≤ D →
      φ.lin (m * (sub ((blockNeClause (lineSuccVar v) v'.val).toBoolPoly R) *
        sub ((blockNeClause (linePredVar v') w).toBoolPoly R))) = 0 := by
    intro v v' hv' w hw m hm
    have hv'lt : v'.val < 2 ^ finBits n := lt_of_lt_of_le v'.isLt (le_two_pow_finBits n)
    have hwlt : w < 2 ^ finBits n := (List.mem_range.mp (List.mem_filter.mp hw).1)
    let h' : Fin (n - 1) := ⟨v'.val - 1, by omega⟩
    have hsing : Finset.univ.filter (fun h : Fin (n - 1) => h.val + 1 = v'.val) = {h'} := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        h']
      omega
    have hdeg_p :
        (sub ((blockNeClause (linePredVar v') w).toBoolPoly R)).totalDegree ≤ finBits n := by
      have h1 := hsub_deg ((blockNeClause (linePredVar v') w).toBoolPoly R)
      have h2 := Clause.totalDegree_toBoolPoly_le (R := R) (blockNeClause (linePredVar v') w)
      rw [length_blockNeClause] at h2
      exact le_trans h1 h2
    have hstep1 := hsucc_block v v'.val hv'lt
      (m * sub ((blockNeClause (linePredVar v') w).toBoolPoly R))
      (by
        have := MvPolynomial.totalDegree_mul m
          (sub ((blockNeClause (linePredVar v') w).toBoolPoly R))
        omega)
    rw [hsing, Finset.sum_singleton] at hstep1
    have hstep2 :
        φ.lin ((m * MvPolynomial.X (v, h')) *
          sub ((blockNeClause (linePredVar v') w).toBoolPoly R)) = 0 := by
      have hXdeg : (m * MvPolynomial.X (v, h')).totalDegree ≤ m.totalDegree + 1 := by
        have h1 := MvPolynomial.totalDegree_mul m (MvPolynomial.X (v, h'))
        have h2 : (MvPolynomial.X (v, h') : MvPolynomial (Fin n × Fin (n - 1)) R).totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
        omega
      have hfb1 : 1 ≤ finBits n := Nat.clog_pos (by decide) (by have := v'.isLt; omega)
      by_cases hw0 : w = 0
      · subst hw0
        have hvne0 : v.val ≠ 0 := by
          unfold lineNeVals at hw
          rw [List.mem_filter] at hw
          intro h0
          simp [h0] at hw
        have hpb := hpred_block_zero v' hv' (m * MvPolynomial.X (v, h')) (by omega)
        have hkill :
            φ.lin (m * (MvPolynomial.X (v, h') *
              (1 - ∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val ≠ 0),
                MvPolynomial.X (u, h')))) = 0 := by
          have hv_mem : v ∈ Finset.univ.filter (fun u : Fin n => u.val ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvne0⟩
          have hsplit :
              (MvPolynomial.X (v, h') : MvPolynomial (Fin n × Fin (n - 1)) R) *
                (1 - ∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val ≠ 0),
                  MvPolynomial.X (u, h')) =
              -(MvPolynomial.X (v, h') * MvPolynomial.X (v, h') - MvPolynomial.X (v, h')) -
                ∑ u ∈ (Finset.univ.filter (fun u : Fin n => u.val ≠ 0)).erase v,
                  MvPolynomial.X (v, h') * MvPolynomial.X (u, h') := by
            rw [← Finset.add_sum_erase _ _ hv_mem]
            rw [mul_sub, mul_one, mul_add, Finset.mul_sum]
            ring
          rw [hsplit, mul_sub, mul_neg, map_sub, map_neg, hbool_zero (v, h') m (by omega),
            neg_zero, zero_sub, Finset.mul_sum, map_sum, neg_eq_zero]
          refine Finset.sum_eq_zero fun u hu => ?_
          exact hinj_zero h' (Ne.symm (Finset.mem_erase.mp hu).1) m (by omega)
        have hcomb :
            (m * MvPolynomial.X (v, h')) * sub ((blockNeClause (linePredVar v') 0).toBoolPoly R) =
            (m * MvPolynomial.X (v, h')) *
              (sub ((blockNeClause (linePredVar v') 0).toBoolPoly R) -
                (1 - ∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val ≠ 0),
                  MvPolynomial.X (u, h'))) +
            m * (MvPolynomial.X (v, h') *
              (1 - ∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val ≠ 0),
                MvPolynomial.X (u, h'))) := by ring
        rw [hcomb, map_add, hpb, hkill, add_zero]
      · have hwpos : 0 < w := Nat.pos_of_ne_zero hw0
        have hpb := hpred_block_pos v' hv' w hwpos hwlt (m * MvPolynomial.X (v, h')) (by omega)
        have hkill :
            φ.lin ((m * MvPolynomial.X (v, h')) *
              ∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val = w),
                MvPolynomial.X (u, h')) = 0 := by
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_eq_zero fun u hu => ?_
          have huw : u.val = w := (Finset.mem_filter.mp hu).2
          have hvu : v ≠ u := by
            intro heq
            subst heq
            unfold lineNeVals at hw
            rw [List.mem_filter] at hw
            by_cases hv0 : v.val = 0
            · omega
            · simp only [hv0, ↓reduceIte, decide_eq_true_eq] at hw
              exact hw.2 huw.symm
          rw [mul_assoc]
          exact hinj_zero h' hvu m (by omega)
        have hcomb :
            (m * MvPolynomial.X (v, h')) * sub ((blockNeClause (linePredVar v') w).toBoolPoly R) =
            (m * MvPolynomial.X (v, h')) *
              (sub ((blockNeClause (linePredVar v') w).toBoolPoly R) -
                ∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val = w), MvPolynomial.X (u, h')) +
            (m * MvPolynomial.X (v, h')) *
              ∑ u ∈ Finset.univ.filter (fun u : Fin n => u.val = w), MvPolynomial.X (u, h') := by
          ring
        rw [hcomb, map_add, hpb, hkill, add_zero]
    have hcomb :
        m * (sub ((blockNeClause (lineSuccVar v) v'.val).toBoolPoly R) *
          sub ((blockNeClause (linePredVar v') w).toBoolPoly R)) =
        (m * sub ((blockNeClause (linePredVar v') w).toBoolPoly R)) *
          (sub ((blockNeClause (lineSuccVar v) v'.val).toBoolPoly R) - MvPolynomial.X (v, h')) +
        (m * MvPolynomial.X (v, h')) * sub ((blockNeClause (linePredVar v') w).toBoolPoly R) := by
      ring
    rw [hcomb, map_add, hstep1, hstep2, add_zero]
  refine ⟨φ.lin.comp sub.toLinearMap, ?_, ?_⟩
  · simp [φ.map_one]
  · intro f hf q hdeg
    have hqdeg : (sub q).totalDegree ≤ d := le_trans (hsub_deg q) (by omega)
    change φ.lin (sub (q * f)) = 0
    rw [map_mul]
    rw [List.mem_append] at hf
    rcases hf with hf | hf
    · simp only [CNF.toBoolPolys, List.mem_map] at hf
      rcases hf with ⟨c, hc, rfl⟩
      unfold solCNF at hc
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_finRange, decide_eq_true_eq, true_and] at hc
      rcases hc with ((⟨w, hw, rfl⟩ | ⟨v, hv, w, hw, rfl⟩) |
          ⟨v, hv, u, uRaw, _, w, hw, rfl⟩) |
          ⟨v, hv, u, uRaw, _, v', hv', w, hw, rfl⟩
      · exact hzero_suffix ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ w hw (sub q) (by omega)
      · rw [Clause.toBoolPoly_append, map_mul sub]
        exact hmatch_suffix ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ v hv w hw (sub q) (by omega)
      · rw [Clause.toBoolPoly_append, Clause.toBoolPoly_append, map_mul sub, map_mul sub,
          ← mul_assoc]
        have hpref_deg :
            (sub q * (sub ((blockNeClause (lineSuccVar u) v.val).toBoolPoly R) *
              sub ((blockNeClause (linePredVar v) uRaw).toBoolPoly R))).totalDegree ≤
            d + 2 * finBits n := by
          have h1 := MvPolynomial.totalDegree_mul (sub q)
            (sub ((blockNeClause (lineSuccVar u) v.val).toBoolPoly R) *
              sub ((blockNeClause (linePredVar v) uRaw).toBoolPoly R))
          have h2 := MvPolynomial.totalDegree_mul
            (sub ((blockNeClause (lineSuccVar u) v.val).toBoolPoly R))
            (sub ((blockNeClause (linePredVar v) uRaw).toBoolPoly R))
          have h3 : (sub ((blockNeClause (lineSuccVar u) v.val).toBoolPoly R)).totalDegree ≤
              finBits n := le_trans (hsub_deg _) (by
            simpa [length_blockNeClause] using
              Clause.totalDegree_toBoolPoly_le (R := R) (blockNeClause (lineSuccVar u) v.val))
          have h4 : (sub ((blockNeClause (linePredVar v) uRaw).toBoolPoly R)).totalDegree ≤
              finBits n := le_trans (hsub_deg _) (by
            simpa [length_blockNeClause] using
              Clause.totalDegree_toBoolPoly_le (R := R) (blockNeClause (linePredVar v) uRaw))
          omega
        exact hzero_suffix v w hw _ (by omega)
      · rw [Clause.toBoolPoly_append, Clause.toBoolPoly_append, Clause.toBoolPoly_append,
          map_mul sub, map_mul sub, map_mul sub]
        have heq_assoc :
            sub q * (sub ((blockNeClause (lineSuccVar u) v.val).toBoolPoly R) *
              sub ((blockNeClause (linePredVar v) uRaw).toBoolPoly R) *
              sub ((blockNeClause (lineSuccVar v) v'.val).toBoolPoly R) *
              sub ((blockNeClause (linePredVar v') w).toBoolPoly R)) =
            (sub q * (sub ((blockNeClause (lineSuccVar u) v.val).toBoolPoly R) *
              sub ((blockNeClause (linePredVar v) uRaw).toBoolPoly R))) *
            (sub ((blockNeClause (lineSuccVar v) v'.val).toBoolPoly R) *
              sub ((blockNeClause (linePredVar v') w).toBoolPoly R)) := by ring
        rw [heq_assoc]
        have hpref_deg :
            (sub q * (sub ((blockNeClause (lineSuccVar u) v.val).toBoolPoly R) *
              sub ((blockNeClause (linePredVar v) uRaw).toBoolPoly R))).totalDegree ≤
            d + 2 * finBits n := by
          have h1 := MvPolynomial.totalDegree_mul (sub q)
            (sub ((blockNeClause (lineSuccVar u) v.val).toBoolPoly R) *
              sub ((blockNeClause (linePredVar v) uRaw).toBoolPoly R))
          have h2 := MvPolynomial.totalDegree_mul
            (sub ((blockNeClause (lineSuccVar u) v.val).toBoolPoly R))
            (sub ((blockNeClause (linePredVar v) uRaw).toBoolPoly R))
          have h3 : (sub ((blockNeClause (lineSuccVar u) v.val).toBoolPoly R)).totalDegree ≤
              finBits n := le_trans (hsub_deg _) (by
            simpa [length_blockNeClause] using
              Clause.totalDegree_toBoolPoly_le (R := R) (blockNeClause (lineSuccVar u) v.val))
          have h4 : (sub ((blockNeClause (linePredVar v) uRaw).toBoolPoly R)).totalDegree ≤
              finBits n := le_trans (hsub_deg _) (by
            simpa [length_blockNeClause] using
              Clause.totalDegree_toBoolPoly_le (R := R) (blockNeClause (linePredVar v) uRaw))
          omega
        exact hmatch_suffix v v' hv' w hw _ (by omega)
    · -- Boolean axiom X v^2 - X v
      rw [Algebraic.mem_boolAxioms] at hf
      rcases hf with ⟨lv, rfl⟩
      simp only [Algebraic.boolAxiom, sq, map_sub, map_mul, sub, MvPolynomial.bind₁_X_right]
      rcases lv with ⟨isPred, u, t⟩
      cases isPred with
      | false =>
        dsimp only [solSubstVar]
        set S := Finset.univ.filter (fun h : Fin (n - 1) => bitOfNat (finBits n) (h.val + 1) t)
        have hsq :
            (∑ h ∈ S, (MvPolynomial.X (u, h) : MvPolynomial (Fin n × Fin (n - 1)) R)) *
              (∑ h ∈ S, MvPolynomial.X (u, h)) -
              ∑ h ∈ S, MvPolynomial.X (u, h) =
            ∑ h₁ ∈ S, ∑ h₂ ∈ S,
              if h₂ = h₁ then MvPolynomial.X (u, h₁) * MvPolynomial.X (u, h₁) -
                MvPolynomial.X (u, h₁)
              else MvPolynomial.X (u, h₁) * MvPolynomial.X (u, h₂) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun h₁ hh₁ => ?_
          rw [Finset.mul_sum]
          have hsing : MvPolynomial.X (u, h₁) =
              ∑ h₂ ∈ S, if h₂ = h₁ then MvPolynomial.X (u, h₁) else (0 : MvPolynomial _ R) := by
            rw [Finset.sum_eq_single h₁]
            · simp
            · intro h₂ _ hne; simp [hne]
            · intro hnot; exact absurd hh₁ hnot
          conv_lhs => arg 2; rw [hsing]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun h₂ _ => ?_
          split_ifs with heq
          · subst heq; rfl
          · simp
        rw [hsq, Finset.mul_sum, map_sum]
        refine Finset.sum_eq_zero fun h₁ _ => ?_
        rw [Finset.mul_sum, map_sum]
        refine Finset.sum_eq_zero fun h₂ _ => ?_
        split_ifs with heq
        · exact hbool_zero (u, h₁) (sub q) (by omega)
        · exact hfunc_zero u (Ne.symm heq) (sub q) (by omega)
      | true =>
        dsimp only [solSubstVar]
        split_ifs with hu
        · let h : Fin (n - 1) := ⟨u.val - 1, by omega⟩
          set S := Finset.univ.filter (fun a : Fin n => bitOfNat (finBits n) a.val t)
          have hsq :
              (∑ a ∈ S, (MvPolynomial.X (a, h) : MvPolynomial (Fin n × Fin (n - 1)) R)) *
                (∑ a ∈ S, MvPolynomial.X (a, h)) -
                ∑ a ∈ S, MvPolynomial.X (a, h) =
              ∑ a₁ ∈ S, ∑ a₂ ∈ S,
                if a₂ = a₁ then MvPolynomial.X (a₁, h) * MvPolynomial.X (a₁, h) -
                  MvPolynomial.X (a₁, h)
                else MvPolynomial.X (a₁, h) * MvPolynomial.X (a₂, h) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun a₁ ha₁ => ?_
            rw [Finset.mul_sum]
            have hsing : MvPolynomial.X (a₁, h) =
                ∑ a₂ ∈ S, if a₂ = a₁ then MvPolynomial.X (a₁, h) else (0 : MvPolynomial _ R) := by
              rw [Finset.sum_eq_single a₁]
              · simp
              · intro a₂ _ hne; simp [hne]
              · intro hnot; exact absurd ha₁ hnot
            conv_lhs => arg 2; rw [hsing]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun a₂ _ => ?_
            split_ifs with heq
            · subst heq; rfl
            · simp
          rw [hsq, Finset.mul_sum, map_sum]
          refine Finset.sum_eq_zero fun a₁ _ => ?_
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_eq_zero fun a₂ _ => ?_
          split_ifs with heq
          · exact hbool_zero (a₁, h) (sub q) (by omega)
          · exact hinj_zero h (Ne.symm heq) (sub q) (by omega)
        · simp

/-- Characteristic-independent `F`-NS degree lower bound for `solCNF n` (`Ω(√n)`). -/
public theorem solCNF_not_ns_refutable (R : Type*) [CommRing R] [Nontrivial R]
    (n d D : ℕ) [NeZero n] (hD1 : 1 ≤ D) (hDtri : triNum D ≤ n - 1)
    (hdD : d + 4 * finBits n + 2 ≤ D) :
    ¬ NS.RefutableInDegree ((solCNF n).toBoolPolys R ++ Algebraic.boolAxioms (LineVar n) R) d :=
  not_refutableInDegree_of_nsDesign (solCNFDesign R n d D hD1 hDtri hdD) (Nat.lt_succ_self d)

/-- Every individual clause `c ∈ solCNF n` witnesses a fixed `SoL_n` solution node `v`: whenever
`c` is falsified by `x`, `v` is a valid `SoL_n` solution for `x`. -/
public theorem solCNF_clause_sound_node (n : ℕ) [NeZero n] {c : Clause (LineVar n)}
    (hc : c ∈ solCNF n) :
    ∃ v : Fin n, ∀ x : LineVar n → Bool, c.eval x = false → solRel x v := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let z : Fin n := ⟨0, hn⟩
  have happ : ∀ {c₁ c₂ : Clause (LineVar n)} {x : LineVar n → Bool},
      (c₁ ++ c₂).eval x = false → c₁.eval x = false ∧ c₂.eval x = false := by
    intro c₁ c₂ x hf
    constructor
    · rw [← Bool.not_eq_true, Clause.eval_eq_true_iff]
      rintro ⟨l, hl, hxl⟩
      have ht : (c₁ ++ c₂).eval x = true :=
        (Clause.eval_eq_true_iff x _).mpr ⟨l, List.mem_append_left _ hl, hxl⟩
      rw [hf] at ht; exact Bool.false_ne_true ht
    · rw [← Bool.not_eq_true, Clause.eval_eq_true_iff]
      rintro ⟨l, hl, hxl⟩
      have ht : (c₁ ++ c₂).eval x = true :=
        (Clause.eval_eq_true_iff x _).mpr ⟨l, List.mem_append_right _ hl, hxl⟩
      rw [hf] at ht; exact Bool.false_ne_true ht
  have hzero : ∀ {var : Fin (finBits n) → LineVar n} {w : ℕ} {x : LineVar n → Bool},
      w ∈ lineZeroVals n → (blockNeClause var w).eval x = false →
      (decodeFin n (fun t => x (var t))).val = 0 := by
    intro var w x hw hf
    by_contra hne
    have ht := (eval_blockNeClause_decodeFin_ne_zero var x).mpr hne w hw
    rw [hf] at ht; exact Bool.false_ne_true ht
  have hpos : ∀ {var : Fin (finBits n) → LineVar n} {v : Fin n} {x : LineVar n → Bool},
      0 < v.val → (blockNeClause var v.val).eval x = false →
      decodeFin n (fun t => x (var t)) = v := by
    intro var v x hv hf
    by_contra hne
    have ht := (eval_blockNeClause_decodeFin_eq_pos var hv x).mpr hne
    rw [hf] at ht; exact Bool.false_ne_true ht
  have heq_val : ∀ {var : Fin (finBits n) → LineVar n} {u : Fin n} {w : ℕ}
      {x : LineVar n → Bool}, w ∈ lineEqVals n u → (blockNeClause var w).eval x = false →
      decodeFin n (fun t => x (var t)) = u := by
    intro var u w x hw hf
    unfold lineEqVals at hw
    by_cases hu0 : u.val = 0
    · simp only [hu0, ↓reduceIte] at hw
      exact Fin.ext ((hzero hw hf).trans hu0.symm)
    · simp only [hu0, ↓reduceIte, List.mem_singleton] at hw
      subst hw
      exact hpos (Nat.pos_of_ne_zero hu0) hf
  have hne_val : ∀ {var : Fin (finBits n) → LineVar n} {u : Fin n} {w : ℕ}
      {x : LineVar n → Bool}, w ∈ lineNeVals n u → (blockNeClause var w).eval x = false →
      decodeFin n (fun t => x (var t)) ≠ u := by
    intro var u w x hw hf heq
    have ht := (eval_blockNeClause_lineNeVals_iff var u x).mpr heq w hw
    rw [hf] at ht; exact Bool.false_ne_true ht
  unfold solCNF at hc
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, decide_eq_true_eq, true_and] at hc
  rcases hc with ((⟨w, hw, rfl⟩ | ⟨v, hvpos, w, hw, rfl⟩) |
      ⟨v, hvpos, u, uRaw, huRaw, w, hw, rfl⟩) |
      ⟨v, hvpos, u, uRaw, huRaw, v', hv'pos, w, hw, rfl⟩
  · refine ⟨z, fun x hf => Or.inl ⟨rfl, fun hnout => ?_⟩⟩
    exact hnout.1 (hzero hw hf)
  · refine ⟨z, fun x hf => Or.inl ⟨rfl, fun hnout => ?_⟩⟩
    rcases happ hf with ⟨hf1, hf2⟩
    have hs : lineSucc x z = v := hpos hvpos hf1
    have hp : linePred x v ≠ z := hne_val hw hf2
    exact hp (by simpa [hs] using hnout.2)
  · refine ⟨v, fun x hf => Or.inr ⟨by omega, ?_, fun hnout => ?_⟩⟩
    · rcases happ hf with ⟨hf12, _⟩
      rcases happ hf12 with ⟨hf1, hf2⟩
      have hsu : lineSucc x u = v := hpos hvpos hf1
      have hpv : linePred x v = u := heq_val huRaw hf2
      exact ⟨by omega, by simpa [hpv] using hsu⟩
    · rcases happ hf with ⟨_, hf3⟩
      exact hnout.1 (hzero hw hf3)
  · refine ⟨v, fun x hf => Or.inr ⟨by omega, ?_, fun hnout => ?_⟩⟩
    · rcases happ hf with ⟨hf123, _⟩
      rcases happ hf123 with ⟨hf12, _⟩
      rcases happ hf12 with ⟨hf1, hf2⟩
      have hsu : lineSucc x u = v := hpos hvpos hf1
      have hpv : linePred x v = u := heq_val huRaw hf2
      exact ⟨by omega, by simpa [hpv] using hsu⟩
    · rcases happ hf with ⟨hf123, hf4⟩
      rcases happ hf123 with ⟨_, hf3⟩
      have hsv : lineSucc x v = v' := hpos hv'pos hf3
      have hpv' : linePred x v' ≠ v := hne_val hw hf4
      exact hpv' (by simpa [hsv] using hnout.2)

end

end Papers.arxiv_2205_02168
