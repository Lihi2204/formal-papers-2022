/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work): Deepak Bal, Alan Frieze, and Paweł Prałat,
"Rainbow spanning trees in randomly coloured $G_{k-out}$", arXiv:2210.01327 (v1),
https://arxiv.org/abs/2210.01327. Copyright © 2022 Deepak Bal, Alan Frieze, and Paweł Prałat.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). This Lean 4 formalization is an
AI-generated adaptation with modifications of the original preprint, provided without warranties
(CC BY 4.0 Section 5) and without endorsement by the authors.
-/

public import Papers.arxiv_2210_01327.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Probability Helpers and Connectedness of $G_{k\text{-out}}(n)$

This module provides shared finite-graph and probability-bound helpers on `outGraph`,
`kOutProb`, `kOutInjProb`, and `colouredOutProb`, together with the w.h.p. connectedness
theorem for $G_{k\text{-out}}(n)$ from Deepak Bal, Alan Frieze, and Paweł Prałat, *Rainbow
spanning trees in randomly coloured $G_{k-out}$* (`arXiv:2210.01327v1`):

- `finite_vertexSet_outGraph`, `finite_edgeSet_outGraph`,
  `ncard_vertexSet_outGraph`: finiteness and vertex count of `outGraph S`.
- `colouredOutProb_real_fst`, `colouredOutProb_cond_le`: marginal and conditional
  probability bounds on $G_{k, q}(n)$.
- `kOutProb_real_eq_kOutInjProb`, `descFactorial_div_le_pow`,
  `kOutProb_directed_edges_le`, `nat_choose_le_exp_pow`,
  `choose_mul_prob_pow_le_one`: descending-factorial, binomial, and directed-edge
  probability bounds for `kOutProb` and `kOutInjProb`.
- `card_colorAssign_eq_color_le`: upper bound on the probability that two distinct edge
  slots receive the same colour in an equitable colouring.
- `outGraph_connected_whp`: for every fixed $k \ge 2$, $G_{k\text{-out}}(n)$ is connected
  w.h.p.

## Source correspondence

- `Rkout.tex` (Section 1; Section 3 connectivity argument).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Graph

namespace Papers.arxiv_2210_01327

open Graph
open scoped Papers.arxiv_2210_01327

/-! ### Common Probability and Graph Helpers -/

section Helpers

/-- Vertex set finiteness for `outGraph S`. -/
theorem finite_vertexSet_outGraph {n k : ℕ} (S : OutChoice n k) :
    Finite V(outGraph S) := by rw [vertexSet_outGraph]; infer_instance

/-- Edge set finiteness for `outGraph S`. -/
theorem finite_edgeSet_outGraph {n k : ℕ} (S : OutChoice n k) :
    Finite E(outGraph S) := by rw [edgeSet_outGraph]; infer_instance

/-- Vertex cardinality of `outGraph S` equals `n`. -/
theorem ncard_vertexSet_outGraph {n k : ℕ} (S : OutChoice n k) :
    V(outGraph S).ncard = n := by rw [vertexSet_outGraph, Set.ncard_univ, Nat.card_fin]

/-- Marginal probability under `colouredOutProb` of an event depending only on the graph. -/
theorem colouredOutProb_real_fst {n k : ℕ} (hk : k ≤ n - 1) (P : OutChoice n k → Prop) :
    (colouredOutProb n k).real {ω | P ω.1} = (kOutProb n k).real {S | P S} := by
  classical
  rw [colouredOutProb_real_setOf hk, kOutProb_real_setOf hk]
  have hfilt : (Finset.univ.filter fun ω : ColouredOutConfig n k ↦ P ω.1) =
      (Finset.univ.filter P) ×ˢ (Finset.univ : Finset (ColorAssign n k)) := by
    ext ⟨S, π⟩; simp
  rw [hfilt, Finset.card_product, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, Finset.card_univ]
  exact mul_div_mul_right _ _
    (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr (nonempty_colorAssign n k)).ne')

/-- Conditional probability bound under `colouredOutProb` given a graph event `P` and colour
event `Q`. -/
theorem colouredOutProb_cond_le {n k : ℕ} (hk : k ≤ n - 1)
    (P : OutChoice n k → Prop) (Q : OutChoice n k → ColorAssign n k → Prop)
    [∀ S, DecidablePred (Q S)]
    (p : ℝ) (hp : ∀ S : OutChoice n k, P S →
      ((Finset.univ.filter fun π : ColorAssign n k ↦ Q S π).card : ℝ) /
        (Fintype.card (ColorAssign n k) : ℝ) ≤ p) :
    (colouredOutProb n k).real {ω | P ω.1 ∧ Q ω.1 ω.2} ≤ (kOutProb n k).real {S | P S} * p := by
  classical
  have hS : (0 : ℝ) < (Fintype.card (OutChoice n k) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (nonempty_outChoice hk))
  have hπ : (0 : ℝ) < (Fintype.card (ColorAssign n k) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (nonempty_colorAssign n k))
  rw [colouredOutProb_real_setOf hk, kOutProb_real_setOf hk, Fintype.card_prod, Nat.cast_mul]
  have hpart : (Finset.univ.filter fun ω : ColouredOutConfig n k ↦ P ω.1 ∧ Q ω.1 ω.2).card =
      ∑ S ∈ Finset.univ.filter P, (Finset.univ.filter fun π : ColorAssign n k ↦ Q S π).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
      (fun ω hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2.1⟩)]
    refine Finset.sum_congr rfl fun S hSmem ↦ Finset.card_bij (fun ω _ ↦ ω.2)
      (fun ω hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h := Finset.mem_filter.mp hω
        have h1 := (Finset.mem_filter.mp h.1).2.2
        rwa [h.2] at h1⟩)
      (fun ω₁ hω₁ ω₂ hω₂ h ↦ Prod.ext
        ((Finset.mem_filter.mp hω₁).2.trans (Finset.mem_filter.mp hω₂).2.symm) h)
      (fun π hπ ↦ ⟨(S, π), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hSmem).2, (Finset.mem_filter.mp hπ).2⟩, rfl⟩, rfl⟩)
  rw [hpart, Nat.cast_sum, div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hS hπ) hS]
  calc (∑ S ∈ Finset.univ.filter P,
          ((Finset.univ.filter fun π : ColorAssign n k ↦ Q S π).card : ℝ)) *
        (Fintype.card (OutChoice n k) : ℝ)
      ≤ (∑ _S ∈ Finset.univ.filter P, p * (Fintype.card (ColorAssign n k) : ℝ)) *
          (Fintype.card (OutChoice n k) : ℝ) := by
          gcongr with S hSmem; exact (div_le_iff₀ hπ).mp (hp S (Finset.mem_filter.mp hSmem).2)
    _ = ((Finset.univ.filter P).card : ℝ) * p *
          ((Fintype.card (OutChoice n k) : ℝ) * (Fintype.card (ColorAssign n k) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Measure-preserving bridge from `kOutProb` to `kOutInjProb` via `forgetOrder`. -/
theorem kOutProb_real_eq_kOutInjProb {n k : ℕ} (hk : k ≤ n - 1) (A : Set (OutChoice n k)) :
    (kOutProb n k).real A = (kOutInjProb n k).real (forgetOrder ⁻¹' A) := by
  rw [← map_forgetOrder_kOutInjProb hk, measureReal_def,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete, measureReal_def]

/-- Descending factorial ratio upper bound `(a)_d / (b)_d ≤ (a / b)^d` for `a ≤ b` and `d ≤ b`. -/
theorem descFactorial_div_le_pow {a b d : ℕ} (hab : a ≤ b) (hdb : d ≤ b) :
    (a.descFactorial d : ℝ) / (b.descFactorial d : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ d := by
  induction d generalizing a b with
  | zero => simp
  | succ d ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ']
    by_cases had : a < d + 1
    · rw [show a - d = 0 by omega, Nat.cast_zero, zero_mul, zero_div]; positivity
    · push Not at had
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      have hbd_pos : (0 : ℝ) < ((b - d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - d)
      have hrat : ((a - d : ℕ) : ℝ) / ((b - d : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
        rw [div_le_div_iff₀ hbd_pos hb_pos]
        exact_mod_cast (by zify [show d ≤ a by omega, show d ≤ b by omega]; nlinarith :
          (a - d) * b ≤ a * (b - d))
      rw [mul_div_mul_comm]
      exact mul_le_mul hrat (ih hab (Nat.le_of_succ_le hdb)) (by positivity) (by positivity)

private lemma kOutProb_pi_eq {n k : ℕ} (hk : k ≤ n - 1)
    (P : Fin n → Finset (Fin n) → Prop) [∀ v s, Decidable (P v s)] :
    (kOutProb n k).real {S : OutChoice n k | ∀ v, P v (S v).1} =
      ∏ v : Fin n, ((((Finset.univ.erase v).powersetCard k).filter fun s ↦ P v s).card : ℝ) /
        (((n - 1).choose k : ℕ) : ℝ) := by
  classical
  let e : OutChoice n k ≃
      ∀ v : Fin n, {s : Finset (Fin n) // s ∈ (Finset.univ.erase v).powersetCard k} :=
    ⟨fun S ↦ S, fun S ↦ S, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let T : ∀ v : Fin n, Finset {s : Finset (Fin n) // s ∈ (Finset.univ.erase v).powersetCard k} :=
    fun v ↦ ((Finset.univ.erase v).powersetCard k).attach.filter fun s ↦ P v s.1
  have hcard : (Finset.univ.filter fun S : OutChoice n k ↦ ∀ v, P v (S v).1).card =
      ∏ v : Fin n, (T v).card := by
    have hbij : (Finset.univ.filter fun S : OutChoice n k ↦ ∀ v, P v (S v).1).card =
        (Finset.univ.pi T).card :=
      Finset.card_bij (fun S _ v _ ↦ e S v)
        (fun S hS ↦ Finset.mem_pi.mpr fun v _ ↦
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hS).2 v⟩)
        (fun _ _ _ _ h ↦ e.injective (funext fun v ↦ congrFun (congrFun h v) (Finset.mem_univ v)))
        (fun g hg ↦ ⟨e.symm fun v ↦ g v (Finset.mem_univ v), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun v ↦
            (Finset.mem_filter.mp ((Finset.mem_pi.mp hg) v (Finset.mem_univ v))).2⟩,
          by ext v; rfl⟩)
    rw [hbij, Finset.card_pi]
  have hT : ∀ v : Fin n, (T v).card =
      (((Finset.univ.erase v).powersetCard k).filter fun s ↦ P v s).card := fun v ↦
    Finset.card_bij (fun s _ ↦ s.1)
      (fun s hs ↦ Finset.mem_filter.mpr ⟨s.2, (Finset.mem_filter.mp hs).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun s hs ↦ ⟨⟨s, (Finset.mem_filter.mp hs).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hs).2⟩, rfl⟩)
  rw [kOutProb_real_setOf hk, hcard, card_outChoice, Nat.cast_prod, Nat.cast_pow,
    show (((n - 1).choose k : ℝ) ^ n) = ∏ _v : Fin n, (((n - 1).choose k : ℕ) : ℝ) from by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin], ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun v _ ↦ by rw [hT v]

private lemma choose_superset_ratio {n k d : ℕ} (hd : d ≤ k) (hk : k ≤ n - 1) :
    (((n - 1 - d).choose (k - d) : ℕ) : ℝ) / (((n - 1).choose k : ℕ) : ℝ) =
      ((k.descFactorial d : ℕ) : ℝ) / (((n - 1).descFactorial d : ℕ) : ℝ) := by
  have hnat : (n - 1 - d).choose (k - d) * (n - 1).descFactorial d =
      k.descFactorial d * (n - 1).choose k := by
    apply Nat.mul_right_cancel
      (Nat.mul_pos (Nat.factorial_pos (k - d)) (Nat.factorial_pos (n - 1 - k)))
    have hsub : n - 1 - d - (k - d) = n - 1 - k := by omega
    calc (n - 1 - d).choose (k - d) * (n - 1).descFactorial d *
          ((k - d).factorial * (n - 1 - k).factorial)
        = ((n - 1 - d).choose (k - d) * (k - d).factorial * (n - 1 - k).factorial) *
            (n - 1).descFactorial d := by ring
      _ = (n - 1 - d).factorial * (n - 1).descFactorial d := by
          rw [← hsub, Nat.choose_mul_factorial_mul_factorial (by omega)]
      _ = (n - 1).factorial := Nat.factorial_mul_descFactorial (hd.trans hk)
      _ = (n - 1).choose k * k.factorial * (n - 1 - k).factorial :=
          (Nat.choose_mul_factorial_mul_factorial hk).symm
      _ = k.descFactorial d * (n - 1).choose k * ((k - d).factorial * (n - 1 - k).factorial) := by
          rw [← Nat.factorial_mul_descFactorial hd]; ring
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')
    (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (hd.trans hk)).ne')]
  exact_mod_cast hnat

private lemma kOutProb_forall_subset_pow_le {n k : ℕ} (hk : k ≤ n - 1)
    (reqs : Fin n → Finset (Fin n)) (hreq_card : ∀ v, (reqs v).card ≤ k)
    (hreq_ne : ∀ v, v ∉ reqs v) :
    (kOutProb n k).real {S : OutChoice n k | ∀ v, reqs v ⊆ (S v).1} ≤
      ((k : ℝ) / ((n : ℝ) - 1)) ^ (∑ v : Fin n, (reqs v).card) := by
  classical
  rw [kOutProb_pi_eq hk (fun v s ↦ reqs v ⊆ s)]
  have hterm : ∀ v : Fin n,
      ((((Finset.univ.erase v).powersetCard k).filter fun s ↦ reqs v ⊆ s).card : ℝ) /
        (((n - 1).choose k : ℕ) : ℝ) ≤
      ((k : ℝ) / ((n : ℝ) - 1)) ^ (reqs v).card := fun v ↦ by
    have hsub : reqs v ⊆ Finset.univ.erase v := fun u hu ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ hreq_ne v (heq ▸ hu), Finset.mem_univ _⟩
    have hbij : (((Finset.univ.erase v).powersetCard k).filter fun s ↦ reqs v ⊆ s).card =
        (((Finset.univ.erase v) \ reqs v).powersetCard (k - (reqs v).card)).card :=
      Finset.card_bij (fun s _ ↦ s \ reqs v)
        (fun s hs ↦ Finset.mem_powersetCard.mpr
          ⟨Finset.sdiff_subset_sdiff
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).1 Finset.Subset.rfl, by
            rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hs).2,
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2]⟩)
        (fun s₁ hs₁ s₂ hs₂ h ↦ by
          have hs1 : reqs v ⊆ s₁ := (Finset.mem_filter.mp hs₁).2
          have hs2 : reqs v ⊆ s₂ := (Finset.mem_filter.mp hs₂).2
          rw [← Finset.sdiff_union_of_subset hs1, ← Finset.sdiff_union_of_subset hs2, h])
        (fun t ht ↦ by
          rw [Finset.mem_powersetCard] at ht
          have hdisj : Disjoint t (reqs v) := Disjoint.mono_left ht.1 Finset.sdiff_disjoint
          exact ⟨t ∪ reqs v, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.union_subset (ht.1.trans Finset.sdiff_subset) hsub,
              by rw [Finset.card_union_of_disjoint hdisj, ht.2, Nat.sub_add_cancel (hreq_card v)]⟩,
            Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩)
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hsub,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
      choose_superset_ratio (hreq_card v) hk]
    have hle := descFactorial_div_le_pow hk ((hreq_card v).trans hk) (d := (reqs v).card)
    by_cases hn1 : 1 ≤ n
    · rwa [Nat.cast_sub hn1, Nat.cast_one] at hle
    · have hk0 : k = 0 := by omega
      have hd0 : (reqs v).card = 0 := by have := hreq_card v; omega
      simp [hk0, hd0]
  calc ∏ v : Fin n, _ ≤ ∏ v : Fin n, ((k : ℝ) / ((n : ℝ) - 1)) ^ (reqs v).card := by
        gcongr with v _; exact hterm v
    _ = ((k : ℝ) / ((n : ℝ) - 1)) ^ (∑ v : Fin n, (reqs v).card) := by
        rw [Finset.prod_pow_eq_pow_sum]

/-- Probability upper bound `(k / (n - 1))^|D|` for a set `D` of directed edges to be chosen
by `S` in `G_{k-out}(n)`. -/
theorem kOutProb_directed_edges_le {n k : ℕ} (hk : k ≤ n - 1)
    (D : Finset (Fin n × Fin n)) (hloop : ∀ p ∈ D, p.1 ≠ p.2)
    (hdeg : ∀ v, (D.filter fun p ↦ p.1 = v).card ≤ k) :
    (kOutProb n k).real {S : OutChoice n k | ∀ p ∈ D, p.2 ∈ (S p.1).1} ≤
      ((k : ℝ) / ((n : ℝ) - 1)) ^ D.card := by
  let reqs : Fin n → Finset (Fin n) := fun v ↦ (D.filter fun p ↦ p.1 = v).image Prod.snd
  have heq : {S : OutChoice n k | ∀ p ∈ D, p.2 ∈ (S p.1).1} =
      {S : OutChoice n k | ∀ v, reqs v ⊆ (S v).1} := by
    ext S; simp only [reqs, Finset.subset_iff, Finset.mem_image, Finset.mem_filter]
    exact ⟨by rintro h v u ⟨p, ⟨hp, rfl⟩, rfl⟩; exact h p hp,
      fun h ⟨a, b⟩ hp ↦ h a ⟨(a, b), ⟨hp, rfl⟩, rfl⟩⟩
  have hcard_eq : ∀ v, (reqs v).card = (D.filter fun p ↦ p.1 = v).card := fun v ↦
    Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ h ↦
      Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h
  have hsum : ∑ v : Fin n, (reqs v).card = D.card := by
    simp_rw [hcard_eq]
    rw [← Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ ↦ Finset.mem_univ _)]
  rw [heq, ← hsum]
  exact kOutProb_forall_subset_pow_le hk reqs (fun v ↦ hcard_eq v ▸ hdeg v) (fun v hv ↦ by
    obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hv
    exact hloop p (Finset.mem_filter.mp hp).1 ((Finset.mem_filter.mp hp).2.trans hpeq.symm))

/-- Standard binomial upper bound `choose N r ≤ (e * N / r)^r` for `0 < r`. -/
theorem nat_choose_le_exp_pow (N r : ℕ) (hr : 0 < r) :
    (N.choose r : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (r : ℝ)) ^ r := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hterm : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ Real.exp (r : ℝ) :=
    Real.pow_div_factorial_le_exp (x := (r : ℝ)) (Nat.cast_nonneg r) r
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hchoose : (N.choose r : ℝ) * (r.factorial : ℝ) ≤ (N : ℝ) ^ r := by
    have h1 : N.choose r * r.factorial = N.descFactorial r := by
      rw [Nat.mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose N r).symm
    exact_mod_cast h1 ▸ Nat.descFactorial_le_pow N r
  have hpow_exp : Real.exp (r : ℝ) = (Real.exp 1) ^ r := by rw [← Real.exp_nat_mul, mul_one]
  calc (N.choose r : ℝ) ≤ (N : ℝ) ^ r / (r.factorial : ℝ) := (le_div_iff₀ hfac_pos).mpr hchoose
    _ = ((N : ℝ) / (r : ℝ)) ^ r * ((r : ℝ) ^ r / (r.factorial : ℝ)) := by
          rw [div_pow]; field_simp [hrpos.ne', hfac_pos.ne']
    _ ≤ ((N : ℝ) / (r : ℝ)) ^ r * Real.exp (r : ℝ) := by gcongr
    _ = (Real.exp 1 * (N : ℝ) / (r : ℝ)) ^ r := by rw [hpow_exp, mul_div_assoc, mul_pow, mul_comm]

/-- Probability that two distinct edge slots receive the same colour under an equitable
colouring with each colour class of size at most `3`. -/
theorem card_colorAssign_eq_color_le {n k q : ℕ} (hq : 0 < q)
    (hbound : ∀ c : Fin q,
      (Finset.univ.filter fun i : Fin (k * n) ↦ equitableColor (k * n) q hq i = c).card ≤ 3)
    {e₁ e₂ : Fin n × Fin k} (he : e₁ ≠ e₂) :
    ((Finset.univ.filter fun π : ColorAssign n k ↦
        equitableColor (k * n) q hq (π.symm e₁) =
          equitableColor (k * n) q hq (π.symm e₂)).card : ℝ) /
      (Fintype.card (ColorAssign n k) : ℝ) ≤ 2 / ((k * n : ℕ) - 1 : ℝ) := by
  classical
  have hge2 : 2 ≤ k * n := by
    by_contra hlt
    have : Fintype.card (Fin n × Fin k) < 2 := by
      simpa [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] using hlt
    exact he ((@Fintype.card_le_one_iff_subsingleton _ _).mp (by omega) |>.elim e₁ e₂)
  let fib (i₁ i₂ : Fin (k * n)) : Finset (ColorAssign n k) :=
    Finset.univ.filter fun π ↦ π.symm e₁ = i₁ ∧ π.symm e₂ = i₂
  have hfib_eq : ∀ {i₁ i₂ j₁ j₂ : Fin (k * n)}, i₁ ≠ i₂ → j₁ ≠ j₂ →
      (fib i₁ i₂).card = (fib j₁ j₂).card := fun {i₁ i₂ j₁ j₂} hi hj ↦ by
    let τ₁ := Equiv.swap i₁ j₁; let τ := τ₁.trans (Equiv.swap (τ₁ i₂) j₂)
    have hτ1 : τ i₁ = j₁ := by
      have hne : τ₁ i₁ ≠ τ₁ i₂ := fun h ↦ hi (τ₁.injective h)
      rw [Equiv.swap_apply_left] at hne
      simp only [τ, Equiv.trans_apply, τ₁, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hne hj
    have hτ2 : τ i₂ = j₂ := by simp [τ]
    have hτ_symm1 : τ.symm j₁ = i₁ := by rw [← hτ1, Equiv.symm_apply_apply]
    have hτ_symm2 : τ.symm j₂ = i₂ := by rw [← hτ2, Equiv.symm_apply_apply]
    refine Finset.card_bij (fun π _ ↦ τ.symm.trans π)
      (fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h := (Finset.mem_filter.mp hπ).2
        change τ ((Equiv.symm π) e₁) = j₁ ∧ τ ((Equiv.symm π) e₂) = j₂
        rw [h.1, h.2, hτ1, hτ2]; exact ⟨rfl, rfl⟩⟩)
      (fun _ _ _ _ h ↦ Equiv.ext fun x ↦ by
        simpa using congrArg (fun σ : ColorAssign n k ↦ σ (τ x)) h)
      (fun π hπ ↦ ⟨τ.trans π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h := (Finset.mem_filter.mp hπ).2
        change τ.symm ((Equiv.symm π) e₁) = i₁ ∧ τ.symm ((Equiv.symm π) e₂) = i₂
        rw [h.1, h.2, hτ_symm1, hτ_symm2]; exact ⟨rfl, rfl⟩⟩,
        Equiv.ext fun x ↦ by simp⟩)
  let i₀ : Fin (k * n) := ⟨0, by omega⟩; let i₁ : Fin (k * n) := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let F₀ := (fib i₀ i₁).card
  let pairs : Finset (Fin (k * n) × Fin (k * n)) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hfiber : ∀ (Q : Fin (k * n) × Fin (k * n) → Prop) [DecidablePred Q],
      (Finset.univ.filter fun π : ColorAssign n k ↦ Q (π.symm e₁, π.symm e₂)).card =
        (pairs.filter Q).card * F₀ := fun Q _ ↦ by
    refine (Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun π : ColorAssign n k ↦ Q (π.symm e₁, π.symm e₂))
      (t := pairs.filter Q)
      (f := fun π : ColorAssign n k ↦ (π.symm e₁, π.symm e₂))
      (fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun h ↦ he (π.symm.injective h)⟩,
        (Finset.mem_filter.mp hπ).2⟩)).trans ?_
    calc ∑ p ∈ pairs.filter Q, ((Finset.univ.filter fun π : ColorAssign n k ↦
          Q (π.symm e₁, π.symm e₂)).filter fun π ↦ (π.symm e₁, π.symm e₂) = p).card
        = ∑ p ∈ pairs.filter Q, (fib p.1 p.2).card := Finset.sum_congr rfl fun p hp ↦
            congrArg Finset.card (by
              ext π; have hp' := (Finset.mem_filter.mp hp).2
              simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h.1, h.2]; exact hp', h⟩⟩)
      _ = ∑ _p ∈ pairs.filter Q, F₀ := Finset.sum_congr rfl fun p hp ↦
            hfib_eq (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 h01
      _ = (pairs.filter Q).card * F₀ := by rw [Finset.sum_const, smul_eq_mul]
  have hpart_tot : Fintype.card (ColorAssign n k) = pairs.card * F₀ := by
    simpa using hfiber (fun _ ↦ True)
  let P := pairs.filter fun p ↦
    equitableColor (k * n) q hq p.1 = equitableColor (k * n) q hq p.2
  have hpart_P : (Finset.univ.filter fun π : ColorAssign n k ↦
      equitableColor (k * n) q hq (π.symm e₁) =
        equitableColor (k * n) q hq (π.symm e₂)).card = P.card * F₀ :=
    hfiber fun p ↦ equitableColor (k * n) q hq p.1 = equitableColor (k * n) q hq p.2
  have hpairs_card : pairs.card = (k * n) * (k * n - 1) := by
    rw [show pairs = (Finset.univ : Finset (Fin (k * n))).offDiag from by
      ext ⟨a, b⟩; simp [pairs, Finset.mem_offDiag], Finset.offDiag_card, Finset.card_univ,
      Fintype.card_fin]
    cases hc : k * n <;> simp_all [Nat.mul_succ]
  have hP_le : P.card ≤ 2 * (k * n) := by
    have hP_sub : P ⊆ (Finset.univ.sigma fun a : Fin (k * n) ↦
        (Finset.univ.filter fun b : Fin (k * n) ↦
          equitableColor (k * n) q hq b = equitableColor (k * n) q hq a).erase a).image
        (fun x ↦ (x.1, x.2)) := fun ⟨a, b⟩ hp ↦ by
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      exact Finset.mem_image.mpr ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_erase.mpr ⟨hp.1.2.symm, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hp.2.symm⟩⟩⟩, rfl⟩
    refine (Finset.card_le_card hP_sub).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_sigma]
    calc ∑ a : Fin (k * n), ((Finset.univ.filter fun b : Fin (k * n) ↦
            equitableColor (k * n) q hq b = equitableColor (k * n) q hq a).erase a).card
        ≤ ∑ _a : Fin (k * n), 2 := Finset.sum_le_sum fun a _ ↦ by
          have hmem : a ∈ Finset.univ.filter fun b : Fin (k * n) ↦
              equitableColor (k * n) q hq b = equitableColor (k * n) q hq a :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          rw [Finset.card_erase_of_mem hmem]
          exact Nat.sub_le_of_le_add (hbound _)
      _ = 2 * (k * n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hF0_pos : (0 : ℝ) < (F₀ : ℝ) := by
    have htot := Fintype.card_pos_iff.mpr (nonempty_colorAssign n k)
    rw [hpart_tot] at htot; exact Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left htot)
  have hkn_pos : (0 : ℝ) < ((k * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k * n)
  have hkn1_pos : (0 : ℝ) < ((k * n : ℕ) - 1 : ℝ) := by
    have : (1 : ℝ) < ((k * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < k * n)
    linarith
  rw [hpart_P, hpart_tot, hpairs_card, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ k * n), Nat.cast_one]
  calc (P.card : ℝ) * (F₀ : ℝ) / (((k * n : ℕ) : ℝ) * ((k * n : ℕ) - 1 : ℝ) * (F₀ : ℝ))
      ≤ (2 * ((k * n : ℕ) : ℝ)) * (F₀ : ℝ) /
          (((k * n : ℕ) : ℝ) * ((k * n : ℕ) - 1 : ℝ) * (F₀ : ℝ)) := by
          gcongr; exact_mod_cast hP_le
    _ = 2 / ((k * n : ℕ) - 1 : ℝ) := by field_simp [hkn_pos.ne', hkn1_pos.ne', hF0_pos.ne']

end Helpers

/-! ### Connectedness of $G_{k\text{-out}}$ -/

section Connectedness

private lemma choose_div_choose_eq_descFactorial_div (a b k : ℕ) :
    (a.choose k : ℝ) / (b.choose k : ℝ) =
      (a.descFactorial k : ℝ) / (b.descFactorial k : ℝ) := by
  have h1 : a.choose k * k.factorial = a.descFactorial k := by
    rw [Nat.mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose a k).symm
  have h2 : b.choose k * k.factorial = b.descFactorial k := by
    rw [Nat.mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose b k).symm
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
  rw [← h1, ← h2, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hfac]

private lemma exists_closed_set_of_not_connected {n k : ℕ} (hn : 1 ≤ n)
    {S : OutChoice n k} (hnc : ¬ (outGraph S).Connected) :
    ∃ U : Finset (Fin n), k + 1 ≤ U.card ∧ U.card ≤ n / 2 ∧
      (∀ v ∈ U, (S v).1 ⊆ U) ∧ (∀ v ∉ U, (S v).1 ⊆ Uᶜ) := by
  classical
  have hVne : V(outGraph S).Nonempty := by
    rw [vertexSet_outGraph]; exact ⟨⟨0, hn⟩, Set.mem_univ _⟩
  rw [connected_iff_forall_reachable] at hnc
  push Not at hnc
  obtain ⟨x, y, _, _, hnot⟩ := hnc hVne
  let R : Finset (Fin n) := Finset.univ.filter fun u ↦ (outGraph S).Reachable x u
  have hxR : x ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Reachable.refl (by rw [vertexSet_outGraph]; exact Set.mem_univ _)⟩
  have hyR : y ∉ R := fun h ↦ by rw [Finset.mem_filter] at h; exact hnot h.2
  have hR_closed : ∀ u ∈ R, (S u).1 ⊆ R := fun u hu w hw ↦ by
    obtain ⟨j, hj⟩ := (outNeighbor_mem_iff_exists S u w).mp hw
    have hlink := (outGraph_isLink S (u, j) u w).mpr (Or.inl ⟨rfl, hj.symm⟩)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.trans hlink.reachable⟩
  have hRc_closed : ∀ u ∉ R, (S u).1 ⊆ Rᶜ := fun u hu w hw ↦ by
    obtain ⟨j, hj⟩ := (outNeighbor_mem_iff_exists S u w).mp hw
    have hlink := (outGraph_isLink S (u, j) w u).mpr (Or.inr ⟨rfl, hj.symm⟩)
    rw [Finset.mem_compl]
    exact fun hwR ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hwR).2.trans hlink.reachable⟩)
  by_cases hhalf : R.card ≤ n / 2
  · refine ⟨R, ?_, hhalf, hR_closed, hRc_closed⟩
    have hsub : (S x).1 ⊆ R.erase x := fun w hw ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (S x).2).1 (h ▸ hw))).1 rfl,
        hR_closed x hxR hw⟩
    have h1 := Nat.lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hxR)
    have hSk : (S x).1.card = k := (Finset.mem_powersetCard.mp (S x).2).2
    omega
  · have hRc_le : Rᶜ.card ≤ n / 2 := by rw [Finset.card_compl, Fintype.card_fin]; omega
    have hyRc : y ∈ Rᶜ := Finset.mem_compl.mpr hyR
    refine ⟨Rᶜ, ?_, hRc_le, fun u hu ↦ hRc_closed u (Finset.mem_compl.mp hu),
      fun u hu ↦ by simpa using hR_closed u (by simpa using hu)⟩
    have hsub : (S y).1 ⊆ Rᶜ.erase y := fun w hw ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (S y).2).1 (h ▸ hw))).1 rfl,
        Finset.mem_compl.mpr (by have hmem := hRc_closed y hyR hw; rwa [Finset.mem_compl] at hmem)⟩
    have h1 := Nat.lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hyRc)
    have hSk : (S y).1.card = k := (Finset.mem_powersetCard.mp (S y).2).2
    omega

private lemma kOutProb_closed_set_le {n k : ℕ} (hk : k ≤ n - 1)
    (U : Finset (Fin n)) (hU1 : 1 ≤ U.card) (hU2 : U.card ≤ n - 1) :
    (kOutProb n k).real {S : OutChoice n k | (∀ v ∈ U, (S v).1 ⊆ U) ∧ (∀ v ∉ U, (S v).1 ⊆ Uᶜ)} ≤
      ((U.card : ℝ) / (n : ℝ)) ^ (k * U.card) *
        (1 - (U.card : ℝ) / (n : ℝ)) ^ (k * (n - U.card)) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let P : Fin n → Finset (Fin n) → Prop := fun v s ↦ if v ∈ U then s ⊆ U else s ⊆ Uᶜ
  have heq : {S : OutChoice n k | (∀ v ∈ U, (S v).1 ⊆ U) ∧ (∀ v ∉ U, (S v).1 ⊆ Uᶜ)} =
      {S : OutChoice n k | ∀ v, P v (S v).1} := by
    ext S; simp only [P]; constructor
    · rintro ⟨h1, h2⟩ v; split_ifs with hv <;> [exact h1 v hv; exact h2 v hv]
    · intro h; exact ⟨fun v hv ↦ by simpa [hv] using h v, fun v hv ↦ by simpa [hv] using h v⟩
  rw [heq, kOutProb_pi_eq hk P]
  have hn2 : 2 ≤ n := by omega
  have hn1p : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hsub_rat : ∀ a : ℕ, 1 ≤ a → a ≤ n →
      (((a - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ k ≤ ((a : ℝ) / (n : ℝ)) ^ k := fun a ha han ↦ by
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [div_le_div_iff₀ hn1p hn_pos]
    exact_mod_cast (by zify [ha, hn1]; nlinarith : (a - 1) * n ≤ a * (n - 1))
  have hterm_in : ∀ v ∈ U,
      ((((Finset.univ.erase v).powersetCard k).filter fun s ↦ P v s).card : ℝ) /
        (((n - 1).choose k : ℕ) : ℝ) ≤ ((U.card : ℝ) / (n : ℝ)) ^ k := fun v hv ↦ by
    have hfilt : ((Finset.univ.erase v).powersetCard k).filter (fun s ↦ P v s) =
        (U.erase v).powersetCard k := by
      ext s; simp only [Finset.mem_filter, Finset.mem_powersetCard, P, hv, ↓reduceIte]
      exact ⟨fun ⟨⟨hs1, hsc⟩, hsU⟩ ↦ ⟨Finset.subset_erase.mpr
        ⟨hsU, fun hv' ↦ (Finset.subset_erase.mp hs1).2 hv'⟩, hsc⟩,
        fun ⟨hsU, hsc⟩ ↦ ⟨⟨hsU.trans (Finset.erase_subset_erase _ (Finset.subset_univ _)), hsc⟩,
          hsU.trans (Finset.erase_subset _ _)⟩⟩
    rw [hfilt, Finset.card_powersetCard, Finset.card_erase_of_mem hv,
      choose_div_choose_eq_descFactorial_div]
    have hle1 := descFactorial_div_le_pow (a := U.card - 1) (b := n - 1) (d := k)
      (Nat.sub_le_sub_right (Finset.card_le_univ U |>.trans_eq (Fintype.card_fin n)) 1) hk
    exact hle1.trans (hsub_rat U.card hU1 (by simpa using Finset.card_le_univ U))
  have hterm_out : ∀ v ∉ U,
      ((((Finset.univ.erase v).powersetCard k).filter fun s ↦ P v s).card : ℝ) /
        (((n - 1).choose k : ℕ) : ℝ) ≤ (1 - (U.card : ℝ) / (n : ℝ)) ^ k := fun v hv ↦ by
    have hfilt : ((Finset.univ.erase v).powersetCard k).filter (fun s ↦ P v s) =
        (Uᶜ.erase v).powersetCard k := by
      ext s; simp only [Finset.mem_filter, Finset.mem_powersetCard, P, hv, ↓reduceIte]
      exact ⟨fun ⟨⟨hs1, hsc⟩, hsU⟩ ↦ ⟨Finset.subset_erase.mpr
        ⟨hsU, fun hv' ↦ (Finset.subset_erase.mp hs1).2 hv'⟩, hsc⟩,
        fun ⟨hsU, hsc⟩ ↦ ⟨⟨hsU.trans (Finset.erase_subset_erase _ (Finset.subset_univ _)), hsc⟩,
          hsU.trans (Finset.erase_subset _ _)⟩⟩
    have hvUc : v ∈ Uᶜ := Finset.mem_compl.mpr hv
    have hUc_card : Uᶜ.card = n - U.card := by rw [Finset.card_compl, Fintype.card_fin]
    rw [hfilt, Finset.card_powersetCard, Finset.card_erase_of_mem hvUc, hUc_card,
      choose_div_choose_eq_descFactorial_div]
    have hle1 := descFactorial_div_le_pow (a := n - U.card - 1) (b := n - 1) (d := k)
      (by omega) hk
    have hle2 := hsub_rat (n - U.card) (by omega) (Nat.sub_le _ _)
    have hcast : ((n - U.card : ℕ) : ℝ) / (n : ℝ) = 1 - (U.card : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub (by omega : U.card ≤ n)]; field_simp [hn_pos.ne']
    rw [hcast] at hle2
    exact hle1.trans hle2
  let f : Fin n → ℝ := fun v ↦
    ((((Finset.univ.erase v).powersetCard k).filter fun s ↦ P v s).card : ℝ) /
      (((n - 1).choose k : ℕ) : ℝ)
  change ∏ v : Fin n, f v ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v ↦ v ∈ U)]
  have hU_eq : Finset.univ.filter (fun v ↦ v ∈ U) = U := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hUc_eq : Finset.univ.filter (fun v ↦ ¬ v ∈ U) = Uᶜ := by
    rw [Finset.filter_not, hU_eq, Finset.compl_eq_univ_sdiff]
  rw [hU_eq, hUc_eq]
  have hp1 : ∏ v ∈ U, f v ≤ ∏ _v ∈ U, ((U.card : ℝ) / (n : ℝ)) ^ k := by
    gcongr with v hv; exact hterm_in v hv
  have hp2 : ∏ v ∈ Uᶜ, f v ≤ ∏ _v ∈ Uᶜ, (1 - (U.card : ℝ) / (n : ℝ)) ^ k := by
    gcongr with v hv; exact hterm_out v (Finset.mem_compl.mp hv)
  calc (∏ v ∈ U, f v) * (∏ v ∈ Uᶜ, f v)
      ≤ (∏ _v ∈ U, ((U.card : ℝ) / (n : ℝ)) ^ k) *
          (∏ _v ∈ Uᶜ, (1 - (U.card : ℝ) / (n : ℝ)) ^ k) :=
        mul_le_mul hp1 hp2 (Finset.prod_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _)
          (Nat.cast_nonneg _)) (Finset.prod_nonneg fun _ _ ↦ by positivity)
    _ = ((U.card : ℝ) / (n : ℝ)) ^ (k * U.card) *
          (1 - (U.card : ℝ) / (n : ℝ)) ^ (k * (n - U.card)) := by
        rw [Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin,
          ← pow_mul, ← pow_mul]

/-- Binomial-term bound `(n choose s) * (s/n)^s * (1 - s/n)^(n-s) ≤ 1`. -/
theorem choose_mul_prob_pow_le_one (n s : ℕ) (hs : s ≤ n) (hn : 1 ≤ n) :
    (n.choose s : ℝ) * ((s : ℝ) / (n : ℝ)) ^ s * (1 - (s : ℝ) / (n : ℝ)) ^ (n - s) ≤ 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let p : ℝ := (s : ℝ) / (n : ℝ)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : 0 ≤ 1 - p := by
    have : (s : ℝ) ≤ n := by exact_mod_cast hs
    rw [sub_nonneg, div_le_one hn_pos]; exact this
  have hsum : (p + (1 - p)) ^ n = ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) := by
    rw [add_pow]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h1 : (p + (1 - p)) ^ n = 1 := by simp
  conv_rhs => rw [← h1, hsum]
  exact Finset.single_le_sum (f := fun i ↦ (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i))
    (fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)) (pow_nonneg hp1 _))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))

private lemma pow_six_le_two_pow (t : ℕ) (ht : 30 ≤ t) : t ^ 6 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h6 : (m + 1) ^ 6 ≤ 2 * m ^ 6 := by
      have h10 : 10 * (m + 1) ≤ 11 * m := by omega
      have hpow := Nat.pow_le_pow_left h10 6
      have h11 : (11 : ℕ) ^ 6 ≤ 2 * 10 ^ 6 := by norm_num
      have hmul : 10 ^ 6 * (m + 1) ^ 6 ≤ 10 ^ 6 * (2 * m ^ 6) := by
        calc 10 ^ 6 * (m + 1) ^ 6 = (10 * (m + 1)) ^ 6 := by ring
          _ ≤ (11 * m) ^ 6 := hpow
          _ = 11 ^ 6 * m ^ 6 := by ring
          _ ≤ 2 * 10 ^ 6 * m ^ 6 := Nat.mul_le_mul_right _ h11
          _ = 10 ^ 6 * (2 * m ^ 6) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by norm_num)
    calc (m + 1) ^ 6 ≤ 2 * m ^ 6 := h6
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ']

private lemma div_pow_le_27_div_cube {n s : ℕ} (hn : 900 ≤ n) (hs1 : 3 ≤ s) (hs2 : s ≤ n / 2) :
    ((s : ℝ) / (n : ℝ)) ^ s ≤ 27 / (n : ℝ) ^ 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsn : (s : ℝ) / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    exact_mod_cast (by omega : s * 2 ≤ 1 * n)
  have hsn1 : (s : ℝ) / (n : ℝ) ≤ 1 := hsn.trans (by norm_num)
  by_cases hs3 : s = 3
  · subst hs3; ring_nf; exact le_rfl
  · by_cases hs4 : s = 4
    · subst hs4
      have h900 : (900 : ℝ) ≤ n := by exact_mod_cast hn
      calc ((4 : ℝ) / (n : ℝ)) ^ 4 = (256 / (n : ℝ)) / (n : ℝ) ^ 3 := by ring
        _ ≤ 27 / (n : ℝ) ^ 3 := by gcongr; rw [div_le_iff₀ hn_pos]; linarith
    · by_cases hs5 : s = 5
      · subst hs5
        have h900 : (900 : ℝ) ≤ n := by exact_mod_cast hn
        calc ((5 : ℝ) / (n : ℝ)) ^ 5 = (3125 / (n : ℝ) ^ 2) / (n : ℝ) ^ 3 := by ring
          _ ≤ 27 / (n : ℝ) ^ 3 := by
              gcongr; rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]; nlinarith
      · have hs6 : 6 ≤ s := by omega
        by_cases hsq : s * s ≤ n
        · have hle6 : ((s : ℝ) / (n : ℝ)) ^ s ≤ ((s : ℝ) / (n : ℝ)) ^ 6 :=
            pow_le_pow_of_le_one (by positivity) hsn1 hs6
          have hsn3 : ((s : ℝ) * (s : ℝ)) ^ 3 ≤ (n : ℝ) ^ 3 := by
            gcongr; exact_mod_cast hsq
          calc ((s : ℝ) / (n : ℝ)) ^ s ≤ ((s : ℝ) / (n : ℝ)) ^ 6 := hle6
            _ = ((s : ℝ) * (s : ℝ)) ^ 3 / (n : ℝ) ^ 6 := by ring
            _ ≤ (n : ℝ) ^ 3 / (n : ℝ) ^ 6 := by gcongr
            _ = 1 / (n : ℝ) ^ 3 := by field_simp [hn_pos.ne']
            _ ≤ 27 / (n : ℝ) ^ 3 := by gcongr; norm_num
        · have hlt : n < s * s := by omega
          have hs30 : 30 ≤ s := by nlinarith
          have hn3_le : (n : ℝ) ^ 3 ≤ 2 ^ s := by
            have h1 : n ^ 3 ≤ s ^ 6 := by
              calc n ^ 3 ≤ (s * s) ^ 3 := Nat.pow_le_pow_left hlt.le 3
                _ = s ^ 6 := by ring
            exact_mod_cast h1.trans (pow_six_le_two_pow s hs30)
          calc ((s : ℝ) / (n : ℝ)) ^ s ≤ (1 / 2 : ℝ) ^ s := pow_le_pow_left₀ (by positivity) hsn s
            _ = 1 / (2 : ℝ) ^ s := by rw [one_div, inv_pow, one_div]
            _ ≤ 1 / (n : ℝ) ^ 3 := one_div_le_one_div_of_le (by positivity) hn3_le
            _ ≤ 27 / (n : ℝ) ^ 3 := by gcongr; norm_num

/-- For every fixed $k \ge 2$, $G_{k\text{-out}}(n)$ is connected w.h.p. -/
theorem outGraph_connected_whp (k : ℕ) (hk2 : 2 ≤ k) :
    Whp fun n ↦ (kOutProb n k).real {S | (outGraph S).Connected} := by
  apply Whp.of_one_sub_tendsto_zero
  have htend : Filter.Tendsto (fun n : ℕ ↦ (27 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
    have : IsProbabilityMeasure (kOutProb n k) := isProbabilityMeasure_kOutProb (by omega)
    linarith [measureReal_le_one (μ := kOutProb n k) (s := {S | (outGraph S).Connected})]
  · filter_upwards [Filter.eventually_ge_atTop (max 900 (2 * k + 3))] with n hn
    have hn900 : 900 ≤ n := le_trans (le_max_left _ _) hn
    have hnk : k ≤ n - 1 := by have := le_trans (le_max_right _ _) hn; omega
    have : IsProbabilityMeasure (kOutProb n k) := isProbabilityMeasure_kOutProb hnk
    rw [show {S : OutChoice n k | (outGraph S).Connected} =
        ({S : OutChoice n k | ¬ (outGraph S).Connected})ᶜ from by ext S; simp,
      measureReal_compl MeasurableSet.of_discrete, measureReal_def, measure_univ,
      ENNReal.toReal_one, sub_sub_cancel]
    change (kOutProb n k).real {S | ¬ (outGraph S).Connected} ≤ 27 / (n : ℝ)
    let closedSet (U : Finset (Fin n)) : Set (OutChoice n k) :=
      {S | (∀ v ∈ U, (S v).1 ⊆ U) ∧ (∀ v ∉ U, (S v).1 ⊆ Uᶜ)}
    have hsub : {S : OutChoice n k | ¬ (outGraph S).Connected} ⊆
        ⋃ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter
          (fun U ↦ k + 1 ≤ U.card ∧ U.card ≤ n / 2), closedSet U := fun S hnc ↦ by
      obtain ⟨U, h1, h2, h3, h4⟩ := exists_closed_set_of_not_connected (by omega) hnc
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩) ⟨h3, h4⟩
    calc (kOutProb n k).real {S | ¬ (outGraph S).Connected}
        ≤ (kOutProb n k).real (⋃ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter
            (fun U ↦ k + 1 ≤ U.card ∧ U.card ≤ n / 2), closedSet U) :=
          measureReal_mono (h₂ := measure_ne_top _ _) hsub
      _ ≤ ∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter
            (fun U ↦ k + 1 ≤ U.card ∧ U.card ≤ n / 2), (kOutProb n k).real (closedSet U) :=
          measureReal_biUnion_finset_le _ _
      _ = ∑ s ∈ Finset.Icc (k + 1) (n / 2),
            ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
              (kOutProb n k).real (closedSet U) := by
          rw [← Finset.sum_biUnion]
          · refine Finset.sum_congr (by
              ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
                Finset.mem_Icc, Finset.mem_powersetCard]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨U.card, ⟨h1, h2⟩, Finset.subset_univ _, rfl⟩,
                fun ⟨s, ⟨h1, h2⟩, _, hcard⟩ ↦ hcard ▸ ⟨h1, h2⟩⟩) fun _ _ ↦ rfl
          · intro s₁ _ s₂ _ hne
            exact Finset.disjoint_left.mpr fun U h1 h2 ↦ hne
              ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
      _ ≤ ∑ s ∈ Finset.Icc (k + 1) (n / 2), (27 : ℝ) / (n : ℝ) ^ 3 := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          rw [Finset.mem_Icc] at hs
          have hsn : s ≤ n := hs.2.trans (Nat.div_le_self _ _)
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hchoose := choose_mul_prob_pow_le_one n s hsn (by omega)
          have hp0 : 0 ≤ (s : ℝ) / (n : ℝ) := by positivity
          have hp1 : 0 ≤ 1 - (s : ℝ) / (n : ℝ) := by
            rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast hsn
          have hterm_s : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
              (kOutProb n k).real (closedSet U) ≤
                ((s : ℝ) / (n : ℝ)) ^ (k * s) * (1 - (s : ℝ) / (n : ℝ)) ^ (k * (n - s)) :=
            fun U hU ↦ by
              have hUc : U.card = s := (Finset.mem_powersetCard.mp hU).2
              simpa [hUc] using kOutProb_closed_set_le hnk U (by omega) (by omega)
          calc ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
                (kOutProb n k).real (closedSet U)
              ≤ ∑ _U ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
                  (((s : ℝ) / (n : ℝ)) ^ (k * s) * (1 - (s : ℝ) / (n : ℝ)) ^ (k * (n - s))) :=
                Finset.sum_le_sum hterm_s
            _ = (n.choose s : ℝ) * (((s : ℝ) / (n : ℝ)) ^ s *
                  (1 - (s : ℝ) / (n : ℝ)) ^ (n - s)) ^ k := by
                rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, mul_pow, ← pow_mul, ← pow_mul, mul_comm s k, mul_comm (n - s) k]
            _ = ((n.choose s : ℝ) * ((s : ℝ) / (n : ℝ)) ^ s *
                  (1 - (s : ℝ) / (n : ℝ)) ^ (n - s)) *
                  (((s : ℝ) / (n : ℝ)) ^ s * (1 - (s : ℝ) / (n : ℝ)) ^ (n - s)) ^ (k - 1) := by
                have hk1 : k = 1 + (k - 1) := by omega
                conv_lhs => rw [hk1, pow_add, pow_one]
                ring
            _ ≤ 1 * (((s : ℝ) / (n : ℝ)) ^ s * (1 - (s : ℝ) / (n : ℝ)) ^ (n - s)) ^ (k - 1) := by
                gcongr
            _ ≤ ((s : ℝ) / (n : ℝ)) ^ s := by
                rw [one_mul]
                have hbase_le : ((s : ℝ) / (n : ℝ)) ^ s * (1 - (s : ℝ) / (n : ℝ)) ^ (n - s) ≤
                    ((s : ℝ) / (n : ℝ)) ^ s := by
                  have h1 : (1 - (s : ℝ) / (n : ℝ)) ^ (n - s) ≤ 1 :=
                    pow_le_one₀ hp1 (by linarith)
                  exact mul_le_of_le_one_right (pow_nonneg hp0 _) h1
                have hle1 : ((s : ℝ) / (n : ℝ)) ^ s * (1 - (s : ℝ) / (n : ℝ)) ^ (n - s) ≤ 1 :=
                  hbase_le.trans (pow_le_one₀ hp0 (by rw [div_le_one hn_pos]; exact_mod_cast hsn))
                exact (pow_le_pow_of_le_one (by positivity) hle1 (by omega : 1 ≤ k - 1)).trans
                  (by rw [pow_one]; exact hbase_le)
            _ ≤ 27 / (n : ℝ) ^ 3 := div_pow_le_27_div_cube hn900 (by omega) hs.2
      _ ≤ (n : ℝ) * (27 / (n : ℝ) ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.Icc (k + 1) (n / 2)).card ≤ n := by
            rw [Nat.card_Icc]; omega
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
      _ = 27 / (n : ℝ) ^ 2 := by
          have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          field_simp [hn0]
      _ ≤ 27 / (n : ℝ) := by
          gcongr; have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
          simpa using pow_le_pow_right₀ this (by omega : 1 ≤ 2)

end Connectedness

end Papers.arxiv_2210_01327
