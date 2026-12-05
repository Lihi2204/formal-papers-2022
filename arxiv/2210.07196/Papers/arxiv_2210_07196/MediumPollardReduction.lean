module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun
   Zhou, "Small subsets with large sumset: Beyond the Cauchy–Davenport bound", arXiv:2210.07196,
   https://arxiv.org/abs/2210.07196, DOI: https://doi.org/10.1017/s0963548324000014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_07196.Defs
public import PaperLib.Combinatorics.Additive.AlmostAllSumsets
public import PaperLib.Combinatorics.Additive.SumsetWalks
public import PaperLib.Combinatorics.Additive.PollardDenseConvolution
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pollard-Type Sumset Reduction for Medium-Sized Subsets in $\mathbb{Z}_p$ and $\mathbb{Z}$

This module proves the probabilistic-and-walk dichotomy underlying Theorem  in
Section 2.2 of Jacob Fox, Sammy Luo, Huy Tuan Pham, and Yunkun Zhou, *Small subsets with large
sumset: Beyond the Cauchy–Davenport bound* (`arXiv:2210.07196`), removing any external unproved
hypothesis and using only standard Lean axioms:

1. **Modular dichotomy (`exists_medium_sumset_or_small_doubling`)**: for all `β, ε_keep, η₂ > 0`,
   there exists `C_red > 0` such that any nonempty equal-sized `A, B ⊆ ZMod p` with
   `#A ≤ ((1 - β) / 2) * p` either yield subsets `A' ⊆ A, B' ⊆ B` of size at most
   `C_red * √(#A)` with `#(A' + B') ≥ 2 * #A - 1`, or yield dense equal-sized subsets
   `A'' ⊆ A, B'' ⊆ B` with `#A'' ≥ (1 - ε_keep) * #A` and `#(A'' + B'') ≤ (2 + η₂) * #A''`.
2. **Integer corollary (`exists_int_medium_sumset_or_small_doubling`)**: the same dichotomy holds
   unconditionally for finite nonempty equal-sized subsets `A, B ⊆ ℤ` by shifting to `[0, M]` and
   embedding into `ZMod p` for a sufficiently large prime `p`.

## Main declarations

* `Papers.arxiv_2210_07196.exists_medium_sumset_or_small_doubling`
* `Papers.arxiv_2210_07196.exists_int_medium_sumset_or_small_doubling`

## Source correspondence

From `main.tex` (`arXiv:2210.07196`, Section 2.2):
* Supporting reduction for  (lines 255–278):
  `exists_medium_sumset_or_small_doubling`, `exists_int_medium_sumset_or_small_doubling`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset Pointwise

namespace Papers.arxiv_2210_07196

/-! ### Binomial Weight Identities, Concavity, and Chernoff Tail Bounds -/

private lemma powerset_disjoint_image_insert {α : Type*} [DecidableEq α]
    {x : α} {s : Finset α} (hx : x ∉ s) :
    Disjoint s.powerset (s.powerset.image (insert x)) ∧
      Set.InjOn (insert x) (s.powerset : Set (Finset α)) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    rw [Finset.mem_image] at hS₂
    rcases hS₂ with ⟨S', _, rfl⟩
    exact hx (Finset.mem_powerset.mp hS₁ (Finset.mem_insert_self x S'))
  · intro S₁ hS₁ S₂ hS₂ heq
    have hx₁ : x ∉ S₁ := fun h ↦ hx (Finset.mem_powerset.mp hS₁ h)
    have hx₂ : x ∉ S₂ := fun h ↦ hx (Finset.mem_powerset.mp hS₂ h)
    have h' := congrArg (fun T ↦ T.erase x) heq
    simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using h'

private lemma sum_powerset_pow_mul_pow_sub {α : Type*} (A : Finset α) (a b : ℝ) :
    ∑ S ∈ A.powerset, a ^ #S * b ^ (#A - #S) = (a + b) ^ #A := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    obtain ⟨hdisj, hinj⟩ := powerset_disjoint_image_insert hx
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have h1 : ∑ S ∈ s.powerset, a ^ #S * b ^ (#(insert x s) - #S) =
        b * ∑ S ∈ s.powerset, a ^ #S * b ^ (#s - #S) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hle : #S ≤ #s := Finset.card_le_card (Finset.mem_powerset.mp hS)
      have hsub : #(insert x s) - #S = (#s - #S) + 1 := by
        rw [Finset.card_insert_of_notMem hx]; omega
      rw [hsub, pow_succ']; ring
    have h2 : ∑ S ∈ s.powerset, a ^ #(insert x S) * b ^ (#(insert x s) - #(insert x S)) =
        a * ∑ S ∈ s.powerset, a ^ #S * b ^ (#s - #S) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hxS : x ∉ S := fun h ↦ hx (Finset.mem_powerset.mp hS h)
      rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hxS,
        Nat.add_sub_add_right, pow_succ']
      ring
    rw [h1, h2, ih, Finset.card_insert_of_notMem hx, pow_succ']
    ring

private noncomputable def bernoulliWeight {α : Type*} (q : ℝ) (A S : Finset α) : ℝ :=
  q ^ #S * (1 - q) ^ (#A - #S)

private lemma bernoulliWeight_nonneg {α : Type*} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (A S : Finset α) : 0 ≤ bernoulliWeight q A S := by
  unfold bernoulliWeight
  exact mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (sub_nonneg.mpr hq1) _)

private lemma sum_bernoulliWeight {α : Type*} (A : Finset α) (q : ℝ) :
    ∑ S ∈ A.powerset, bernoulliWeight q A S = 1 := by
  simpa [bernoulliWeight] using sum_powerset_pow_mul_pow_sub A q (1 - q)

private lemma sum_bernoulliWeight_mul_two_pow {α : Type*} (A : Finset α) (q : ℝ) :
    ∑ S ∈ A.powerset, bernoulliWeight q A S * (2 : ℝ) ^ #S = (1 + q) ^ #A := by
  have hcongr : ∑ S ∈ A.powerset, bernoulliWeight q A S * (2 : ℝ) ^ #S =
      ∑ S ∈ A.powerset, (2 * q) ^ #S * (1 - q) ^ (#A - #S) := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    unfold bernoulliWeight
    rw [mul_pow]; ring
  rw [hcongr, sum_powerset_pow_mul_pow_sub]
  ring_nf

private lemma sum_bernoulliWeight_sdiff {α : Type*} [DecidableEq α]
    (B C : Finset α) (hCB : C ⊆ B) (q : ℝ) :
    ∑ T ∈ (B \ C).powerset, bernoulliWeight q B T = (1 - q) ^ #C := by
  have hcongr : ∑ T ∈ (B \ C).powerset, bernoulliWeight q B T =
      (1 - q) ^ #C * ∑ T ∈ (B \ C).powerset, bernoulliWeight q (B \ C) T := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hTB : T ⊆ B \ C := Finset.mem_powerset.mp hT
    have hcard : #B - #T = (#(B \ C) - #T) + #C := by
      have h1 := Finset.card_sdiff_add_card_eq_card hCB
      have h2 : #T ≤ #(B \ C) := Finset.card_le_card hTB
      omega
    unfold bernoulliWeight
    rw [hcard, pow_add]; ring
  rw [hcongr, sum_bernoulliWeight, mul_one]

private lemma sum_bernoulliWeight_mul_pow_inter {α : Type*} [DecidableEq α]
    (A Ax : Finset α) (q : ℝ) :
    ∑ S ∈ A.powerset, bernoulliWeight q A S * (1 - q) ^ #(S ∩ Ax) = (1 - q ^ 2) ^ #(A ∩ Ax) := by
  induction A using Finset.induction_on with
  | empty => simp [bernoulliWeight]
  | @insert x s hx ih =>
    obtain ⟨hdisj, hinj⟩ := powerset_disjoint_image_insert hx
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have h1 : ∑ S ∈ s.powerset, bernoulliWeight q (insert x s) S * (1 - q) ^ #(S ∩ Ax) =
        (1 - q) * ∑ S ∈ s.powerset, bernoulliWeight q s S * (1 - q) ^ #(S ∩ Ax) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hle : #S ≤ #s := Finset.card_le_card (Finset.mem_powerset.mp hS)
      have hsub : #(insert x s) - #S = (#s - #S) + 1 := by
        rw [Finset.card_insert_of_notMem hx]; omega
      unfold bernoulliWeight
      rw [hsub, pow_succ']; ring
    by_cases hxAx : x ∈ Ax
    · have h2 : ∑ S ∈ s.powerset,
          bernoulliWeight q (insert x s) (insert x S) * (1 - q) ^ #((insert x S) ∩ Ax) =
          (q * (1 - q)) * ∑ S ∈ s.powerset, bernoulliWeight q s S * (1 - q) ^ #(S ∩ Ax) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hxS : x ∉ S := fun h ↦ hx (Finset.mem_powerset.mp hS h)
        have hxSA : x ∉ S ∩ Ax := fun h ↦ hxS (Finset.mem_inter.mp h).1
        have hinter : (insert x S) ∩ Ax = insert x (S ∩ Ax) := by
          ext y
          simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨h, ha⟩ ↦ h.elim (fun heq ↦ Or.inl heq) (fun hS ↦ Or.inr ⟨hS, ha⟩),
            fun h ↦ h.elim (fun heq ↦ ⟨Or.inl heq, heq ▸ hxAx⟩) (fun ⟨hS, ha⟩ ↦ ⟨Or.inr hS, ha⟩)⟩
        unfold bernoulliWeight
        rw [hinter, Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hxS,
          Finset.card_insert_of_notMem hxSA, Nat.add_sub_add_right, pow_succ', pow_succ']
        ring
      have hxs : (insert x s) ∩ Ax = insert x (s ∩ Ax) := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨h, ha⟩ ↦ h.elim (fun heq ↦ Or.inl heq) (fun hs ↦ Or.inr ⟨hs, ha⟩),
          fun h ↦ h.elim (fun heq ↦ ⟨Or.inl heq, heq ▸ hxAx⟩) (fun ⟨hs, ha⟩ ↦ ⟨Or.inr hs, ha⟩)⟩
      have hxs_not : x ∉ s ∩ Ax := fun h ↦ hx (Finset.mem_inter.mp h).1
      rw [h1, h2, ih, hxs, Finset.card_insert_of_notMem hxs_not, pow_succ']; ring
    · have h2 : ∑ S ∈ s.powerset,
          bernoulliWeight q (insert x s) (insert x S) * (1 - q) ^ #((insert x S) ∩ Ax) =
          q * ∑ S ∈ s.powerset, bernoulliWeight q s S * (1 - q) ^ #(S ∩ Ax) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hxS : x ∉ S := fun h ↦ hx (Finset.mem_powerset.mp hS h)
        have hinter : (insert x S) ∩ Ax = S ∩ Ax := by
          ext y; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨h, ha⟩ ↦ ⟨h.resolve_left (fun heq ↦ hxAx (heq ▸ ha)), ha⟩,
            fun ⟨h, ha⟩ ↦ ⟨Or.inr h, ha⟩⟩
        unfold bernoulliWeight
        rw [hinter, Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hxS,
          Nat.add_sub_add_right, pow_succ']
        ring
      have hxs : (insert x s) ∩ Ax = s ∩ Ax := by
        ext y; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨h, ha⟩ ↦ ⟨h.resolve_left (fun heq ↦ hxAx (heq ▸ ha)), ha⟩,
          fun ⟨h, ha⟩ ↦ ⟨Or.inr h, ha⟩⟩
      rw [h1, h2, ih, hxs]; ring

private lemma addConvolution_eq_card_filter_sub {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (x : G) :
    A.addConvolution B x = #{a ∈ A | x - a ∈ B} := by
  have hconv : A.addConvolution B x = #{ab ∈ A ×ˢ B | ab.1 + ab.2 = x} := rfl
  rw [hconv]
  refine Finset.card_nbij' (fun ab ↦ ab.1) (fun a ↦ (a, x - a)) ?_ ?_ ?_ ?_
  · intro ab hab
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hab
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨hab.1.1, (eq_sub_of_add_eq' hab.2).symm ▸ hab.1.2⟩
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_filter] at ha
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha.1, ha.2⟩, add_sub_cancel a x⟩
  · intro ab hab
    rw [Finset.mem_coe, Finset.mem_filter] at hab
    ext
    · rfl
    · exact (eq_sub_of_add_eq' hab.2).symm
  · intro _ _; rfl

private lemma sum_bernoulliWeight_add_mem {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (q : ℝ) (x : G) :
    ∑ S ∈ A.powerset, ∑ T ∈ B.powerset,
      bernoulliWeight q A S * bernoulliWeight q B T * (if x ∈ S + T then (1 : ℝ) else 0) =
      1 - (1 - q ^ 2) ^ (A.addConvolution B x) := by
  have hsplit : ∀ S T : Finset G,
      bernoulliWeight q A S * bernoulliWeight q B T * (if x ∈ S + T then (1 : ℝ) else 0) =
        bernoulliWeight q A S * bernoulliWeight q B T -
          bernoulliWeight q A S * (bernoulliWeight q B T *
            (if x ∉ S + T then (1 : ℝ) else 0)) := fun S T ↦ by
    by_cases hx : x ∈ S + T <;> simp [hx]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have htot : ∑ S ∈ A.powerset, ∑ T ∈ B.powerset,
      bernoulliWeight q A S * bernoulliWeight q B T = 1 := by
    simp_rw [← Finset.mul_sum, sum_bernoulliWeight, mul_one]
    exact sum_bernoulliWeight A q
  rw [htot]
  congr 1
  let Ax : Finset G := A.filter fun a ↦ x - a ∈ B
  have hinner : ∀ S ∈ A.powerset,
      ∑ T ∈ B.powerset, bernoulliWeight q B T * (if x ∉ S + T then (1 : ℝ) else 0) =
        (1 - q) ^ #(S ∩ Ax) := by
    intro S hS
    have hSA : S ⊆ A := Finset.mem_powerset.mp hS
    let Bs : Finset G := B.filter fun b ↦ x - b ∈ S
    have hfilt : (B.powerset.filter fun T ↦ x ∉ S + T) = (B \ Bs).powerset := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
      constructor
      · rintro ⟨hTB, hxnot⟩
        refine ⟨hTB, Finset.disjoint_left.mpr fun b hbT hbBs ↦ ?_⟩
        exact hxnot (Finset.mem_add.mpr
          ⟨x - b, (Finset.mem_filter.mp hbBs).2, b, hbT, sub_add_cancel x b⟩)
      · rintro ⟨hTB, hdisj⟩
        refine ⟨hTB, fun hxmem ↦ ?_⟩
        obtain ⟨a, haS, b, hbT, hab⟩ := Finset.mem_add.mp hxmem
        exact (Finset.disjoint_left.mp hdisj) hbT
          (Finset.mem_filter.mpr ⟨hTB hbT, eq_sub_of_add_eq hab ▸ haS⟩)
    have hite : ∀ T : Finset G,
        bernoulliWeight q B T * (if x ∉ S + T then (1 : ℝ) else 0) =
          if x ∉ S + T then bernoulliWeight q B T else 0 := fun T ↦ by
      split_ifs <;> ring
    have hcard_eq : #Bs = #(S ∩ Ax) := by
      refine Finset.card_nbij' (fun b ↦ x - b) (fun a ↦ x - a) ?_ ?_
        (fun _ _ ↦ sub_sub_cancel x _) (fun _ _ ↦ sub_sub_cancel x _)
      · intro b hb
        rw [Finset.mem_coe, Finset.mem_filter] at hb
        rw [Finset.mem_coe, Finset.mem_inter, Finset.mem_filter]
        exact ⟨hb.2, hSA hb.2, by simpa [sub_sub_cancel] using hb.1⟩
      · intro a ha
        rw [Finset.mem_coe, Finset.mem_inter, Finset.mem_filter] at ha
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨ha.2.2, by simpa [sub_sub_cancel] using ha.1⟩
    simp_rw [hite, ← Finset.sum_filter, hfilt]
    rw [sum_bernoulliWeight_sdiff B Bs (Finset.filter_subset _ _) q, hcard_eq]
  have houter : ∑ S ∈ A.powerset, ∑ T ∈ B.powerset,
      bernoulliWeight q A S * (bernoulliWeight q B T * (if x ∉ S + T then (1 : ℝ) else 0)) =
      ∑ S ∈ A.powerset, bernoulliWeight q A S * (1 - q) ^ #(S ∩ Ax) :=
    Finset.sum_congr rfl fun S hS ↦ by rw [← Finset.mul_sum, hinner S hS]
  have hAinter : A ∩ Ax = Ax := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  rw [houter, sum_bernoulliWeight_mul_pow_inter A Ax q, hAinter,
    addConvolution_eq_card_filter_sub A B x]

private lemma expectation_card_add_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (q : ℝ) :
    ∑ S ∈ A.powerset, ∑ T ∈ B.powerset,
      bernoulliWeight q A S * bernoulliWeight q B T * (#(S + T) : ℝ) =
      ∑ x ∈ A + B, (1 - (1 - q ^ 2) ^ (A.addConvolution B x)) := by
  have hterm : ∀ S ∈ A.powerset, ∀ T ∈ B.powerset,
      bernoulliWeight q A S * bernoulliWeight q B T * (#(S + T) : ℝ) =
        ∑ x ∈ A + B, bernoulliWeight q A S * bernoulliWeight q B T *
          (if x ∈ S + T then (1 : ℝ) else 0) := by
    intro S hS T hT
    have hsub : S + T ⊆ A + B :=
      Finset.add_subset_add (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp hT)
    have hcard : (#(S + T) : ℝ) = ∑ x ∈ A + B, if x ∈ S + T then (1 : ℝ) else 0 := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    rw [hcard, Finset.mul_sum]
  calc ∑ S ∈ A.powerset, ∑ T ∈ B.powerset,
        bernoulliWeight q A S * bernoulliWeight q B T * (#(S + T) : ℝ)
      = ∑ S ∈ A.powerset, ∑ T ∈ B.powerset, ∑ x ∈ A + B,
          bernoulliWeight q A S * bernoulliWeight q B T * (if x ∈ S + T then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun S hS ↦ Finset.sum_congr rfl fun T hT ↦ hterm S hS T hT
    _ = ∑ S ∈ A.powerset, ∑ x ∈ A + B, ∑ T ∈ B.powerset,
          bernoulliWeight q A S * bernoulliWeight q B T * (if x ∈ S + T then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ x ∈ A + B, ∑ S ∈ A.powerset, ∑ T ∈ B.powerset,
          bernoulliWeight q A S * bernoulliWeight q B T * (if x ∈ S + T then (1 : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ x ∈ A + B, (1 - (1 - q ^ 2) ^ (A.addConvolution B x)) :=
        Finset.sum_congr rfl fun x _ ↦ sum_bernoulliWeight_add_mem A B q x

private lemma mul_one_sub_pow_ge_mul_one_sub_pow {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {r t : ℕ} (hrt : r ≤ t) :
    (r : ℝ) * (1 - u ^ t) ≤ (t : ℝ) * (1 - u ^ r) := by
  rw [← geom_sum_mul_neg u t, ← geom_sum_mul_neg u r]
  have hsum : (r : ℝ) * ∑ j ∈ Finset.range t, u ^ j ≤ (t : ℝ) * ∑ i ∈ Finset.range r, u ^ i := by
    have hlow : (r : ℝ) * u ^ r ≤ ∑ i ∈ Finset.range r, u ^ i := by
      calc (r : ℝ) * u ^ r = ∑ _ ∈ Finset.range r, u ^ r := by simp
        _ ≤ ∑ i ∈ Finset.range r, u ^ i := Finset.sum_le_sum fun i hi ↦
          pow_le_pow_of_le_one hu0 hu1 (Finset.mem_range.mp hi).le
    have hhigh : ∑ j ∈ Finset.Ico r t, u ^ j ≤ ((t - r : ℕ) : ℝ) * u ^ r := by
      calc ∑ j ∈ Finset.Ico r t, u ^ j
          ≤ ∑ _ ∈ Finset.Ico r t, u ^ r := Finset.sum_le_sum fun j hj ↦
            pow_le_pow_of_le_one hu0 hu1 (Finset.mem_Ico.mp hj).1
        _ = ((t - r : ℕ) : ℝ) * u ^ r := by simp [Nat.card_Ico]
    have htr : ((t - r : ℕ) : ℝ) = (t : ℝ) - (r : ℝ) := Nat.cast_sub hrt
    have hdiff_nn : 0 ≤ (t : ℝ) - (r : ℝ) := by
      linarith only [show (r : ℝ) ≤ (t : ℝ) by exact_mod_cast hrt]
    have h1 : (r : ℝ) * ∑ j ∈ Finset.range t, u ^ j =
        (r : ℝ) * ∑ i ∈ Finset.range r, u ^ i + (r : ℝ) * ∑ j ∈ Finset.Ico r t, u ^ j := by
      rw [← Finset.sum_range_add_sum_Ico _ hrt, mul_add]
    have h2 : (r : ℝ) * ∑ j ∈ Finset.Ico r t, u ^ j ≤ ((t : ℝ) - (r : ℝ)) * ((r : ℝ) * u ^ r) :=
      (mul_le_mul_of_nonneg_left hhigh (Nat.cast_nonneg r)).trans_eq (by rw [htr]; ring)
    have h3 : ((t : ℝ) - (r : ℝ)) * ((r : ℝ) * u ^ r) ≤
        ((t : ℝ) - (r : ℝ)) * ∑ i ∈ Finset.range r, u ^ i :=
      mul_le_mul_of_nonneg_left hlow hdiff_nn
    linarith only [h1, h2, h3]
  calc (r : ℝ) * ((∑ j ∈ Finset.range t, u ^ j) * (1 - u))
      = ((r : ℝ) * ∑ j ∈ Finset.range t, u ^ j) * (1 - u) := by ring
    _ ≤ ((t : ℝ) * ∑ i ∈ Finset.range r, u ^ i) * (1 - u) :=
        mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hu1)
    _ = (t : ℝ) * ((∑ i ∈ Finset.range r, u ^ i) * (1 - u)) := by ring

private lemma nat_eight_mul_pow_four_le_four_pow (k : ℕ) (hk : 8 ≤ k) : 8 * k ^ 4 ≤ 4 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | @succ k hk ih =>
    have hk2 : 64 ≤ k ^ 2 := by nlinarith only [hk]
    have hk3 : 8 * k ^ 2 ≤ k ^ 3 := by nlinarith only [hk, hk2]
    have hstep : (k + 1) ^ 4 ≤ 4 * k ^ 4 := by nlinarith only [hk, hk2, hk3]
    calc 8 * (k + 1) ^ 4 ≤ 8 * (4 * k ^ 4) := Nat.mul_le_mul_left 8 hstep
      _ = 4 * (8 * k ^ 4) := by ring
      _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ (k + 1) := by rw [pow_succ']

private lemma tail_sum_bernoulliWeight_le {α : Type*}
    {A : Finset α} {C₀ : ℕ} (hC₀ : 10 ≤ C₀) (hn : 10 ^ 6 < #A)
    (hC₀_sq : 4 * (C₀ : ℝ) ^ 2 < (#A : ℝ)) :
    let q : ℝ := (C₀ : ℝ) / Real.sqrt (#A : ℝ)
    let u : ℝ := (C₀ : ℝ) * Real.sqrt (#A : ℝ)
    ∑ S ∈ A.powerset.filter (fun S ↦ 4 * u < (#S : ℝ)), bernoulliWeight q A S ≤
      4 / (4 : ℝ) ^ (Nat.floor u) ∧
      2 * (#A : ℝ) ^ 2 * (4 / (4 : ℝ) ^ (Nat.floor u)) ≤ 1 := by
  classical
  intro q u
  have hn_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast (by omega : 0 < #A)
  have hsq_pos : 0 < Real.sqrt (#A : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hC₀_real : (10 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    have h1 : (2 * (C₀ : ℝ)) ^ 2 < (Real.sqrt (#A : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hn_pos.le]; linarith only [hC₀_sq]
    have hlt : (C₀ : ℝ) < Real.sqrt (#A : ℝ) := by nlinarith only [h1, hC₀_real, hsq_pos]
    exact (div_le_one hsq_pos).mpr hlt.le
  have hsqrt_gt : (1000 : ℝ) < Real.sqrt (#A : ℝ) := by
    have h1 : (1000 : ℝ) ^ 2 < (Real.sqrt (#A : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hn_pos.le]; exact_mod_cast hn
    nlinarith only [h1, hsq_pos]
  have hu_ge_ten : 10 * Real.sqrt (#A : ℝ) ≤ u :=
    mul_le_mul_of_nonneg_right hC₀_real hsq_pos.le
  have hu_gt : (10000 : ℝ) < u := by linarith only [hsqrt_gt, hu_ge_ten]
  let m : ℕ := Nat.floor u
  have hm_ge : 10000 ≤ m := Nat.le_floor (by norm_num; linarith only [hu_gt])
  have hm_le : (m : ℝ) ≤ u := Nat.floor_le (by linarith only [hu_gt])
  have hm_succ : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
  have hqn : q * (#A : ℝ) = u := by
    dsimp [q, u]; field_simp; rw [Real.sq_sqrt hn_pos.le]
  have hmom : ∑ S ∈ A.powerset, bernoulliWeight q A S * (2 : ℝ) ^ #S ≤
      Real.exp 1 * (Real.exp 1) ^ m := by
    rw [sum_bernoulliWeight_mul_two_pow]
    have h1q : (1 + q) ^ #A ≤ (Real.exp q) ^ #A :=
      pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp q]) #A
    rw [← Real.exp_nat_mul, mul_comm (#A : ℝ) q, hqn] at h1q
    have hexp_lt : Real.exp u ≤ Real.exp ((m : ℝ) + 1) := Real.exp_le_exp.mpr hm_succ.le
    rw [Real.exp_add, mul_comm (Real.exp (m : ℝ)) (Real.exp 1)] at hexp_lt
    have hexp_pow : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul, mul_one]
    exact h1q.trans (hexp_pow ▸ hexp_lt)
  let S_bad := A.powerset.filter (fun S ↦ 4 * u < (#S : ℝ))
  have hmarkov : (16 : ℝ) ^ m * ∑ S ∈ S_bad, bernoulliWeight q A S ≤
      ∑ S ∈ A.powerset, bernoulliWeight q A S * (2 : ℝ) ^ #S := by
    rw [Finset.mul_sum]
    have hbad_le : ∑ S ∈ S_bad, (16 : ℝ) ^ m * bernoulliWeight q A S ≤
        ∑ S ∈ S_bad, bernoulliWeight q A S * (2 : ℝ) ^ #S := by
      refine Finset.sum_le_sum fun S hS ↦ ?_
      have hS_gt : 4 * u < (#S : ℝ) := (Finset.mem_filter.mp hS).2
      have h4m_lt : (4 * m : ℕ) < #S := by
        have : ((4 * m : ℕ) : ℝ) < (#S : ℝ) := by push_cast; linarith only [hm_le, hS_gt]
        exact_mod_cast this
      have hpow : (16 : ℝ) ^ m ≤ (2 : ℝ) ^ #S := by
        calc (16 : ℝ) ^ m = ((2 : ℝ) ^ 4) ^ m := by norm_num
          _ = (2 : ℝ) ^ (4 * m) := (pow_mul (2 : ℝ) 4 m).symm
          _ ≤ (2 : ℝ) ^ #S := pow_le_pow_right₀ (by norm_num) h4m_lt.le
      rw [mul_comm ((16 : ℝ) ^ m) _]
      exact mul_le_mul_of_nonneg_left hpow (bernoulliWeight_nonneg hq0 hq1 A S)
    have hpow_le :
        ∑ S ∈ S_bad, bernoulliWeight q A S * (2 : ℝ) ^ #S ≤
          ∑ S ∈ A.powerset, bernoulliWeight q A S * (2 : ℝ) ^ #S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ ↦
        mul_nonneg (bernoulliWeight_nonneg hq0 hq1 A S) (by positivity)
    exact hbad_le.trans hpow_le
  have hexp1_lt4 : Real.exp 1 ≤ 4 := by linarith only [Real.exp_one_lt_d9]
  have htail : ∑ S ∈ S_bad, bernoulliWeight q A S ≤ 4 / (4 : ℝ) ^ m := by
    have h1 : (16 : ℝ) ^ m * ∑ S ∈ S_bad, bernoulliWeight q A S ≤ 4 * (4 : ℝ) ^ m :=
      (hmarkov.trans hmom).trans (mul_le_mul hexp1_lt4
        (pow_le_pow_left₀ (Real.exp_pos 1).le hexp1_lt4 m) (by positivity) (by norm_num))
    have h2 : ∑ S ∈ S_bad, bernoulliWeight q A S ≤ 4 * (4 : ℝ) ^ m / (16 : ℝ) ^ m :=
      (le_div_iff₀' (by positivity)).mpr h1
    have h16_eq : (16 : ℝ) ^ m = (4 : ℝ) ^ m * (4 : ℝ) ^ m := by rw [← mul_pow]; norm_num
    rwa [h16_eq, mul_div_mul_right _ _ (by positivity)] at h2
  have hn_le_msq : (#A : ℝ) ≤ (m : ℝ) ^ 2 := by
    have hm_ge_9 : 9 * Real.sqrt (#A : ℝ) ≤ (m : ℝ) := by
      linarith only [hu_ge_ten, hm_succ, hsqrt_gt]
    calc (#A : ℝ) = (Real.sqrt (#A : ℝ)) ^ 2 := (Real.sq_sqrt hn_pos.le).symm
      _ ≤ (9 * Real.sqrt (#A : ℝ)) ^ 2 := by nlinarith only [hsq_pos]
      _ ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hm_ge_9 2
  have h4m_bound : 8 * (#A : ℝ) ^ 2 ≤ (4 : ℝ) ^ m := by
    have hnat_real : 8 * (m : ℝ) ^ 4 ≤ (4 : ℝ) ^ m := by
      exact_mod_cast nat_eight_mul_pow_four_le_four_pow m (by omega)
    calc 8 * (#A : ℝ) ^ 2 ≤ 8 * ((m : ℝ) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn_pos.le hn_le_msq 2) (by norm_num)
      _ = 8 * (m : ℝ) ^ 4 := by ring
      _ ≤ (4 : ℝ) ^ m := hnat_real
  refine ⟨htail, ?_⟩
  rw [mul_div_assoc', div_le_one (by positivity)]
  linarith only [h4m_bound]

private lemma exists_small_subsets_card_add_ge_of_expectation {p : ℕ}
    {A B : Finset (ZMod p)} {C₀ : ℕ} (hAB : #A = #B) (hC₀ : 10 ≤ C₀)
    (hn : 10 ^ 6 < #A) (hC₀_sq : 4 * (C₀ : ℝ) ^ 2 < (#A : ℝ))
    (hexp : (2 : ℝ) * (#A : ℝ) ≤
      ∑ S ∈ A.powerset, ∑ T ∈ B.powerset,
        bernoulliWeight ((C₀ : ℝ) / Real.sqrt (#A : ℝ)) A S *
          bernoulliWeight ((C₀ : ℝ) / Real.sqrt (#A : ℝ)) B T * (#(S + T) : ℝ)) :
    ∃ A' ⊆ A, ∃ B' ⊆ B,
      (#A' : ℝ) ≤ 4 * (C₀ : ℝ) * Real.sqrt (#A : ℝ) ∧
      (#B' : ℝ) ≤ 4 * (C₀ : ℝ) * Real.sqrt (#A : ℝ) ∧
      (2 : ℝ) * (#A : ℝ) - 1 ≤ (#(A' + B') : ℝ) := by
  let q : ℝ := (C₀ : ℝ) / Real.sqrt (#A : ℝ)
  let u : ℝ := (C₀ : ℝ) * Real.sqrt (#A : ℝ)
  have hn_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast (by omega : 0 < #A)
  have hn_ge1 : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast (by omega : 1 ≤ #A)
  have hsq_pos : 0 < Real.sqrt (#A : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hC₀_real : (10 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀
  have hq0 : 0 ≤ q := by positivity
  have hq_lt1 : q < 1 := by
    have h1 : (2 * (C₀ : ℝ)) ^ 2 < (Real.sqrt (#A : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hn_pos.le]; linarith only [hC₀_sq]
    have hlt : (C₀ : ℝ) < Real.sqrt (#A : ℝ) := by nlinarith only [h1, hC₀_real, hsq_pos]
    exact (div_lt_one hsq_pos).mpr hlt
  have hq1 : q ≤ 1 := hq_lt1.le
  obtain ⟨htailA, hbound⟩ := tail_sum_bernoulliWeight_le hC₀ hn hC₀_sq
  have htailB := (tail_sum_bernoulliWeight_le (A := B) hC₀ (hAB ▸ hn) (hAB ▸ hC₀_sq)).1
  simp only [← hAB] at htailB
  let goodA : Finset (Finset (ZMod p)) := A.powerset.filter fun S ↦ (#S : ℝ) ≤ 4 * u
  let goodB : Finset (Finset (ZMod p)) := B.powerset.filter fun T ↦ (#T : ℝ) ≤ 4 * u
  let badA : Finset (Finset (ZMod p)) := A.powerset.filter fun S ↦ 4 * u < (#S : ℝ)
  let badB : Finset (Finset (ZMod p)) := B.powerset.filter fun T ↦ 4 * u < (#T : ℝ)
  have hpartA : ∀ f : Finset (ZMod p) → ℝ,
      ∑ S ∈ A.powerset, f S = ∑ S ∈ goodA, f S + ∑ S ∈ badA, f S := fun f ↦ by
    simpa only [goodA, badA, not_le] using
      (Finset.sum_filter_add_sum_filter_not A.powerset (fun S ↦ (#S : ℝ) ≤ 4 * u) f).symm
  have hpartB : ∀ f : Finset (ZMod p) → ℝ,
      ∑ T ∈ B.powerset, f T = ∑ T ∈ goodB, f T + ∑ T ∈ badB, f T := fun f ↦ by
    simpa only [goodB, badB, not_le] using
      (Finset.sum_filter_add_sum_filter_not B.powerset (fun T ↦ (#T : ℝ) ≤ 4 * u) f).symm
  have hcard_le : ∀ S ∈ A.powerset, ∀ T ∈ B.powerset, (#(S + T) : ℝ) ≤ (#A : ℝ) ^ 2 := by
    intro S hS T hT
    have h1 : #(S + T) ≤ #(A + B) := Finset.card_le_card
      (Finset.add_subset_add (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp hT))
    exact_mod_cast h1.trans (Finset.card_add_le.trans_eq (by rw [← hAB, sq]))
  have hbad_sum :
      ∑ S ∈ A.powerset, ∑ T ∈ B.powerset,
          bernoulliWeight q A S * bernoulliWeight q B T * (#(S + T) : ℝ) -
        ∑ S ∈ goodA, ∑ T ∈ goodB,
          bernoulliWeight q A S * bernoulliWeight q B T * (#(S + T) : ℝ) ≤ 1 := by
    have hdecomp :
        ∑ S ∈ A.powerset, ∑ T ∈ B.powerset,
            bernoulliWeight q A S * bernoulliWeight q B T * (#(S + T) : ℝ) -
          ∑ S ∈ goodA, ∑ T ∈ goodB,
            bernoulliWeight q A S * bernoulliWeight q B T * (#(S + T) : ℝ) =
        ∑ S ∈ goodA, ∑ T ∈ badB,
            bernoulliWeight q A S * bernoulliWeight q B T * (#(S + T) : ℝ) +
          ∑ S ∈ badA, ∑ T ∈ B.powerset,
            bernoulliWeight q A S * bernoulliWeight q B T * (#(S + T) : ℝ) := by
      rw [hpartA]
      have hgood : ∑ S ∈ goodA, ∑ T ∈ B.powerset,
            bernoulliWeight q A S * bernoulliWeight q B T * (#(S + T) : ℝ) =
          ∑ S ∈ goodA, ∑ T ∈ goodB,
            bernoulliWeight q A S * bernoulliWeight q B T * (#(S + T) : ℝ) +
          ∑ S ∈ goodA, ∑ T ∈ badB,
            bernoulliWeight q A S * bernoulliWeight q B T * (#(S + T) : ℝ) := by
        simp_rw [hpartB]; rw [Finset.sum_add_distrib]
      linarith only [hgood]
    have h1 : ∑ S ∈ goodA, ∑ T ∈ badB,
        bernoulliWeight q A S * bernoulliWeight q B T * (#(S + T) : ℝ) ≤
        (#A : ℝ) ^ 2 * (4 / (4 : ℝ) ^ (Nat.floor u)) := by
      have hterm : ∑ S ∈ goodA, ∑ T ∈ badB,
          bernoulliWeight q A S * bernoulliWeight q B T * (#(S + T) : ℝ) ≤
          ∑ S ∈ goodA, ∑ T ∈ badB,
            bernoulliWeight q A S * bernoulliWeight q B T * (#A : ℝ) ^ 2 :=
        Finset.sum_le_sum fun S hS ↦ Finset.sum_le_sum fun T hT ↦
          mul_le_mul_of_nonneg_left
            (hcard_le S (Finset.filter_subset _ _ hS) T (Finset.filter_subset _ _ hT))
            (mul_nonneg (bernoulliWeight_nonneg hq0 hq1 A S) (bernoulliWeight_nonneg hq0 hq1 B T))
      have hgoodA_le : ∑ S ∈ goodA, bernoulliWeight q A S ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ ↦
          bernoulliWeight_nonneg hq0 hq1 A S).trans_eq (sum_bernoulliWeight A q)
      have hfact : ∑ S ∈ goodA, ∑ T ∈ badB,
            bernoulliWeight q A S * bernoulliWeight q B T * (#A : ℝ) ^ 2 =
          (#A : ℝ) ^ 2 * ((∑ S ∈ goodA, bernoulliWeight q A S) *
            (∑ T ∈ badB, bernoulliWeight q B T)) := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]; ring
      calc ∑ S ∈ goodA, ∑ T ∈ badB,
            bernoulliWeight q A S * bernoulliWeight q B T * (#(S + T) : ℝ)
          ≤ ∑ S ∈ goodA, ∑ T ∈ badB,
              bernoulliWeight q A S * bernoulliWeight q B T * (#A : ℝ) ^ 2 := hterm
        _ = (#A : ℝ) ^ 2 * ((∑ S ∈ goodA, bernoulliWeight q A S) *
              (∑ T ∈ badB, bernoulliWeight q B T)) := hfact
        _ ≤ (#A : ℝ) ^ 2 * (1 * (4 / (4 : ℝ) ^ (Nat.floor u))) := by
            gcongr; exact Finset.sum_nonneg fun T _ ↦ bernoulliWeight_nonneg hq0 hq1 B T
        _ = (#A : ℝ) ^ 2 * (4 / (4 : ℝ) ^ (Nat.floor u)) := by rw [one_mul]
    have h2 : ∑ S ∈ badA, ∑ T ∈ B.powerset,
        bernoulliWeight q A S * bernoulliWeight q B T * (#(S + T) : ℝ) ≤
        (#A : ℝ) ^ 2 * (4 / (4 : ℝ) ^ (Nat.floor u)) := by
      have hterm : ∑ S ∈ badA, ∑ T ∈ B.powerset,
          bernoulliWeight q A S * bernoulliWeight q B T * (#(S + T) : ℝ) ≤
          ∑ S ∈ badA, ∑ T ∈ B.powerset,
            bernoulliWeight q A S * bernoulliWeight q B T * (#A : ℝ) ^ 2 :=
        Finset.sum_le_sum fun S hS ↦ Finset.sum_le_sum fun T hT ↦
          mul_le_mul_of_nonneg_left
            (hcard_le S (Finset.filter_subset _ _ hS) T hT)
            (mul_nonneg (bernoulliWeight_nonneg hq0 hq1 A S) (bernoulliWeight_nonneg hq0 hq1 B T))
      have hfact : ∑ S ∈ badA, ∑ T ∈ B.powerset,
            bernoulliWeight q A S * bernoulliWeight q B T * (#A : ℝ) ^ 2 =
          (#A : ℝ) ^ 2 * ((∑ S ∈ badA, bernoulliWeight q A S) *
            (∑ T ∈ B.powerset, bernoulliWeight q B T)) := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]; ring
      calc ∑ S ∈ badA, ∑ T ∈ B.powerset,
            bernoulliWeight q A S * bernoulliWeight q B T * (#(S + T) : ℝ)
          ≤ ∑ S ∈ badA, ∑ T ∈ B.powerset,
              bernoulliWeight q A S * bernoulliWeight q B T * (#A : ℝ) ^ 2 := hterm
        _ = (#A : ℝ) ^ 2 * ((∑ S ∈ badA, bernoulliWeight q A S) *
              (∑ T ∈ B.powerset, bernoulliWeight q B T)) := hfact
        _ = (#A : ℝ) ^ 2 * (∑ S ∈ badA, bernoulliWeight q A S) := by
            rw [sum_bernoulliWeight, mul_one]
        _ ≤ (#A : ℝ) ^ 2 * (4 / (4 : ℝ) ^ (Nat.floor u)) := by gcongr
    linarith only [hdecomp, h1, h2, hbound]
  have hgood_ge : (2 : ℝ) * (#A : ℝ) - 1 ≤
      ∑ S ∈ goodA, ∑ T ∈ goodB,
        bernoulliWeight q A S * bernoulliWeight q B T * (#(S + T) : ℝ) := by
    linarith only [hexp, hbad_sum]
  by_contra hno
  push Not at hno
  have hlt_all : ∀ S ∈ goodA, ∀ T ∈ goodB, (#(S + T) : ℝ) < (2 : ℝ) * (#A : ℝ) - 1 :=
    fun S hS T hT ↦
    hno S (Finset.mem_powerset.mp (Finset.filter_subset _ _ hS))
      T (Finset.mem_powerset.mp (Finset.filter_subset _ _ hT))
      ((Finset.mem_filter.mp hS).2.trans_eq (by dsimp [u]; ring))
      ((Finset.mem_filter.mp hT).2.trans_eq (by dsimp [u]; ring))
  have hemptyA : (∅ : Finset (ZMod p)) ∈ goodA :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by
      simp only [Finset.card_empty, Nat.cast_zero]; positivity⟩
  have hemptyB : (∅ : Finset (ZMod p)) ∈ goodB :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by
      simp only [Finset.card_empty, Nat.cast_zero]; positivity⟩
  have hterm_le : ∀ S ∈ goodA, ∀ T ∈ goodB,
      bernoulliWeight q A S * bernoulliWeight q B T * (#(S + T) : ℝ) ≤
        bernoulliWeight q A S * bernoulliWeight q B T * ((2 : ℝ) * (#A : ℝ) - 1) :=
    fun S hS T hT ↦ mul_le_mul_of_nonneg_left (hlt_all S hS T hT).le
      (mul_nonneg (bernoulliWeight_nonneg hq0 hq1 A S) (bernoulliWeight_nonneg hq0 hq1 B T))
  have hw_pos : 0 < bernoulliWeight q A ∅ * bernoulliWeight q B ∅ := by
    have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
    unfold bernoulliWeight; simp only [Finset.card_empty, pow_zero, one_mul,
      Nat.sub_zero]; positivity
  have hsum_lt :
      ∑ S ∈ goodA, ∑ T ∈ goodB,
        bernoulliWeight q A S * bernoulliWeight q B T * (#(S + T) : ℝ) <
        ∑ S ∈ goodA, ∑ T ∈ goodB,
          bernoulliWeight q A S * bernoulliWeight q B T * ((2 : ℝ) * (#A : ℝ) - 1) :=
    Finset.sum_lt_sum (fun S hS ↦ Finset.sum_le_sum fun T hT ↦ hterm_le S hS T hT)
      ⟨∅, hemptyA, Finset.sum_lt_sum (fun T hT ↦ hterm_le ∅ hemptyA T hT)
        ⟨∅, hemptyB, mul_lt_mul_of_pos_left (hlt_all ∅ hemptyA ∅ hemptyB) hw_pos⟩⟩
  have h2n_nn : 0 ≤ (2 : ℝ) * (#A : ℝ) - 1 := by linarith only [hn_ge1]
  have hsum_good_le :
      ∑ S ∈ goodA, ∑ T ∈ goodB,
        bernoulliWeight q A S * bernoulliWeight q B T * ((2 : ℝ) * (#A : ℝ) - 1) ≤
        (2 : ℝ) * (#A : ℝ) - 1 := by
    have hprobA : ∑ S ∈ goodA, bernoulliWeight q A S ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ ↦
        bernoulliWeight_nonneg hq0 hq1 A S).trans_eq (sum_bernoulliWeight A q)
    have hprobB : ∑ T ∈ goodB, bernoulliWeight q B T ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T _ _ ↦
        bernoulliWeight_nonneg hq0 hq1 B T).trans_eq (sum_bernoulliWeight B q)
    have hfact :
        ∑ S ∈ goodA, ∑ T ∈ goodB,
            bernoulliWeight q A S * bernoulliWeight q B T * ((2 : ℝ) * (#A : ℝ) - 1) =
          (∑ S ∈ goodA, bernoulliWeight q A S) * (∑ T ∈ goodB, bernoulliWeight q B T) *
            ((2 : ℝ) * (#A : ℝ) - 1) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfact]
    have hnnB : 0 ≤ ∑ T ∈ goodB, bernoulliWeight q B T :=
      Finset.sum_nonneg fun T _ ↦ bernoulliWeight_nonneg hq0 hq1 B T
    have hprob_le : (∑ S ∈ goodA, bernoulliWeight q A S) * (∑ T ∈ goodB, bernoulliWeight q B T) ≤
        1 := by nlinarith only [hprobA, hprobB, hnnB]
    exact (mul_le_mul_of_nonneg_right hprob_le h2n_nn).trans_eq (one_mul _)
  linarith only [hgood_ge, hsum_lt, hsum_good_le]

/-! ### Case C: Popular Sumset Extraction, Bipartite Walk Bound, and Almost-All Regularization -/

private lemma sum_addConvolution_filter_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B H : Finset G) :
    ∑ x ∈ H, A.addConvolution B x = ∑ a ∈ A, #{b ∈ B | a + b ∈ H} := by
  have h1 : ∀ x, A.addConvolution B x = ∑ ab ∈ A ×ˢ B, if ab.1 + ab.2 = x then 1 else 0 :=
    fun x ↦ by rw [show A.addConvolution B x = #{ab ∈ A ×ˢ B | ab.1 + ab.2 = x} from rfl,
      Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∑ ab ∈ A ×ˢ B, ∑ x ∈ H, (if ab.1 + ab.2 = x then 1 else 0) =
      ∑ ab ∈ A ×ˢ B, if ab.1 + ab.2 ∈ H then 1 else 0 :=
    Finset.sum_congr rfl fun ab _ ↦ by simp [eq_comm]
  rw [h2, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.card_filter]

private lemma sum_addConvolution_add_eq_mul {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) :
    ∑ x ∈ A + B, A.addConvolution B x = #A * #B := by
  rw [sum_addConvolution_filter_eq A B (A + B)]
  have hterm : ∀ a ∈ A, #{b ∈ B | a + b ∈ A + B} = #B := fun a ha ↦ by
    rw [Finset.filter_true_of_mem fun b hb ↦ Finset.add_mem_add ha hb]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_const, smul_eq_mul]

private lemma popular_good_subsets {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B H : Finset G} (hA : A.Nonempty) (hAB : #A = #B) (hH_sub : H ⊆ A + B)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 160)
    (hL_sum : ∑ x ∈ (A + B) \ H, (A.addConvolution B x : ℝ) <
      3 * (δ ^ 2 / 16) * (#A : ℝ) ^ 2) :
    ∃ A₀ ⊆ A, ∃ B₀ ⊆ B, A₀.Nonempty ∧ B₀.Nonempty ∧ #A₀ = #B₀ ∧
      (1 - δ) * (#A : ℝ) ≤ (#A₀ : ℝ) ∧
      (∀ a ∈ A₀, (#{b ∈ B | a + b ∉ H} : ℝ) ≤ δ * (#A : ℝ)) ∧
      (∀ b ∈ B₀, (#{a ∈ A | a + b ∉ H} : ℝ) ≤ δ * (#A : ℝ)) := by
  classical
  let n : ℕ := #A
  let L : Finset G := (A + B) \ H
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hHL_sum : ∑ x ∈ H, A.addConvolution B x + ∑ x ∈ L, A.addConvolution B x = #A * #B := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hH_sub,
      sum_addConvolution_add_eq_mul]
  have hbadB_sum : (∑ a ∈ A, (#{b ∈ B | a + b ∉ H} : ℝ)) < 3 * (δ ^ 2 / 16) * (n : ℝ) ^ 2 := by
    have hnat : ∑ a ∈ A, #{b ∈ B | a + b ∉ H} + ∑ a ∈ A, #{b ∈ B | a + b ∈ H} = #A * #B := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ a ∈ A, #{b ∈ B | a + b ∉ H} + #{b ∈ B | a + b ∈ H} = #B := fun a _ ↦ by
        rw [add_comm]
        exact Finset.card_filter_add_card_filter_not (s := B) (fun b ↦ a + b ∈ H)
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_const, smul_eq_mul]
    rw [← sum_addConvolution_filter_eq] at hnat
    have hreal : (∑ a ∈ A, (#{b ∈ B | a + b ∉ H} : ℝ)) =
        ∑ x ∈ L, (A.addConvolution B x : ℝ) := by
      exact_mod_cast (by omega : ∑ a ∈ A, #{b ∈ B | a + b ∉ H} = ∑ x ∈ L, A.addConvolution B x)
    exact hreal.symm ▸ hL_sum
  have hbadA_sum : (∑ b ∈ B, (#{a ∈ A | a + b ∉ H} : ℝ)) < 3 * (δ ^ 2 / 16) * (n : ℝ) ^ 2 := by
    have hswap : ∑ b ∈ B, #{a ∈ A | a + b ∉ H} = ∑ a ∈ A, #{b ∈ B | a + b ∉ H} := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    have hreal : (∑ b ∈ B, (#{a ∈ A | a + b ∉ H} : ℝ)) =
        ∑ a ∈ A, (#{b ∈ B | a + b ∉ H} : ℝ) := by exact_mod_cast hswap
    exact hreal.symm ▸ hbadB_sum
  let A_good : Finset G := A.filter fun a ↦ (#{b ∈ B | a + b ∉ H} : ℝ) ≤ δ * (n : ℝ)
  let B_good : Finset G := B.filter fun b ↦ (#{a ∈ A | a + b ∉ H} : ℝ) ≤ δ * (n : ℝ)
  have hAgood_card : (1 - δ) * (n : ℝ) ≤ (#A_good : ℝ) := by
    have hbad : (#(A \ A_good) : ℝ) * (δ * (n : ℝ)) ≤ 3 * (δ ^ 2 / 16) * (n : ℝ) ^ 2 := by
      calc (#(A \ A_good) : ℝ) * (δ * (n : ℝ))
          = ∑ _ ∈ A \ A_good, (δ * (n : ℝ)) := by simp
        _ ≤ ∑ a ∈ A \ A_good, (#{b ∈ B | a + b ∉ H} : ℝ) := Finset.sum_le_sum fun a ha ↦
            (not_le.mp fun hle ↦ (Finset.mem_sdiff.mp ha).2
              (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1, hle⟩)).le
        _ ≤ ∑ a ∈ A, (#{b ∈ B | a + b ∉ H} : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
            Finset.sdiff_subset (fun _ _ _ ↦ Nat.cast_nonneg _)
        _ ≤ 3 * (δ ^ 2 / 16) * (n : ℝ) ^ 2 := hbadB_sum.le
    have hbad_le : (#(A \ A_good) : ℝ) ≤ δ * (n : ℝ) := by
      refine le_of_mul_le_mul_right ?_ (mul_pos hδ_pos hn_pos)
      calc (#(A \ A_good) : ℝ) * (δ * (n : ℝ)) ≤ 3 * (δ ^ 2 / 16) * (n : ℝ) ^ 2 := hbad
        _ = (3 / 16 : ℝ) * (δ * (n : ℝ)) * (δ * (n : ℝ)) := by ring
        _ ≤ 1 * (δ * (n : ℝ)) * (δ * (n : ℝ)) := by nlinarith only [sq_nonneg (δ * (n : ℝ))]
        _ = (δ * (n : ℝ)) * (δ * (n : ℝ)) := by ring
    have hnat_part : #A_good + #(A \ A_good) = n := by
      rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hpart : (#A_good : ℝ) + (#(A \ A_good) : ℝ) = (n : ℝ) := by exact_mod_cast hnat_part
    linarith only [hpart, hbad_le]
  have hBgood_card : (1 - δ) * (n : ℝ) ≤ (#B_good : ℝ) := by
    have hbad : (#(B \ B_good) : ℝ) * (δ * (n : ℝ)) ≤ 3 * (δ ^ 2 / 16) * (n : ℝ) ^ 2 := by
      calc (#(B \ B_good) : ℝ) * (δ * (n : ℝ))
          = ∑ _ ∈ B \ B_good, (δ * (n : ℝ)) := by simp
        _ ≤ ∑ b ∈ B \ B_good, (#{a ∈ A | a + b ∉ H} : ℝ) := Finset.sum_le_sum fun b hb ↦
            (not_le.mp fun hle ↦ (Finset.mem_sdiff.mp hb).2
              (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1, hle⟩)).le
        _ ≤ ∑ b ∈ B, (#{a ∈ A | a + b ∉ H} : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg
            Finset.sdiff_subset (fun _ _ _ ↦ Nat.cast_nonneg _)
        _ ≤ 3 * (δ ^ 2 / 16) * (n : ℝ) ^ 2 := hbadA_sum.le
    have hbad_le : (#(B \ B_good) : ℝ) ≤ δ * (n : ℝ) := by
      refine le_of_mul_le_mul_right ?_ (mul_pos hδ_pos hn_pos)
      calc (#(B \ B_good) : ℝ) * (δ * (n : ℝ)) ≤ 3 * (δ ^ 2 / 16) * (n : ℝ) ^ 2 := hbad
        _ = (3 / 16 : ℝ) * (δ * (n : ℝ)) * (δ * (n : ℝ)) := by ring
        _ ≤ 1 * (δ * (n : ℝ)) * (δ * (n : ℝ)) := by nlinarith only [sq_nonneg (δ * (n : ℝ))]
        _ = (δ * (n : ℝ)) * (δ * (n : ℝ)) := by ring
    have hnat_part : #B_good + #(B \ B_good) = n := by
      rw [add_comm]; exact (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)).trans
        hAB.symm
    have hpart : (#B_good : ℝ) + (#(B \ B_good) : ℝ) = (n : ℝ) := by exact_mod_cast hnat_part
    linarith only [hpart, hbad_le]
  let n₀ : ℕ := min #A_good #B_good
  obtain ⟨A₀, hA₀_sub, hA₀_card⟩ := Finset.exists_subset_card_eq (min_le_left #A_good #B_good)
  obtain ⟨B₀, hB₀_sub, hB₀_card⟩ := Finset.exists_subset_card_eq (min_le_right #A_good #B_good)
  have hn₀_ge : (1 - δ) * (n : ℝ) ≤ (n₀ : ℝ) := by simpa [n₀] using le_min hAgood_card hBgood_card
  have hn₀_pos : 0 < n₀ := by
    have : (0 : ℝ) < (n₀ : ℝ) := by nlinarith only [hn₀_ge, hn_pos, hδ_le]
    exact_mod_cast this
  refine ⟨A₀, hA₀_sub.trans (Finset.filter_subset _ _),
    B₀, hB₀_sub.trans (Finset.filter_subset _ _),
    Finset.card_pos.mp (hA₀_card.symm ▸ hn₀_pos),
    Finset.card_pos.mp (hB₀_card.symm ▸ hn₀_pos),
    hA₀_card.trans hB₀_card.symm, hA₀_card.symm ▸ hn₀_ge,
    fun a ha ↦ (Finset.mem_filter.mp (hA₀_sub ha)).2,
    fun b hb ↦ (Finset.mem_filter.mp (hB₀_sub hb)).2⟩

private lemma bipartite_sumset_le_sixteen_of_popular_good {G : Type*} [AddCommGroup G]
    [DecidableEq G]
    {A B H A₀ B₀ : Finset G} (hA : A.Nonempty) (hA₀_sub : A₀ ⊆ A) (hB₀_sub : B₀ ⊆ B)
    (hA₀_ne : A₀.Nonempty) (hAB₀ : #A₀ = #B₀)
    {δ η₃ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 160) (hη₃_le : η₃ ≤ 1 / 80)
    (hA₀_ge : (1 - δ) * (#A : ℝ) ≤ (#A₀ : ℝ))
    (hdegA_good : ∀ a ∈ A₀, (#{b ∈ B | a + b ∉ H} : ℝ) ≤ δ * (#A : ℝ))
    (hdegB_good : ∀ b ∈ B₀, (#{a ∈ A | a + b ∉ H} : ℝ) ≤ δ * (#A : ℝ))
    (hH_card : (#H : ℝ) < (2 + η₃) * (#A : ℝ)) :
    (#(A₀ + B₀) : ℝ) ≤ 16 * (#A₀ : ℝ) := by
  let n : ℕ := #A
  let n₀ : ℕ := #A₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hA₀_ne.card_pos
  have hn_le_2n₀ : (n : ℝ) ≤ 2 * (n₀ : ℝ) := by nlinarith only [hA₀_ge, hδ_le]
  have hdegA : ∀ a : ↥A₀,
      (1 - 2 * δ) * (n₀ : ℝ) ≤
        ((Finset.sumsetBipartiteGraph A₀ B₀ H).degree (Sum.inl a) : ℝ) := by
    intro a
    rw [Finset.degree_sumsetBipartiteGraph_inl]
    have hbad_sub : {b ∈ B₀ | (a : G) + b ∉ H} ⊆ {b ∈ B | (a : G) + b ∉ H} :=
      Finset.filter_subset_filter _ hB₀_sub
    have hbad_le : (#{b ∈ B₀ | (a : G) + b ∉ H} : ℝ) ≤ δ * (n : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card hbad_sub)).trans (hdegA_good (a : G) a.2)
    have hpart : (#{b ∈ B₀ | (a : G) + b ∈ H} : ℝ) + (#{b ∈ B₀ | (a : G) + b ∉ H} : ℝ) =
        (n₀ : ℝ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := B₀)
        (fun b ↦ (a : G) + b ∈ H)).trans hAB₀.symm
    have hδn : δ * (n : ℝ) ≤ 2 * δ * (n₀ : ℝ) := by nlinarith only [hn_le_2n₀, hδ_pos]
    linarith only [hpart, hbad_le, hδn]
  have hdegB : ∀ b : ↥B₀,
      (1 - 2 * δ) * (n₀ : ℝ) ≤
        ((Finset.sumsetBipartiteGraph A₀ B₀ H).degree (Sum.inr b) : ℝ) := by
    intro b
    rw [Finset.degree_sumsetBipartiteGraph_inr]
    have hbad_sub : {a ∈ A₀ | a + (b : G) ∉ H} ⊆ {a ∈ A | a + (b : G) ∉ H} :=
      Finset.filter_subset_filter _ hA₀_sub
    have hbad_le : (#{a ∈ A₀ | a + (b : G) ∉ H} : ℝ) ≤ δ * (n : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card hbad_sub)).trans (hdegB_good (b : G) b.2)
    have hpart : (#{a ∈ A₀ | a + (b : G) ∈ H} : ℝ) + (#{a ∈ A₀ | a + (b : G) ∉ H} : ℝ) =
        (n₀ : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := A₀) (fun a ↦ a + (b : G) ∈ H)
    have hδn : δ * (n : ℝ) ≤ 2 * δ * (n₀ : ℝ) := by nlinarith only [hn_le_2n₀, hδ_pos]
    linarith only [hpart, hbad_le, hδn]
  have hwalks : ∀ (a : ↥A₀) (b : ↥B₀),
      (3 / 4 : ℝ) * (n₀ : ℝ) ^ 2 ≤
        (#((Finset.sumsetBipartiteGraph A₀ B₀ H).finsetWalkLength 3
          (Sum.inl a) (Sum.inr b)) : ℝ) := by
    intro a b
    have hw3 := Finset.mul_two_mul_sub_le_card_finsetWalkLength_three (b := b)
      (by nlinarith only [hn₀_pos, hδ_le]) (hdegA a) hdegB
    have h34 : (3 / 4 : ℝ) ≤ (1 - 2 * δ) * (1 - 4 * δ) := by nlinarith only [hδ_pos.le, hδ_le]
    have halg : (3 / 4 : ℝ) * (n₀ : ℝ) ^ 2 ≤
        ((1 - 2 * δ) * (n₀ : ℝ)) * (2 * ((1 - 2 * δ) * (n₀ : ℝ)) - (n₀ : ℝ)) := by
      nlinarith only [h34, sq_nonneg (n₀ : ℝ)]
    exact halg.trans hw3
  have hpow3 := Finset.card_add_mul_le_pow_of_odd_walks (by decide : Odd 3) hwalks
  have hn_le_ratio : (n : ℝ) ≤ (160 / 159 : ℝ) * (n₀ : ℝ) := by
    have h159 : (159 / 160 : ℝ) * (n : ℝ) ≤ (n₀ : ℝ) := by nlinarith only [hA₀_ge, hδ_le]
    linarith only [h159]
  have hH_le : (#H : ℝ) ≤ (322 / 159 : ℝ) * (n₀ : ℝ) := by
    have h2η : 2 + η₃ ≤ 161 / 80 := by linarith only [hη₃_le]
    calc (#H : ℝ) ≤ (2 + η₃) * (n : ℝ) := hH_card.le
      _ ≤ (161 / 80 : ℝ) * ((160 / 159 : ℝ) * (n₀ : ℝ)) :=
          mul_le_mul h2η hn_le_ratio hn_pos.le (by norm_num)
      _ = (322 / 159 : ℝ) * (n₀ : ℝ) := by ring
  have hH3 : (#H : ℝ) ^ 3 ≤ 12 * (n₀ : ℝ) ^ 3 := by
    have hcoeff : ((322 / 159 : ℝ) ^ 3 : ℝ) ≤ 12 := by norm_num
    calc (#H : ℝ) ^ 3 ≤ ((322 / 159 : ℝ) * (n₀ : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hH_le 3
      _ = (322 / 159 : ℝ) ^ 3 * (n₀ : ℝ) ^ 3 := by ring
      _ ≤ 12 * (n₀ : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hmul : (#(A₀ + B₀) : ℝ) * ((3 / 4 : ℝ) * (n₀ : ℝ) ^ 2) ≤
      (16 * (n₀ : ℝ)) * ((3 / 4 : ℝ) * (n₀ : ℝ) ^ 2) := by
    have halg : (12 : ℝ) * (n₀ : ℝ) ^ 3 = (16 * (n₀ : ℝ)) * ((3 / 4 : ℝ) * (n₀ : ℝ) ^ 2) := by ring
    exact hpow3.trans (hH3.trans_eq halg)
  exact le_of_mul_le_mul_right hmul (by positivity)

private lemma exists_small_doubling_of_small_popular {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hAB : #A = #B)
    {ε_keep' η₂' : ℝ} (hε_pos : 0 < ε_keep') (hε_le : ε_keep' ≤ 1 / 4)
    (hη_pos : 0 < η₂') (hη_le : η₂' ≤ 1 / 10)
    {C_aa : ℕ} (hC_aa_pos : 1 ≤ C_aa)
    (hBLT_aa : ∀ {A₀ B₀ : Finset G}, A₀.Nonempty → B₀.Nonempty → #A₀ = #B₀ →
      (#(A₀ + B₀) : ℝ) ≤ 16 * (#A₀ : ℝ) →
      ∃ A₃ ⊆ A₀, ∃ B₃ ⊆ B₀, A₃.Nonempty ∧ B₃.Nonempty ∧
        (1 - min (η₂' / 40) (ε_keep' / 4)) * (#A₀ : ℝ) ≤ (#A₃ : ℝ) ∧
        (1 - min (η₂' / 40) (ε_keep' / 4)) * (#B₀ : ℝ) ≤ (#B₃ : ℝ) ∧
        ∃ B_small ⊆ B₃, #B_small ≤ C_aa ∧
          (1 - min (η₂' / 40) (ε_keep' / 4)) * (#(A₃ + B₃) : ℝ) ≤ (#(A₃ + B_small) : ℝ))
    {t : ℕ} (hH_card : (#(A.popularAdd B t) : ℝ) < (2 + η₂' / 8) * (#A : ℝ))
    (hL_sum : ∑ x ∈ (A + B) \ A.popularAdd B t, (A.addConvolution B x : ℝ) <
      3 * ((min (ε_keep' / 8) (η₂' / (16 * (C_aa : ℝ)))) ^ 2 / 16) * (#A : ℝ) ^ 2) :
    ∃ A'' ⊆ A, ∃ B'' ⊆ B,
      A''.Nonempty ∧ B''.Nonempty ∧ #A'' = #B'' ∧
      (1 - ε_keep') * (#A : ℝ) ≤ (#A'' : ℝ) ∧
      (#(A'' + B'') : ℝ) ≤ (2 + η₂') * (#A'' : ℝ) := by
  let ε_aa : ℝ := min (η₂' / 40) (ε_keep' / 4)
  let η₃ : ℝ := η₂' / 8
  let δ : ℝ := min (ε_keep' / 8) (η₂' / (16 * (C_aa : ℝ)))
  let n : ℕ := #A
  let H : Finset G := A.popularAdd B t
  have hC_aa_real : (1 : ℝ) ≤ (C_aa : ℝ) := by exact_mod_cast hC_aa_pos
  have hδ_pos : 0 < δ := lt_min (by linarith only [hε_pos]) (by positivity)
  have hδ_le_160 : δ ≤ 1 / 160 :=
    (min_le_right _ _).trans (by rw [div_le_iff₀ (by positivity)]; nlinarith only [hη_le,
      hC_aa_real])
  have hδ_le_eps : δ ≤ ε_keep' / 8 := min_le_left _ _
  have hδ_le_eta : δ ≤ η₂' / (16 * (C_aa : ℝ)) := min_le_right _ _
  have hε_aa_pos : 0 < ε_aa := lt_min (by linarith only [hη_pos]) (by linarith only [hε_pos])
  have hε_aa_le_eps : ε_aa ≤ ε_keep' / 4 := min_le_right _ _
  have hε_aa_le_eta : ε_aa ≤ η₂' / 40 := min_le_left _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hA.card_pos
  obtain ⟨A₀, hA₀_sub, B₀, hB₀_sub, hA₀_ne, hB₀_ne, hAB₀, hA₀_ge, hdegA_good, hdegB_good⟩ :=
    popular_good_subsets hA hAB (Finset.filter_subset _ _) hδ_pos hδ_le_160 hL_sum
  have hsum_A₀B₀ : (#(A₀ + B₀) : ℝ) ≤ 16 * (#A₀ : ℝ) :=
    bipartite_sumset_le_sixteen_of_popular_good hA hA₀_sub hB₀_sub hA₀_ne hAB₀ hδ_pos hδ_le_160
      (by linarith only [hη_le])
      hA₀_ge hdegA_good hdegB_good hH_card
  obtain ⟨A₃, hA₃_sub, B₃, hB₃_sub, hA₃_ne, hB₃_ne, hA₃_ge, hB₃_ge, B_small, hB_small_sub,
    hB_small_card, hcover_small⟩ := hBLT_aa hA₀_ne hB₀_ne hAB₀ hsum_A₀B₀
  let n'' : ℕ := min #A₃ #B₃
  obtain ⟨A'', hA''_sub, hA''_card⟩ := Finset.exists_subset_card_eq (min_le_left #A₃ #B₃)
  obtain ⟨B'', hB''_sub, hB''_card⟩ := Finset.exists_subset_card_eq (min_le_right #A₃ #B₃)
  have hn''_pos : 0 < n'' := lt_min hA₃_ne.card_pos hB₃_ne.card_pos
  have hA''_ne : A''.Nonempty := Finset.card_pos.mp (hA''_card.symm ▸ hn''_pos)
  have hB''_ne : B''.Nonempty := Finset.card_pos.mp (hB''_card.symm ▸ hn''_pos)
  have hAB'' : #A'' = #B'' := hA''_card.trans hB''_card.symm
  have h1_prod : (1 - ε_aa - δ) * (n : ℝ) ≤ (1 - ε_aa) * (#A₀ : ℝ) := by
    have h1 : 1 - ε_aa - δ ≤ (1 - ε_aa) * (1 - δ) := by nlinarith only [hε_aa_pos.le, hδ_pos.le]
    have h2 : (1 - ε_aa) * (1 - δ) * (n : ℝ) ≤ (1 - ε_aa) * (#A₀ : ℝ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hA₀_ge (by linarith only [hε_aa_le_eta, hη_le])
    nlinarith only [h1, h2, hn_pos]
  have hn''_ge : (1 - ε_aa - δ) * (n : ℝ) ≤ (n'' : ℝ) := by
    have hA₃_n : (1 - ε_aa - δ) * (n : ℝ) ≤ (#A₃ : ℝ) := h1_prod.trans hA₃_ge
    have hB₃_n : (1 - ε_aa - δ) * (n : ℝ) ≤ (#B₃ : ℝ) :=
      h1_prod.trans ((congrArg (Nat.cast : ℕ → ℝ) hAB₀ ▸ hB₃_ge))
    simpa [n''] using le_min hA₃_n hB₃_n
  have hn''_keep : (1 - ε_keep') * (#A : ℝ) ≤ (#A'' : ℝ) := by
    have hkeep : 1 - ε_keep' ≤ 1 - ε_aa - δ := by
      linarith only [hε_aa_le_eps, hδ_le_eps, hε_pos]
    calc (1 - ε_keep') * (#A : ℝ) ≤ (1 - ε_aa - δ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hkeep hn_pos.le
      _ ≤ (n'' : ℝ) := hn''_ge
      _ = (#A'' : ℝ) := by rw [hA''_card]
  have hcov_small_H : (#(A₃ + B_small) : ℝ) ≤ (#H : ℝ) + (#B_small : ℝ) * (δ * (n : ℝ)) := by
    have hsub : A₃ + B_small ⊆ H ∪ B_small.biUnion (fun b ↦ (A + {b}) \ H) := by
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
      by_cases hzH : a + b ∈ H
      · exact Finset.mem_union_left _ hzH
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, hb, ?_⟩)
        exact Finset.mem_sdiff.mpr
          ⟨Finset.add_mem_add (hA₀_sub (hA₃_sub ha)) (Finset.mem_singleton_self b), hzH⟩
    have hnat : #(A₃ + B_small) ≤ #H + ∑ b ∈ B_small, #((A + {b}) \ H) :=
      (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_biUnion_le _))
    have hreal : (#(A₃ + B_small) : ℝ) ≤ (#H : ℝ) + ∑ b ∈ B_small, (#((A + {b}) \ H) : ℝ) := by
      exact_mod_cast hnat
    have hslice : ∀ b ∈ B_small, (#((A + {b}) \ H) : ℝ) ≤ δ * (n : ℝ) := by
      intro b hb
      have hcard_eq : #((A + {b}) \ H) = #{a ∈ A | a + b ∉ H} := by
        refine Finset.card_nbij' (fun z ↦ z - b) (fun a ↦ a + b) ?_ ?_
          (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
        · intro z hz
          rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_add] at hz
          obtain ⟨⟨a, ha, b', hb', rfl⟩, hzH⟩ := hz
          rw [Finset.mem_singleton] at hb'; subst hb'
          rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨by simpa [add_sub_cancel_right] using ha,
            fun hc ↦ hzH (by simpa [add_sub_cancel_right] using hc)⟩
        · intro a ha
          rw [Finset.mem_coe, Finset.mem_filter] at ha
          rw [Finset.mem_coe, Finset.mem_sdiff]
          exact ⟨Finset.add_mem_add ha.1 (Finset.mem_singleton_self b), ha.2⟩
      rw [hcard_eq]
      exact hdegB_good b (hB₃_sub (hB_small_sub hb))
    have hsum_le : ∑ b ∈ B_small, (#((A + {b}) \ H) : ℝ) ≤ (#B_small : ℝ) * (δ * (n : ℝ)) :=
      (Finset.sum_le_sum hslice).trans_eq (by simp)
    linarith only [hreal, hsum_le]
  have h1_eps_aa_pos : 0 < 1 - ε_aa := by linarith only [hε_aa_le_eps, hε_le]
  have hsum_A''B'' : (#(A'' + B'') : ℝ) ≤ (2 + η₂') * (#A'' : ℝ) := by
    have hsub_add : (#(A'' + B'') : ℝ) ≤ (#(A₃ + B₃) : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.add_subset_add hA''_sub hB''_sub))
    have hCaa_δ : (#B_small : ℝ) * δ ≤ η₂' / 16 := by
      have hBs_real : (#B_small : ℝ) ≤ (C_aa : ℝ) := by exact_mod_cast hB_small_card
      calc (#B_small : ℝ) * δ ≤ (C_aa : ℝ) * (η₂' / (16 * (C_aa : ℝ))) :=
            mul_le_mul hBs_real hδ_le_eta hδ_pos.le (by positivity)
        _ = η₂' / 16 := by field_simp
    have h1 : (1 - ε_aa) * (#(A'' + B'') : ℝ) ≤ (2 + (3 / 16 : ℝ) * η₂') * (n : ℝ) :=
      calc (1 - ε_aa) * (#(A'' + B'') : ℝ)
          ≤ (1 - ε_aa) * (#(A₃ + B₃) : ℝ) := mul_le_mul_of_nonneg_left hsub_add h1_eps_aa_pos.le
        _ ≤ (#(A₃ + B_small) : ℝ) := hcover_small
        _ ≤ (#H : ℝ) + (#B_small : ℝ) * (δ * (n : ℝ)) := hcov_small_H
        _ ≤ (2 + η₃) * (n : ℝ) + (η₂' / 16) * (n : ℝ) := by
            have hH_le : (#H : ℝ) ≤ (2 + η₃) * (n : ℝ) := hH_card.le
            have h3 : (#B_small : ℝ) * (δ * (n : ℝ)) = ((#B_small : ℝ) * δ) * (n : ℝ) := by ring
            rw [h3]
            exact add_le_add hH_le (mul_le_mul_of_nonneg_right hCaa_δ hn_pos.le)
        _ = (2 + (3 / 16 : ℝ) * η₂') * (n : ℝ) := by dsimp [η₃]; ring
    have hc1 : 1 - 2 * ε_aa - δ ≤ (1 - ε_aa) * (1 - ε_aa - δ) := by
      have hsum_nn : 0 ≤ ε_aa + δ := add_nonneg hε_aa_pos.le hδ_pos.le
      nlinarith only [hε_aa_pos.le, hsum_nn]
    have hc2 : 1 - (9 / 80 : ℝ) * η₂' ≤ 1 - 2 * ε_aa - δ := by
      have hC1 : δ ≤ η₂' / 16 := hδ_le_eta.trans (by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hη_pos, hC_aa_real])
      linarith only [hε_aa_le_eta, hC1]
    have hc3 : (2 + (3 / 16 : ℝ) * η₂') ≤ (1 - (9 / 80 : ℝ) * η₂') * (2 + η₂') := by
      nlinarith only [hη_pos, hη_le]
    have hn''_A'' : (n'' : ℝ) = (#A'' : ℝ) := congrArg (Nat.cast : ℕ → ℝ) hA''_card.symm
    have h2 : (2 + (3 / 16 : ℝ) * η₂') * (n : ℝ) ≤ (1 - ε_aa) * ((2 + η₂') * (#A'' : ℝ)) :=
      calc (2 + (3 / 16 : ℝ) * η₂') * (n : ℝ)
          ≤ (1 - (9 / 80 : ℝ) * η₂') * (2 + η₂') * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hc3 hn_pos.le
        _ ≤ (1 - 2 * ε_aa - δ) * (2 + η₂') * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2
              (by linarith only [hη_pos])) hn_pos.le
        _ ≤ (1 - ε_aa) * (1 - ε_aa - δ) * (2 + η₂') * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1
              (by linarith only [hη_pos])) hn_pos.le
        _ = (1 - ε_aa) * (2 + η₂') * ((1 - ε_aa - δ) * (n : ℝ)) := by ring
        _ ≤ (1 - ε_aa) * (2 + η₂') * (#A'' : ℝ) := by
            rw [← hn''_A'']
            exact mul_le_mul_of_nonneg_left hn''_ge
              (mul_nonneg h1_eps_aa_pos.le (by linarith only [hη_pos]))
        _ = (1 - ε_aa) * ((2 + η₂') * (#A'' : ℝ)) := by ring
    exact le_of_mul_le_mul_left (h1.trans h2) h1_eps_aa_pos
  exact ⟨A'', hA''_sub.trans (hA₃_sub.trans hA₀_sub),
    B'', hB''_sub.trans (hB₃_sub.trans hB₀_sub),
    hA''_ne, hB''_ne, hAB'', hn''_keep, hsum_A''B''⟩

/-! ### Main Modular and Integer Reduction Theorems -/

/-- Probabilistic-and-walk Pollard reduction in `ZMod p`: for every `β, ε_keep, η₂ > 0`, there
exists `C_red > 0` such that any nonempty equal-sized `A, B : Finset (ZMod p)` with
`#A ≤ ((1 - β) / 2) * p` either admit subsets `A' ⊆ A, B' ⊆ B` of size at most
`C_red * √(#A)` with `#(A' + B') ≥ 2 * #A - 1`, or admit equal-sized subsets `A'' ⊆ A, B'' ⊆ B`
with `#A'' ≥ (1 - ε_keep) * #A` and `#(A'' + B'') ≤ (2 + η₂) * #A''`. -/
theorem exists_medium_sumset_or_small_doubling
    {β ε_keep η₂ : ℝ} (hβ : 0 < β) (hε : 0 < ε_keep) (hη : 0 < η₂) :
    ∃ C_red : ℝ, 0 < C_red ∧
      ∀ {p : ℕ} [Fact p.Prime] (A B : Finset (ZMod p)),
        A.Nonempty → B.Nonempty → #A = #B →
        (#A : ℝ) ≤ ((1 - β) / 2) * (p : ℝ) →
        (∃ A' ⊆ A, ∃ B' ⊆ B,
          (#A' : ℝ) ≤ C_red * Real.sqrt (#A : ℝ) ∧
          (#B' : ℝ) ≤ C_red * Real.sqrt (#A : ℝ) ∧
          (2 : ℝ) * (#A : ℝ) - 1 ≤ (#(A' + B') : ℝ)) ∨
        (∃ A'' ⊆ A, ∃ B'' ⊆ B,
          A''.Nonempty ∧ B''.Nonempty ∧ #A'' = #B'' ∧
          (1 - ε_keep) * (#A : ℝ) ≤ (#A'' : ℝ) ∧
          (#(A'' + B'') : ℝ) ≤ (2 + η₂) * (#A'' : ℝ)) := by
  let ε_keep' : ℝ := min ε_keep (1 / 4)
  let η₂' : ℝ := min η₂ (1 / 10)
  have hε'_pos : 0 < ε_keep' := lt_min hε (by norm_num)
  have hε'_le : ε_keep' ≤ 1 / 4 := min_le_right _ _
  have hη'_pos : 0 < η₂' := lt_min hη (by norm_num)
  have hη'_le : η₂' ≤ 1 / 10 := min_le_right _ _
  let ε_aa : ℝ := min (η₂' / 40) (ε_keep' / 4)
  let η₃ : ℝ := η₂' / 8
  have hε_aa_pos : 0 < ε_aa := lt_min (by linarith only [hη'_pos]) (by linarith only [hε'_pos])
  obtain ⟨C_aa, hC_aa_pos, hBLT_aa⟩ :=
    Finset.exists_almost_all_subsets_add_ge (lam := 16) (ε := ε_aa) (by norm_num) hε_aa_pos
  let δ : ℝ := min (ε_keep' / 8) (η₂' / (16 * (C_aa : ℝ)))
  let ε₁ : ℝ := δ ^ 2 / 16
  have hC_aa_real : (1 : ℝ) ≤ (C_aa : ℝ) := by exact_mod_cast hC_aa_pos
  have hδ_pos : 0 < δ := lt_min (by linarith only [hε'_pos]) (by positivity)
  have hε₁_pos : 0 < ε₁ := by positivity
  let K_exp : ℝ := 100 + 10 / η₃
  have hK_exp_pos : 0 < K_exp := by positivity
  let C₀ : ℕ := Nat.ceil (Real.sqrt (K_exp / ε₁)) + 10
  let N₀ : ℕ := max (4 * C₀ ^ 2 + 100) (Nat.ceil (100 / ε₁) + 10 ^ 6)
  let C_red : ℝ := max (4 * (C₀ : ℝ)) (Real.sqrt (N₀ : ℝ) + 1)
  have hC₀_ge : 10 ≤ C₀ := Nat.le_add_left 10 _
  have hC_red_pos : 0 < C_red := (by positivity : 0 < Real.sqrt (N₀ : ℝ) + 1).trans_le
    (le_max_right _ _)
  refine ⟨C_red, hC_red_pos, fun {p} hp A B hA hB hAB hAp ↦ ?_⟩
  let n : ℕ := #A
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hA.card_pos
  by_cases hn_small : n ≤ N₀
  · left
    have hn_le_Cred : (n : ℝ) ≤ C_red * Real.sqrt (n : ℝ) := by
      have hsq_le : Real.sqrt (n : ℝ) ≤ Real.sqrt (N₀ : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hn_small)
      calc (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := (Real.mul_self_sqrt hn_pos.le).symm
        _ ≤ (Real.sqrt (N₀ : ℝ) + 1) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hsq_le]) (Real.sqrt_nonneg _)
        _ ≤ C_red * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
    refine ⟨A, Finset.Subset.rfl, B, Finset.Subset.rfl, hn_le_Cred, hAB ▸ hn_le_Cred, ?_⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    have h2n_lt_p : 2 * n - 1 ≤ p := by
      have h2n_real : (2 : ℝ) * (n : ℝ) ≤ (p : ℝ) := by nlinarith only [hAp, hβ, hp_pos]
      have h2n_nat : 2 * n ≤ p := by exact_mod_cast h2n_real
      omega
    have hcd := ZMod.cauchy_davenport hp.out hA hB
    have hmin : min p (#A + #B - 1) = 2 * n - 1 := by
      have : #A + #B - 1 = 2 * n - 1 := by simp [n, hAB]; omega
      rw [this, min_eq_right h2n_lt_p]
    have hnat : 2 * n - 1 ≤ #(A + B) := hmin ▸ hcd
    have hreal : ((2 * n - 1 : ℕ) : ℝ) ≤ (#(A + B) : ℝ) := Nat.cast_le.mpr hnat
    have h1_le_2n : 1 ≤ 2 * n := by have := hA.card_pos; change 1 ≤ 2 * n; omega
    rwa [Nat.cast_sub h1_le_2n, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hreal
  · push Not at hn_small
    have hn_gt_4C : 4 * (C₀ : ℝ) ^ 2 < (n : ℝ) := by
      have h1 : 4 * C₀ ^ 2 < n :=
        lt_of_le_of_lt ((Nat.le_add_right _ 100).trans (le_max_left _ _)) hn_small
      exact_mod_cast h1
    have hn_gt_106 : 10 ^ 6 < n :=
      lt_of_le_of_lt ((Nat.le_add_left (10 ^ 6) _).trans (le_max_right _ _)) hn_small
    have hn_gt_eps : 100 / ε₁ ≤ (n : ℝ) := by
      have h1 : Nat.ceil (100 / ε₁) < n :=
        lt_of_le_of_lt ((Nat.le_add_right _ (10 ^ 6)).trans (le_max_right _ _)) hn_small
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1.le)
    let t : ℕ := Nat.ceil (ε₁ * (n : ℝ))
    have ht_pos : 1 ≤ t := Nat.ceil_pos.mpr (mul_pos hε₁_pos hn_pos)
    have ht_le : (t : ℝ) ≤ 1.01 * ε₁ * (n : ℝ) := by
      have hceil := Nat.ceil_lt_add_one (mul_pos hε₁_pos hn_pos).le
      have h100 : 1 ≤ 0.01 * (ε₁ * (n : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hn_gt_eps hε₁_pos.le
        rw [mul_div_cancel₀ _ hε₁_pos.ne'] at hmul
        linarith only [hmul]
      linarith only [hceil, h100]
    let H : Finset (ZMod p) := A.popularAdd B t
    let L : Finset (ZMod p) := (A + B) \ H
    let q : ℝ := (C₀ : ℝ) / Real.sqrt (n : ℝ)
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hq_pos : 0 < q := by positivity
    have hq_lt1 : q < 1 := by
      have hC₀_real : (10 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀_ge
      have h1 : (2 * (C₀ : ℝ)) ^ 2 < (Real.sqrt (n : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt hn_pos.le]; linarith only [hn_gt_4C]
      have hlt : (C₀ : ℝ) < Real.sqrt (n : ℝ) := by nlinarith only [h1, hC₀_real, hsq_pos]
      exact (div_lt_one hsq_pos).mpr hlt
    have h1q2_nonneg : 0 ≤ 1 - q ^ 2 := by nlinarith only [hq_pos, hq_lt1]
    have h1q2_le1 : 1 - q ^ 2 ≤ 1 := by nlinarith only [hq_pos]
    have hexp_t_bound : (1 - q ^ 2) ^ t ≤ Real.exp (-K_exp) := by
      have h1 : 1 - q ^ 2 ≤ Real.exp (-(q ^ 2)) := by linarith only [Real.add_one_le_exp (-(q ^ 2))]
      have h2 : (1 - q ^ 2) ^ t ≤ (Real.exp (-(q ^ 2))) ^ t := pow_le_pow_left₀ h1q2_nonneg h1 t
      rw [← Real.exp_nat_mul] at h2
      have hC₀_sq : K_exp / ε₁ ≤ (C₀ : ℝ) ^ 2 := by
        have hsqrt : Real.sqrt (K_exp / ε₁) ≤ (C₀ : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_right _ 10 :
            Nat.ceil (Real.sqrt (K_exp / ε₁)) ≤ C₀))
        calc K_exp / ε₁ = (Real.sqrt (K_exp / ε₁)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ ≤ (C₀ : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
      have hmul_ge : K_exp ≤ (t : ℝ) * q ^ 2 := by
        have hq2 : q ^ 2 = (C₀ : ℝ) ^ 2 / (n : ℝ) := by
          dsimp [q]; rw [div_pow, Real.sq_sqrt hn_pos.le]
        calc K_exp = ε₁ * (K_exp / ε₁) := (mul_div_cancel₀ _ hε₁_pos.ne').symm
          _ ≤ ε₁ * (C₀ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hC₀_sq hε₁_pos.le
          _ = (ε₁ * (n : ℝ)) * ((C₀ : ℝ) ^ 2 / (n : ℝ)) := by
              rw [mul_assoc, mul_div_cancel₀ _ hn_pos.ne']
          _ ≤ (t : ℝ) * q ^ 2 := by
              rw [← hq2]; exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (sq_nonneg q)
      exact h2.trans (Real.exp_le_exp.mpr (by linarith only [hmul_ge]))
    have hexp_K_101 : Real.exp (-K_exp) ≤ 1 / 101 := by
      have h1 : 101 ≤ 1 + K_exp := by
        have : 0 ≤ 10 / η₃ := by positivity
        dsimp [K_exp]; linarith only [this]
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (h1.trans (by linarith only [Real.add_one_le_exp K_exp]))
    have hexp_K_eta : Real.exp (-K_exp) ≤ η₃ / 10 := by
      have h1 : 10 / η₃ ≤ 1 + K_exp := by dsimp [K_exp]; linarith only
      rw [Real.exp_neg, inv_eq_one_div]
      calc 1 / Real.exp K_exp ≤ 1 / (10 / η₃) :=
            one_div_le_one_div_of_le (by positivity)
              (h1.trans (by linarith only [Real.add_one_le_exp K_exp]))
        _ = η₃ / 10 := by rw [one_div_div]
    by_cases hcaseA : (2 + η₃) * (n : ℝ) ≤ (#H : ℝ)
    · left
      have hsum_exp : (2 : ℝ) * (n : ℝ) ≤
          ∑ S ∈ A.powerset, ∑ T ∈ B.powerset,
            bernoulliWeight q A S * bernoulliWeight q B T * (#(S + T) : ℝ) := by
        rw [expectation_card_add_eq]
        have hterm : ∀ x ∈ H, 1 - Real.exp (-K_exp) ≤
            1 - (1 - q ^ 2) ^ (A.addConvolution B x) := fun x hx ↦ by
          have hr : t ≤ A.addConvolution B x := (Finset.mem_popularAdd_iff.mp hx).2
          have hpow := pow_le_pow_of_le_one h1q2_nonneg h1q2_le1 hr
          linarith only [hpow, hexp_t_bound]
        have hsum_H : (#H : ℝ) * (1 - Real.exp (-K_exp)) ≤
            ∑ x ∈ A + B, (1 - (1 - q ^ 2) ^ (A.addConvolution B x)) := by
          calc (#H : ℝ) * (1 - Real.exp (-K_exp))
              = ∑ _ ∈ H, (1 - Real.exp (-K_exp)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ x ∈ H, (1 - (1 - q ^ 2) ^ (A.addConvolution B x)) := Finset.sum_le_sum hterm
            _ ≤ ∑ x ∈ A + B, (1 - (1 - q ^ 2) ^ (A.addConvolution B x)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ ↦
                  sub_nonneg.mpr (pow_le_one₀ h1q2_nonneg h1q2_le1)
        have h1exp : (2 : ℝ) ≤ (2 + η₃) * (1 - Real.exp (-K_exp)) := by
          have hη₃_pos : 0 < η₃ := by dsimp [η₃]; positivity
          have hη₃_le : η₃ ≤ 1 / 80 := by dsimp [η₃]; linarith only [hη'_le]
          have hmul : (2 + η₃) * (1 - η₃ / 10) ≤ (2 + η₃) * (1 - Real.exp (-K_exp)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hexp_K_eta]) (by linarith only [hη₃_pos])
          nlinarith only [hmul, hη₃_pos, hη₃_le]
        calc (2 : ℝ) * (n : ℝ) ≤ ((2 + η₃) * (1 - Real.exp (-K_exp))) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right h1exp hn_pos.le
          _ = ((2 + η₃) * (n : ℝ)) * (1 - Real.exp (-K_exp)) := by ring
          _ ≤ (#H : ℝ) * (1 - Real.exp (-K_exp)) :=
              mul_le_mul_of_nonneg_right hcaseA (by linarith only [hexp_K_101])
          _ ≤ ∑ x ∈ A + B, (1 - (1 - q ^ 2) ^ (A.addConvolution B x)) := hsum_H
      obtain ⟨A', hA', B', hB', hcA', hcB', hsum'⟩ :=
        exists_small_subsets_card_add_ge_of_expectation hAB hC₀_ge hn_gt_106 hn_gt_4C hsum_exp
      exact ⟨A', hA', B', hB',
        hcA'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)),
        hcB'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)), hsum'⟩
    · push Not at hcaseA
      by_cases hcaseB : 3 * ε₁ * (n : ℝ) ^ 2 ≤ ∑ x ∈ L, (A.addConvolution B x : ℝ)
      · left
        have hsum_exp : (2 : ℝ) * (n : ℝ) ≤
            ∑ S ∈ A.powerset, ∑ T ∈ B.powerset,
              bernoulliWeight q A S * bernoulliWeight q B T * (#(S + T) : ℝ) := by
          rw [expectation_card_add_eq]
          have hterm : ∀ x ∈ L,
              (A.addConvolution B x : ℝ) * (1 - Real.exp (-K_exp)) ≤
                (t : ℝ) * (1 - (1 - q ^ 2) ^ (A.addConvolution B x)) := fun x hx ↦ by
            have hxL := Finset.mem_sdiff.mp hx
            have hlt : A.addConvolution B x < t :=
              not_le.mp fun hle ↦ hxL.2 (Finset.mem_popularAdd_iff.mpr ⟨hxL.1, hle⟩)
            have h1 : (A.addConvolution B x : ℝ) * (1 - Real.exp (-K_exp)) ≤
                (A.addConvolution B x : ℝ) * (1 - (1 - q ^ 2) ^ t) :=
              mul_le_mul_of_nonneg_left (by linarith only [hexp_t_bound]) (Nat.cast_nonneg _)
            exact h1.trans (mul_one_sub_pow_ge_mul_one_sub_pow h1q2_nonneg h1q2_le1 hlt.le)
          have hsum_L : (∑ x ∈ L, (A.addConvolution B x : ℝ)) * (1 - Real.exp (-K_exp)) ≤
              (t : ℝ) * ∑ x ∈ L, (1 - (1 - q ^ 2) ^ (A.addConvolution B x)) := by
            rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_le_sum hterm
          have hsum_L_ge : (300 / 101 : ℝ) * ε₁ * (n : ℝ) ^ 2 ≤
              (t : ℝ) * ∑ x ∈ L, (1 - (1 - q ^ 2) ^ (A.addConvolution B x)) := by
            have h1 : (100 / 101 : ℝ) ≤ 1 - Real.exp (-K_exp) := by linarith only [hexp_K_101]
            calc (300 / 101 : ℝ) * ε₁ * (n : ℝ) ^ 2
                = (3 * ε₁ * (n : ℝ) ^ 2) * (100 / 101 : ℝ) := by ring
              _ ≤ (∑ x ∈ L, (A.addConvolution B x : ℝ)) * (1 - Real.exp (-K_exp)) :=
                  mul_le_mul hcaseB h1 (by norm_num) (by positivity)
              _ ≤ (t : ℝ) * ∑ x ∈ L, (1 - (1 - q ^ 2) ^ (A.addConvolution B x)) := hsum_L
          have hdiv_t : (2 : ℝ) * (n : ℝ) ≤
            ∑ x ∈ L, (1 - (1 - q ^ 2) ^ (A.addConvolution B x)) := by
            refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr ht_pos)
            calc (t : ℝ) * ((2 : ℝ) * (n : ℝ))
                ≤ (1.01 * ε₁ * (n : ℝ)) * ((2 : ℝ) * (n : ℝ)) :=
                  mul_le_mul_of_nonneg_right ht_le (by positivity)
              _ = 2.02 * ε₁ * (n : ℝ) ^ 2 := by ring
              _ ≤ (300 / 101 : ℝ) * ε₁ * (n : ℝ) ^ 2 := by
                  nlinarith only [hε₁_pos, sq_nonneg (n : ℝ)]
              _ ≤ (t : ℝ) * ∑ x ∈ L, (1 - (1 - q ^ 2) ^ (A.addConvolution B x)) := hsum_L_ge
          exact hdiv_t.trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦
            sub_nonneg.mpr (pow_le_one₀ h1q2_nonneg h1q2_le1))
        obtain ⟨A', hA', B', hB', hcA', hcB', hsum'⟩ :=
          exists_small_subsets_card_add_ge_of_expectation hAB hC₀_ge hn_gt_106 hn_gt_4C hsum_exp
        exact ⟨A', hA', B', hB',
          hcA'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)),
          hcB'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)), hsum'⟩
      · push Not at hcaseB
        right
        obtain ⟨A'', hA'', B'', hB'', hA''_ne, hB''_ne, hAB'', hcA'', hsum''⟩ :=
          exists_small_doubling_of_small_popular hA hAB hε'_pos hε'_le hη'_pos hη'_le
            hC_aa_pos (fun h1 h2 h3 h4 ↦ hBLT_aa h1 h2 h3 h4) hcaseA hcaseB
        have hkeep_relax : (1 - ε_keep) * (#A : ℝ) ≤ (#A'' : ℝ) :=
          (mul_le_mul_of_nonneg_right (by linarith only [min_le_left ε_keep (1 / 4)])
            hn_pos.le).trans hcA''
        have hdoub_relax : (#(A'' + B'') : ℝ) ≤ (2 + η₂) * (#A'' : ℝ) :=
          hsum''.trans (mul_le_mul_of_nonneg_right (by linarith only [min_le_left η₂ (1 / 10)])
            (Nat.cast_nonneg _))
        exact ⟨A'', hA'', B'', hB'', hA''_ne, hB''_ne, hAB'', hkeep_relax, hdoub_relax⟩

private lemma injOn_intCast_zmod_Icc {p K : ℕ} (hp : K < p) {U : Finset ℤ}
    (hU : ∀ z ∈ U, 0 ≤ z ∧ z ≤ (K : ℤ)) :
    Set.InjOn (Int.cast : ℤ → ZMod p) (U : Set ℤ) := by
  intro x hx y hy heq
  have hx_b := hU x hx
  have hy_b := hU y hy
  have hxn : x.toNat < p := by omega
  have hyn : y.toNat < p := by omega
  have hx_nat : (x.toNat : ZMod p) = (x : ZMod p) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hx_b.1]
  have hy_nat : (y.toNat : ZMod p) = (y : ZMod p) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hy_b.1]
  have hval : (x.toNat : ZMod p).val = (y.toNat : ZMod p).val := by
    rw [hx_nat, heq, hy_nat]
  rw [ZMod.val_natCast_of_lt hxn, ZMod.val_natCast_of_lt hyn] at hval
  omega

private lemma pull_back_int_subsets_card {p : ℕ}
    {A B : Finset ℤ} {a₀ b₀ : ℤ} {M : ℕ} (hp_span : 2 * M < p)
    (hA_range : ∀ a ∈ A, 0 ≤ a - a₀ ∧ a - a₀ ≤ (M : ℤ))
    (hB_range : ∀ b ∈ B, 0 ≤ b - b₀ ∧ b - b₀ ≤ (M : ℤ))
    {S_mod T_mod : Finset (ZMod p)}
    (hS_sub : S_mod ⊆ (A.image (fun a ↦ a - a₀)).image (Int.cast : ℤ → ZMod p))
    (hT_sub : T_mod ⊆ (B.image (fun b ↦ b - b₀)).image (Int.cast : ℤ → ZMod p)) :
    ∃ S ⊆ A, ∃ T ⊆ B, #S = #S_mod ∧ #T = #T_mod ∧ #(S + T) = #(S_mod + T_mod) := by
  let A_sh : Finset ℤ := A.image (fun a ↦ a - a₀)
  let B_sh : Finset ℤ := B.image (fun b ↦ b - b₀)
  have hA_sh_inj : Set.InjOn (Int.cast : ℤ → ZMod p) (A_sh : Set ℤ) :=
    injOn_intCast_zmod_Icc hp_span fun z hz ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      have h := hA_range a ha
      exact ⟨h.1, by push_cast; linarith only [h.1, h.2]⟩
  have hB_sh_inj : Set.InjOn (Int.cast : ℤ → ZMod p) (B_sh : Set ℤ) :=
    injOn_intCast_zmod_Icc hp_span fun z hz ↦ by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
      have h := hB_range b hb
      exact ⟨h.1, by push_cast; linarith only [h.1, h.2]⟩
  let S_sh : Finset ℤ := A_sh.filter fun x ↦ (x : ZMod p) ∈ S_mod
  let T_sh : Finset ℤ := B_sh.filter fun y ↦ (y : ZMod p) ∈ T_mod
  have hS_im : S_sh.image (Int.cast : ℤ → ZMod p) = S_mod := by
    ext u; simp only [Finset.mem_image, Finset.mem_filter, S_sh]
    exact ⟨fun ⟨_, ⟨_, hx⟩, h⟩ ↦ h ▸ hx, fun hu ↦
      let ⟨x, hxA, h⟩ := Finset.mem_image.mp (hS_sub hu); ⟨x, ⟨hxA, h ▸ hu⟩, h⟩⟩
  have hT_im : T_sh.image (Int.cast : ℤ → ZMod p) = T_mod := by
    ext u; simp only [Finset.mem_image, Finset.mem_filter, T_sh]
    exact ⟨fun ⟨_, ⟨_, hy⟩, h⟩ ↦ h ▸ hy, fun hu ↦
      let ⟨y, hyB, h⟩ := Finset.mem_image.mp (hT_sub hu); ⟨y, ⟨hyB, h ▸ hu⟩, h⟩⟩
  have hS_sh_card : #S_sh = #S_mod :=
    (hS_im ▸ Finset.card_image_of_injOn (hA_sh_inj.mono (Finset.filter_subset _ _))).symm
  have hT_sh_card : #T_sh = #T_mod :=
    (hT_im ▸ Finset.card_image_of_injOn (hB_sh_inj.mono (Finset.filter_subset _ _))).symm
  have hST_im : (S_sh + T_sh).image (Int.cast : ℤ → ZMod p) = S_mod + T_mod := by
    rw [← hS_im, ← hT_im]
    ext u; simp only [Finset.mem_image, Finset.mem_add]
    constructor
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨(x : ZMod p), ⟨x, hx, rfl⟩, (y : ZMod p), ⟨y, hy, rfl⟩, by push_cast; rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by push_cast; rfl⟩
  have hST_inj : Set.InjOn (Int.cast : ℤ → ZMod p) (↑(S_sh + T_sh) : Set ℤ) :=
    injOn_intCast_zmod_Icc (U := S_sh + T_sh) hp_span fun z hz ↦ by
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
      have hx' : x ∈ A_sh := (Finset.mem_filter.mp hx).1
      have hy' : y ∈ B_sh := (Finset.mem_filter.mp hy).1
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy'
      have ha' := hA_range a ha
      have hb' := hB_range b hb
      exact ⟨by linarith only [ha'.1, hb'.1], by push_cast; linarith only [ha'.2, hb'.2]⟩
  have hST_sh_card : #(S_sh + T_sh) = #(S_mod + T_mod) :=
    (hST_im ▸ Finset.card_image_of_injOn hST_inj).symm
  let S : Finset ℤ := S_sh.image (fun x ↦ x + a₀)
  let T : Finset ℤ := T_sh.image (fun y ↦ y + b₀)
  have hS_A : S ⊆ A := fun a ha ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp (Finset.filter_subset _ _ hx)
    simpa [sub_add_cancel] using ha'
  have hT_B : T ⊆ B := fun b hb ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp (Finset.filter_subset _ _ hy)
    simpa [sub_add_cancel] using hb'
  have hST_eq : S + T = (S_sh + T_sh).image (fun z ↦ z + (a₀ + b₀)) := by
    ext w; simp only [Finset.mem_add, Finset.mem_image, S, T]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨x + a₀, ⟨x, hx, rfl⟩, y + b₀, ⟨y, hy, rfl⟩, by ring⟩
  refine ⟨S, hS_A, T, hT_B, ?_, ?_, ?_⟩
  · exact (Finset.card_image_of_injective _ (fun _ _ h ↦ by linarith)).trans hS_sh_card
  · exact (Finset.card_image_of_injective _ (fun _ _ h ↦ by linarith)).trans hT_sh_card
  · rw [hST_eq, Finset.card_image_of_injective _ (fun _ _ h ↦ by linarith), hST_sh_card]

/-- Integer corollary of `exists_medium_sumset_or_small_doubling`: for every `ε_keep, η₂ > 0`,
there exists `C_red > 0` such that any nonempty equal-sized `A, B : Finset ℤ` either admit subsets
`A' ⊆ A, B' ⊆ B` of size at most `C_red * √(#A)` with `#(A' + B') ≥ 2 * #A - 1`, or admit
equal-sized subsets `A'' ⊆ A, B'' ⊆ B` with `#A'' ≥ (1 - ε_keep) * #A` and
`#(A'' + B'') ≤ (2 + η₂) * #A''`. -/
theorem exists_int_medium_sumset_or_small_doubling
    {ε_keep η₂ : ℝ} (hε : 0 < ε_keep) (hη : 0 < η₂) :
    ∃ C_red : ℝ, 0 < C_red ∧
      ∀ (A B : Finset ℤ),
        A.Nonempty → B.Nonempty → #A = #B →
        (∃ A' ⊆ A, ∃ B' ⊆ B,
          (#A' : ℝ) ≤ C_red * Real.sqrt (#A : ℝ) ∧
          (#B' : ℝ) ≤ C_red * Real.sqrt (#A : ℝ) ∧
          (2 : ℝ) * (#A : ℝ) - 1 ≤ (#(A' + B') : ℝ)) ∨
        (∃ A'' ⊆ A, ∃ B'' ⊆ B,
          A''.Nonempty ∧ B''.Nonempty ∧ #A'' = #B'' ∧
          (1 - ε_keep) * (#A : ℝ) ≤ (#A'' : ℝ) ∧
          (#(A'' + B'') : ℝ) ≤ (2 + η₂) * (#A'' : ℝ)) := by
  obtain ⟨C_red, hC_red_pos, hmod⟩ :=
    exists_medium_sumset_or_small_doubling (β := 1 / 2) (by norm_num) hε hη
  refine ⟨C_red, hC_red_pos, fun A B hA hB hAB ↦ ?_⟩
  let a₀ : ℤ := A.min' hA
  let b₀ : ℤ := B.min' hB
  let A_sh : Finset ℤ := A.image (fun a ↦ a - a₀)
  let B_sh : Finset ℤ := B.image (fun b ↦ b - b₀)
  have hA_sh_ne : A_sh.Nonempty := hA.image _
  have hB_sh_ne : B_sh.Nonempty := hB.image _
  let M : ℕ := (max (A_sh.max' hA_sh_ne) (B_sh.max' hB_sh_ne)).toNat
  have hA_range : ∀ a ∈ A, 0 ≤ a - a₀ ∧ a - a₀ ≤ (M : ℤ) := fun a ha ↦ by
    have hmin : a₀ ≤ a := Finset.min'_le A a ha
    have hmax : a - a₀ ≤ A_sh.max' hA_sh_ne := Finset.le_max' A_sh _ (Finset.mem_image_of_mem _ ha)
    have hmax_nn : 0 ≤ max (A_sh.max' hA_sh_ne) (B_sh.max' hB_sh_ne) :=
      le_trans (sub_nonneg.mpr hmin) (hmax.trans (le_max_left _ _))
    exact ⟨sub_nonneg.mpr hmin, hmax.trans ((le_max_left _ _).trans_eq
      (Int.toNat_of_nonneg hmax_nn).symm)⟩
  have hB_range : ∀ b ∈ B, 0 ≤ b - b₀ ∧ b - b₀ ≤ (M : ℤ) := fun b hb ↦ by
    have hmin : b₀ ≤ b := Finset.min'_le B b hb
    have hmax : b - b₀ ≤ B_sh.max' hB_sh_ne := Finset.le_max' B_sh _ (Finset.mem_image_of_mem _ hb)
    have hmax_nn : 0 ≤ max (A_sh.max' hA_sh_ne) (B_sh.max' hB_sh_ne) :=
      le_trans (sub_nonneg.mpr hmin) (hmax.trans (le_max_right _ _))
    exact ⟨sub_nonneg.mpr hmin, hmax.trans ((le_max_right _ _).trans_eq
      (Int.toNat_of_nonneg hmax_nn).symm)⟩
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (2 * M + 4 * #A + 10)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_span : 2 * M < p := by omega
  let A_mod : Finset (ZMod p) := A_sh.image (Int.cast : ℤ → ZMod p)
  let B_mod : Finset (ZMod p) := B_sh.image (Int.cast : ℤ → ZMod p)
  have hA_sh_card : #A_sh = #A := Finset.card_image_of_injective _ (fun _ _ h ↦ by linarith)
  have hB_sh_card : #B_sh = #B := Finset.card_image_of_injective _ (fun _ _ h ↦ by linarith)
  have hA_mod_card : #A_mod = #A := by
    rw [← hA_sh_card]
    exact Finset.card_image_of_injOn (injOn_intCast_zmod_Icc (by omega : M < p) fun z hz ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz; exact hA_range a ha)
  have hB_mod_card : #B_mod = #B := by
    rw [← hB_sh_card]
    exact Finset.card_image_of_injOn (injOn_intCast_zmod_Icc (by omega : M < p) fun z hz ↦ by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz; exact hB_range b hb)
  have hAp_mod : (#A_mod : ℝ) ≤ ((1 - 1 / 2) / 2) * (p : ℝ) := by
    rw [hA_mod_card]
    have h4 : (4 * #A : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 4 * #A ≤ p)
    linarith only [h4]
  rcases hmod A_mod B_mod (hA_sh_ne.image _) (hB_sh_ne.image _)
      (by rw [hA_mod_card, hB_mod_card, hAB]) hAp_mod with
    ⟨A'_mod, hA'_sub, B'_mod, hB'_sub, hcA', hcB', hsum'⟩ |
    ⟨A''_mod, hA''_sub, B''_mod, hB''_sub, hA''_ne, hB''_ne, hAB'', hcA'', hsum''⟩
  · left
    obtain ⟨A', hA', B', hB', hcA_eq, hcB_eq, hsum_eq⟩ :=
      pull_back_int_subsets_card hp_span hA_range hB_range hA'_sub hB'_sub
    rw [hA_mod_card] at hcA' hcB' hsum'
    exact ⟨A', hA', B', hB', hcA_eq ▸ hcA', hcB_eq ▸ hcB', hsum_eq ▸ hsum'⟩
  · right
    obtain ⟨A'', hA'', B'', hB'', hcA_eq, hcB_eq, hsum_eq⟩ :=
      pull_back_int_subsets_card hp_span hA_range hB_range hA''_sub hB''_sub
    have hA''_ne' : A''.Nonempty := Finset.card_pos.mp (hcA_eq ▸ hA''_ne.card_pos)
    have hB''_ne' : B''.Nonempty := Finset.card_pos.mp (hcB_eq ▸ hB''_ne.card_pos)
    have hAB''_eq : #A'' = #B'' := by rw [hcA_eq, hcB_eq, hAB'']
    rw [hA_mod_card] at hcA''
    exact ⟨A'', hA'', B'', hB'', hA''_ne', hB''_ne', hAB''_eq,
      hcA_eq ▸ hcA'', hcA_eq ▸ (hsum_eq ▸ hsum'')⟩

end Papers.arxiv_2210_07196
