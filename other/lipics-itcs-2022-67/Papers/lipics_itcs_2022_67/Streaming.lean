module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ezra and Ron D. Rothblum, "Small
   Circuits Imply Efficient Arthur-Merlin Protocols", lipics-itcs-2022-67, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.67. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Papers.lipics_itcs_2022_67.InnerProductHIP

import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Foundations.Data.BitString.List
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# AM[2d] Streaming Protocols for Low-Degree Polynomials (Theorem 9)

This module formalizes Theorem 9 of *Small Circuits Imply Efficient Arthur-Merlin Protocols*
(`lipics-itcs-2022-67`, DOI: `10.4230/LIPIcs.ITCS.2022.67`):

- **Homogeneous degree-`d` polynomial representation (`exists_homog_repr`)**: every function in
  `lowDegree (ZMod 2) (Fin n) d` (`d ≥ 1`) can be written as `c₀ ⊕ ∑_{j : Fin d → Fin n} coef j ·
  ∏_{r : Fin d} x (j r)`.
- **Multi-round `AM[2d]`-DS sumcheck-style protocol with linear-combination collapsing
  (`homogAMDS`, `theorem9_am2d_ds_low_degree_poly`)**: given a size-`S` `DNF ∘ T` circuit
  approximating `IP₂` on `5 / 6 + ε` of `n`-bit inputs, every degree-`d` polynomial `P : {0,1}^n →
  {0,1}` admits an `AM[2d]`-DS protocol with `O(d · (log d)² · log(S / ε) · log(d) / ε²)`
  randomness, proof length, and verifier space complexity.
- See `Papers/lipics_itcs_2022_67/Triangle.lean` for Definition 10 (`⊕Triangle`) and Theorem 11.
-/

public section

namespace Papers.lipics_itcs_2022_67

open Cslib Cslib.BitString Cslib.Complexity Cslib.Complexity.AMGame Cslib.Streaming Finset

/-! ### Homogeneous Degree-`d` Polynomial Representation over `GF(2)` -/

/-- Evaluate a homogeneous degree-`d` polynomial given by coefficient tensor
`coef : (Fin d → Fin n) → Bool` on `x : BitString n`. -/
@[expose] def evalHomogPoly {n d : ℕ} (coef : (Fin d → Fin n) → Bool) (x : BitString n) : Bool :=
  ∑ j : Fin d → Fin n, coef j * ∏ r : Fin d, x (j r)

theorem evalHomogPoly_eq {n d : ℕ} (coef : (Fin d → Fin n) → Bool) (x : BitString n) :
    evalHomogPoly coef x = ∑ j : Fin d → Fin n, coef j * ∏ r : Fin d, x (j r) := rfl

/-- Every function in `lowDegree (ZMod 2) (Fin n) d` has a constant term `c₀ : Bool` and
a homogeneous degree-`d` coefficient tensor `coef : (Fin d → Fin n) → Bool` over `GF(2)`. -/
theorem exists_homog_repr {n d : ℕ} {P : BitString n → ZMod 2}
    (hP : P ∈ lowDegree (ZMod 2) (Fin n) d) :
    ∃ (c₀ : Bool) (coef : (Fin d → Fin n) → Bool),
      ∀ x : BitString n, bitEquiv (P x) = c₀ + evalHomogPoly coef x := by
  classical
  -- Express `P` as a finite linear combination of monomials of size `≤ d`.
  let M : Finset (Finset (Fin n)) := univ.filter fun S : Finset (Fin n) ↦ #S ≤ d
  let enum : Fin M.card ≃ M := (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
  have hspan : P ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin M.card ↦
      monomial (ZMod 2) (enum i).1) := by
    refine Submodule.span_mono ?_ hP
    rintro _ ⟨S, hS, rfl⟩
    have hSm : S ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩
    exact ⟨enum.symm ⟨S, hSm⟩, by simp⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hspan
  obtain ⟨c, hc⟩ := hspan
  -- For each nonempty `S ∈ M`, build a tuple `tupleOf S : Fin d → Fin n` whose image is `S`.
  have hex_tuple (S : Finset (Fin n)) (hS : #S ≤ d) (hne : S.Nonempty) :
      ∃ tup : Fin d → Fin n,
        ∀ x : BitString n, bitEquiv (monomial (ZMod 2) S x) = ∏ r : Fin d, x (tup r) := by
    let eS : Fin #S ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let a₀ : Fin n := hne.choose
    have ha₀ : a₀ ∈ S := hne.choose_spec
    let tup : Fin d → Fin n := fun r ↦
      if hr : r.val < #S then (eS ⟨r.val, hr⟩).1 else a₀
    refine ⟨tup, fun x ↦ ?_⟩
    rw [monomial_apply]
    have hiff : (∀ a ∈ S, x a = true) ↔ (∀ r : Fin d, x (tup r) = true) := by
      constructor
      · intro hall r
        dsimp only [tup]
        split_ifs with hr
        · exact hall _ (eS ⟨r.val, hr⟩).2
        · exact hall a₀ ha₀
      · intro hall a ha
        let idx : Fin #S := eS.symm ⟨a, ha⟩
        have hlt : idx.val < d := lt_of_lt_of_le idx.2 hS
        have h := hall ⟨idx.val, hlt⟩
        dsimp only [tup] at h
        rw [dite_eq_left idx.2] at h
        simpa [idx] using h
    by_cases h : ∀ a ∈ S, x a = true
    · rw [ite_eq_left h]
      exact (Finset.prod_eq_one fun r _ ↦ hiff.mp h r).symm
    · rw [ite_eq_right h]
      have hnot : ¬∀ r : Fin d, x (tup r) = true := fun h' ↦ h (hiff.mpr h')
      push Not at hnot
      obtain ⟨r, hr⟩ := hnot
      exact (Finset.prod_eq_zero (Finset.mem_univ r) (Bool.eq_false_iff.mpr hr)).symm
  -- Accumulate constant term (from `S = ∅`) and tuple coefficients (from nonempty `S`).
  let c₀ : Bool := ∑ i : Fin M.card, if (enum i).1 = ∅ then bitEquiv (c i) else false
  let coef : (Fin d → Fin n) → Bool := fun j ↦
    ∑ i : Fin M.card,
      if h : (enum i).1.Nonempty then
        if (hex_tuple (enum i).1 (Finset.mem_filter.mp (enum i).2).2 h).choose = j then
          bitEquiv (c i)
        else false
      else false
  refine ⟨c₀, coef, fun x ↦ ?_⟩
  have hPx : bitEquiv (P x) =
      ∑ i : Fin M.card, bitEquiv (c i) * bitEquiv (monomial (ZMod 2) (enum i).1 x) := by
    have h1 : P x = ∑ i : Fin M.card, c i * monomial (ZMod 2) (enum i).1 x := by
      rw [← hc]; simp [Finset.sum_apply, smul_eq_mul]
    rw [h1, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_mul bitEquiv _ _
  have hhom : evalHomogPoly coef x =
      ∑ i : Fin M.card,
        if (enum i).1.Nonempty then bitEquiv (c i) * bitEquiv (monomial (ZMod 2) (enum i).1 x)
        else false := by
    unfold evalHomogPoly
    simp only [coef, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hne : (enum i).1.Nonempty
    · simp only [hne, ↓reduceDIte, ↓reduceIte]
      set tup := (hex_tuple (enum i).1 (Finset.mem_filter.mp (enum i).2).2 hne).choose
      have htup : bitEquiv (monomial (ZMod 2) (enum i).1 x) = ∏ r : Fin d, x (tup r) :=
        (hex_tuple (enum i).1 (Finset.mem_filter.mp (enum i).2).2 hne).choose_spec x
      rw [Finset.sum_eq_single tup]
      · simp [htup]
      · intro j _ hne_j
        rw [ite_eq_right (Ne.symm hne_j)]
        exact zero_mul _
      · simp
    · simp only [hne, ↓reduceDIte, ↓reduceIte]
      exact Finset.sum_eq_zero fun _ _ ↦ zero_mul _
  rw [hPx, hhom]
  dsimp only [c₀]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases Finset.eq_empty_or_nonempty (enum i).1 with hemp | hne
  · rw [ite_eq_left hemp, ite_eq_right (by simp [hemp]), hemp, monomial_empty]
    change bitEquiv (c i) * 1 = bitEquiv (c i) + 0
    simp
  · have hne' : (enum i).1 ≠ ∅ := hne.ne_empty
    rw [ite_eq_right hne', ite_eq_left hne]
    exact (zero_add _).symm

/-! ### Stage-`i` Weights, Peeling, and Linear-Code Pullback -/

/-- Stage-`i` partial evaluation of a homogeneous degree-`d` polynomial with prefix weight `β`. -/
@[expose] def evalWeight {n d : ℕ} (coef : (Fin d → Fin n) → Bool) (x : BitString n)
    {i : ℕ} (hi : i ≤ d) (β : (Fin i → Fin n) → Bool) : Bool :=
  ∑ j : Fin d → Fin n,
    β (fun r : Fin i ↦ j ⟨r.val, lt_of_lt_of_le r.2 hi⟩) *
    (∏ r : Fin (d - i), x (j ⟨i + r.val, by omega⟩)) *
    coef j

/-- At `i = 0` with constant weight `1`, `evalWeight` recovers `evalHomogPoly`. -/
theorem evalWeight_zero {n d : ℕ} (coef : (Fin d → Fin n) → Bool) (x : BitString n) :
    evalWeight coef x (Nat.zero_le d) (fun _ ↦ true) = evalHomogPoly coef x := by
  unfold evalWeight evalHomogPoly
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hprod : (∏ r : Fin (d - 0), x (j ⟨0 + r.val, by omega⟩)) = ∏ r : Fin d, x (j r) := by
    refine Finset.prod_bij (fun r _ ↦ ⟨r.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg Fin.val h))
      (fun r _ ↦ ⟨⟨r.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun r _ ↦ by simp)
  rw [hprod]
  change 1 * (∏ r : Fin d, x (j r)) * coef j = coef j * ∏ r : Fin d, x (j r)
  rw [one_mul, mul_comm]

/-- At `i = d`, `evalWeight` is independent of the input `x`. -/
theorem evalWeight_self {n d : ℕ} (coef : (Fin d → Fin n) → Bool) (x y : BitString n)
    (β : (Fin d → Fin n) → Bool) :
    evalWeight coef x le_rfl β = evalWeight coef y le_rfl β := by
  unfold evalWeight
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h0 : d - d = 0 := Nat.sub_self d
  have hprod (z : BitString n) : (∏ r : Fin (d - d), z (j ⟨d + r.val, by omega⟩)) = true :=
    Finset.prod_eq_one fun r _ ↦ absurd r.2 (by omega)
  rw [hprod x, hprod y]

/-- `evalWeight` is linear in the prefix weight `β` (over `GF(2)`). -/
theorem evalWeight_linearComb {n d M : ℕ} (coef : (Fin d → Fin n) → Bool) (x : BitString n)
    {i : ℕ} (hi : i ≤ d) (α : BitString M) (β : Fin M → (Fin i → Fin n) → Bool) :
    evalWeight coef x hi (fun p ↦ ∑ c : Fin M, α c * β c p) =
      ∑ c : Fin M, α c * evalWeight coef x hi (β c) := by
  unfold evalWeight
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- `evalWeight` of the zero weight is `false`. -/
theorem evalWeight_zeroWeight {n d : ℕ} (coef : (Fin d → Fin n) → Bool) (x : BitString n)
    {i : ℕ} (hi : i ≤ d) :
    evalWeight coef x hi (fun _ ↦ false) = false := by
  unfold evalWeight
  exact Finset.sum_eq_zero fun _ _ ↦ by
    change (0 : Bool) * _ * _ = 0
    rw [zero_mul, zero_mul]

/-- The `n`-bit slice vector obtained by peeling coordinate `i` off a stage-`i` weight `β`. -/
def sliceVec {n d : ℕ} (coef : (Fin d → Fin n) → Bool) (x : BitString n)
    {i : ℕ} (hi : i < d) (β : (Fin i → Fin n) → Bool) (u : Fin n) : Bool :=
  ∑ j ∈ univ.filter (fun j : Fin d → Fin n ↦ j ⟨i, hi⟩ = u),
    β (fun r : Fin i ↦ j ⟨r.val, lt_trans r.2 hi⟩) *
    (∏ r : Fin (d - (i + 1)), x (j ⟨i + 1 + r.val, by omega⟩)) *
    coef j

/-- **Peeling Identity**: `evalWeight` at stage `i < d` equals `IP₂(x, sliceVec β)`. -/
theorem evalWeight_eq_ip2_sliceVec {n d : ℕ} (coef : (Fin d → Fin n) → Bool) (x : BitString n)
    {i : ℕ} (hi : i < d) (β : (Fin i → Fin n) → Bool) :
    evalWeight coef x hi.le β = ip2 x (sliceVec coef x hi β) := by
  rw [ip2_eq]
  unfold evalWeight dotProduct sliceVec
  have hpeel (j : Fin d → Fin n) :
      (∏ r : Fin (d - i), x (j ⟨i + r.val, by omega⟩)) =
        x (j ⟨i, hi⟩) * ∏ r : Fin (d - (i + 1)), x (j ⟨i + 1 + r.val, by omega⟩) := by
    have hpos : 0 < d - i := Nat.sub_pos_of_lt hi
    let r0 : Fin (d - i) := ⟨0, hpos⟩
    rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ r0)]
    congr 1
    refine Finset.prod_bij (fun r hr ↦ ⟨r.val - 1, by
        have hne : r.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h0)
        omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun r₁ hr₁ r₂ hr₂ heq ↦ by
        have h1 : r₁.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hr₁).1 (Fin.ext h0)
        have h2 : r₂.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hr₂).1 (Fin.ext h0)
        have hv : r₁.val - 1 = r₂.val - 1 := congrArg Fin.val heq
        exact Fin.ext (by omega))
      (fun s _ ↦ ⟨⟨s.val + 1, by omega⟩,
        Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [r0] at this,
          Finset.mem_univ _⟩,
        Fin.ext (by simp)⟩)
      (fun r hr ↦ by
        have hne : r.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h0)
        congr 2
        apply Fin.ext
        dsimp only
        omega)
  simp_rw [hpeel]
  have hfib := (Finset.sum_fiberwise_of_maps_to
    (s := (univ : Finset (Fin d → Fin n))) (t := (univ : Finset (Fin n)))
    (g := fun j : Fin d → Fin n ↦ j ⟨i, hi⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j ↦ β (fun r : Fin i ↦ j ⟨r.val, lt_trans r.2 hi⟩) *
      (x (j ⟨i, hi⟩) * ∏ r : Fin (d - (i + 1)), x (j ⟨i + 1 + r.val, by omega⟩)) * coef j)).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hju : j ⟨i, hi⟩ = u := (Finset.mem_filter.mp hj).2
  rw [hju]
  ring

/-- Extend a stage-`i` weight `β` by the `idx`-th row of linear code `T₂` to a stage-`(i + 1)`
weight. -/
@[expose] def extendWeight {n n' i : ℕ} (T₂ : LinearCode n n') (idx : Fin n')
    (β : (Fin i → Fin n) → Bool) : (Fin (i + 1) → Fin n) → Bool :=
  fun p ↦ bitEquiv (T₂ (Pi.single (p ⟨i, Nat.lt_succ_self i⟩) 1) idx) *
    β (fun r : Fin i ↦ p ⟨r.val, Nat.lt_succ_of_lt r.2⟩)

/-- **Linear-Code Pullback Identity**: querying bit `idx` of `T₂(sliceVec β)` equals evaluating the
extended stage-`(i + 1)` weight `extendWeight T₂ idx β`. -/
theorem evalLinearCode_sliceVec {n n' d : ℕ} (T₂ : LinearCode n n') (idx : Fin n')
    (coef : (Fin d → Fin n) → Bool) (x : BitString n) {i : ℕ} (hi : i < d)
    (β : (Fin i → Fin n) → Bool) :
    evalLinearCode T₂ (sliceVec coef x hi β) idx =
      evalWeight coef x hi (extendWeight T₂ idx β) := by
  rw [evalLinearCode_apply_eq_sum]
  unfold sliceVec evalWeight extendWeight
  have hfib := (Finset.sum_fiberwise_of_maps_to
    (s := (univ : Finset (Fin d → Fin n))) (t := (univ : Finset (Fin n)))
    (g := fun j : Fin d → Fin n ↦ j ⟨i, hi⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j ↦ bitEquiv (T₂ (Pi.single (j ⟨i, hi⟩) 1) idx) *
      β (fun r : Fin i ↦ j ⟨r.val, lt_trans r.2 hi⟩) *
      (∏ r : Fin (d - (i + 1)), x (j ⟨i + 1 + r.val, by omega⟩)) * coef j)).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hju : j ⟨i, hi⟩ = u := (Finset.mem_filter.mp hj).2
  rw [hju]
  ring

/-! ### Random Linear Combination Soundness Lemma -/

/-- If a nonzero vector `Δ : BitString M` is tested against `k` independent uniform linear
combinations `α : Fin k → BitString M`, the probability that all `k` inner products vanish is
exactly `2 ^ (-k)`. -/
private theorem card_all_dotProduct_false_eq {M k : ℕ} {Δ : BitString M}
    (hΔ : ∃ c : Fin M, Δ c = true) :
    (univ.filter fun α : BitString (k * M) ↦
      ∀ s : Fin k, ip2 (block α s) Δ = false).card * 2 ^ k = 2 ^ (k * M) := by
  obtain ⟨c₀, hc₀⟩ := hΔ
  have hsingle : (univ.filter fun a : BitString M ↦ ip2 a Δ = false).card * 2 = 2 ^ M := by
    let flip : BitString M → BitString M := fun a ↦ a + Pi.single c₀ true
    have hflip_inv (a : BitString M) : flip (flip a) = a := by
      funext i
      simp only [flip, Pi.add_apply, Pi.single_apply]
      split_ifs <;> cases a i <;> rfl
    have hflip_ip (a : BitString M) : ip2 (flip a) Δ = !ip2 a Δ := by
      have hsing : ip2 (Pi.single c₀ true) Δ = true := by
        simp only [ip2_eq, dotProduct]
        rw [Finset.sum_eq_single c₀]
        · simp only [Pi.single_eq_same, hc₀]; rfl
        · intro i _ hi
          simp only [Pi.single_eq_of_ne hi, zero_mul]
        · simp
      rw [ip2_eq, add_dotProduct]
      change ip2 a Δ + ip2 (Pi.single c₀ true) Δ = !ip2 a Δ
      rw [hsing]
      cases ip2 a Δ <;> rfl
    have hcard_eq : (univ.filter fun a : BitString M ↦ ip2 a Δ = false).card =
        (univ.filter fun a : BitString M ↦ ip2 a Δ = true).card :=
      Finset.card_bij (fun a _ ↦ flip a)
        (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hflip_ip, (Finset.mem_filter.mp ha).2]; rfl⟩)
        (fun a₁ _ a₂ _ h ↦ by rw [← hflip_inv a₁, ← hflip_inv a₂, h])
        (fun a ha ↦ ⟨flip a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hflip_ip, (Finset.mem_filter.mp ha).2]; rfl⟩, hflip_inv a⟩)
    have htot := card_filter_add_card_filter_not (s := (univ : Finset (BitString M)))
      (fun a ↦ ip2 a Δ = false)
    have hnot : (univ.filter fun a : BitString M ↦ ¬ip2 a Δ = false) =
        univ.filter fun a ↦ ip2 a Δ = true :=
      Finset.filter_congr fun a _ ↦ by cases ip2 a Δ <;> simp
    rw [hnot, ← hcard_eq] at htot
    have hcardU : (univ : Finset (BitString M)).card = 2 ^ M := by
      simp [Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
    omega
  -- Factor `BitString (k * M)` via `blocksEquiv` into `Fin k → BitString M`.
  let good1 : Finset (BitString M) := univ.filter fun a ↦ ip2 a Δ = false
  have hbij : (univ.filter fun α : BitString (k * M) ↦
      ∀ s : Fin k, ip2 (block α s) Δ = false).card =
      (Fintype.piFinset fun _ : Fin k ↦ good1).card :=
    Finset.card_bij (fun α _ ↦ block α)
      (fun α hα ↦ Fintype.mem_piFinset.mpr fun s ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hα).2 s⟩)
      (fun α₁ _ α₂ _ h ↦ blocksEquiv.injective h)
      (fun f hf ↦ ⟨blocksEquiv.symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s ↦ by
        simpa using (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf s)).2⟩, by simp⟩)
  rw [hbij, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_pow, hsingle, ← pow_mul, mul_comm]

/-! ### Multi-Round `AM[2d]`-DS Protocol for Homogeneous Degree-`d` Polynomials -/

section MultiRoundAMDS

/-- Move shape of `rem` rounds of Arthur `(aLen)` followed by Merlin `(mLen)`. -/
@[expose] def multiRoundShape (aLen mLen : ℕ) : ℕ → List (AMMove × ℕ)
  | 0 => []
  | rem + 1 => (.arthur, aLen) :: (.merlin, mLen) :: multiRoundShape aLen mLen rem

theorem multiRoundShape_isAM2d (aLen mLen rem : ℕ) :
    (multiRoundShape aLen mLen rem).map Prod.fst = alternatingMoves .arthur (2 * rem) := by
  induction rem with
  | zero => rfl
  | succ rem ih =>
    rw [show 2 * (rem + 1) = 2 * rem + 2 by omega]
    simp only [multiRoundShape, List.map_cons, alternatingMoves, ih]
    rfl

theorem arthurBits_multiRoundShape (aLen mLen rem : ℕ) :
    arthurBits (multiRoundShape aLen mLen rem) = rem * aLen := by
  induction rem with
  | zero => simp [multiRoundShape, arthurBits]
  | succ rem ih =>
    simp only [multiRoundShape, arthurBits, ih]
    ring

theorem merlinBits_multiRoundShape (aLen mLen rem : ℕ) :
    merlinBits (multiRoundShape aLen mLen rem) = rem * mLen := by
  induction rem with
  | zero => simp only [multiRoundShape, merlinBits_nil, Nat.zero_mul]
  | succ rem ih =>
    simp only [multiRoundShape, merlinBits_cons_arthur, merlinBits_cons_merlin, ih]
    ring

/-- State of the multi-round verifier after `i` rounds: `M` claims `(β_c, v_c)`, plus accumulated
queries to `T₁(x)` and accumulated HIP verification predicates. -/
private structure RoundState (n n' i M : ℕ) where
  claims : Fin M → ((Fin i → Fin n) → Bool) × Bool

/-- Advance the multi-round verifier state by one round (`i → i + 1`), returning:
- the `k * q` oracle indices on `T₁(x)` needed for round `i`,
- the round-`i` HIP acceptance predicate given the `k * q` bits of `T₁(x)`, and
- the next stage-`(i + 1)` claims. -/
private def stepRound {n n' i k q : ℕ} (T₂ : LinearCode n n') (H : AM2HIP Bool n')
    (hq : H.queryCount = q) (st : RoundState n n' i (max 1 (k * q)))
    (aMsg : BitString (k * max 1 (k * q) + k * H.randBits))
    (mMsg : BitString (k * (H.proofBits + q))) :
    (Fin (k * q) → Fin n') ×
    (BitString (k * q) → Bool) ×
    RoundState n n' (i + 1) (max 1 (k * q)) :=
  let M := max 1 (k * q)
  let α : Fin k → BitString M := block (fstBits aMsg)
  let r : Fin k → BitString H.randBits := block (sndBits aMsg)
  let π : Fin k → BitString H.proofBits := fun s ↦ fstBits (block mMsg s)
  let u : Fin k → BitString q := fun s ↦ sndBits (block mMsg s)
  let combW (s : Fin k) : (Fin i → Fin n) → Bool := fun p ↦
    ∑ c : Fin M, α s c * (st.claims c).1 p
  let combV (s : Fin k) : Bool := ∑ c : Fin M, α s c * (st.claims c).2
  let idxAt (s : Fin k) (t : Fin q) : Fin n' :=
    H.queries (combV s) (r s) (π s) (Fin.cast hq.symm t)
  let idxs : Fin (k * q) → Fin n' := fun p ↦
    idxAt (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  let check (t₁Ans : BitString (k * q)) : Bool :=
    if ∀ s : Fin k,
        H.decide (combV s) (r s) (π s)
          (fun t : Fin H.queryCount ↦
            t₁Ans (finProdFinEquiv (s, Fin.cast hq t)) + u s (Fin.cast hq t)) = true
    then true else false
  let nextClaims : Fin M → ((Fin (i + 1) → Fin n) → Bool) × Bool := fun c ↦
    if hc : c.val < k * q then
      let pair := finProdFinEquiv.symm ⟨c.val, hc⟩
      (extendWeight T₂ (idxAt pair.1 pair.2) (combW pair.1), u pair.1 pair.2)
    else (fun _ ↦ false, false)
  (idxs, check, ⟨nextClaims⟩)

/-- Unfold a transcript of `rem` rounds starting from stage `i` (with `i + rem = d`), producing:
- the `rem * (k * q)` queried indices of `T₁(x)`, and
- the combined acceptance check given those `rem * (k * q)` bits of `T₁(x)`. -/
private def runRounds {n n' d k q : ℕ} (T₂ : LinearCode n n') (H : AM2HIP Bool n')
    (hq : H.queryCount = q) (coef : (Fin d → Fin n) → Bool) :
    (rem i : ℕ) → (hi : i + rem = d) →
    RoundState n n' i (max 1 (k * q)) → List Bool →
    (Fin (rem * (k * q)) → Fin n') × (BitString (rem * (k * q)) → Bool)
  | 0, i, hi, st, _ =>
    let check0 : BitString (0 * (k * q)) → Bool := fun _ ↦
      if ∀ c : Fin (max 1 (k * q)),
          evalWeight coef 0 (by omega) (st.claims c).1 = (st.claims c).2
      then true else false
    (fun t ↦ Fin.elim0 (Fin.cast (Nat.zero_mul _) t), check0)
  | rem + 1, i, hi, st, τ =>
    let aLen := k * max 1 (k * q) + k * H.randBits
    let mLen := k * (H.proofBits + q)
    let aMsg : BitString aLen := BitString.ofList aLen (τ.take aLen)
    let mMsg : BitString mLen := BitString.ofList mLen ((τ.drop aLen).take mLen)
    let rest := τ.drop (aLen + mLen)
    let (idxs0, check0, st') := stepRound T₂ H hq st aMsg mMsg
    let (idxsRest, checkRest) := runRounds T₂ H hq coef rem (i + 1) (by omega) st' rest
    let idxsAll : Fin ((rem + 1) * (k * q)) → Fin n' := fun t ↦
      let pair := finProdFinEquiv.symm t
      if h0 : pair.1.val = 0 then idxs0 pair.2
      else idxsRest (finProdFinEquiv (⟨pair.1.val - 1, by omega⟩, pair.2))
    let checkAll : BitString ((rem + 1) * (k * q)) → Bool := fun ans ↦
      let ans0 : BitString (k * q) := block ans ⟨0, Nat.succ_pos rem⟩
      let ansRest : BitString (rem * (k * q)) :=
        blocksEquiv.symm fun j : Fin rem ↦ block ans j.succ
      check0 ans0 && checkRest ansRest
    (idxsAll, checkAll)

/-- Evaluating `runRounds` on the actual linear-code answers `T₁(x)` unfolds cleanly by one round.
-/
private theorem runRounds_eval_succ {n n' d k q : ℕ} (T₁ T₂ : LinearCode n n') (H : AM2HIP Bool n')
    (hq : H.queryCount = q) (coef : (Fin d → Fin n) → Bool) (x : BitString n)
    (rem i : ℕ) (hi : i + (rem + 1) = d) (st : RoundState n n' i (max 1 (k * q)))
    (aMsg : BitString (k * max 1 (k * q) + k * H.randBits))
    (mMsg : BitString (k * (H.proofBits + q))) (rest : List Bool) :
    let res := runRounds T₂ H hq coef (rem + 1) i hi st
      (List.ofFn aMsg ++ (List.ofFn mMsg ++ rest))
    let step := stepRound T₂ H hq st aMsg mMsg
    let sub := runRounds T₂ H hq coef rem (i + 1) (by omega) step.2.2 rest
    res.2 (fun t ↦ evalLinearCode T₁ x (res.1 t)) =
      (step.2.1 (fun t ↦ evalLinearCode T₁ x (step.1 t)) &&
        sub.2 (fun t ↦ evalLinearCode T₁ x (sub.1 t))) := by
  have htakeA :
      (List.ofFn aMsg ++ (List.ofFn mMsg ++ rest)).take (k * max 1 (k * q) + k * H.randBits) =
        List.ofFn aMsg :=
    List.take_left' List.length_ofFn
  have htakeM :
      ((List.ofFn aMsg ++ (List.ofFn mMsg ++ rest)).drop (k * max 1 (k * q) + k * H.randBits)).take
        (k * (H.proofBits + q)) = List.ofFn mMsg := by
    rw [List.drop_left' List.length_ofFn, List.take_left' List.length_ofFn]
  have hdrop :
      (List.ofFn aMsg ++ (List.ofFn mMsg ++ rest)).drop
        ((k * max 1 (k * q) + k * H.randBits) + (k * (H.proofBits + q))) = rest := by
    rw [← List.append_assoc, List.drop_left' (by simp)]
  simp only [runRounds, htakeA, htakeM, hdrop, BitString.ofList_ofFn]
  congr 1
  · refine congrArg _ (funext fun t ↦ ?_)
    simp [block]
  · refine congrArg _ (funext fun t ↦ ?_)
    have hidx :
        (finProdFinEquiv.symm
          (finProdFinEquiv ((finProdFinEquiv.symm t).1.succ, (finProdFinEquiv.symm t).2))) =
        ((finProdFinEquiv.symm t).1.succ, (finProdFinEquiv.symm t).2) :=
      Equiv.symm_apply_apply _ _
    simp only [blocksEquiv_symm_apply, block_apply, hidx, Fin.val_succ, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, Prod.mk.eta,
      Equiv.apply_symm_apply]

/-- Recursive completeness and soundness of `runRounds` on `AMGame.value`. -/
private theorem runRounds_value_bounds {n n' d k q : ℕ} (T : LinearCode (n + n) n')
    (H : AM2HIP Bool n') (hq : H.queryCount = q) {δ_H : ℚ} (hδ0 : 0 ≤ δ_H)
    (hH : H.DecidesWithError (δ_H : ℝ)
      (fun p : BitString n × BitString n ↦ evalLinearCode T (Fin.append p.1 p.2)) (langIP n))
    (coef : (Fin d → Fin n) → Bool) (x : BitString n)
    (rem : ℕ) :
    ∀ (i : ℕ) (hi : i + rem = d) (st : RoundState n n' i (max 1 (k * q))),
      let aLen := k * max 1 (k * q) + k * H.randBits
      let mLen := k * (H.proofBits + q)
      let val : ℚ := value true (multiRoundShape aLen mLen rem) fun τ ↦
        let res := runRounds (rightLinearCode T) H hq coef rem i hi st τ
        ((res.2 (fun t ↦ evalLinearCode (leftLinearCode T) x (res.1 t))).toNat : ℚ)
      ((∀ c, evalWeight coef x (by omega) (st.claims c).1 = (st.claims c).2) →
        1 - (rem : ℚ) * ((k : ℚ) * δ_H) ≤ val) ∧
      ((∃ c, evalWeight coef x (by omega) (st.claims c).1 ≠ (st.claims c).2) →
        val ≤ (rem : ℚ) * ((1 / 2 : ℚ) ^ k + (k : ℚ) * δ_H)) := by
  classical
  let T₁ := leftLinearCode T
  let T₂ := rightLinearCode T
  let M := max 1 (k * q)
  let aLen := k * M + k * H.randBits
  let mLen := k * (H.proofBits + q)
  induction rem with
  | zero =>
    intro i hi st
    have hi_eq : i = d := by omega
    subst hi_eq
    have hval : value true (multiRoundShape aLen mLen 0) (fun τ ↦
        let res := runRounds T₂ H hq coef 0 i rfl st τ
        ((res.2 (fun t ↦ evalLinearCode T₁ x (res.1 t))).toNat : ℚ)) =
        if ∀ c : Fin M, evalWeight coef x le_rfl (st.claims c).1 = (st.claims c).2 then 1
        else 0 := by
      simp only [multiRoundShape, value_nil, runRounds]
      have heq : (∀ c : Fin M, evalWeight coef 0 le_rfl (st.claims c).1 = (st.claims c).2) ↔
          (∀ c : Fin M, evalWeight coef x le_rfl (st.claims c).1 = (st.claims c).2) :=
        forall_congr' fun c ↦ by rw [evalWeight_self coef 0 x]
      by_cases h : ∀ c : Fin M, evalWeight coef x le_rfl (st.claims c).1 = (st.claims c).2
      · rw [ite_eq_left (heq.mpr h), ite_eq_left h]; rfl
      · rw [ite_eq_right (fun h' ↦ h (heq.mp h')), ite_eq_right h]; rfl
    change _ ∧ _
    rw [hval]
    constructor
    · intro hall; simp [hall]
    · intro ⟨c, hc⟩
      have hnot : ¬∀ c : Fin M, evalWeight coef x le_rfl (st.claims c).1 = (st.claims c).2 :=
        fun h ↦ hc (h c)
      simp [hnot]
  | succ rem ih =>
    intro i hi st
    have hi_lt : i < d := by omega
    -- Rewrite the outer Arthur + Merlin round cleanly.
    have hval_step :
        value true (multiRoundShape aLen mLen (rem + 1)) (fun τ ↦
          let res := runRounds T₂ H hq coef (rem + 1) i hi st τ
          ((res.2 (fun t ↦ evalLinearCode T₁ x (res.1 t))).toNat : ℚ)) =
        (∑ aMsg : BitString aLen,
          univ.sup' univ_nonempty fun mMsg : BitString mLen ↦
            let step := stepRound T₂ H hq st aMsg mMsg
            if step.2.1 (fun t ↦ evalLinearCode T₁ x (step.1 t)) = true then
              value true (multiRoundShape aLen mLen rem) fun rest ↦
                let sub := runRounds T₂ H hq coef rem (i + 1) (by omega) step.2.2 rest
                ((sub.2 (fun t ↦ evalLinearCode T₁ x (sub.1 t))).toNat : ℚ)
            else 0) / (2 ^ aLen : ℚ) := by
      simp only [multiRoundShape, value_arthur, value_merlin_true]
      congr 1
      refine Finset.sum_congr rfl fun aMsg _ ↦
        Finset.sup'_congr univ_nonempty rfl fun mMsg _ ↦ ?_
      have hfn : (fun rest ↦
          let res := runRounds T₂ H hq coef (rem + 1) i hi st
            (List.ofFn aMsg ++ (List.ofFn mMsg ++ rest))
          ((res.2 (fun t ↦ evalLinearCode T₁ x (res.1 t))).toNat : ℚ)) =
        (fun rest ↦
          let step := stepRound T₂ H hq st aMsg mMsg
          let sub := runRounds T₂ H hq coef rem (i + 1) (by omega) step.2.2 rest
          (((step.2.1 (fun t ↦ evalLinearCode T₁ x (step.1 t)) &&
            sub.2 (fun t ↦ evalLinearCode T₁ x (sub.1 t))).toNat : ℚ))) :=
        funext fun rest ↦ by
          dsimp only
          rw [runRounds_eval_succ T₁ T₂ H hq coef x rem i hi st aMsg mMsg rest]
      rw [hfn]
      by_cases hb0 : (stepRound T₂ H hq st aMsg mMsg).2.1
          (fun t ↦ evalLinearCode T₁ x ((stepRound T₂ H hq st aMsg mMsg).1 t)) = true
      · rw [ite_eq_left hb0]
        refine congrArg (value true (multiRoundShape aLen mLen rem)) (funext fun rest ↦ ?_)
        simp only [hb0, Bool.true_and]
      · rw [ite_eq_right hb0]
        have hbf : (stepRound T₂ H hq st aMsg mMsg).2.1
            (fun t ↦ evalLinearCode T₁ x ((stepRound T₂ H hq st aMsg mMsg).1 t)) = false :=
          Bool.eq_false_iff.mpr hb0
        have hfn0 : (fun rest ↦
            let step := stepRound T₂ H hq st aMsg mMsg
            let sub := runRounds T₂ H hq coef rem (i + 1) (by omega) step.2.2 rest
            (((step.2.1 (fun t ↦ evalLinearCode T₁ x (step.1 t)) &&
              sub.2 (fun t ↦ evalLinearCode T₁ x (sub.1 t))).toNat : ℚ))) =
            fun _ ↦ (0 : ℚ) :=
          funext fun rest ↦ by simp only [hbf, Bool.false_and, Bool.toNat_false, Nat.cast_zero]
        rw [hfn0]
        simpa using value_affine true (multiRoundShape aLen mLen rem)
          (fun _ ↦ (0 : ℚ)) (le_rfl : (0 : ℚ) ≤ 0) (0 : ℚ)
    -- Helper: acceptance predicate of `stepRound` on `T₁(x)` in terms of `H.decide`.
    have hcast (t : Fin H.queryCount) : Fin.cast hq.symm (Fin.cast hq t) = t := Fin.ext rfl
    have hstep_check (aMsg : BitString aLen) (mMsg : BitString mLen) :
        let step := stepRound T₂ H hq st aMsg mMsg
        step.2.1 (fun t ↦ evalLinearCode T₁ x (step.1 t)) = true ↔
        ∀ s : Fin k,
          let α_s := block (fstBits aMsg) s
          let r_s := block (sndBits aMsg) s
          let π_s := fstBits (block mMsg s)
          let u_s := sndBits (block mMsg s)
          let combV_s := ∑ c : Fin M, α_s c * (st.claims c).2
          H.decide combV_s r_s π_s (fun t : Fin H.queryCount ↦
            evalLinearCode T₁ x (H.queries combV_s r_s π_s t) + u_s (Fin.cast hq t)) = true := by
      simp only [stepRound, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not,
        Equiv.symm_apply_apply, hcast]
      exact Iff.rfl
    have hposA : (0 : ℚ) < 2 ^ aLen := by positivity
    change _ ∧ _
    rw [hval_step]
    constructor
    · -- COMPLETENESS: all `st.claims` are true.
      intro hall
      have hcomb_true (α : BitString (k * M)) (s : Fin k) :
          evalWeight coef x hi_lt.le (fun p ↦ ∑ c : Fin M, block α s c * (st.claims c).1 p) =
            ∑ c : Fin M, block α s c * (st.claims c).2 := by
        rw [evalWeight_linearComb]
        exact Finset.sum_congr rfl fun c _ ↦ by rw [hall c]
      -- For fixed `α`, define `goodR α` where all `k` HIP calls have accepting proofs.
      let goodR (α : BitString (k * M)) : Finset (BitString (k * H.randBits)) :=
        univ.filter fun r ↦ ∀ s : Fin k,
          let combW_s := fun p ↦ ∑ c : Fin M, block α s c * (st.claims c).1 p
          let combV_s := ∑ c : Fin M, block α s c * (st.claims c).2
          ∃ π_s : BitString H.proofBits,
            H.accepts combV_s (evalLinearCode T (Fin.append x (sliceVec coef x hi_lt combW_s)))
              (block r s) π_s = true
      have hgoodR_card (α : BitString (k * M)) :
          (1 - (k : ℚ) * δ_H) * (2 ^ (k * H.randBits) : ℚ) ≤ ((goodR α).card : ℚ) := by
        -- Union bound over `s : Fin k` on bad challenges.
        let badS (s : Fin k) : Finset (BitString (k * H.randBits)) :=
          univ.filter fun r ↦
            let combW_s := fun p ↦ ∑ c : Fin M, block α s c * (st.claims c).1 p
            let combV_s := ∑ c : Fin M, block α s c * (st.claims c).2
            ¬∃ π_s : BitString H.proofBits,
              H.accepts combV_s (evalLinearCode T (Fin.append x (sliceVec coef x hi_lt combW_s)))
                (block r s) π_s = true
        have hbadS_card (s : Fin k) :
            ((badS s).card : ℚ) ≤ δ_H * (2 ^ (k * H.randBits) : ℚ) := by
          let combW_s := fun p ↦ ∑ c : Fin M, block α s c * (st.claims c).1 p
          let combV_s := ∑ c : Fin M, block α s c * (st.claims c).2
          have hmem : (combV_s, (x, sliceVec coef x hi_lt combW_s)) ∈ langIP n := by
            rw [mem_langIP, ← evalWeight_eq_ip2_sliceVec]
            exact hcomb_true α s
          have h1 := (hH combV_s (x, sliceVec coef x hi_lt combW_s)).1 hmem
          let bad1 : Finset (BitString H.randBits) :=
            univ.filter fun rs ↦ ¬∃ π_s : BitString H.proofBits,
              H.accepts combV_s (evalLinearCode T (Fin.append x (sliceVec coef x hi_lt combW_s)))
                rs π_s = true
          have hbad1_le : (bad1.card : ℝ) ≤ (δ_H : ℝ) * (2 ^ H.randBits : ℝ) := by
            have htot := card_filter_add_card_filter_not
              (s := (univ : Finset (BitString H.randBits)))
              (fun rs ↦ ∃ π_s : BitString H.proofBits,
                H.accepts combV_s (evalLinearCode T (Fin.append x (sliceVec coef x hi_lt combW_s)))
                  rs π_s = true)
            have htotR : ((univ.filter fun rs : BitString H.randBits ↦
                ∃ π_s : BitString H.proofBits,
                  H.accepts combV_s
                    (evalLinearCode T (Fin.append x (sliceVec coef x hi_lt combW_s)))
                    rs π_s = true).card : ℝ) + (bad1.card : ℝ) = (2 ^ H.randBits : ℝ) := by
              exact_mod_cast (by
                simpa [bad1, Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
                  using htot)
            rw [AM2HIP.acceptProb_eq, le_div_iff₀ (by positivity)] at h1
            linarith
          -- Lift `bad1` from `BitString H.randBits` to coordinate `s` of `k * H.randBits`.
          have hlift : (badS s).card * 2 ^ H.randBits = bad1.card * 2 ^ (k * H.randBits) := by
            let S_pi : Fin k → Finset (BitString H.randBits) := fun j ↦
              if j = s then bad1 else univ
            have hbij : (badS s).card = (Fintype.piFinset S_pi).card :=
              Finset.card_bij (fun r _ ↦ block r)
                (fun r hr ↦ Fintype.mem_piFinset.mpr fun j ↦ by
                  dsimp only [S_pi]
                  split_ifs with hj
                  · subst hj
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
                  · exact Finset.mem_univ _)
                (fun r₁ _ r₂ _ h ↦ blocksEquiv.injective h)
                (fun f hf ↦ ⟨blocksEquiv.symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have := Fintype.mem_piFinset.mp hf s
                  simp only [S_pi, ↓reduceIte, bad1, Finset.mem_filter, Finset.mem_univ,
                    true_and] at this
                  simpa only [combW_s, combV_s, block_blocksEquiv_symm] using this⟩, by simp⟩)
            rw [hbij, Fintype.card_piFinset, ← Finset.mul_prod_erase univ _ (Finset.mem_univ s)]
            have hprod_rest :
                (∏ j ∈ (univ : Finset (Fin k)).erase s, #(S_pi j)) * 2 ^ H.randBits =
                  2 ^ (k * H.randBits) := by
              have herase : ∏ j ∈ (univ : Finset (Fin k)).erase s, #(S_pi j) =
                  (2 ^ H.randBits) ^ (k - 1) := by
                have hconst : ∀ j ∈ (univ : Finset (Fin k)).erase s,
                    #(S_pi j) = 2 ^ H.randBits := by
                  intro j hj
                  have hne : j ≠ s := (Finset.mem_erase.mp hj).1
                  simp [S_pi, hne, Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
                rw [Finset.prod_congr rfl hconst, Finset.prod_const,
                  Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin]
              rw [herase, ← pow_succ, Nat.sub_add_cancel (by have := s.2; omega), ← pow_mul,
                mul_comm]
            have hs_eq : #(S_pi s) = #bad1 := by simp [S_pi]
            rw [hs_eq, mul_assoc, hprod_rest]
          have hbad1_Q : (bad1.card : ℚ) ≤ δ_H * (2 ^ H.randBits : ℚ) := by
            exact_mod_cast hbad1_le
          have hlift_Q : ((badS s).card : ℚ) * (2 ^ H.randBits : ℚ) =
              (bad1.card : ℚ) * (2 ^ (k * H.randBits) : ℚ) := by exact_mod_cast hlift
          have hposH : (0 : ℚ) < 2 ^ H.randBits := by positivity
          have hnn : (0 : ℚ) ≤ 2 ^ (k * H.randBits) := by positivity
          refine le_of_mul_le_mul_right ?_ hposH
          calc ((badS s).card : ℚ) * (2 ^ H.randBits : ℚ)
              = (bad1.card : ℚ) * (2 ^ (k * H.randBits) : ℚ) := hlift_Q
            _ ≤ (δ_H * (2 ^ H.randBits : ℚ)) * (2 ^ (k * H.randBits) : ℚ) :=
                mul_le_mul_of_nonneg_right hbad1_Q hnn
            _ = (δ_H * (2 ^ (k * H.randBits) : ℚ)) * (2 ^ H.randBits : ℚ) := by ring
        have hcomp : ((goodR α).card : ℚ) + ((univ.filter fun r ↦ r ∉ goodR α).card : ℚ) =
            (2 ^ (k * H.randBits) : ℚ) := by
          have hnat := card_filter_add_card_filter_not
            (s := (univ : Finset (BitString (k * H.randBits)))) (fun r ↦ r ∈ goodR α)
          have hf1 : (univ.filter fun r ↦ r ∈ goodR α) = goodR α := by ext r; simp
          rw [hf1] at hnat
          exact_mod_cast (by
            simpa [Finset.card_univ, Fintype.card_bool, Fintype.card_fin] using hnat)
        have hsub : (univ.filter fun r ↦ r ∉ goodR α) ⊆ univ.biUnion badS := by
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodR, not_forall] at hr
          obtain ⟨s, hs⟩ := hr
          exact Finset.mem_biUnion.mpr
            ⟨s, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
        have hbad_tot : ((univ.filter fun r ↦ r ∉ goodR α).card : ℚ) ≤
            (k : ℚ) * δ_H * (2 ^ (k * H.randBits) : ℚ) := by
          calc ((univ.filter fun r ↦ r ∉ goodR α).card : ℚ)
              ≤ ((univ.biUnion badS).card : ℚ) := by exact_mod_cast Finset.card_le_card hsub
            _ ≤ ∑ s : Fin k, ((badS s).card : ℚ) := by exact_mod_cast Finset.card_biUnion_le
            _ ≤ ∑ _s : Fin k, δ_H * (2 ^ (k * H.randBits) : ℚ) :=
                Finset.sum_le_sum fun s _ ↦ hbadS_card s
            _ = (k : ℚ) * δ_H * (2 ^ (k * H.randBits) : ℚ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
        linarith
      -- For `r ∈ goodR α`, Merlin has an `mMsg` achieving `≥ 1 - rem * k * δ_H`.
      have hterm_ge (α : BitString (k * M)) (r : BitString (k * H.randBits)) (hr : r ∈ goodR α) :
          1 - (rem : ℚ) * ((k : ℚ) * δ_H) ≤
            univ.sup' univ_nonempty fun mMsg : BitString mLen ↦
              let step := stepRound T₂ H hq st (Fin.append α r) mMsg
              if step.2.1 (fun t ↦ evalLinearCode T₁ x (step.1 t)) = true then
                value true (multiRoundShape aLen mLen rem) fun rest ↦
                  let sub := runRounds T₂ H hq coef rem (i + 1) (by omega) step.2.2 rest
                  ((sub.2 (fun t ↦ evalLinearCode T₁ x (sub.1 t))).toNat : ℚ)
              else 0 := by
        have hr' := (Finset.mem_filter.mp hr).2
        choose π hπ using hr'
        let combW (s : Fin k) : (Fin i → Fin n) → Bool := fun p ↦
          ∑ c : Fin M, block α s c * (st.claims c).1 p
        let combV (s : Fin k) : Bool := ∑ c : Fin M, block α s c * (st.claims c).2
        let u (s : Fin k) : BitString q := fun t ↦
          evalLinearCode T₂ (sliceVec coef x hi_lt (combW s))
            (H.queries (combV s) (block r s) (π s) (Fin.cast hq.symm t))
        let mMsg : BitString mLen :=
          blocksEquiv.symm fun s : Fin k ↦ Fin.append (π s) (u s)
        refine le_trans ?_ (Finset.le_sup' (f := fun mMsg : BitString mLen ↦
          let step := stepRound T₂ H hq st (Fin.append α r) mMsg
          if step.2.1 (fun t ↦ evalLinearCode T₁ x (step.1 t)) = true then
            value true (multiRoundShape aLen mLen rem) fun rest ↦
              let sub := runRounds T₂ H hq coef rem (i + 1) (by omega) step.2.2 rest
              ((sub.2 (fun t ↦ evalLinearCode T₁ x (sub.1 t))).toNat : ℚ)
          else 0) (Finset.mem_univ mMsg))
        have hchk : (stepRound T₂ H hq st (Fin.append α r) mMsg).2.1
            (fun t ↦ evalLinearCode T₁ x ((stepRound T₂ H hq st (Fin.append α r) mMsg).1 t)) =
            true := by
          refine (hstep_check (Fin.append α r) mMsg).mpr fun s ↦ ?_
          simp only [fstBits_append, sndBits_append, mMsg, block_blocksEquiv_symm]
          have hacc := hπ s
          rw [AM2HIP.accepts_eq] at hacc
          convert hacc using 2
          funext t
          dsimp only [u]
          rw [hcast t, evalLinearCode_append]
          rfl
        rw [ite_eq_left hchk]
        refine (ih (i + 1) (by omega)
          (stepRound T₂ H hq st (Fin.append α r) mMsg).2.2).1 fun c ↦ ?_
        dsimp only [stepRound]
        split_ifs with hc
        · simp only [fstBits_append, sndBits_append, mMsg, block_blocksEquiv_symm]
          exact (evalLinearCode_sliceVec T₂ _ coef x hi_lt _).symm
        · exact evalWeight_zeroWeight coef x (by omega)
      -- Average over `aMsg = (α, r)` using `0 ≤ sup'`.
      have hsup_nonneg (aMsg : BitString aLen) :
          0 ≤ univ.sup' univ_nonempty fun mMsg : BitString mLen ↦
            let step := stepRound T₂ H hq st aMsg mMsg
            if step.2.1 (fun t ↦ evalLinearCode T₁ x (step.1 t)) = true then
              value true (multiRoundShape aLen mLen rem) fun rest ↦
                let sub := runRounds T₂ H hq coef rem (i + 1) (by omega) step.2.2 rest
                ((sub.2 (fun t ↦ evalLinearCode T₁ x (sub.1 t))).toNat : ℚ)
            else 0 := by
        refine le_trans ?_ (Finset.le_sup' (f := fun mMsg : BitString mLen ↦
          let step := stepRound T₂ H hq st aMsg mMsg
          if step.2.1 (fun t ↦ evalLinearCode T₁ x (step.1 t)) = true then
            value true (multiRoundShape aLen mLen rem) fun rest ↦
              let sub := runRounds T₂ H hq coef rem (i + 1) (by omega) step.2.2 rest
              ((sub.2 (fun t ↦ evalLinearCode T₁ x (sub.1 t))).toNat : ℚ)
          else 0) (Finset.mem_univ (0 : BitString mLen)))
        dsimp only
        split_ifs
        · exact value_nonneg _ _ fun _ ↦ by positivity
        · exact le_rfl
      have hrem_le_one : 1 - (rem : ℚ) * ((k : ℚ) * δ_H) ≤ 1 := by
        have : (0 : ℚ) ≤ (rem : ℚ) * ((k : ℚ) * δ_H) := by positivity
        linarith
      by_cases hnonneg_rem : 0 ≤ 1 - (rem : ℚ) * ((k : ℚ) * δ_H)
      · have hsum_ge :
            (2 ^ (k * M) : ℚ) * ((1 - (k : ℚ) * δ_H) * (2 ^ (k * H.randBits) : ℚ) *
              (1 - (rem : ℚ) * ((k : ℚ) * δ_H))) ≤
            ∑ aMsg : BitString aLen,
              univ.sup' univ_nonempty fun mMsg : BitString mLen ↦
                let step := stepRound T₂ H hq st aMsg mMsg
                if step.2.1 (fun t ↦ evalLinearCode T₁ x (step.1 t)) = true then
                  value true (multiRoundShape aLen mLen rem) fun rest ↦
                    let sub := runRounds T₂ H hq coef rem (i + 1) (by omega) step.2.2 rest
                    ((sub.2 (fun t ↦ evalLinearCode T₁ x (sub.1 t))).toNat : ℚ)
                else 0 := by
          have hsplit : ∑ aMsg : BitString aLen,
                univ.sup' univ_nonempty (fun mMsg : BitString mLen ↦
                  let step := stepRound T₂ H hq st aMsg mMsg
                  if step.2.1 (fun t ↦ evalLinearCode T₁ x (step.1 t)) = true then
                    value true (multiRoundShape aLen mLen rem) fun rest ↦
                      let sub := runRounds T₂ H hq coef rem (i + 1) (by omega) step.2.2 rest
                      ((sub.2 (fun t ↦ evalLinearCode T₁ x (sub.1 t))).toNat : ℚ)
                  else 0) =
              ∑ α : BitString (k * M), ∑ r : BitString (k * H.randBits),
                univ.sup' univ_nonempty (fun mMsg : BitString mLen ↦
                  let step := stepRound T₂ H hq st (Fin.append α r) mMsg
                  if step.2.1 (fun t ↦ evalLinearCode T₁ x (step.1 t)) = true then
                    value true (multiRoundShape aLen mLen rem) fun rest ↦
                      let sub := runRounds T₂ H hq coef rem (i + 1) (by omega) step.2.2 rest
                      ((sub.2 (fun t ↦ evalLinearCode T₁ x (sub.1 t))).toNat : ℚ)
                  else 0) := by
            rw [← Fintype.sum_prod_type']
            exact (Fintype.sum_equiv (Fin.appendEquiv (k * M) (k * H.randBits))
              _ _ fun _ ↦ rfl).symm
          rw [hsplit]
          calc (2 ^ (k * M) : ℚ) * ((1 - (k : ℚ) * δ_H) * (2 ^ (k * H.randBits) : ℚ) *
                (1 - (rem : ℚ) * ((k : ℚ) * δ_H)))
              = ∑ _α : BitString (k * M),
                  (1 - (k : ℚ) * δ_H) * (2 ^ (k * H.randBits) : ℚ) *
                    (1 - (rem : ℚ) * ((k : ℚ) * δ_H)) := by
                simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
            _ ≤ ∑ α : BitString (k * M),
                  ((goodR α).card : ℚ) * (1 - (rem : ℚ) * ((k : ℚ) * δ_H)) :=
                Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_right (hgoodR_card α) hnonneg_rem
            _ ≤ ∑ α : BitString (k * M), ∑ r ∈ goodR α,
                  univ.sup' univ_nonempty (fun mMsg : BitString mLen ↦
                    let step := stepRound T₂ H hq st (Fin.append α r) mMsg
                    if step.2.1 (fun t ↦ evalLinearCode T₁ x (step.1 t)) = true then
                      value true (multiRoundShape aLen mLen rem) fun rest ↦
                        let sub := runRounds T₂ H hq coef rem (i + 1) (by omega) step.2.2 rest
                        ((sub.2 (fun t ↦ evalLinearCode T₁ x (sub.1 t))).toNat : ℚ)
                    else 0) := by
                refine Finset.sum_le_sum fun α _ ↦ ?_
                rw [← nsmul_eq_mul, ← Finset.sum_const]
                exact Finset.sum_le_sum fun r hr ↦ hterm_ge α r hr
            _ ≤ ∑ α : BitString (k * M), ∑ r : BitString (k * H.randBits),
                  univ.sup' univ_nonempty (fun mMsg : BitString mLen ↦
                    let step := stepRound T₂ H hq st (Fin.append α r) mMsg
                    if step.2.1 (fun t ↦ evalLinearCode T₁ x (step.1 t)) = true then
                      value true (multiRoundShape aLen mLen rem) fun rest ↦
                        let sub := runRounds T₂ H hq coef rem (i + 1) (by omega) step.2.2 rest
                        ((sub.2 (fun t ↦ evalLinearCode T₁ x (sub.1 t))).toNat : ℚ)
                    else 0) :=
                Finset.sum_le_sum fun α _ ↦
                  Finset.sum_le_univ_sum_of_nonneg fun r ↦ hsup_nonneg (Fin.append α r)
        rw [le_div_iff₀ hposA]
        have hpow_a : (2 ^ aLen : ℚ) = (2 ^ (k * M) : ℚ) * (2 ^ (k * H.randBits) : ℚ) := by
          dsimp only [aLen]; rw [pow_add]
        have hbernoulli :
            1 - ((rem + 1 : ℕ) : ℚ) * ((k : ℚ) * δ_H) ≤
              (1 - (k : ℚ) * δ_H) * (1 - (rem : ℚ) * ((k : ℚ) * δ_H)) := by
          push_cast
          have hsq : (0 : ℚ) ≤ (rem : ℚ) * ((k : ℚ) * δ_H) * ((k : ℚ) * δ_H) := by positivity
          linarith
        have hmul_b :
            (1 - ((rem + 1 : ℕ) : ℚ) * ((k : ℚ) * δ_H)) * (2 ^ aLen : ℚ) ≤
              (2 ^ (k * M) : ℚ) * ((1 - (k : ℚ) * δ_H) * (2 ^ (k * H.randBits) : ℚ) *
                (1 - (rem : ℚ) * ((k : ℚ) * δ_H))) := by
          rw [hpow_a]
          have hpos_p : (0 : ℚ) ≤ (2 ^ (k * M) : ℚ) * (2 ^ (k * H.randBits) : ℚ) := by positivity
          nlinarith
        exact hmul_b.trans hsum_ge
      · -- If `1 - rem * k * δ_H < 0`, the LHS is `< 0 ≤ RHS` trivially.
        have hneg : 1 - ((rem + 1 : ℕ) : ℚ) * ((k : ℚ) * δ_H) ≤ 0 := by
          push_cast
          have hkδ : (0 : ℚ) ≤ (k : ℚ) * δ_H := by positivity
          linarith
        exact hneg.trans (div_nonneg (Finset.sum_nonneg fun aMsg _ ↦ hsup_nonneg aMsg) hposA.le)
    · -- SOUNDNESS: some claim `c₀` in `st.claims` is false.
      rintro ⟨c₀, hc₀⟩
      let Δ : BitString M := fun c ↦
        if evalWeight coef x hi_lt.le (st.claims c).1 = (st.claims c).2 then false else true
      have hΔ_nz : ∃ c : Fin M, Δ c = true := ⟨c₀, by simp [Δ, hc₀]⟩
      let badAlpha : Finset (BitString (k * M)) :=
        univ.filter fun α ↦ ∀ s : Fin k, ip2 (block α s) Δ = false
      have hbadAlpha_card : (badAlpha.card : ℚ) = (1 / 2 : ℚ) ^ k * (2 ^ (k * M) : ℚ) := by
        have h := card_all_dotProduct_false_eq (k := k) hΔ_nz
        have hQ : (badAlpha.card : ℚ) * (2 ^ k : ℚ) = (2 ^ (k * M) : ℚ) := by exact_mod_cast h
        have h2k : (0 : ℚ) < 2 ^ k := by positivity
        rw [one_div, inv_pow, ← div_eq_inv_mul, eq_div_iff h2k.ne']
        exact hQ
      -- Every `sup'` is at most `1`.
      have hsup_le_one (aMsg : BitString aLen) :
          (univ.sup' univ_nonempty fun mMsg : BitString mLen ↦
            let step := stepRound T₂ H hq st aMsg mMsg
            if step.2.1 (fun t ↦ evalLinearCode T₁ x (step.1 t)) = true then
              value true (multiRoundShape aLen mLen rem) fun rest ↦
                let sub := runRounds T₂ H hq coef rem (i + 1) (by omega) step.2.2 rest
                ((sub.2 (fun t ↦ evalLinearCode T₁ x (sub.1 t))).toNat : ℚ)
            else 0) ≤ 1 := by
        refine Finset.sup'_le _ _ fun mMsg _ ↦ ?_
        dsimp only
        split_ifs
        · exact value_le_one _ _ fun _ ↦ by
            have hle : ∀ b : Bool, (b.toNat : ℚ) ≤ 1 := fun b ↦ by cases b <;> norm_num
            exact hle _
        · norm_num
      -- For `α ∉ badAlpha`, pick `s₀` where `comb s₀` is false; bound average over `r`.
      have hgoodAlpha_sum (α : BitString (k * M)) (hα : α ∉ badAlpha) :
          (∑ r : BitString (k * H.randBits),
            univ.sup' univ_nonempty fun mMsg : BitString mLen ↦
              let step := stepRound T₂ H hq st (Fin.append α r) mMsg
              if step.2.1 (fun t ↦ evalLinearCode T₁ x (step.1 t)) = true then
                value true (multiRoundShape aLen mLen rem) fun rest ↦
                  let sub := runRounds T₂ H hq coef rem (i + 1) (by omega) step.2.2 rest
                  ((sub.2 (fun t ↦ evalLinearCode T₁ x (sub.1 t))).toNat : ℚ)
              else 0) ≤
            (δ_H + (rem : ℚ) * ((1 / 2 : ℚ) ^ k + (k : ℚ) * δ_H)) *
              (2 ^ (k * H.randBits) : ℚ) := by
        have hex_s : ∃ s : Fin k, ip2 (block α s) Δ = true := by
          simp only [badAlpha, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hα
          obtain ⟨s, hs⟩ := hα
          exact ⟨s, Bool.eq_true_of_not_eq_false hs⟩
        obtain ⟨s₀, hs₀⟩ := hex_s
        let combW₀ := fun p ↦ ∑ c : Fin M, block α s₀ c * (st.claims c).1 p
        let combV₀ := ∑ c : Fin M, block α s₀ c * (st.claims c).2
        have hfalse₀ : evalWeight coef x hi_lt.le combW₀ ≠ combV₀ := by
          have hdiff : evalWeight coef x hi_lt.le combW₀ + combV₀ = ip2 (block α s₀) Δ := by
            rw [evalWeight_linearComb]
            rw [ip2_eq]
            dsimp only [combV₀, dotProduct, Δ]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            cases block α s₀ c <;> cases evalWeight coef x hi_lt.le (st.claims c).1 <;>
              cases (st.claims c).2 <;> rfl
          intro heq
          have h0 : evalWeight coef x hi_lt.le combW₀ + combV₀ = false := by
            rw [heq]; cases combV₀ <;> rfl
          rw [hdiff, hs₀] at h0
          exact Bool.noConfusion h0
        have hnmem₀ : (combV₀, (x, sliceVec coef x hi_lt combW₀)) ∉ langIP n := by
          rw [mem_langIP, ← evalWeight_eq_ip2_sliceVec]
          exact hfalse₀
        let badR₀ : Finset (BitString (k * H.randBits)) :=
          univ.filter fun r ↦ ∃ π_s : BitString H.proofBits,
            H.accepts combV₀ (evalLinearCode T (Fin.append x (sliceVec coef x hi_lt combW₀)))
              (block r s₀) π_s = true
        have hbadR₀_card : (badR₀.card : ℚ) ≤ δ_H * (2 ^ (k * H.randBits) : ℚ) := by
          have h2 := (hH combV₀ (x, sliceVec coef x hi_lt combW₀)).2 hnmem₀
          let bad1 : Finset (BitString H.randBits) :=
            univ.filter fun rs ↦ ∃ π_s : BitString H.proofBits,
              H.accepts combV₀ (evalLinearCode T (Fin.append x (sliceVec coef x hi_lt combW₀)))
                rs π_s = true
          have hbad1_Q : (bad1.card : ℚ) ≤ δ_H * (2 ^ H.randBits : ℚ) := by
            rw [AM2HIP.acceptProb_eq, div_le_iff₀ (by positivity)] at h2
            exact_mod_cast h2
          have hlift : badR₀.card * 2 ^ H.randBits = bad1.card * 2 ^ (k * H.randBits) := by
            let S_pi : Fin k → Finset (BitString H.randBits) := fun j ↦
              if j = s₀ then bad1 else univ
            have hbij : badR₀.card = (Fintype.piFinset S_pi).card :=
              Finset.card_bij (fun r _ ↦ block r)
                (fun r hr ↦ Fintype.mem_piFinset.mpr fun j ↦ by
                  dsimp only [S_pi]
                  split_ifs with hj
                  · subst hj
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
                  · exact Finset.mem_univ _)
                (fun r₁ _ r₂ _ h ↦ blocksEquiv.injective h)
                (fun f hf ↦ ⟨blocksEquiv.symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have := Fintype.mem_piFinset.mp hf s₀
                  simp only [S_pi, ↓reduceIte, bad1, Finset.mem_filter, Finset.mem_univ,
                    true_and] at this
                  simpa only [combW₀, combV₀, block_blocksEquiv_symm] using this⟩, by simp⟩)
            rw [hbij, Fintype.card_piFinset, ← Finset.mul_prod_erase univ _ (Finset.mem_univ s₀)]
            have hprod_rest :
                (∏ j ∈ (univ : Finset (Fin k)).erase s₀, #(S_pi j)) * 2 ^ H.randBits =
                  2 ^ (k * H.randBits) := by
              have herase : ∏ j ∈ (univ : Finset (Fin k)).erase s₀, #(S_pi j) =
                  (2 ^ H.randBits) ^ (k - 1) := by
                have hconst : ∀ j ∈ (univ : Finset (Fin k)).erase s₀,
                    #(S_pi j) = 2 ^ H.randBits := by
                  intro j hj
                  have hne : j ≠ s₀ := (Finset.mem_erase.mp hj).1
                  simp [S_pi, hne, Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
                rw [Finset.prod_congr rfl hconst, Finset.prod_const,
                  Finset.card_erase_of_mem (Finset.mem_univ s₀), Finset.card_univ, Fintype.card_fin]
              rw [herase, ← pow_succ, Nat.sub_add_cancel (by have := s₀.2; omega), ← pow_mul,
                mul_comm]
            have hs_eq : #(S_pi s₀) = #bad1 := by simp [S_pi]
            rw [hs_eq, mul_assoc, hprod_rest]
          have hlift_Q : (badR₀.card : ℚ) * (2 ^ H.randBits : ℚ) =
              (bad1.card : ℚ) * (2 ^ (k * H.randBits) : ℚ) := by exact_mod_cast hlift
          have hposH : (0 : ℚ) < 2 ^ H.randBits := by positivity
          have hnn : (0 : ℚ) ≤ 2 ^ (k * H.randBits) := by positivity
          refine le_of_mul_le_mul_right ?_ hposH
          calc (badR₀.card : ℚ) * (2 ^ H.randBits : ℚ)
              = (bad1.card : ℚ) * (2 ^ (k * H.randBits) : ℚ) := hlift_Q
            _ ≤ (δ_H * (2 ^ H.randBits : ℚ)) * (2 ^ (k * H.randBits) : ℚ) :=
                mul_le_mul_of_nonneg_right hbad1_Q hnn
            _ = (δ_H * (2 ^ (k * H.randBits) : ℚ)) * (2 ^ H.randBits : ℚ) := by ring
        -- For `r ∉ badR₀`, every `mMsg` fails round-`i` check or produces a false next claim.
        have hgoodR_le (r : BitString (k * H.randBits)) (hr : r ∉ badR₀) :
            (univ.sup' univ_nonempty fun mMsg : BitString mLen ↦
              let step := stepRound T₂ H hq st (Fin.append α r) mMsg
              if step.2.1 (fun t ↦ evalLinearCode T₁ x (step.1 t)) = true then
                value true (multiRoundShape aLen mLen rem) fun rest ↦
                  let sub := runRounds T₂ H hq coef rem (i + 1) (by omega) step.2.2 rest
                  ((sub.2 (fun t ↦ evalLinearCode T₁ x (sub.1 t))).toNat : ℚ)
              else 0) ≤
              (rem : ℚ) * ((1 / 2 : ℚ) ^ k + (k : ℚ) * δ_H) := by
          refine Finset.sup'_le _ _ fun mMsg _ ↦ ?_
          dsimp only
          split_ifs with hchk
          · have hchk_s₀ := (hstep_check (Fin.append α r) mMsg).mp hchk s₀
            simp only [fstBits_append, sndBits_append] at hchk_s₀
            have hex_t : ∃ t : Fin q,
                evalLinearCode T₂ (sliceVec coef x hi_lt combW₀)
                  (H.queries combV₀ (block r s₀) (fstBits (block mMsg s₀)) (Fin.cast hq.symm t)) ≠
                sndBits (block mMsg s₀) t := by
              by_contra hall_t
              push Not at hall_t
              have hacc : H.accepts combV₀
                  (evalLinearCode T (Fin.append x (sliceVec coef x hi_lt combW₀)))
                  (block r s₀) (fstBits (block mMsg s₀)) = true := by
                rw [AM2HIP.accepts_eq]
                convert hchk_s₀ using 2
                funext t
                have ht := hall_t (Fin.cast hq t)
                rw [hcast t] at ht
                rw [evalLinearCode_append, Pi.add_apply, ht]
              exact hr (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, ⟨fstBits (block mMsg s₀), hacc⟩⟩)
            obtain ⟨t₀, ht₀⟩ := hex_t
            let cNext : Fin M := ⟨(finProdFinEquiv (s₀, t₀)).val,
              lt_of_lt_of_le (finProdFinEquiv (s₀, t₀)).2 (le_max_right 1 (k * q))⟩
            refine (ih (i + 1) (by omega)
              (stepRound T₂ H hq st (Fin.append α r) mMsg).2.2).2 ⟨cNext, ?_⟩
            have hlt : cNext.val < k * q := (finProdFinEquiv (s₀, t₀)).2
            simp only [stepRound, hlt, ↓reduceDIte, fstBits_append, sndBits_append]
            have hpair : finProdFinEquiv.symm ⟨cNext.val, hlt⟩ = (s₀, t₀) := by
              have : (⟨cNext.val, hlt⟩ : Fin (k * q)) = finProdFinEquiv (s₀, t₀) := Fin.ext rfl
              rw [this, Equiv.symm_apply_apply]
            rw [hpair, ← evalLinearCode_sliceVec]
            exact ht₀
          · positivity
        have hpt (r : BitString (k * H.randBits)) :
            (univ.sup' univ_nonempty fun mMsg : BitString mLen ↦
              let step := stepRound T₂ H hq st (Fin.append α r) mMsg
              if step.2.1 (fun t ↦ evalLinearCode T₁ x (step.1 t)) = true then
                value true (multiRoundShape aLen mLen rem) fun rest ↦
                  let sub := runRounds T₂ H hq coef rem (i + 1) (by omega) step.2.2 rest
                  ((sub.2 (fun t ↦ evalLinearCode T₁ x (sub.1 t))).toNat : ℚ)
              else 0) ≤
            (if r ∈ badR₀ then (1 : ℚ) else 0) +
              (rem : ℚ) * ((1 / 2 : ℚ) ^ k + (k : ℚ) * δ_H) := by
          by_cases hr : r ∈ badR₀
          · simp only [hr, ↓reduceIte]
            have h1 := hsup_le_one (Fin.append α r)
            have hnn : (0 : ℚ) ≤ (rem : ℚ) * ((1 / 2 : ℚ) ^ k + (k : ℚ) * δ_H) := by positivity
            linarith
          · simp only [hr, ↓reduceIte, zero_add]
            exact hgoodR_le r hr
        calc (∑ r : BitString (k * H.randBits),
              univ.sup' univ_nonempty fun mMsg : BitString mLen ↦
                let step := stepRound T₂ H hq st (Fin.append α r) mMsg
                if step.2.1 (fun t ↦ evalLinearCode T₁ x (step.1 t)) = true then
                  value true (multiRoundShape aLen mLen rem) fun rest ↦
                    let sub := runRounds T₂ H hq coef rem (i + 1) (by omega) step.2.2 rest
                    ((sub.2 (fun t ↦ evalLinearCode T₁ x (sub.1 t))).toNat : ℚ)
                else 0)
            ≤ ∑ r : BitString (k * H.randBits),
                ((if r ∈ badR₀ then (1 : ℚ) else 0) +
                  (rem : ℚ) * ((1 / 2 : ℚ) ^ k + (k : ℚ) * δ_H)) :=
              Finset.sum_le_sum fun r _ ↦ hpt r
          _ = (badR₀.card : ℚ) +
              (rem : ℚ) * ((1 / 2 : ℚ) ^ k + (k : ℚ) * δ_H) * (2 ^ (k * H.randBits) : ℚ) := by
              have hcardR : (Fintype.card (BitString (k * H.randBits)) : ℚ) =
                  (2 ^ (k * H.randBits) : ℚ) := by
                simp
              have hfilt : (univ.filter fun r : BitString (k * H.randBits) ↦ r ∈ badR₀) =
                  badR₀ := by
                ext r; simp
              simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, smul_zero,
                add_zero, nsmul_eq_mul, mul_one, Finset.card_univ, hcardR, hfilt]
              ring
          _ ≤ (δ_H + (rem : ℚ) * ((1 / 2 : ℚ) ^ k + (k : ℚ) * δ_H)) *
              (2 ^ (k * H.randBits) : ℚ) := by linarith
      -- Combine over all `α : BitString (k * M)`.
      have hsplit : ∑ aMsg : BitString aLen,
            univ.sup' univ_nonempty (fun mMsg : BitString mLen ↦
              let step := stepRound T₂ H hq st aMsg mMsg
              if step.2.1 (fun t ↦ evalLinearCode T₁ x (step.1 t)) = true then
                value true (multiRoundShape aLen mLen rem) fun rest ↦
                  let sub := runRounds T₂ H hq coef rem (i + 1) (by omega) step.2.2 rest
                  ((sub.2 (fun t ↦ evalLinearCode T₁ x (sub.1 t))).toNat : ℚ)
              else 0) =
          ∑ α : BitString (k * M), ∑ r : BitString (k * H.randBits),
            univ.sup' univ_nonempty (fun mMsg : BitString mLen ↦
              let step := stepRound T₂ H hq st (Fin.append α r) mMsg
              if step.2.1 (fun t ↦ evalLinearCode T₁ x (step.1 t)) = true then
                value true (multiRoundShape aLen mLen rem) fun rest ↦
                  let sub := runRounds T₂ H hq coef rem (i + 1) (by omega) step.2.2 rest
                  ((sub.2 (fun t ↦ evalLinearCode T₁ x (sub.1 t))).toNat : ℚ)
              else 0) := by
        rw [← Fintype.sum_prod_type']
        exact (Fintype.sum_equiv (Fin.appendEquiv (k * M) (k * H.randBits)) _ _ fun _ ↦ rfl).symm
      rw [hsplit, div_le_iff₀ hposA]
      have hpt_α (α : BitString (k * M)) :
          (∑ r : BitString (k * H.randBits),
            univ.sup' univ_nonempty fun mMsg : BitString mLen ↦
              let step := stepRound T₂ H hq st (Fin.append α r) mMsg
              if step.2.1 (fun t ↦ evalLinearCode T₁ x (step.1 t)) = true then
                value true (multiRoundShape aLen mLen rem) fun rest ↦
                  let sub := runRounds T₂ H hq coef rem (i + 1) (by omega) step.2.2 rest
                  ((sub.2 (fun t ↦ evalLinearCode T₁ x (sub.1 t))).toNat : ℚ)
              else 0) ≤
          ((if α ∈ badAlpha then (1 : ℚ) else 0) +
            (δ_H + (rem : ℚ) * ((1 / 2 : ℚ) ^ k + (k : ℚ) * δ_H))) *
            (2 ^ (k * H.randBits) : ℚ) := by
        by_cases hα : α ∈ badAlpha
        · simp only [hα, ↓reduceIte]
          have h1 : (∑ r : BitString (k * H.randBits),
              univ.sup' univ_nonempty fun mMsg : BitString mLen ↦
                let step := stepRound T₂ H hq st (Fin.append α r) mMsg
                if step.2.1 (fun t ↦ evalLinearCode T₁ x (step.1 t)) = true then
                  value true (multiRoundShape aLen mLen rem) fun rest ↦
                    let sub := runRounds T₂ H hq coef rem (i + 1) (by omega) step.2.2 rest
                    ((sub.2 (fun t ↦ evalLinearCode T₁ x (sub.1 t))).toNat : ℚ)
                else 0) ≤ (2 ^ (k * H.randBits) : ℚ) := by
            calc _ ≤ ∑ _r : BitString (k * H.randBits), (1 : ℚ) :=
                  Finset.sum_le_sum fun r _ ↦ hsup_le_one (Fin.append α r)
              _ = (2 ^ (k * H.randBits) : ℚ) := by
                  simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
          have hnn : (0 : ℚ) ≤ (δ_H + (rem : ℚ) * ((1 / 2 : ℚ) ^ k + (k : ℚ) * δ_H)) *
              (2 ^ (k * H.randBits) : ℚ) := by positivity
          linarith
        · simp only [hα, ↓reduceIte, zero_add]
          exact hgoodAlpha_sum α hα
      have hpow_a : (2 ^ aLen : ℚ) = (2 ^ (k * M) : ℚ) * (2 ^ (k * H.randBits) : ℚ) := by
        dsimp only [aLen]; rw [pow_add]
      have hsum_le :
          (∑ α : BitString (k * M), ∑ r : BitString (k * H.randBits),
            univ.sup' univ_nonempty fun mMsg : BitString mLen ↦
              let step := stepRound T₂ H hq st (Fin.append α r) mMsg
              if step.2.1 (fun t ↦ evalLinearCode T₁ x (step.1 t)) = true then
                value true (multiRoundShape aLen mLen rem) fun rest ↦
                  let sub := runRounds T₂ H hq coef rem (i + 1) (by omega) step.2.2 rest
                  ((sub.2 (fun t ↦ evalLinearCode T₁ x (sub.1 t))).toNat : ℚ)
              else 0) ≤
          ((1 / 2 : ℚ) ^ k + δ_H + (rem : ℚ) * ((1 / 2 : ℚ) ^ k + (k : ℚ) * δ_H)) *
            (2 ^ aLen : ℚ) := by
        calc _ ≤ ∑ α : BitString (k * M),
              (((if α ∈ badAlpha then (1 : ℚ) else 0) +
                (δ_H + (rem : ℚ) * ((1 / 2 : ℚ) ^ k + (k : ℚ) * δ_H))) *
                (2 ^ (k * H.randBits) : ℚ)) := Finset.sum_le_sum fun α _ ↦ hpt_α α
          _ = ((badAlpha.card : ℚ) +
                (δ_H + (rem : ℚ) * ((1 / 2 : ℚ) ^ k + (k : ℚ) * δ_H)) * (2 ^ (k * M) : ℚ)) *
                (2 ^ (k * H.randBits) : ℚ) := by
              rw [← Finset.sum_mul]
              congr 1
              have hcardA : (Fintype.card (BitString (k * M)) : ℚ) = (2 ^ (k * M) : ℚ) := by simp
              have hfilt : (univ.filter fun α : BitString (k * M) ↦ α ∈ badAlpha) = badAlpha := by
                ext α; simp
              simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, smul_zero,
                add_zero, nsmul_eq_mul, mul_one, Finset.card_univ, hcardA, hfilt]
              ring
          _ = ((1 / 2 : ℚ) ^ k + δ_H + (rem : ℚ) * ((1 / 2 : ℚ) ^ k + (k : ℚ) * δ_H)) *
                (2 ^ aLen : ℚ) := by
              rw [hbadAlpha_card, hpow_a]; ring
      -- For `k ≥ 1`, `δ_H ≤ k * δ_H`; for `k = 0`, `(1 / 2) ^ 0 = 1`, so RHS ≥ 1.
      by_cases hk : 1 ≤ k
      · have hkQ : (1 : ℚ) ≤ k := by exact_mod_cast hk
        have hδle : δ_H ≤ (k : ℚ) * δ_H := le_mul_of_one_le_left hδ0 hkQ
        have hstep_le :
            (1 / 2 : ℚ) ^ k + δ_H + (rem : ℚ) * ((1 / 2 : ℚ) ^ k + (k : ℚ) * δ_H) ≤
            ((rem + 1 : ℕ) : ℚ) * ((1 / 2 : ℚ) ^ k + (k : ℚ) * δ_H) := by
          push_cast; linarith
        exact hsum_le.trans (mul_le_mul_of_nonneg_right hstep_le hposA.le)
      · have hk0 : k = 0 := by omega
        subst hk0
        have h1 : (∑ α : BitString (0 * M), ∑ r : BitString (0 * H.randBits),
            univ.sup' univ_nonempty fun mMsg : BitString mLen ↦
              let step := stepRound T₂ H hq st (Fin.append α r) mMsg
              if step.2.1 (fun t ↦ evalLinearCode T₁ x (step.1 t)) = true then
                value true (multiRoundShape aLen mLen rem) fun rest ↦
                  let sub := runRounds T₂ H hq coef rem (i + 1) (by omega) step.2.2 rest
                  ((sub.2 (fun t ↦ evalLinearCode T₁ x (sub.1 t))).toNat : ℚ)
              else 0) ≤ (2 ^ aLen : ℚ) := by
          rw [← hsplit]
          calc _ ≤ ∑ _a : BitString aLen, (1 : ℚ) := Finset.sum_le_sum fun a _ ↦ hsup_le_one a
            _ = (2 ^ aLen : ℚ) := by
                simp [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
        have hrhs : (1 : ℚ) ≤ ((rem + 1 : ℕ) : ℚ) * ((1 / 2 : ℚ) ^ 0 + (0 : ℕ) * δ_H) := by
          push_cast; linarith
        exact h1.trans (by nlinarith)

/-- For a transcript `τ`, the `(d * (k * H.queryCount))` linear-code query indices and acceptance
predicate produced by the multi-round `AM[2d]`-DS protocol for `evalHomogPoly coef = b`. -/
def homogAMDSQuery {n n' d : ℕ} (T : LinearCode (n + n) n') (H : AM2HIP Bool n') (k : ℕ)
    (coef : (Fin d → Fin n) → Bool) (b : Bool) (τ : List Bool) :
    (Fin (d * (k * H.queryCount)) → Fin n') × (BitString (d * (k * H.queryCount)) → Bool) :=
  let q := H.queryCount
  let M := max 1 (k * q)
  let initState : RoundState n n' 0 M :=
    ⟨fun c ↦ if c.val = 0 then (fun _ ↦ true, b) else (fun _ ↦ false, false)⟩
  runRounds (rightLinearCode T) H rfl coef d 0 (Nat.zero_add d) initState τ

/-- Construct the `AM[2d]`-DS protocol for a homogeneous degree-`d` polynomial `evalHomogPoly coef`
and target bit `b`, given a linear-code `AM[2]-HIP` `H` for `langIP n` and combination count `k`.
-/
def homogAMDS {n n' d : ℕ} (T : LinearCode (n + n) n') (H : AM2HIP Bool n') (k : ℕ)
    (coef : (Fin d → Fin n) → Bool) (b : Bool) : AMDS (Fin n × Bool) :=
  let q := H.queryCount
  let M := max 1 (k * q)
  { shape := multiRoundShape (k * M + k * H.randBits) (k * (H.proofBits + q)) d
    spaceBits := d * (k * q)
    streamAlg := fun τ ↦
      let res := homogAMDSQuery T H k coef b τ
      linearParityStreamAlg (leftLinearCode T) res.1 res.2 }

/-- Running `homogAMDS` on `graphStream x` evaluates `homogAMDSQuery` on `leftLinearCode T` at `x`.
-/
theorem homogAMDS_streamAlg_run {n n' d : ℕ} (T : LinearCode (n + n) n') (H : AM2HIP Bool n')
    (k : ℕ) (coef : (Fin d → Fin n) → Bool) (b : Bool) (τ : List Bool) (x : BitString n) :
    ((homogAMDS T H k coef b).streamAlg τ).run (graphStream x) =
      let res := homogAMDSQuery T H k coef b τ
      res.2 (fun t ↦ evalLinearCode (leftLinearCode T) x (res.1 t)) :=
  linearParityStreamAlg_run_graphStream (leftLinearCode T) _ _ x

/-- Move shape of `homogAMDS T H k coef b`. -/
theorem homogAMDS_shape {n n' d : ℕ} (T : LinearCode (n + n) n') (H : AM2HIP Bool n') (k : ℕ)
    (coef : (Fin d → Fin n) → Bool) (b : Bool) :
    (homogAMDS T H k coef b).shape =
      multiRoundShape (k * max 1 (k * H.queryCount) + k * H.randBits)
        (k * (H.proofBits + H.queryCount)) d := by
  rfl

/-- `homogAMDS` has `2 * d` alternating Arthur–Merlin rounds (`AM[2d]-DS`). -/
theorem homogAMDS_isAM2d {n n' d : ℕ} (T : LinearCode (n + n) n') (H : AM2HIP Bool n') (k : ℕ)
    (coef : (Fin d → Fin n) → Bool) (b : Bool) :
    (homogAMDS T H k coef b).IsAMk (2 * d) :=
  multiRoundShape_isAM2d _ _ d

/-- Soundness and completeness of `homogAMDS` when `2 ^ k ≥ 6 * d` and `H` has error
`≤ 1 / (6 * d * k)`. -/
theorem homogAMDS_decidesBits {n n' d : ℕ} (hd : 1 ≤ d) (T : LinearCode (n + n) n')
    (H : AM2HIP Bool n') {k : ℕ} (hk : 1 ≤ k) (hk_pow : 6 * d ≤ 2 ^ k)
    (hH : H.DecidesWithError ((1 / (6 * (d : ℚ) * (k : ℚ)) : ℚ) : ℝ)
      (fun p : BitString n × BitString n ↦ evalLinearCode T (Fin.append p.1 p.2)) (langIP n))
    (coef : (Fin d → Fin n) → Bool) (b : Bool) :
    (homogAMDS T H k coef b).DecidesBits {x : BitString n | evalHomogPoly coef x = b} := by
  intro x
  let q := H.queryCount
  let M := max 1 (k * q)
  let initState : RoundState n n' 0 M :=
    ⟨fun c ↦ if c.val = 0 then (fun _ ↦ true, b) else (fun _ ↦ false, false)⟩
  have hrun (τ : List Bool) :
      ((homogAMDS T H k coef b).streamAlg τ).run (graphStream x) =
        let res := runRounds (rightLinearCode T) H rfl coef d 0 (Nat.zero_add d) initState τ
        res.2 (fun t ↦ evalLinearCode (leftLinearCode T) x (res.1 t)) :=
    homogAMDS_streamAlg_run T H k coef b τ x
  have hacc : (homogAMDS T H k coef b).acceptProb (graphStream x) =
      value true (multiRoundShape (k * M + k * H.randBits) (k * (H.proofBits + q)) d) fun τ ↦
        let res := runRounds (rightLinearCode T) H rfl coef d 0 (Nat.zero_add d) initState τ
        ((res.2 (fun t ↦ evalLinearCode (leftLinearCode T) x (res.1 t))).toNat : ℚ) := by
    rw [AMDS.acceptProb_eq]
    simp only [hrun]
    rfl
  let δ_H : ℚ := 1 / (6 * (d : ℚ) * (k : ℚ))
  have hδ0 : (0 : ℚ) ≤ δ_H := by positivity
  have hbounds := runRounds_value_bounds T H rfl hδ0 hH coef x d 0 (Nat.zero_add d) initState
  rw [hacc]
  have hd_pos : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  have hk_pos : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  have hdk_mul : (d : ℚ) * ((k : ℚ) * δ_H) = 1 / 6 := by
    dsimp only [δ_H]; field_simp
  have hpow_le : (d : ℚ) * (1 / 2 : ℚ) ^ k ≤ 1 / 6 := by
    have h6d : (6 : ℚ) * d ≤ 2 ^ k := by exact_mod_cast hk_pow
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  constructor
  · intro hmem
    have hall : ∀ c : Fin M,
        evalWeight coef x (Nat.zero_le d) (initState.claims c).1 = (initState.claims c).2 := by
      intro c
      dsimp only [initState]
      split_ifs
      · rw [evalWeight_zero]; exact hmem
      · exact evalWeight_zeroWeight coef x (Nat.zero_le d)
    have h1 := hbounds.1 hall
    linarith
  · intro hnmem
    let c0 : Fin M := ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (k * q))⟩
    have hex : ∃ c : Fin M,
        evalWeight coef x (Nat.zero_le d) (initState.claims c).1 ≠ (initState.claims c).2 := by
      refine ⟨c0, ?_⟩
      simp only [initState, c0, ↓reduceIte, evalWeight_zero]
      exact hnmem
    have h2 := hbounds.2 hex
    linarith

end MultiRoundAMDS

/-! ### Theorem 9: AM[2d]-DS for Degree-`d` Polynomials -/

/-- **Theorem 9 (`AM[2d]-DS` for degree-`d` polynomials over `GF(2)`)**: given a size-`S` circuit
`C = DNF ∘ T` computing `IP₂` on at least a `5 / 6 + ε` fraction of `n`-bit inputs, any degree-`d`
polynomial `P ∈ lowDegree (ZMod 2) (Fin n) d` and target bit `b : Bool` admit an `AM[2d]`-DS
protocol deciding `{x : BitString n | bitEquiv (P x) = b}` with explicit `log(S) · Õ(d / ε²)`
randomness, proof length, and verifier space bounds. -/
theorem theorem9_am2d_ds_low_degree_poly {n n' d : ℕ} (C : DNFCompLinear (n + n) n')
    {ε : ℝ} (hε : 0 < ε) (happrox : C.ApproximatesIP2 (5 / 6 + ε))
    {P : BitString n → ZMod 2} (hP : P ∈ lowDegree (ZMod 2) (Fin n) d) (b : Bool) :
    let k : ℕ := max 1 (Nat.clog 2 (6 * d))
    let δ : ℝ := 1 / (6 * (max 1 d : ℝ) * (k : ℝ))
    let m : ℕ := ⌈(32 / 9 : ℝ) * Real.log (2 / δ) / ε ^ 2⌉₊ + 1
    let p_H : ℕ := m * (3 * (Nat.clog 2 C.size + 1))
    let q_H : ℕ := m * (3 * Nat.clog 2 ⌈(C.size : ℝ) / (ε / 2)⌉₊)
    let r_H : ℕ := Nat.clog 2 ⌈((2 * n + 2 : ℕ) : ℝ) / (δ ^ 2 / 2)⌉₊
    ∃ Q : AMDS (Fin n × Bool),
      Q.IsAMk (2 * d) ∧
      Q.randBits ≤ d * (k * max 1 (k * q_H) + k * r_H) ∧
      Q.proofBits ≤ d * (k * (p_H + q_H)) ∧
      Q.spaceBits ≤ d * (k * q_H) ∧
      Q.DecidesBits {x : BitString n | bitEquiv (P x) = b} := by
  intro k δ m p_H q_H r_H
  -- Degenerate case `d = 0`: `P` is constant, decided by an `AM[0]-DS` protocol with 0 cost.
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hconst : ∀ x : BitString n, P x = P 0 := by
      have hspan : P ∈ Submodule.span (ZMod 2) {monomial (ZMod 2) (∅ : Finset (Fin n))} := by
        refine Submodule.span_mono ?_ hP
        rintro _ ⟨S, hS, rfl⟩
        have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
        simp [hS0]
      rw [Submodule.mem_span_singleton] at hspan
      obtain ⟨c, rfl⟩ := hspan
      intro x; simp [monomial_empty]
    let Q₀ : AMDS (Fin n × Bool) :=
      { shape := []
        spaceBits := 0
        streamAlg := fun _ ↦
          { init := 0, update := fun st _ ↦ st, output := fun _ ↦ decide (bitEquiv (P 0) = b) } }
    refine ⟨Q₀, rfl, by simp [Q₀, AMDS.randBits_eq, arthurBits],
      by rw [AMDS.proofBits_eq]; exact Nat.zero_le _, Nat.zero_le _, fun x ↦ ?_⟩
    have hrun : (Q₀.streamAlg []).run (graphStream x) = decide (bitEquiv (P 0) = b) := rfl
    have hacc : Q₀.acceptProb (graphStream x) = ((decide (bitEquiv (P 0) = b)).toNat : ℚ) := by
      rw [AMDS.acceptProb_eq]
      simp only [Q₀, value_nil]
      exact congrArg (fun bb : Bool ↦ (bb.toNat : ℚ)) hrun
    rw [hacc, Set.mem_ofPred_eq, hconst x]
    constructor
    · intro h; simp [h]
    · intro h; simp [h]
  -- Main case `d ≥ 1`.
  obtain ⟨c₀, coef, hrepr⟩ := exists_homog_repr hP
  have hk1 : 1 ≤ k := le_max_left 1 _
  have hk_pow : 6 * d ≤ 2 ^ k :=
    (Nat.le_pow_clog one_lt_two (6 * d)).trans
      (Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _))
  have hδ_eq : δ = ((1 / (6 * (d : ℚ) * (k : ℚ)) : ℚ) : ℝ) := by
    dsimp only [δ]
    rw [show (max 1 (d : ℝ)) = (d : ℝ) from max_eq_right (by exact_mod_cast hd)]
    push_cast; rfl
  have hδ0 : 0 < δ := by
    rw [hδ_eq]; positivity
  have hδ1 : δ < 1 / 2 := by
    rw [hδ_eq]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    push_cast
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨H, hrH, hpH, hqH, hdecH⟩ := lemma5_am2hip_langIP_with_error C hε hδ0 hδ1 happrox
  rw [hδ_eq] at hdecH
  let Q := homogAMDS C.linear H k coef (b + c₀)
  refine ⟨Q, homogAMDS_isAM2d C.linear H k coef (b + c₀), ?_, ?_, ?_, ?_⟩
  · change arthurBits (multiRoundShape _ _ d) ≤ _
    rw [arthurBits_multiRoundShape]
    gcongr
  · change merlinBits (multiRoundShape _ _ d) ≤ _
    rw [merlinBits_multiRoundShape]
    gcongr
  · change d * (k * H.queryCount) ≤ d * (k * q_H)
    gcongr
  · have hdec := homogAMDS_decidesBits hd C.linear H hk1 hk_pow hdecH coef (b + c₀)
    intro x
    have hiff : bitEquiv (P x) = b ↔ evalHomogPoly coef x = b + c₀ := by
      rw [hrepr x]
      cases c₀ <;> cases evalHomogPoly coef x <;> cases b <;> decide
    simpa [hiff] using hdec x

end Papers.lipics_itcs_2022_67
