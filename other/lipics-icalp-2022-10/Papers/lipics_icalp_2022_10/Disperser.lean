/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Alrabiah, Eshan Chattopadhyay, Jesse
   Goodman, Xin Li, and João Ribeiro, "Low-Degree Polynomials Extract From Local Sources",
   lipics-icalp-2022-10, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.10. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2022_10.Defs
public import Papers.lipics_icalp_2022_10.PolyDecomp
public import Papers.lipics_icalp_2022_10.ReductionLocal
public import Papers.lipics_icalp_2022_10.LowWeightCWBound
public import Papers.lipics_icalp_2022_10.LowWeightCW
public import Papers.lipics_icalp_2022_10.ReedMullerBias
public import Papers.lipics_icalp_2022_10.ReedMullerConcentrate
public import Papers.lipics_icalp_2022_10.UpperBound
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import CslibFrontier.Probability.MinEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dispersers for Local Sources (Remark 1.3)

Formalizes:
* `remark_1_3_general`, `remark_1_3`, `remark_1_3_r_eq_one`, and `remark_1_3_asymp`:
  random degree-`≤ r` polynomials are dispersers for `d`-local sources down to min-entropy
  `k = O(d^2 r (n (∑_{i≤r} C(d,i) + d log₂ n))^(1/r))` (matching `O(d^2 r (d n log₂ n)^(1/r))`
  in the regime `∑_{i≤r} C(d,i) ≤ 2^r d log₂ n`, in particular for all `r = 1` or fixed `d` and
  sufficiently large `n`).
-/

public section

namespace Papers.lipics_icalp_2022_10

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open Finset Module

/-! ### Helper Lemmas: Binomial Counting, Monomial Coordinates, Biased Support -/

private lemma sumChoose_eq_card_finset {m r : ℕ} :
    sumChoose m r = Fintype.card {T : Finset (Fin m) // #T ≤ r} := by
  classical
  rw [Fintype.card_subtype, card_finset_card_le_eq_sum_choose, sumChoose_eq]
  simp only [show ¬(r : ℤ) < 0 from by omega, ↓reduceIte, Int.toNat_natCast]

private lemma sumChoose_ge_one_add {d r : ℕ} (hr : 1 ≤ r) : 1 + d ≤ sumChoose d r := by
  rw [sumChoose_eq]
  simp only [show ¬(r : ℤ) < 0 from by omega, ↓reduceIte, Int.toNat_natCast]
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (r + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp only [Finset.mem_range] <;> omega
  calc
    1 + d = d.choose 0 + d.choose 1 := by simp
    _ = ∑ i ∈ ({0, 1} : Finset ℕ), d.choose i := by
        rw [Finset.sum_pair (by omega)]
    _ ≤ ∑ i ∈ Finset.range (r + 1), d.choose i :=
        Finset.sum_le_sum_of_subset hsub

private lemma card_subset_le_sumChoose {α : Type*} [Fintype α]
    {d : ℕ} (hm : Fintype.card α ≤ d) (r : ℕ) :
    Fintype.card {U : Finset α // #U ≤ r} ≤ sumChoose d r := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  have h1 : Fintype.card {U : Finset α // #U ≤ r} =
      Fintype.card {U : Finset (Fin (Fintype.card α)) // #U ≤ r} := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun U => ⟨U.1.map e.toEmbedding, by simpa [Finset.card_map] using U.2⟩
        invFun := fun V => ⟨V.1.map e.symm.toEmbedding, by simpa [Finset.card_map] using V.2⟩
        left_inv := fun U => Subtype.ext (by ext a; simp)
        right_inv := fun V => Subtype.ext (by ext b; simp) }
  rw [h1, Fintype.card_subtype, card_finset_card_le_eq_sum_choose, sumChoose_eq]
  simp only [show ¬(r : ℤ) < 0 from by omega, ↓reduceIte, Int.toNat_natCast]
  exact Finset.sum_le_sum fun i _ => Nat.choose_le_choose i hm

private lemma prod_range_sub_eq_factorial' (r : ℕ) :
    ∏ i ∈ Finset.range r, (r - i) = Nat.factorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ', tsub_zero, Nat.factorial_succ]
    simp only [Nat.succ_sub_succ_eq_sub, ih]
    ring

private lemma div_pow_le_choose' {m r : ℕ} (hrm : r ≤ m) (hr : 1 ≤ r) :
    ((m : ℝ) / (r : ℝ)) ^ r ≤ (m.choose r : ℝ) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hdesc : (m.choose r : ℝ) * (r.factorial : ℝ) =
      ∏ i ∈ Finset.range r, ((m - i : ℕ) : ℝ) := by
    have hnat : m.choose r * r.factorial = m.descFactorial r := by
      rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose m r).symm
    have hnat2 : m.choose r * r.factorial = ∏ i ∈ Finset.range r, (m - i) :=
      hnat.trans (Nat.descFactorial_eq_prod_range m r)
    exact_mod_cast hnat2
  have hfact : (r.factorial : ℝ) = ∏ i ∈ Finset.range r, ((r - i : ℕ) : ℝ) := by
    exact_mod_cast (prod_range_sub_eq_factorial' r).symm
  have hfact_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hratio : (m.choose r : ℝ) =
      ∏ i ∈ Finset.range r, ((m - i : ℕ) : ℝ) / ((r - i : ℕ) : ℝ) := by
    rw [Finset.prod_div_distrib, ← hdesc, ← hfact, mul_div_cancel_right₀ _ hfact_pos.ne']
  rw [hratio]
  calc
    ((m : ℝ) / (r : ℝ)) ^ r = ∏ _i ∈ Finset.range r, ((m : ℝ) / (r : ℝ)) := by
        rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range r, ((m - i : ℕ) : ℝ) / ((r - i : ℕ) : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i hi => ?_
        have hir : i < r := Finset.mem_range.mp hi
        have him : i ≤ m := hir.le.trans hrm
        have hri_pos : (0 : ℝ) < ((r - i : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hir)
        rw [div_le_div_iff₀ hr_pos hri_pos, Nat.cast_sub him, Nat.cast_sub hir.le]
        have hi_nn : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        have hrm_r : (r : ℝ) ≤ m := Nat.cast_le.mpr hrm
        nlinarith

private lemma div_pow_le_sumChoose {m r : ℕ} (hrm : r ≤ m) (hr : 1 ≤ r) :
    ((m : ℝ) / (r : ℝ)) ^ r ≤ (sumChoose m r : ℝ) := by
  refine (div_pow_le_choose' hrm hr).trans ?_
  rw [sumChoose]
  simp only [show ¬(r : ℤ) < 0 from by omega, ↓reduceIte, Int.toNat_natCast]
  exact_mod_cast Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_self r))

private lemma zmod2_val_cases' (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod2_bitVal_decide (z : ZMod 2) :
    bitVal (ZMod 2) (decide (z = 1)) = z := by
  fin_cases z <;> rfl

private lemma mem_lowDegree_fin {k : ℕ} (h : BitString k → ZMod 2) :
    h ∈ lowDegree (ZMod 2) (Fin k) k := by
  simpa only [Fintype.card_fin] using mem_lowDegree_self h

private lemma monoEquiv_basis_eval {k : ℕ} (U : Finset (Fin k)) (hUk : #U ≤ k) :
    ((monoEquiv k k).symm ⟨monomial (ZMod 2) U, mem_lowDegree_fin _⟩) =
      Pi.single ⟨U, hUk⟩ (1 : ZMod 2) := by
  have heval : (monoEquiv k k (Pi.single ⟨U, hUk⟩ (1 : ZMod 2))).1 = monomial (ZMod 2) U := by
    rw [monoEquiv_apply]
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨U, hUk⟩]
    · simp
    · intro b _ hb; simp [hb]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hsub : (⟨monomial (ZMod 2) U, mem_lowDegree_fin _⟩ : lowDegree (ZMod 2) (Fin k) k) =
      monoEquiv k k (Pi.single ⟨U, hUk⟩ (1 : ZMod 2)) := Subtype.ext heval.symm
  rw [hsub, (monoEquiv k k).symm_apply_apply]

private lemma higherDegree_monoEquiv_symm_eq_zero {k r : ℕ}
    {h : BitString k → ZMod 2} (hh : h ∈ higherDegree (Fin k) r)
    {T : {T : Finset (Fin k) // #T ≤ k}} (hTr : #T.1 ≤ r) :
    ((monoEquiv k k).symm ⟨h, mem_lowDegree_fin h⟩) T = 0 := by
  induction hh using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨U, hUr, rfl⟩ := hu
    change r < #U at hUr
    have hUk : #U ≤ k := (Finset.card_le_univ U).trans_eq (Fintype.card_fin k)
    rw [monoEquiv_basis_eval U hUk]
    have hne : T ≠ ⟨U, hUk⟩ := fun he => by
      have he' : T.1 = U := congrArg Subtype.val he
      rw [← he'] at hUr
      omega
    exact Pi.single_eq_of_ne (M := fun _ => ZMod 2) hne (1 : ZMod 2)
  | zero =>
    have h0 : (⟨0, mem_lowDegree_fin 0⟩ : lowDegree (ZMod 2) (Fin k) k) = 0 := rfl
    rw [h0, map_zero, Pi.zero_apply]
  | add u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
    have ha : (⟨u₁ + u₂, mem_lowDegree_fin _⟩ : lowDegree (ZMod 2) (Fin k) k) =
        ⟨u₁, mem_lowDegree_fin u₁⟩ + ⟨u₂, mem_lowDegree_fin u₂⟩ := rfl
    rw [ha, map_add, Pi.add_apply, ih₁, ih₂, add_zero]
  | smul c u hu ih =>
    have hs : (⟨c • u, mem_lowDegree_fin _⟩ : lowDegree (ZMod 2) (Fin k) k) =
        c • ⟨u, mem_lowDegree_fin u⟩ := rfl
    rw [hs, map_smul, Pi.smul_apply, ih, smul_zero]

private lemma monoEquiv_symm_lowDegree_eq {k r : ℕ}
    (Q : lowDegree (ZMod 2) (Fin k) r) {T : {T : Finset (Fin k) // #T ≤ k}} (hTr : #T.1 ≤ r) :
    ((monoEquiv k k).symm ⟨Q.1, mem_lowDegree_fin Q.1⟩) T =
      ((monoEquiv r k).symm Q) ⟨T.1, hTr⟩ := by
  let fQ : {V : Finset (Fin k) // #V ≤ k} → ZMod 2 := fun V =>
    if hV : #V.1 ≤ r then ((monoEquiv r k).symm Q) ⟨V.1, hV⟩ else 0
  have heval : (monoEquiv k k fQ).1 = Q.1 := by
    have hQ : Q = monoEquiv r k ((monoEquiv r k).symm Q) :=
      ((monoEquiv r k).apply_symm_apply Q).symm
    conv_rhs => rw [hQ]
    rw [monoEquiv_apply, monoEquiv_apply]
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    let emb : {U : Finset (Fin k) // #U ≤ r} ↪ {V : Finset (Fin k) // #V ≤ k} :=
      ⟨fun U => ⟨U.1, (Finset.card_le_univ U.1).trans_eq (Fintype.card_fin k)⟩,
       fun U₁ U₂ h => Subtype.ext (congrArg (fun x : {V : Finset (Fin k) // #V ≤ k} => x.1) h)⟩
    have hsub : ∑ V : {V : Finset (Fin k) // #V ≤ k},
          fQ V * monomial (ZMod 2) V.1 y =
        ∑ V ∈ Finset.univ.map emb, fQ V * monomial (ZMod 2) V.1 y := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun V _ hV => ?_
      have hnot : ¬ #V.1 ≤ r := fun hle =>
        hV (Finset.mem_map.mpr ⟨⟨V.1, hle⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      simp [fQ, hnot]
    rw [hsub, Finset.sum_map]
    refine Finset.sum_congr rfl fun U _ => ?_
    change (if hV : #U.1 ≤ r then ((monoEquiv r k).symm Q) ⟨U.1, hV⟩ else 0) *
        monomial (ZMod 2) U.1 y = _
    simp only [U.2, ↓reduceDIte]
  have hsub : (⟨Q.1, mem_lowDegree_fin Q.1⟩ : lowDegree (ZMod 2) (Fin k) k) =
      monoEquiv k k fQ := Subtype.ext heval.symm
  rw [hsub, (monoEquiv k k).symm_apply_apply]
  simp [fQ, hTr]

private lemma biased_pmf_pi_support_full {α : Type*} [Fintype α] {δ : ℝ} (hδ : δ < 1)
    {p : α → PMF Bool} (hp : ∀ i : α, |(p i true).toReal - (p i false).toReal| ≤ δ)
    (y : α → Bool) : y ∈ (PMF.pi p).support := by
  rw [PMF.mem_support_iff, PMF.pi_apply]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  have hsum : (p i true).toReal + (p i false).toReal = 1 := by
    have ht := (p i).tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at ht
    have htr := congrArg ENNReal.toReal ht
    rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      ENNReal.toReal_one] at htr
  have hdiff : |(p i true).toReal - (p i false).toReal| < 1 := (hp i).trans_lt hδ
  have hpos : ∀ b : Bool, 0 < (p i b).toReal := by
    intro b
    rcases abs_sub_lt_iff.mp hdiff with ⟨h1, h2⟩
    cases b <;> linarith
  intro hzero
  have := hpos (y i)
  rw [hzero, ENNReal.toReal_zero] at this
  exact lt_irrefl 0 this

/-! ### Remark 1.3: Random Low-Degree Polynomials Disperse From Local Sources -/

/-- **Remark 1.3 (General binomial form)**:
For `2 ≤ n`, `1 ≤ d`, `1 ≤ r`, at least `99/100` of degree-`≤ r` polynomials over `𝔽₂` are
dispersers for all `d`-local sources with min-entropy
`k ≥ 64 d^2 r (n * (∑_{i≤r} C(d,i) + d log₂ n + 1))^(1/r)`. -/
theorem remark_1_3_general {n d r : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hr : 1 ≤ r)
    [Fintype (lowDegree (ZMod 2) (Fin n) r)] :
    let k₀ : ℝ := 64 * (d : ℝ) ^ 2 * (r : ℝ) *
      ((n : ℝ) * ((sumChoose d r : ℝ) + (d : ℝ) * Real.logb 2 n + 1)) ^ ((1 : ℝ) / r)
    (#(@Finset.filter (lowDegree (ZMod 2) (Fin n) r)
        (fun P => ∀ k : ℝ, k₀ ≤ k →
          IsDisperser (fun x => decide (P.1 x = 1))
            {X : PMF (BitString n) | IsLocalSource d X ∧ k ≤ minEntropy X})
        (Classical.decPred _) Finset.univ) : ℝ) /
      (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) ≥ 99 / 100 := by
  classical
  intro k₀
  have hlog1 : 1 ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hsum_ge2 : 2 ≤ sumChoose d r := by
    have := sumChoose_ge_one_add (d := d) hr
    omega
  let M : ℝ := (n : ℝ) * ((sumChoose d r : ℝ) + (d : ℝ) * Real.logb 2 n + 1)
  have hM_ge8 : 8 ≤ M := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hs2 : (2 : ℝ) ≤ sumChoose d r := by exact_mod_cast hsum_ge2
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hdl : (1 : ℝ) ≤ (d : ℝ) * Real.logb 2 n := by nlinarith
    dsimp only [M]; nlinarith
  have hM_rpow : 1 ≤ M ^ ((1 : ℝ) / r) := Real.one_le_rpow (by linarith) (by positivity)
  let t₀ : ℝ := 16 * (r : ℝ) * M ^ ((1 : ℝ) / r)
  have ht₀_ge16 : 16 ≤ t₀ := by
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have h1 : 1 ≤ (r : ℝ) * M ^ ((1 : ℝ) / r) := one_le_mul_of_one_le_of_one_le hr1 hM_rpow
    dsimp only [t₀]; nlinarith
  let Good : Finset (lowDegree (ZMod 2) (Fin n) r) :=
    Finset.univ.filter fun P =>
      ∀ k : ℝ, k₀ ≤ k →
        IsDisperser (fun x => decide (P.1 x = 1))
          {X : PMF (BitString n) | IsLocalSource d X ∧ k ≤ minEntropy X}
  let Kset := Finset.Icc (Nat.ceil t₀) n
  let Sset (k' : ℕ) : Finset (Finset (Fin n)) := Finset.univ.filter fun S => #S = k'
  let LowData (S : Finset (Fin n)) :=
    (j : Fin n) → Σ T : {T : Finset S // #T ≤ min d #S},
      ({U : Finset (Fin (#T.1)) // #U ≤ r} → ZMod 2)
  let aOf (k' : ℕ) (S : Finset (Fin n)) (hSk : #S = k') (data : LowData S)
      (y : BitString k') (j : Fin n) : Bool :=
    let eS' : Fin k' ≃ S := (Equiv.cast (congrArg Fin hSk.symm)).trans (Finset.equivFin S).symm
    if hj : j ∈ S then y (eS'.symm ⟨j, hj⟩)
    else
      let T := (data j).1
      let eT : Fin (#T.1) ≃ T.1 := (Finset.equivFin T.1).symm
      decide ((∑ U : {U : Finset (Fin (#T.1)) // #U ≤ r},
        (data j).2 U • monomial (ZMod 2) U.1
          (fun u => y (eS'.symm (eT u).1))) = 1)
  let BadOf (k' : ℕ) (S : Finset (Fin n)) (hSk : #S = k') (data : LowData S) :
      Finset (lowDegree (ZMod 2) (Fin n) r) :=
    Finset.univ.filter fun P =>
      ∀ T : {T : Finset (Fin k') // #T ≤ k'}, 1 ≤ #T.1 → #T.1 ≤ r →
        ((monoEquiv k' k').symm ⟨P.1 ∘ aOf k' S hSk data, mem_lowDegree_fin _⟩) T = 0
  let BadUnion : Finset (lowDegree (ZMod 2) (Fin n) r) :=
    Kset.biUnion fun k' =>
      (Sset k').biUnion fun S =>
        if hSk : #S = k' then
          Finset.univ.biUnion fun data : LowData S => BadOf k' S hSk data
        else ∅
  have hcompl_sub : Finset.univ \ Good ⊆ BadUnion := by
    intro P hP
    have hnot : ¬∀ k : ℝ, k₀ ≤ k →
        IsDisperser (fun x => decide (P.1 x = 1))
          {X : PMF (BitString n) | IsLocalSource d X ∧ k ≤ minEntropy X} := by
      simpa [Good] using hP
    simp only [isDisperser_iff, Set.mem_ofPred_eq, not_forall, not_not] at hnot
    rcases hnot with ⟨k, hk_ge, X, ⟨hX_loc, hkX⟩, c_const, hc_val⟩
    have hX_le_n : minEntropy X ≤ n := by
      calc
        minEntropy X ≤ Real.logb 2 (Fintype.card (BitString n)) := minEntropy_le_logb_card X
        _ = n := by
            simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
              Nat.cast_ofNat, Real.logb_two_pow]
    have hk_le_n : k ≤ n := hkX.trans hX_le_n
    let k' : ℕ := Nat.floor (k / (2 * (d : ℝ) ^ 2))
    have hk'_le_n : k' ≤ n := by
      have hk'_le : (k' : ℝ) ≤ k / (2 * (d : ℝ) ^ 2) :=
        Nat.floor_le (div_nonneg (hk_ge.trans' (by positivity)) (by positivity))
      have hd2_ge1 : (1 : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        nlinarith
      have hdiv_le : k / (2 * (d : ℝ) ^ 2) ≤ k :=
        div_le_self (hk_ge.trans' (by positivity)) hd2_ge1
      have : (k' : ℝ) ≤ n := hk'_le.trans (hdiv_le.trans hk_le_n)
      exact_mod_cast this
    have hk'_ge_t₀ : t₀ ≤ k' := by
      have hd2_pos : (0 : ℝ) < 2 * (d : ℝ) ^ 2 := by positivity
      have hfl := Nat.sub_one_lt_floor (k / (2 * (d : ℝ) ^ 2))
      change _ < (k' : ℝ) at hfl
      have hdiv_ge : 2 * t₀ ≤ k / (2 * (d : ℝ) ^ 2) := by
        rw [le_div_iff₀ hd2_pos]
        dsimp only [t₀, k₀, M] at hk_ge ⊢
        linarith
      linarith
    have hk'K : k' ∈ Kset := Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hk'_ge_t₀, hk'_le_n⟩
    have hconv := lemma_4_5 hd hX_loc hkX
    rcases hconv with ⟨ι, _, μ, F, hF, rfl⟩
    obtain ⟨idx, hidx⟩ := μ.support_nonempty
    have hZ := hF idx hidx
    rcases hZ with ⟨S, p, g, hSk, hp, hgood, hbad, hZ_eq⟩
    have hSS : S ∈ Sset k' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSk⟩
    have hdelta : 1 - (2 : ℝ)⁻¹ ^ d < 1 := by
      have : (0 : ℝ) < (2 : ℝ)⁻¹ ^ d := by positivity
      linarith
    have hsupp_Z : ∀ y : S → Bool, g y ∈ (μ.bind F).support := fun y => by
      rw [PMF.mem_support_bind_iff]
      refine ⟨idx, hidx, ?_⟩
      rw [hZ_eq, PMF.mem_support_map_iff]
      exact ⟨y, biased_pmf_pi_support_full hdelta hp y, rfl⟩
    let eS' : Fin k' ≃ S := (Equiv.cast (congrArg Fin hSk.symm)).trans (Finset.equivFin S).symm
    let g' : BitString k' → BitString n := fun y => g (y ∘ eS'.symm)
    have hP_const : ∀ y : BitString k', P.1 (g' y) = if c_const then 1 else 0 := by
      intro y
      have hmem := hsupp_Z (y ∘ eS'.symm)
      have hdec := hc_val (g' y) hmem
      rcases zmod2_val_cases' (P.1 (g' y)) with hp0 | hp1
      · simp only [hp0] at hdec ⊢; cases c_const <;> simp_all
      · simp only [hp1] at hdec ⊢; cases c_const <;> simp_all
    have hdata_ex : ∀ j : Fin n,
        ∃ item : Σ T : {T : Finset S // #T ≤ min d #S},
          ({U : Finset (Fin (#T.1)) // #U ≤ r} → ZMod 2),
          j ∉ S →
            (fun y : BitString k' =>
              let eT : Fin (#item.1.1) ≃ item.1.1 := (Finset.equivFin item.1.1).symm
              bitVal (ZMod 2) (decide ((∑ U : {U : Finset (Fin (#item.1.1)) // #U ≤ r},
                item.2 U • monomial (ZMod 2) U.1
                  (fun u => y (eS'.symm (eT u).1))) = 1) ^^ g' y j)) ∈
              higherDegree (Fin k') r := by
      intro j
      by_cases hj : j ∈ S
      · exact ⟨Sigma.mk ⟨∅, by simp⟩ (fun _ => 0), fun h => absurd hj h⟩
      · obtain ⟨T, hTd, hdep⟩ := hbad j hj
        have hTm : #T ≤ min d #S :=
          le_min hTd ((Finset.card_le_univ T).trans_eq (Fintype.card_coe S))
        let eT : Fin (#T) ≃ T := (Finset.equivFin T).symm
        let ψ : BitString (#T) → ZMod 2 := fun z =>
          bitVal (ZMod 2) (g (fun s => if hs : s ∈ T then z (eT.symm ⟨s, hs⟩) else false) j)
        let coeff := (monoEquiv (#T) (#T)).symm ⟨ψ, mem_lowDegree_fin ψ⟩
        let lowPart : {U : Finset (Fin (#T)) // #U ≤ r} → ZMod 2 := fun U =>
          coeff ⟨U.1, (Finset.card_le_univ U.1).trans_eq (Fintype.card_fin _)⟩
        refine ⟨Sigma.mk ⟨T, hTm⟩ lowPart, fun _ => ?_⟩
        let emb : Fin (#T) → Fin k' := fun u => eS'.symm (eT u).1
        have hemb_inj : Function.Injective emb :=
          eS'.symm.injective.comp (Subtype.val_injective.comp eT.injective)
        have hcoeff_eval : ψ = ∑ U : {U : Finset (Fin (#T)) // #U ≤ #T},
            coeff U • monomial (ZMod 2) U.1 := by
          have hq : (⟨ψ, mem_lowDegree_fin ψ⟩ : lowDegree (ZMod 2) (Fin (#T)) (#T)) =
              monoEquiv (#T) (#T) coeff := ((monoEquiv (#T) (#T)).apply_symm_apply _).symm
          have hval := congrArg Subtype.val hq
          rw [monoEquiv_apply] at hval
          exact hval
        have hfun_eq : (fun y : BitString k' =>
              bitVal (ZMod 2) (decide ((∑ U : {U : Finset (Fin (#T)) // #U ≤ r},
                lowPart U • monomial (ZMod 2) U.1 (fun u => y (emb u))) = 1) ^^ g' y j)) =
            ∑ U ∈ Finset.univ.filter (fun U : {U : Finset (Fin (#T)) // #U ≤ #T} => r < #U.1),
              coeff U • monomial (ZMod 2) (U.1.image emb) := by
          funext y
          have hψ_eq : ψ (fun u => y (emb u)) = bitVal (ZMod 2) (g' y j) := by
            dsimp only [ψ, g', emb]
            congr 1
            refine hdep _ _ fun s hs => ?_
            simp only [hs, ↓reduceDIte, Function.comp_apply]
            have hes : (eT (eT.symm ⟨s, hs⟩)).1 = s :=
              congrArg Subtype.val (eT.apply_symm_apply ⟨s, hs⟩)
            rw [hes]
          have hlow : (∑ U : {U : Finset (Fin (#T)) // #U ≤ r},
                lowPart U • monomial (ZMod 2) U.1 (fun u => y (emb u))) =
              ∑ U ∈ Finset.univ.filter (fun U : {U : Finset (Fin (#T)) // #U ≤ #T} => #U.1 ≤ r),
                coeff U • monomial (ZMod 2) U.1 (fun u => y (emb u)) := by
            refine Finset.sum_nbij (fun U =>
                ⟨U.1, (Finset.card_le_univ U.1).trans_eq (Fintype.card_fin _)⟩)
              ?_ ?_ ?_ ?_
            · intro U _; simp [U.2]
            · intro U₁ _ U₂ _ h
              exact Subtype.ext (congrArg (fun x : {V : Finset (Fin (#T)) // #V ≤ #T} => x.1) h)
            · intro V hV
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hV
              exact ⟨⟨V.1, hV⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Subtype.ext rfl⟩
            · intro U _; rfl
          have hsum_split : (∑ U : {U : Finset (Fin (#T)) // #U ≤ #T},
                coeff U • monomial (ZMod 2) U.1 (fun u => y (emb u))) =
              (∑ U : {U : Finset (Fin (#T)) // #U ≤ r},
                lowPart U • monomial (ZMod 2) U.1 (fun u => y (emb u))) +
              (∑ U ∈ Finset.univ.filter (fun U : {U : Finset (Fin (#T)) // #U ≤ #T} => r < #U.1),
                coeff U • monomial (ZMod 2) U.1 (fun u => y (emb u))) := by
            have hnot : Finset.univ.filter
                  (fun U : {U : Finset (Fin (#T)) // #U ≤ #T} => ¬ #U.1 ≤ r) =
                Finset.univ.filter
                  (fun U : {U : Finset (Fin (#T)) // #U ≤ #T} => r < #U.1) := by
              ext U; simp [not_le]
            rw [hlow, ← hnot,
              (Finset.sum_filter_add_sum_filter_not Finset.univ
                (fun U : {U : Finset (Fin (#T)) // #U ≤ #T} => #U.1 ≤ r)
                (fun U => coeff U • monomial (ZMod 2) U.1 (fun u => y (emb u))))]
          have hxor : ∀ a b : Bool,
              bitVal (ZMod 2) (a ^^ b) = bitVal (ZMod 2) a + bitVal (ZMod 2) b := by
            intro a b; cases a <;> cases b <;> decide
          rw [hxor, zmod2_bitVal_decide, ← hψ_eq]
          have h1 := congrFun hcoeff_eval (fun u => y (emb u))
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
          have h1s := h1.trans hsum_split
          have h2 : (∑ U : {U : Finset (Fin (#T)) // #U ≤ r},
                lowPart U • monomial (ZMod 2) U.1 (fun u => y (emb u))) +
              (∑ U : {U : Finset (Fin (#T)) // #U ≤ r},
                lowPart U • monomial (ZMod 2) U.1 (fun u => y (emb u))) = 0 := by
            rw [← two_mul]; simp [show (2 : ZMod 2) = 0 from rfl]
          have hterm_eq : ∀ U : {U : Finset (Fin (#T)) // #U ≤ #T},
              monomial (ZMod 2) (U.1.image emb) y = monomial (ZMod 2) U.1 (fun u => y (emb u)) := by
            intro U
            simp only [monomial]
            exact Finset.prod_image fun u₁ _ u₂ _ h => hemb_inj h
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          calc
            (∑ U : {U : Finset (Fin (#T)) // #U ≤ r},
                lowPart U • monomial (ZMod 2) U.1 (fun u => y (emb u))) +
                ψ (fun u => y (emb u))
              = ((∑ U : {U : Finset (Fin (#T)) // #U ≤ r},
                    lowPart U • monomial (ZMod 2) U.1 (fun u => y (emb u))) +
                  (∑ U : {U : Finset (Fin (#T)) // #U ≤ r},
                    lowPart U • monomial (ZMod 2) U.1 (fun u => y (emb u)))) +
                (∑ U ∈ Finset.univ.filter (fun U : {U : Finset (Fin (#T)) // #U ≤ #T} => r < #U.1),
                  coeff U • monomial (ZMod 2) U.1 (fun u => y (emb u))) := by
                    rw [h1s]; ring
            _ = ∑ U ∈ Finset.univ.filter (fun U : {U : Finset (Fin (#T)) // #U ≤ #T} => r < #U.1),
                  coeff U * monomial (ZMod 2) (U.1.image emb) y := by
                    rw [h2, zero_add]
                    refine Finset.sum_congr rfl fun U _ => ?_
                    rw [smul_eq_mul, hterm_eq]
        rw [hfun_eq]
        refine Submodule.sum_mem _ fun U hU => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        have hUr : r < #U.1 := (Finset.mem_filter.mp hU).2
        refine ⟨U.1.image emb, ?_, rfl⟩
        simp only [Set.mem_ofPred_eq, Finset.card_image_of_injective _ hemb_inj]
        exact hUr
    choose data hdata_hi using hdata_ex
    let a := aOf k' S hSk data
    let b : BitString k' → BitString n := fun y j => a y j ^^ g' y j
    have ha_add_b : ∀ y : BitString k', a y + b y = g' y := fun y => funext fun j => by
      simp only [b, Pi.add_apply, Bool.add_eq_xor]
      cases a y j <;> cases g' y j <;> decide
    have hb_hi : ∀ j : Fin n, (fun y => bitVal (ZMod 2) (b y j)) ∈ higherDegree (Fin k') r := by
      intro j
      by_cases hj : j ∈ S
      · have h0 : (fun y : BitString k' => bitVal (ZMod 2) (b y j)) = 0 := funext fun y => by
          have ha_j : a y j = y (eS'.symm ⟨j, hj⟩) := by simp [a, aOf, hj, eS']
          have hg_j : g' y j = y (eS'.symm ⟨j, hj⟩) := by
            simp only [g', hgood (y ∘ eS'.symm) ⟨j, hj⟩, Function.comp_apply]
          simp [b, ha_j, hg_j, bitVal]
        rw [h0]
        exact (higherDegree (Fin k') r).zero_mem
      · simpa [b, a, aOf, hj, eS'] using hdata_hi j hj
    obtain ⟨f, _, hf_eq⟩ := exists_mvPolynomial_of_mem_lowDegree P.2
    obtain ⟨h, hh_hi, hh_eq⟩ := polynomialDecomposition_section_2_1_2 f a b hb_hi
    have hPa_eq : P.1 ∘ a =
        (fun _ => if c_const then (1 : ZMod 2) else 0) - h := funext fun y => by
      have hy := hh_eq y
      rw [ha_add_b y, hf_eq] at hy
      have hPc := hP_const y
      calc
        P.1 (a y) = P.1 (g' y) - h y := eq_sub_of_add_eq hy.symm
        _ = (if c_const then (1 : ZMod 2) else 0) - h y := by rw [hPc]
    have hP_bad : P ∈ BadOf k' S hSk data := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun T hT1 _ => ?_⟩
      have hsub : (⟨P.1 ∘ a, mem_lowDegree_fin _⟩ : lowDegree (ZMod 2) (Fin k') k') =
          ⟨(fun _ => if c_const then (1 : ZMod 2) else 0), mem_lowDegree_fin _⟩ -
            ⟨h, mem_lowDegree_fin h⟩ := Subtype.ext hPa_eq
      rw [hsub, map_sub, Pi.sub_apply]
      have hc0 : ((monoEquiv k' k').symm
          ⟨(fun _ => if c_const then (1 : ZMod 2) else 0), mem_lowDegree_fin _⟩) T = 0 := by
        let cz : ZMod 2 := if c_const then 1 else 0
        have hconst : (⟨(fun _ => cz), mem_lowDegree_fin _⟩ : lowDegree (ZMod 2) (Fin k') k') =
            cz • ⟨monomial (ZMod 2) ∅, mem_lowDegree_fin _⟩ := Subtype.ext (funext fun y => by
          cases c_const <;> simp [cz])
        rw [hconst, map_smul, Pi.smul_apply, monoEquiv_basis_eval ∅ (Nat.zero_le k')]
        have hne : T ≠ ⟨∅, Nat.zero_le k'⟩ := fun he =>
          (Finset.card_pos.mp hT1).ne_empty (congrArg Subtype.val he)
        rw [Pi.single_eq_of_ne hne, smul_zero]
      have hh0 : ((monoEquiv k' k').symm ⟨h, mem_lowDegree_fin h⟩) T = 0 :=
        higherDegree_monoEquiv_symm_eq_zero hh_hi (by omega)
      rw [hc0, hh0, sub_zero]
    refine Finset.mem_biUnion.mpr ⟨k', hk'K, Finset.mem_biUnion.mpr ⟨S, hSS, ?_⟩⟩
    simp only [show #S = k' from hSk, ↓reduceDIte]
    exact Finset.mem_biUnion.mpr ⟨data, Finset.mem_univ _, hP_bad⟩
  have hprob_bad_each : ∀ k' ∈ Kset, ∀ S (hSk : #S = k') (data : LowData S),
      ((BadOf k' S hSk data).card : ℝ) /
        (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) ≤
        (2 : ℝ) ^ (1 - (sumChoose k' r : ℝ)) := by
    intro k' _ S hSk data
    let eS' : Fin k' ≃ S := (Equiv.cast (congrArg Fin hSk.symm)).trans (Finset.equivFin S).symm
    let emb : Fin k' ↪ Fin n := eS'.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
    let M_n := {T : Finset (Fin n) // #T ≤ r}
    let M_k := {T : Finset (Fin k') // #T ≤ r}
    let mapT (T : M_k) : M_n := ⟨T.1.map emb, by simpa [Finset.card_map] using T.2⟩
    have hmapT_inj : Function.Injective mapT := fun T₁ T₂ h =>
      Subtype.ext (Finset.map_injective emb (congrArg Subtype.val h))
    let inS : Finset M_n := Finset.univ.image mapT
    let Rest := {T : M_n // T ∉ inS}
    let U_rest := Rest → ZMod 2
    let eqv_sum : (Rest ⊕ M_k) ≃ M_n := by
      refine Equiv.ofBijective (Sum.elim Subtype.val mapT) ⟨?_, ?_⟩
      · rintro (⟨T₁, h1⟩ | T₁) (⟨T₂, h2⟩ | T₂) h
        · exact congrArg Sum.inl (Subtype.ext h)
        · exact absurd (Finset.mem_image.mpr ⟨T₂, Finset.mem_univ _, h.symm⟩) h1
        · exact absurd (Finset.mem_image.mpr ⟨T₁, Finset.mem_univ _, h⟩) h2
        · exact congrArg Sum.inr (hmapT_inj h)
      · intro T
        by_cases hT : T ∈ inS
        · obtain ⟨T₁, _, hT1⟩ := Finset.mem_image.mp hT
          exact ⟨Sum.inr T₁, hT1⟩
        · exact ⟨Sum.inl ⟨T, hT⟩, rfl⟩
    let polyRest (u : U_rest) : BitString n → ZMod 2 :=
      ∑ T : Rest, u T • monomial (ZMod 2) T.1.1
    let polyInS (Q : lowDegree (ZMod 2) (Fin k') r) : BitString n → ZMod 2 :=
      ∑ T : M_k, ((monoEquiv r k').symm Q) T • monomial (ZMod 2) (mapT T).1
    let e1 : U_rest × lowDegree (ZMod 2) (Fin k') r ≃ (Rest ⊕ M_k → ZMod 2) :=
      { toFun := fun p => Sum.elim p.1 ((monoEquiv r k').symm p.2)
        invFun := fun f => (fun T => f (Sum.inl T), monoEquiv r k' (fun T => f (Sum.inr T)))
        left_inv := fun ⟨u, Q⟩ => Prod.ext rfl (by simp)
        right_inv := fun f => funext fun s => by cases s <;> simp }
    let e2 : (Rest ⊕ M_k → ZMod 2) ≃ (M_n → ZMod 2) :=
      Equiv.piCongrLeft' (fun _ => ZMod 2) eqv_sum
    let eqv : U_rest × lowDegree (ZMod 2) (Fin k') r ≃ lowDegree (ZMod 2) (Fin n) r :=
      e1.trans (e2.trans (monoEquiv r n).toEquiv)
    have hdecomp (u : U_rest) (Q : lowDegree (ZMod 2) (Fin k') r) :
        (eqv (u, Q)).1 = polyRest u + polyInS Q := by
      change (monoEquiv r n (e2 (e1 (u, Q)))).1 = _
      rw [monoEquiv_apply]
      have hrew : ∑ T : M_n, e2 (e1 (u, Q)) T • monomial (ZMod 2) T.1 =
          ∑ s : Rest ⊕ M_k, e1 (u, Q) s • monomial (ZMod 2) (eqv_sum s).1 := by
        rw [← Fintype.sum_equiv eqv_sum]
        intro s; congr 1; simp [e2, Equiv.piCongrLeft']
      rw [hrew, Fintype.sum_sum_type]
      rfl
    have hpolyInS_eval (Q : lowDegree (ZMod 2) (Fin k') r) (y : BitString k') :
        polyInS Q (aOf k' S hSk data y) = Q.1 y := by
      have hQ : Q = monoEquiv r k' ((monoEquiv r k').symm Q) :=
        ((monoEquiv r k').apply_symm_apply Q).symm
      conv_rhs => rw [hQ, monoEquiv_apply]
      simp only [polyInS, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun T _ => ?_
      congr 1
      simp only [mapT, monomial, Finset.prod_map]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hjS : (emb j) ∈ S := (eS' j).2
      have ha_j : aOf k' S hSk data y (emb j) = y j := by
        have hemb : emb j = (eS' j).1 := rfl
        simp only [aOf, hjS, ↓reduceDIte]
        congr 1
        convert eS'.symm_apply_apply j
      rw [ha_j]
    have hcard_eq : Fintype.card (lowDegree (ZMod 2) (Fin n) r) =
        Fintype.card U_rest * 2 ^ sumChoose k' r := by
      have hQ_card : Fintype.card (lowDegree (ZMod 2) (Fin k') r) = 2 ^ sumChoose k' r := by
        rw [← Fintype.card_congr (monoEquiv r k').toEquiv, Fintype.card_fun, ZMod.card,
          sumChoose_eq_card_finset]
      rw [← Fintype.card_congr eqv, Fintype.card_prod, hQ_card]
    have hfiber_bad : ∀ u : U_rest,
        #(Finset.univ.filter fun Q : lowDegree (ZMod 2) (Fin k') r =>
          eqv (u, Q) ∈ BadOf k' S hSk data) ≤ 2 := by
      intro u
      let f₀ : {T : Finset (Fin k') // #T ≤ k'} → ZMod 2 :=
        (monoEquiv k' k').symm ⟨polyRest u ∘ aOf k' S hSk data, mem_lowDegree_fin _⟩
      let S_Q := Finset.univ.filter fun Q : lowDegree (ZMod 2) (Fin k') r =>
        eqv (u, Q) ∈ BadOf k' S hSk data
      have hinj : Set.InjOn
          (fun Q : lowDegree (ZMod 2) (Fin k') r => ((monoEquiv r k').symm Q) ⟨∅, Nat.zero_le r⟩)
          S_Q := by
        intro Q₁ hQ1 Q₂ hQ2 heq
        apply (monoEquiv r k').symm.injective
        funext T
        by_cases hT0 : T.1 = ∅
        · have hTeq : T = ⟨∅, Nat.zero_le r⟩ := Subtype.ext hT0
          dsimp only at heq
          rw [hTeq, heq]
        · have hT1 : 1 ≤ #T.1 := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
          have hTk : #T.1 ≤ k' := (Finset.card_le_univ T.1).trans_eq (Fintype.card_fin k')
          have hspec (Q : lowDegree (ZMod 2) (Fin k') r) (hQ : Q ∈ S_Q) :
              ((monoEquiv r k').symm Q) T = -f₀ ⟨T.1, hTk⟩ := by
            have hbadQ := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).2).2
                ⟨T.1, hTk⟩ hT1 T.2
            have hevalQ : (⟨(eqv (u, Q)).1 ∘ aOf k' S hSk data, mem_lowDegree_fin _⟩ :
                  lowDegree (ZMod 2) (Fin k') k') =
                ⟨polyRest u ∘ aOf k' S hSk data, mem_lowDegree_fin _⟩ +
                  ⟨Q.1, mem_lowDegree_fin Q.1⟩ := Subtype.ext (funext fun y => by
                change (eqv (u, Q)).1 (aOf k' S hSk data y) =
                  polyRest u (aOf k' S hSk data y) + Q.1 y
                rw [hdecomp, Pi.add_apply, hpolyInS_eval])
            rw [hevalQ, map_add, Pi.add_apply] at hbadQ
            have hQmono := monoEquiv_symm_lowDegree_eq Q (T := ⟨T.1, hTk⟩) T.2
            rw [← hQmono]
            exact eq_neg_of_add_eq_zero_right hbadQ
          exact (hspec Q₁ hQ1).trans (hspec Q₂ hQ2).symm
      calc
        S_Q.card = (S_Q.image fun Q => ((monoEquiv r k').symm Q) ⟨∅, Nat.zero_le r⟩).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (ZMod 2) := Finset.card_le_univ _
        _ = 2 := ZMod.card 2
    have hbad_card : (BadOf k' S hSk data).card ≤ Fintype.card U_rest * 2 := by
      have h1 : (BadOf k' S hSk data).card =
          #(Finset.univ.filter fun p : U_rest × lowDegree (ZMod 2) (Fin k') r =>
            eqv p ∈ BadOf k' S hSk data) := by
        refine Finset.card_nbij (fun P => eqv.symm P) ?_ ?_ ?_
        · intro P hP
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
          simpa using hP
        · intro a _ b _ h; exact eqv.symm.injective h
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨eqv p, Finset.mem_coe.mpr hp, eqv.symm_apply_apply p⟩
      have hbi : (Finset.univ.filter fun p : U_rest × lowDegree (ZMod 2) (Fin k') r =>
            eqv p ∈ BadOf k' S hSk data) =
          (Finset.univ : Finset U_rest).biUnion fun u =>
            (Finset.univ.filter fun Q : lowDegree (ZMod 2) (Fin k') r =>
              eqv (u, Q) ∈ BadOf k' S hSk data).map
              ⟨fun Q => (u, Q), fun _ _ h => (Prod.ext_iff.mp h).2⟩ := by
        ext ⟨u, Q⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
        exact ⟨fun hm => ⟨u, Q, hm, rfl⟩, fun ⟨u', Q', hm, heq⟩ => by
          rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩; exact hm⟩
      rw [h1, hbi, Finset.card_biUnion]
      · calc
          ∑ u : U_rest, #((Finset.univ.filter fun Q : lowDegree (ZMod 2) (Fin k') r =>
                eqv (u, Q) ∈ BadOf k' S hSk data).map _)
            = ∑ u : U_rest, #(Finset.univ.filter fun Q : lowDegree (ZMod 2) (Fin k') r =>
                eqv (u, Q) ∈ BadOf k' S hSk data) :=
                Finset.sum_congr rfl fun u _ => Finset.card_map _
          _ ≤ ∑ _u : U_rest, 2 := Finset.sum_le_sum fun u _ => hfiber_bad u
          _ = Fintype.card U_rest * 2 := by simp
      · intro u₁ _ u₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨u, Q⟩ h1 h2
        obtain ⟨_, _, h1e⟩ := Finset.mem_map.mp h1
        obtain ⟨_, _, h2e⟩ := Finset.mem_map.mp h2
        exact hne ((Prod.ext_iff.mp h1e).1.trans (Prod.ext_iff.mp h2e).1.symm)
    have hUrest_pos : (0 : ℝ) < (Fintype.card U_rest : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
    rw [hcard_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc
      ((BadOf k' S hSk data).card : ℝ) /
          ((Fintype.card U_rest : ℝ) * (2 : ℝ) ^ sumChoose k' r)
        ≤ ((Fintype.card U_rest : ℝ) * 2) /
            ((Fintype.card U_rest : ℝ) * (2 : ℝ) ^ sumChoose k' r) := by
          gcongr; exact_mod_cast hbad_card
      _ = 2 / (2 : ℝ) ^ sumChoose k' r :=
          mul_div_mul_left _ _ hUrest_pos.ne'
      _ = (2 : ℝ) ^ (1 - (sumChoose k' r : ℝ)) := by
          rw [← Real.rpow_natCast (2 : ℝ) (sumChoose k' r),
            Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  have hexp_bound : ∀ k' ∈ Kset,
      (2 : ℝ) ^ (1 - (sumChoose k' r : ℝ)) ≤ (2 : ℝ) ^ (1 - 16 * M) := by
    intro k' hk'
    have ht₀_le : t₀ ≤ k' := Nat.ceil_le.mp (Finset.mem_Icc.mp hk').1
    have hrk' : r ≤ k' := by
      have : (r : ℝ) ≤ k' := by
        have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
        nlinarith [ht₀_ge16, show 16 * (r : ℝ) ≤ t₀ by
          dsimp only [t₀]; nlinarith [mul_le_mul_of_nonneg_left hM_rpow (by positivity : (0 : ℝ) ≤
            16 * r)]]
      exact_mod_cast this
    have hbase : 16 * M ^ ((1 : ℝ) / r) ≤ (k' : ℝ) / (r : ℝ) := by
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
      rw [le_div_iff₀ hr_pos]
      dsimp only [t₀] at ht₀_le
      linarith
    have hpow : (16 * M ^ ((1 : ℝ) / r)) ^ r ≤ ((k' : ℝ) / (r : ℝ)) ^ r :=
      pow_le_pow_left₀ (by positivity) hbase r
    have hM_pow : (16 * M ^ ((1 : ℝ) / r)) ^ r = 16 ^ r * M := by
      rw [mul_pow, ← Real.rpow_natCast (M ^ ((1 : ℝ) / r)) r, ← Real.rpow_mul (by positivity)]
      have hmul : (1 : ℝ) / r * r = 1 := by
        have hr0 : (r : ℝ) ≠ 0 := by positivity
        field_simp [hr0]
      rw [hmul, Real.rpow_one]
    have h16 : (16 : ℝ) ≤ (16 : ℝ) ^ r := by
      exact_mod_cast Nat.le_self_pow (by omega : r ≠ 0) 16
    have hcomb : 16 * M ≤ (sumChoose k' r : ℝ) := by
      calc
        16 * M ≤ (16 : ℝ) ^ r * M := mul_le_mul_of_nonneg_right h16 (by positivity)
        _ = (16 * M ^ ((1 : ℝ) / r)) ^ r := hM_pow.symm
        _ ≤ ((k' : ℝ) / (r : ℝ)) ^ r := hpow
        _ ≤ (sumChoose k' r : ℝ) := div_pow_le_sumChoose hrk' hr
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hbad_prob : ((BadUnion.card : ℝ) /
      (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ)) ≤ 1 / 100 := by
    have hV_pos : (0 : ℝ) < (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
    have hcard_le : (BadUnion.card : ℝ) ≤
        ∑ k' ∈ Kset, ∑ S ∈ Sset k', ∑ data : LowData S,
          if hSk : #S = k' then ((BadOf k' S hSk data).card : ℝ) else 0 := by
      have hnat : BadUnion.card ≤
          ∑ k' ∈ Kset, ∑ S ∈ Sset k',
            if hSk : #S = k' then ∑ data : LowData S, (BadOf k' S hSk data).card else 0 := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k' _ => ?_)
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun S _ => ?_)
        split_ifs
        · exact Finset.card_biUnion_le
        · simp
      have hcast : ((BadUnion.card : ℕ) : ℝ) ≤
          ∑ k' ∈ Kset, ∑ S ∈ Sset k',
            if hSk : #S = k' then ∑ data : LowData S, ((BadOf k' S hSk data).card : ℝ) else 0 := by
        refine (Nat.cast_le (α := ℝ).mpr hnat).trans_eq ?_
        simp only [Nat.cast_sum, apply_dite ((↑) : ℕ → ℝ), Nat.cast_zero]
      refine hcast.trans_eq (Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun S _ => ?_)
      split_ifs with hSk
      · rfl
      · simp
    have hdata_card : ∀ S : Finset (Fin n),
        (Fintype.card (LowData S) : ℝ) ≤
          ((n : ℝ) + 1) ^ (d * n) * (2 : ℝ) ^ (n * sumChoose d r) := by
      intro S
      have hSn : #S ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
      have hpair : Fintype.card
          (Σ T : {T : Finset S // #T ≤ min d #S},
            ({U : Finset (Fin (#T.1)) // #U ≤ r} → ZMod 2)) ≤
          (n + 1) ^ d * 2 ^ sumChoose d r := by
        rw [Fintype.card_sigma]
        calc
          ∑ T : {T : Finset S // #T ≤ min d #S},
              Fintype.card ({U : Finset (Fin (#T.1)) // #U ≤ r} → ZMod 2)
            ≤ ∑ _T : {T : Finset S // #T ≤ min d #S}, 2 ^ sumChoose d r := by
                refine Finset.sum_le_sum fun T _ => ?_
                rw [Fintype.card_fun, ZMod.card]
                refine Nat.pow_le_pow_right (by omega) ?_
                exact card_subset_le_sumChoose
                  ((Fintype.card_fin (#T.1)).trans_le (T.2.trans (min_le_left _ _))) r
          _ = Fintype.card {T : Finset S // #T ≤ min d #S} * 2 ^ sumChoose d r := by
                simp
          _ ≤ (n + 1) ^ d * 2 ^ sumChoose d r := by
                refine Nat.mul_le_mul_right _ ?_
                calc
                  Fintype.card {T : Finset S // #T ≤ min d #S}
                    ≤ (Fintype.card S + 1) ^ min d #S := card_finset_card_le_le_pow (min d #S)
                  _ = (#S + 1) ^ min d #S := by rw [Fintype.card_coe]
                  _ ≤ (n + 1) ^ min d #S := Nat.pow_le_pow_left (by omega) _
                  _ ≤ (n + 1) ^ d := Nat.pow_le_pow_right (by omega) (min_le_left _ _)
      have hpow : Fintype.card (LowData S) ≤ ((n + 1) ^ d * 2 ^ sumChoose d r) ^ n := by
        rw [Fintype.card_pi]
        calc
          ∏ _j : Fin n, Fintype.card
              (Σ T : {T : Finset S // #T ≤ min d #S},
                ({U : Finset (Fin (#T.1)) // #U ≤ r} → ZMod 2))
            ≤ ∏ _j : Fin n, ((n + 1) ^ d * 2 ^ sumChoose d r) :=
                Finset.prod_le_prod fun _ _ => hpair
          _ = ((n + 1) ^ d * 2 ^ sumChoose d r) ^ n := by simp
      calc
        (Fintype.card (LowData S) : ℝ) ≤ (((n + 1) ^ d * 2 ^ sumChoose d r) ^ n : ℕ) := by
            exact_mod_cast hpow
        _ = ((n : ℝ) + 1) ^ (d * n) * (2 : ℝ) ^ (n * sumChoose d r) := by
            push_cast
            rw [mul_pow, ← pow_mul, ← pow_mul]
            ring_nf
    have hK_card : (Kset.card : ℝ) ≤ (2 : ℝ) ^ n := by
      have h1 : Kset.card ≤ n + 1 := by
        calc
          Kset.card ≤ (Finset.Icc 0 n).card :=
            Finset.card_le_card (Finset.Icc_subset_Icc_left (Nat.zero_le _))
          _ = n + 1 := by simp
      have h2 : ∀ m : ℕ, m + 1 ≤ 2 ^ m := fun m => by
        induction m with
        | zero => norm_num
        | succ m ih => rw [pow_succ']; omega
      exact_mod_cast h1.trans (h2 n)
    have hS_card : ∀ k' : ℕ, ((Sset k').card : ℝ) ≤ (2 : ℝ) ^ n := by
      intro k'
      have h1 : (Sset k').card ≤ Fintype.card (Finset (Fin n)) := Finset.card_le_univ _
      rw [Fintype.card_finset, Fintype.card_fin] at h1
      exact_mod_cast h1
    have hn1_le : ((n : ℝ) + 1) ≤ (2 : ℝ) ^ (1 + Real.logb 2 n) := by
      have hn_pos : (0 : ℝ) < n := by positivity
      have hn1_2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      calc
        (n : ℝ) + 1 ≤ 2 * (n : ℝ) := hn1_2n
        _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ Real.logb 2 n := by
            rw [Real.rpow_one, Real.rpow_logb (by norm_num) (by norm_num) hn_pos]
        _ = (2 : ℝ) ^ (1 + Real.logb 2 n) :=
            (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
    have hcount_pow : (2 : ℝ) ^ n * (2 : ℝ) ^ n *
        (((n : ℝ) + 1) ^ (d * n) * (2 : ℝ) ^ (n * sumChoose d r)) ≤
        (2 : ℝ) ^ (3 * M) := by
      have hdn_pow : ((n : ℝ) + 1) ^ (d * n) ≤ (2 : ℝ) ^ ((d * n : ℝ) * (1 + Real.logb 2 n)) := by
        calc
          ((n : ℝ) + 1) ^ (d * n) ≤ ((2 : ℝ) ^ (1 + Real.logb 2 n)) ^ (d * n) :=
              pow_le_pow_left₀ (by positivity) hn1_le _
          _ = (2 : ℝ) ^ ((1 + Real.logb 2 n) * ((d * n : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast _ (d * n), ← Real.rpow_mul (by norm_num)]
          _ = (2 : ℝ) ^ ((d * n : ℝ) * (1 + Real.logb 2 n)) := by push_cast; ring_nf
      calc
        (2 : ℝ) ^ n * (2 : ℝ) ^ n * (((n : ℝ) + 1) ^ (d * n) * (2 : ℝ) ^ (n * sumChoose d r))
          ≤ (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (n : ℝ) *
              ((2 : ℝ) ^ ((d * n : ℝ) * (1 + Real.logb 2 n)) *
                (2 : ℝ) ^ ((n * sumChoose d r : ℕ) : ℝ)) := by
              gcongr <;> norm_cast
        _ = (2 : ℝ) ^ ((n : ℝ) + (n : ℝ) + (d * n : ℝ) * (1 + Real.logb 2 n) +
              ((n * sumChoose d r : ℕ) : ℝ)) := by
              rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
                ← Real.rpow_add (by norm_num)]
              ring_nf
        _ ≤ (2 : ℝ) ^ (3 * M) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              push_cast
              have hd_sum : (d : ℝ) ≤ (sumChoose d r : ℝ) := by
                have := sumChoose_ge_one_add (d := d) hr
                exact_mod_cast (by omega : d ≤ sumChoose d r)
              have hs2 : (2 : ℝ) ≤ (sumChoose d r : ℝ) := by exact_mod_cast hsum_ge2
              have hdn_le : (d : ℝ) * (n : ℝ) ≤ (n : ℝ) * sumChoose d r := by nlinarith
              have hdl_nn : (0 : ℝ) ≤ (d : ℝ) * (n : ℝ) * Real.logb 2 n := by positivity
              dsimp only [M]
              ring_nf at hdn_le hdl_nn ⊢
              linarith
    calc
      (BadUnion.card : ℝ) / (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ)
        ≤ (∑ k' ∈ Kset, ∑ S ∈ Sset k', ∑ data : LowData S,
            if hSk : #S = k' then ((BadOf k' S hSk data).card : ℝ) else 0) /
            (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) :=
            div_le_div_of_nonneg_right hcard_le hV_pos.le
      _ = ∑ k' ∈ Kset, ∑ S ∈ Sset k', ∑ data : LowData S,
            if hSk : #S = k' then
              ((BadOf k' S hSk data).card : ℝ) /
                (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ)
            else 0 := by
            simp only [Finset.sum_div]
            refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun S _ =>
              Finset.sum_congr rfl fun data _ => ?_
            split_ifs <;> simp
      _ ≤ ∑ k' ∈ Kset, ∑ S ∈ Sset k', ∑ _data : LowData S, (2 : ℝ) ^ (1 - 16 * M) := by
            refine Finset.sum_le_sum fun k' hk' => Finset.sum_le_sum fun S _ =>
              Finset.sum_le_sum fun data _ => ?_
            split_ifs with hSk
            · exact (hprob_bad_each k' hk' S hSk data).trans (hexp_bound k' hk')
            · positivity
      _ = ∑ k' ∈ Kset, ∑ S ∈ Sset k', (Fintype.card (LowData S) : ℝ) * (2 : ℝ) ^ (1 - 16 * M) := by
            refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun S _ => ?_
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ k' ∈ Kset, ∑ _S ∈ Sset k',
            (((n : ℝ) + 1) ^ (d * n) * (2 : ℝ) ^ (n * sumChoose d r)) *
              (2 : ℝ) ^ (1 - 16 * M) := by
            refine Finset.sum_le_sum fun k' _ => Finset.sum_le_sum fun S _ => ?_
            exact mul_le_mul_of_nonneg_right (hdata_card S) (by positivity)
      _ = ∑ k' ∈ Kset, ((Sset k').card : ℝ) *
            ((((n : ℝ) + 1) ^ (d * n) * (2 : ℝ) ^ (n * sumChoose d r)) *
              (2 : ℝ) ^ (1 - 16 * M)) := by
            refine Finset.sum_congr rfl fun k' _ => ?_
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _k' ∈ Kset, (2 : ℝ) ^ n *
            ((((n : ℝ) + 1) ^ (d * n) * (2 : ℝ) ^ (n * sumChoose d r)) *
              (2 : ℝ) ^ (1 - 16 * M)) := by
            refine Finset.sum_le_sum fun k' _ => ?_
            exact mul_le_mul_of_nonneg_right (hS_card k') (by positivity)
      _ = (Kset.card : ℝ) * ((2 : ℝ) ^ n *
            ((((n : ℝ) + 1) ^ (d * n) * (2 : ℝ) ^ (n * sumChoose d r)) *
              (2 : ℝ) ^ (1 - 16 * M))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ n * (2 : ℝ) ^ n *
            (((n : ℝ) + 1) ^ (d * n) * (2 : ℝ) ^ (n * sumChoose d r))) *
            (2 : ℝ) ^ (1 - 16 * M) := by
            calc
              (Kset.card : ℝ) * ((2 : ℝ) ^ n *
                  ((((n : ℝ) + 1) ^ (d * n) * (2 : ℝ) ^ (n * sumChoose d r)) *
                    (2 : ℝ) ^ (1 - 16 * M)))
                ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ n *
                    ((((n : ℝ) + 1) ^ (d * n) * (2 : ℝ) ^ (n * sumChoose d r)) *
                      (2 : ℝ) ^ (1 - 16 * M))) :=
                    mul_le_mul_of_nonneg_right hK_card (by positivity)
              _ = _ := by ring
      _ ≤ (2 : ℝ) ^ (3 * M) * (2 : ℝ) ^ (1 - 16 * M) :=
            mul_le_mul_of_nonneg_right hcount_pow (by positivity)
      _ = (2 : ℝ) ^ (1 - 13 * M) := by
            rw [← Real.rpow_add (by norm_num)]
            congr 1; ring
      _ ≤ (2 : ℝ) ^ (-103 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ 1 / 100 := by
            have hpow : (2 : ℝ) ^ (-103 : ℝ) ≤ (2 : ℝ) ^ (-7 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            exact hpow.trans (by norm_num)
  have hgood_bad : (Good.card : ℝ) + (BadUnion.card : ℝ) ≥
      (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) := by
    have hNat : Fintype.card (lowDegree (ZMod 2) (Fin n) r) ≤ Good.card + BadUnion.card := by
      have h1 : Good.card + (Finset.univ \ Good).card =
          Fintype.card (lowDegree (ZMod 2) (Fin n) r) := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.subset_univ Good), Finset.card_univ]
      rw [← h1]
      exact Nat.add_le_add_left (Finset.card_le_card hcompl_sub) _
    exact_mod_cast hNat
  have hV_pos : (0 : ℝ) < (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hdiv : (Good.card : ℝ) / (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) +
      (BadUnion.card : ℝ) / (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) ≥ 1 := by
    rw [← add_div, ge_iff_le, le_div_iff₀ hV_pos, one_mul]
    exact hgood_bad
  change (Good.card : ℝ) / _ ≥ 99 / 100
  linarith

/-- **Remark 1.3 (Paper regime `∑_{i≤r} C(d,i) ≤ 2^r d log₂ n`)**:
Whenever `(sumChoose d r : ℝ) ≤ (2 : ℝ) ^ r * d * log₂ n` (which forces `2 ≤ n` for `d ≥ 1`), at
least `99/100` of degree-`≤ r` polynomials are dispersers for `d`-local sources with min-entropy
`k ≥ 256 d^2 r (d n log₂ n)^(1/r)`. -/
theorem remark_1_3 {n d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hregime : (sumChoose d r : ℝ) ≤ (2 : ℝ) ^ r * (d : ℝ) * Real.logb 2 n)
    [Fintype (lowDegree (ZMod 2) (Fin n) r)] :
    let k₀ : ℝ := 256 * (d : ℝ) ^ 2 * (r : ℝ) *
      ((d : ℝ) * n * Real.logb 2 n) ^ ((1 : ℝ) / r)
    (#(@Finset.filter (lowDegree (ZMod 2) (Fin n) r)
        (fun P => ∀ k : ℝ, k₀ ≤ k → IsDisperser (fun x => decide (P.1 x = 1))
          {X : PMF (BitString n) | IsLocalSource d X ∧ k ≤ minEntropy X})
        (Classical.decPred _) Finset.univ) : ℝ) /
      (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) ≥ 99 / 100 := by
  classical
  intro k₀
  have hn : 2 ≤ n := by
    by_contra hlt
    have hn1 : n ≤ 1 := by omega
    have hlog0 : Real.logb 2 n = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl <;> simp
    rw [hlog0, mul_zero] at hregime
    have hs2 : (2 : ℝ) ≤ sumChoose d r := by exact_mod_cast (by
      have := sumChoose_ge_one_add (d := d) hr; omega : 2 ≤ sumChoose d r)
    linarith
  have hlog1 : 1 ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hgen := remark_1_3_general (n := n) (d := d) (r := r) hn hd hr
  dsimp only at hgen
  have hV_pos : (0 : ℝ) < (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  refine le_trans hgen (div_le_div_of_nonneg_right ?_ hV_pos.le)
  refine Nat.cast_le.mpr (Finset.card_le_card fun P hP => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
  intro k hk
  refine hP k (le_trans ?_ hk)
  have hsum_le : (sumChoose d r : ℝ) + (d : ℝ) * Real.logb 2 n + 1 ≤
      (4 : ℝ) ^ r * ((d : ℝ) * Real.logb 2 n) := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hdl : 1 ≤ (d : ℝ) * Real.logb 2 n := by nlinarith
    have h4eq : (4 : ℝ) ^ r = ((2 : ℝ) ^ r) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h2r_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast Nat.le_self_pow (by omega : r ≠ 0) 2
    nlinarith
  have hM_le : (n : ℝ) * ((sumChoose d r : ℝ) + (d : ℝ) * Real.logb 2 n + 1) ≤
      (4 : ℝ) ^ r * ((d : ℝ) * n * Real.logb 2 n) := by
    calc
      (n : ℝ) * ((sumChoose d r : ℝ) + (d : ℝ) * Real.logb 2 n + 1)
        ≤ (n : ℝ) * ((4 : ℝ) ^ r * ((d : ℝ) * Real.logb 2 n)) :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg n)
      _ = (4 : ℝ) ^ r * ((d : ℝ) * n * Real.logb 2 n) := by ring
  have hrpow : ((n : ℝ) * ((sumChoose d r : ℝ) + (d : ℝ) * Real.logb 2 n + 1)) ^ ((1 : ℝ) / r) ≤
      4 * ((d : ℝ) * n * Real.logb 2 n) ^ ((1 : ℝ) / r) := by
    have h1 : ((n : ℝ) * ((sumChoose d r : ℝ) + (d : ℝ) * Real.logb 2 n + 1)) ^ ((1 : ℝ) / r) ≤
        ((4 : ℝ) ^ r * ((d : ℝ) * n * Real.logb 2 n)) ^ ((1 : ℝ) / r) :=
      Real.rpow_le_rpow (by positivity) hM_le (by positivity)
    refine h1.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (4 : ℝ) r,
      ← Real.rpow_mul (by norm_num)]
    have hr0 : (r : ℝ) ≠ 0 := by positivity
    rw [show (r : ℝ) * ((1 : ℝ) / r) = 1 by field_simp [hr0], Real.rpow_one]
  calc
    64 * (d : ℝ) ^ 2 * (r : ℝ) *
        ((n : ℝ) * ((sumChoose d r : ℝ) + (d : ℝ) * Real.logb 2 n + 1)) ^ ((1 : ℝ) / r)
      ≤ 64 * (d : ℝ) ^ 2 * (r : ℝ) * (4 * ((d : ℝ) * n * Real.logb 2 n) ^ ((1 : ℝ) / r)) := by
          gcongr
    _ = k₀ := by dsimp only [k₀]; ring

/-- **Remark 1.3 (Unconditional for `r = 1`)**: For all `2 ≤ n`, `1 ≤ d`, linear polynomials over
`𝔽₂` are dispersers for `d`-local sources with min-entropy `k ≥ 256 d^3 n log₂ n` with
probability `≥ 99/100`. -/
theorem remark_1_3_r_eq_one {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    [Fintype (lowDegree (ZMod 2) (Fin n) 1)] :
    let k₀ : ℝ := 256 * (d : ℝ) ^ 2 * (1 : ℕ) *
      ((d : ℝ) * n * Real.logb 2 n) ^ ((1 : ℝ) / (1 : ℕ))
    (#(@Finset.filter (lowDegree (ZMod 2) (Fin n) 1)
        (fun P => ∀ k : ℝ, k₀ ≤ k →
          IsDisperser (fun x => decide (P.1 x = 1))
            {X : PMF (BitString n) | IsLocalSource d X ∧ k ≤ minEntropy X})
        (Classical.decPred _) Finset.univ) : ℝ) /
      (Fintype.card (lowDegree (ZMod 2) (Fin n) 1) : ℝ) ≥ 99 / 100 := by
  classical
  refine remark_1_3 hd (le_refl 1) ?_
  have hlog1 : 1 ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hsum1 : sumChoose d ((1 : ℕ) : ℤ) = 1 + d := sumChoose_one d
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [hsum1]
  push_cast
  nlinarith

/-- **Remark 1.3 (Asymptotic form for fixed `d, r ≥ 1`)**: For any fixed `d, r ≥ 1`, there exists
`N₀` such that for all `n ≥ N₀`, at least `99/100` of degree-`≤ r` polynomials are dispersers for
`d`-local sources with min-entropy `k ≥ 256 d^2 r (d n log₂ n)^(1/r)`. -/
theorem remark_1_3_asymp {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ [Fintype (lowDegree (ZMod 2) (Fin n) r)],
      let k₀ : ℝ := 256 * (d : ℝ) ^ 2 * (r : ℝ) *
        ((d : ℝ) * n * Real.logb 2 n) ^ ((1 : ℝ) / r)
      (#(@Finset.filter (lowDegree (ZMod 2) (Fin n) r)
          (fun P => ∀ k : ℝ, k₀ ≤ k →
            IsDisperser (fun x => decide (P.1 x = 1))
              {X : PMF (BitString n) | IsLocalSource d X ∧ k ≤ minEntropy X})
          (Classical.decPred _) Finset.univ) : ℝ) /
        (Fintype.card (lowDegree (ZMod 2) (Fin n) r) : ℝ) ≥ 99 / 100 := by
  classical
  let m : ℕ := Nat.ceil ((sumChoose d r : ℝ) / ((2 : ℝ) ^ r * (d : ℝ)))
  refine ⟨max 2 (2 ^ m), fun n hn _ => remark_1_3 hd hr ?_⟩
  have hn_pow : (2 ^ m : ℝ) ≤ n := by exact_mod_cast (le_max_right 2 (2 ^ m)).trans hn
  have hlog : (m : ℝ) ≤ Real.logb 2 n := by
    rw [← Real.logb_two_pow m]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hn_pow
  have hm_ge : (sumChoose d r : ℝ) / ((2 : ℝ) ^ r * (d : ℝ)) ≤ m := Nat.le_ceil _
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ r * (d : ℝ) := by positivity
  calc
    (sumChoose d r : ℝ) ≤ m * ((2 : ℝ) ^ r * (d : ℝ)) := (div_le_iff₀ hden_pos).mp hm_ge
    _ ≤ Real.logb 2 n * ((2 : ℝ) ^ r * (d : ℝ)) :=
        mul_le_mul_of_nonneg_right hlog hden_pos.le
    _ = (2 : ℝ) ^ r * (d : ℝ) * Real.logb 2 n := by ring

end Papers.lipics_icalp_2022_10
