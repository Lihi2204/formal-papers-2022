module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kafshdar Goharshady, S. Hitarth,
   Fatemeh Mohammadi, Harshit J Motwani, "Template-based Program Synthesis using Stellensätze",
   arXiv:2209.03602, https://arxiv.org/abs/2209.03602. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03602.HormanderInterval
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith
import TauCeti.FieldTheory.RealClosure.AbstractRolle
import TauCeti.FieldTheory.RealClosure.IVT

/-!
# Correctness of the 1D Hörmander Sign-Table Algorithm

This module completes the inductive proof (`isSignTableFor_computeSignTable`) that for every
Hörmander-closed symbolic polynomial system `sys` and every ring homomorphism `φ : A →+* R`
into a real closed field `R`, `computeSignTable` produces an exact sign table over `R`.
-/

namespace Papers.arxiv_2209_03602.Hormander

public section

open Polynomial

section SignTable

/-- On any open interval `I_j` between consecutive previous roots, the derivative of an active
degree-`k` polynomial has a constant nonzero sign recorded in `colsPrev`. -/
private theorem deriv_nz_on_interval {A R : Type*} [CommRing A]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {D : ℕ} {sys : ClosedSystem A} (hclosed : IsClosedAbove D 0 sys) (φ : A →+* R)
    {k : ℕ} (hk : 1 ≤ k)
    {rootsPrev : List R} {colsPrev : List (ℕ → SignType)}
    (hprev : IsSignTableFor sys.toMeta (fun i ↦ evalPoly1 φ (sys.polys.getD i [])) (k - 1)
      rootsPrev colsPrev)
    {j : ℕ} (hj : j ≤ rootsPrev.length) {i : ℕ} (hi : i < sys.polys.length)
    (hli : (sys.polys.getD i []).length = k + 1)
    (hlc : SignType.sign (φ ((sys.polys.getD i []).getLastD 0)) ≠ 0) :
    colsPrev.getD (2 * j) (fun _ ↦ 0) (sys.derivIdx i) ≠ 0 ∧
    ∀ x : R, InOpenInterval rootsPrev j x →
      SignType.sign ((evalPoly1 φ (sys.polys.getD i [])).derivative.eval x) =
        colsPrev.getD (2 * j) (fun _ ↦ 0) (sys.derivIdx i) := by
  set P : ℕ → Polynomial R := fun t ↦ evalPoly1 φ (sys.polys.getD t [])
  have hlast : φ ((sys.polys.getD i []).getLastD 0) ≠ 0 :=
    fun h0 ↦ hlc (by rw [h0, sign_zero])
  have hdeg : (P i).natDegree = k := by
    change (evalPoly1 φ (sys.polys.getD i [])).natDegree = k
    rw [natDegree_evalPoly1_of_last_ne_zero φ (sys.polys.getD i []) (by omega) hlast, hli]
    omega
  obtain ⟨hder_lt, hder_eq⟩ := hclosed.deriv_ok i hi (by omega)
  have hder_len : sys.toMeta.len (sys.derivIdx i) = k := by
    change (sys.polys.getD (sys.derivIdx i) []).length = k
    rw [hder_eq, derivPoly1_length, hli]; omega
  have hder_poly : P (sys.derivIdx i) = (P i).derivative := by
    change evalPoly1 φ (sys.polys.getD (sys.derivIdx i) []) = _
    rw [hder_eq, evalPoly1_derivPoly1]
  have hder_ne : (P i).derivative ≠ 0 := by
    intro hz
    have hc := congrArg (fun q : Polynomial R ↦ q.coeff (k - 1)) hz
    rw [Polynomial.coeff_derivative, coeff_zero] at hc
    have hkne : ((k : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hkc : (P i).coeff k ≠ 0 := by
      rw [← hdeg]
      exact Polynomial.leadingCoeff_ne_zero.2
        (evalPoly1_ne_zero_of_last_ne_zero φ _ (by omega) hlast)
    have hidx : k - 1 + 1 = k := by omega
    have hcast : ((k - 1 : ℕ) : R) + 1 = (k : R) := by exact_mod_cast hidx
    rw [hidx, hcast] at hc
    exact mul_ne_zero hkc hkne hc
  have hmatch : ∀ x : R, InOpenInterval rootsPrev j x →
      SignType.sign ((P i).derivative.eval x) =
        colsPrev.getD (2 * j) (fun _ ↦ 0) (sys.derivIdx i) := by
    intro x hx
    rw [← hder_poly]
    exact (hprev.on_interval j hj x hx (sys.derivIdx i) hder_lt (by omega)).symm
  obtain ⟨x₀, hx₀⟩ := exists_inOpenInterval rootsPrev hprev.sorted j hj
  refine ⟨?_, hmatch⟩
  rw [← hmatch x₀ hx₀]
  intro h0
  have hroot : (P (sys.derivIdx i)).eval x₀ = 0 := by
    rw [hder_poly]; exact sign_eq_zero_iff.1 h0
  have hx₀_mem : x₀ ∈ rootsPrev := (hprev.mem_roots x₀).2
    ⟨sys.derivIdx i, hder_lt, by omega, by rwa [hder_poly], hroot⟩
  obtain ⟨t, ht, hx₀_eq⟩ := List.getElem_of_mem hx₀_mem
  by_cases htj : t < j
  · have hle : t ≤ j - 1 := by omega
    have hgt : rootsPrev[j - 1]'(by omega) < x₀ := hx₀.1 (by omega) (by omega)
    rw [← hx₀_eq] at hgt
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact lt_irrefl _ hgt
    · exact lt_asymm hgt (List.pairwise_iff_getElem.1 hprev.sorted t (j - 1) ht (by omega) hlt)
  · have hlt : x₀ < rootsPrev[j]'(by omega) := hx₀.2 (by omega)
    rw [← hx₀_eq] at hlt
    rcases eq_or_lt_of_le (Nat.le_of_not_lt htj) with rfl | hgt
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt (List.pairwise_iff_getElem.1 hprev.sorted j t (by omega) ht hgt)

/-- Endpoint sign characterization at any Cauchy sentinel `M` bracketing `rootsPrev`. -/
private theorem endpoints_match_sentinel {A R : Type*} [CommRing A]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {D : ℕ} {sys : ClosedSystem A} (hclosed : IsClosedAbove D 0 sys) (φ : A →+* R)
    {k : ℕ} (hk : 1 ≤ k)
    {rootsPrev : List R} {colsPrev : List (ℕ → SignType)}
    (hprev : IsSignTableFor sys.toMeta (fun i ↦ evalPoly1 φ (sys.polys.getD i [])) (k - 1)
      rootsPrev colsPrev)
    {j : ℕ} (hj : j ≤ rootsPrev.length) {M : R} (hMpos : 0 < M)
    (hMroots : ∀ r ∈ rootsPrev, |r| < M)
    (hMcauchy : ∀ i < sys.polys.length, evalPoly1 φ (sys.polys.getD i []) ≠ 0 →
      ∀ x : R, M ≤ |x| →
        SignType.sign ((evalPoly1 φ (sys.polys.getD i [])).eval x) =
          SignType.sign ((evalPoly1 φ (sys.polys.getD i [])).leadingCoeff *
            x ^ (evalPoly1 φ (sys.polys.getD i [])).natDegree)) :
    let a : R := if h0 : j = 0 then -M else rootsPrev[j - 1]'(by omega)
    let b : R := if hlt : j < rootsPrev.length then rootsPrev[j]'hlt else M
    a < b ∧
    (∀ x ∈ Set.Ioo a b, InOpenInterval rootsPrev j x) ∧
    (∀ i < sys.polys.length, (sys.polys.getD i []).length = k + 1 →
      SignType.sign (φ ((sys.polys.getD i []).getLastD 0)) ≠ 0 →
      SignType.sign ((evalPoly1 φ (sys.polys.getD i [])).eval a) =
        leftEndSign sys.toMeta
          (fun t ↦ SignType.sign (φ ((sys.polys.getD t []).getLastD 0))) k colsPrev j i ∧
      SignType.sign ((evalPoly1 φ (sys.polys.getD i [])).eval b) =
        rightEndSign sys.toMeta
          (fun t ↦ SignType.sign (φ ((sys.polys.getD t []).getLastD 0))) k colsPrev j i) := by
  dsimp only
  set P : ℕ → Polynomial R := fun t ↦ evalPoly1 φ (sys.polys.getD t [])
  set lcSign : ℕ → SignType := fun t ↦ SignType.sign (φ ((sys.polys.getD t []).getLastD 0))
  set a : R := if h0 : j = 0 then -M else rootsPrev[j - 1]'(by omega)
  set b : R := if hlt : j < rootsPrev.length then rootsPrev[j]'hlt else M
  have hab : a < b := by
    dsimp only [a, b]
    split_ifs with h0 hlt hlt
    · have := (abs_lt.1 (hMroots _ (List.getElem_mem hlt))).1; linarith
    · linarith
    · exact List.pairwise_iff_getElem.1 hprev.sorted (j - 1) j (by omega) hlt (by omega)
    · have := (abs_lt.1 (hMroots _ (List.getElem_mem (by omega : j - 1 < rootsPrev.length)))).2
      linarith
  refine ⟨hab, ?_, ?_⟩
  · intro x hx
    refine ⟨fun h0 hlt' ↦ ?_, fun hlt ↦ ?_⟩
    · have hne : j ≠ 0 := by omega
      have h1 := hx.1; simp only [a, hne, ↓reduceDIte] at h1; exact h1
    · have h2 := hx.2; simp only [b, hlt, ↓reduceDIte] at h2; exact h2
  · intro i hi hli hlc
    have hlast : φ ((sys.polys.getD i []).getLastD 0) ≠ 0 :=
      fun h0 ↦ hlc (by rw [h0, sign_zero])
    have hpne : P i ≠ 0 := evalPoly1_ne_zero_of_last_ne_zero φ _ (by omega) hlast
    have hdeg : (P i).natDegree = k := by
      change (evalPoly1 φ (sys.polys.getD i [])).natDegree = k
      rw [natDegree_evalPoly1_of_last_ne_zero φ _ (by omega) hlast, hli]; omega
    have hlead : (P i).leadingCoeff = φ ((sys.polys.getD i []).getLastD 0) :=
      leadingCoeff_evalPoly1_of_last_ne_zero φ _ (by omega) hlast
    constructor
    · rw [leftEndSign_apply]
      by_cases h0 : j = 0
      · simp only [a, h0, ↓reduceDIte, beq_self_eq_true, ↓reduceIte]
        have hsign_negM : SignType.sign ((P i).eval (-M)) =
            negInfSign (P i).natDegree (SignType.sign (P i).leadingCoeff) := by
          have h1 := hMcauchy i hi hpne (-M) (by rw [abs_neg, abs_of_pos hMpos])
          rw [h1, sign_mul, negInfSign_apply, mul_comm]
          congr 1
          rcases Nat.even_or_odd (P i).natDegree with ⟨t, ht⟩ | ⟨t, ht⟩
          · have hmod : (P i).natDegree % 2 = 0 := by omega
            rw [show ((P i).natDegree % 2 == 0) = true by simp [hmod], ite_eq_left rfl]
            have hpow : 0 < (-M) ^ (P i).natDegree := by
              rw [ht, ← two_mul, pow_mul]; exact pow_pos (sq_pos_of_neg (by linarith)) t
            exact sign_pos hpow
          · have hmod : (P i).natDegree % 2 = 1 := by omega
            rw [show ((P i).natDegree % 2 == 0) = false by simp [hmod],
              ite_eq_right Bool.false_ne_true]
            have hpow : (-M) ^ (P i).natDegree < 0 := by
              rw [ht, pow_succ, pow_mul]
              have hsq : 0 < ((-M) ^ 2) ^ t := pow_pos (sq_pos_of_neg (by linarith)) t
              nlinarith
            exact sign_neg hpow
        rw [hsign_negM, hdeg, hlead]
      · simp only [a, h0, ↓reduceDIte, show (j == 0) = false by simp [h0], Bool.false_eq_true,
          ↓reduceIte]
        have hj1 : j - 1 < rootsPrev.length := by omega
        have hidx : 2 * (j - 1) + 1 = 2 * j - 1 := by omega
        rw [← hidx]
        exact (evalAtRootCol_eq hclosed φ hk
          (fun q hq hql ↦ hprev.at_root (j - 1) hj1 q hq (by
            change (sys.polys.getD q []).length ≤ k - 1 + 1; omega))
          (by
            obtain ⟨i₀, hi₀, hlen₀, hne₀, hr₀⟩ :=
              (hprev.mem_roots rootsPrev[j - 1]).1 (List.getElem_mem hj1)
            change (sys.polys.getD i₀ []).length ≤ k - 1 + 1 at hlen₀
            exact ⟨i₀, hi₀, by omega, hne₀, hr₀⟩)
          hi hli).symm
    · rw [rightEndSign_apply]
      by_cases hlt : j < rootsPrev.length
      · have hcl : 2 * j + 1 < colsPrev.length := by rw [hprev.cols_len]; omega
        simp only [b, hlt, ↓reduceDIte, ite_eq_left hcl]
        exact (evalAtRootCol_eq hclosed φ hk
          (fun q hq hql ↦ hprev.at_root j hlt q hq (by
            change (sys.polys.getD q []).length ≤ k - 1 + 1; omega))
          (by
            obtain ⟨i₀, hi₀, hlen₀, hne₀, hr₀⟩ :=
              (hprev.mem_roots rootsPrev[j]).1 (List.getElem_mem hlt)
            change (sys.polys.getD i₀ []).length ≤ k - 1 + 1 at hlen₀
            exact ⟨i₀, hi₀, by omega, hne₀, hr₀⟩)
          hi hli).symm
      · have hcl : ¬ 2 * j + 1 < colsPrev.length := by rw [hprev.cols_len]; omega
        simp only [b, hlt, ↓reduceDIte, ite_eq_right hcl]
        have h1 := hMcauchy i hi hpne M (by rw [abs_of_pos hMpos])
        rw [h1, sign_mul, sign_pos (pow_pos hMpos _), mul_one, hlead]

/-- Local correctness of `splitIntervalCols` on a single open interval `I_j`. -/
private theorem isSignTableFor_splitInterval {A R : Type*} [CommRing A]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {D : ℕ} {sys : ClosedSystem A} (hclosed : IsClosedAbove D 0 sys) (φ : A →+* R)
    {k : ℕ} (hk : 1 ≤ k)
    {rootsPrev : List R} {colsPrev : List (ℕ → SignType)}
    (hprev : IsSignTableFor sys.toMeta (fun i ↦ evalPoly1 φ (sys.polys.getD i [])) (k - 1)
      rootsPrev colsPrev)
    {j : ℕ} (hj : j ≤ rootsPrev.length) :
    let m := sys.toMeta
    let P : ℕ → Polynomial R := fun t ↦ evalPoly1 φ (sys.polys.getD t [])
    let lcSign : ℕ → SignType := fun t ↦ SignType.sign (φ ((sys.polys.getD t []).getLastD 0))
    ∃ newRoots : List R,
      newRoots.Pairwise (· < ·) ∧
      (∀ r ∈ newRoots, InOpenInterval rootsPrev j r) ∧
      (∀ r : R, InOpenInterval rootsPrev j r →
        (r ∈ newRoots ↔ ∃ i < m.size, m.len i ≤ k + 1 ∧ P i ≠ 0 ∧ (P i).eval r = 0)) ∧
      (splitIntervalCols m lcSign k colsPrev j).length = 2 * newRoots.length + 1 ∧
      (∀ v (hv : v < newRoots.length), ∀ i < m.size, m.len i ≤ k + 1 →
        (splitIntervalCols m lcSign k colsPrev j).getD (2 * v + 1) (fun _ ↦ 0) i =
          SignType.sign ((P i).eval newRoots[v])) ∧
      (∀ v ≤ newRoots.length, ∀ x : R,
        InOpenInterval rootsPrev j x → InOpenInterval newRoots v x →
        ∀ i < m.size, m.len i ≤ k + 1 →
          (splitIntervalCols m lcSign k colsPrev j).getD (2 * v) (fun _ ↦ 0) i =
            SignType.sign ((P i).eval x)) := by
  dsimp only
  set m := sys.toMeta
  set P : ℕ → Polynomial R := fun t ↦ evalPoly1 φ (sys.polys.getD t [])
  set lcSign : ℕ → SignType := fun t ↦ SignType.sign (φ ((sys.polys.getD t []).getLastD 0))
  set colI := colsPrev.getD (2 * j) (fun _ ↦ 0)
  set active := (List.range m.size).filter fun i ↦
    (m.len i == k + 1) && (lcSign i != 0) && hasRootInInterval m lcSign k colsPrev j i
  set classes := groupByOrder (rootLtInInterval m colI) active
  obtain ⟨M₀, hM₀pos, _, hM₀roots, hM₀cauchy⟩ :=
    exists_uniform_sentinel m.size P rootsPrev 1
  obtain ⟨hab₀, hint₀, hend₀⟩ := endpoints_match_sentinel hclosed φ hk hprev hj hM₀pos hM₀roots
    hM₀cauchy
  -- For each active degree-`k` polynomial `i`, extract its unique root `rootOf i` in `I_j`
  -- together with its left/right sign laws on all of `I_j`.
  have hactive_root : ∀ i : ℕ, ∃ ξ : R,
      i ∈ active → InOpenInterval rootsPrev j ξ ∧ (P i).eval ξ = 0 ∧
        (∀ x : R, InOpenInterval rootsPrev j x → x < ξ →
          SignType.sign ((P i).eval x) = leftEndSign m lcSign k colsPrev j i ∧
          SignType.sign ((P i).eval x) = -colI (m.derivIdx i)) ∧
        (∀ x : R, InOpenInterval rootsPrev j x → ξ < x →
          SignType.sign ((P i).eval x) = rightEndSign m lcSign k colsPrev j i ∧
          SignType.sign ((P i).eval x) = colI (m.derivIdx i)) := by
    intro i
    by_cases hi_act : i ∈ active
    · simp only [active, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq,
        bne_iff_ne, hasRootInInterval_eq_true_iff] at hi_act
      obtain ⟨hi, ⟨⟨hli, hlc⟩, hopp⟩⟩ := hi_act
      have hli' : (sys.polys.getD i []).length = k + 1 := hli
      obtain ⟨hsd_ne, hderiv⟩ := deriv_nz_on_interval hclosed φ hk hprev hj hi hli' hlc
      obtain ⟨hL₀, hR₀⟩ := hend₀ i hi hli' hlc
      have hana₀ := (mono_interval_analysis (P i) hab₀ hsd_ne
        (fun x hx ↦ hderiv x (hint₀ x hx))).1 (by rw [hL₀, hR₀]; exact hopp)
      obtain ⟨ξ, ⟨hξ_oo, hξ_root, _, _, _, _⟩, _⟩ := hana₀
      -- Helper: for ANY `x ∈ I_j`, bracket `{ξ, x}` inside `(aM, bM)` and apply monotonicity.
      have hbracket : ∀ x : R, InOpenInterval rootsPrev j x →
          (x < ξ → SignType.sign ((P i).eval x) = leftEndSign m lcSign k colsPrev j i ∧
            SignType.sign ((P i).eval x) = -colI (m.derivIdx i)) ∧
          (ξ < x → SignType.sign ((P i).eval x) = rightEndSign m lcSign k colsPrev j i ∧
            SignType.sign ((P i).eval x) = colI (m.derivIdx i)) := by
        intro x hx
        obtain ⟨M, hMpos, hMM₀, hMroots, hMcauchy⟩ :=
          exists_uniform_sentinel m.size P rootsPrev (max M₀ (|x| + 1))
        obtain ⟨habM, hintM, hendM⟩ :=
          endpoints_match_sentinel hclosed φ hk hprev hj hMpos hMroots hMcauchy
        obtain ⟨hLM, hRM⟩ := hendM i hi hli' hlc
        have hanaM := (mono_interval_analysis (P i) habM hsd_ne
          (fun y hy ↦ hderiv y (hintM y hy))).1 (by rw [hLM, hRM]; exact hopp)
        obtain ⟨ξM, ⟨_, _, hltL, hgtR, hsdL, hsdR⟩, _⟩ := hanaM
        have hMge : M₀ < M := lt_of_le_of_lt (le_max_left _ _) hMM₀
        have hMx : |x| < M := by
          have := lt_of_le_of_lt (le_max_right M₀ (|x| + 1)) hMM₀; linarith
        have hξ_inM : ξ ∈ Set.Ioo (if h0 : j = 0 then -M else rootsPrev[j - 1]'(by omega))
            (if hlt : j < rootsPrev.length then rootsPrev[j]'hlt else M) := by
          constructor
          · by_cases h0 : j = 0
            · simp only [h0, ↓reduceDIte]
              have h1 := hξ_oo.1; simp only [h0, ↓reduceDIte] at h1; linarith
            · simp only [h0, ↓reduceDIte]; exact (hint₀ ξ hξ_oo).1 (by omega) (by omega)
          · by_cases hlt : j < rootsPrev.length
            · simp only [hlt, ↓reduceDIte]; exact (hint₀ ξ hξ_oo).2 hlt
            · simp only [hlt, ↓reduceDIte]
              have h2 := hξ_oo.2; simp only [hlt, ↓reduceDIte] at h2; linarith
        have hx_inM : x ∈ Set.Ioo (if h0 : j = 0 then -M else rootsPrev[j - 1]'(by omega))
            (if hlt : j < rootsPrev.length then rootsPrev[j]'hlt else M) := by
          constructor
          · by_cases h0 : j = 0
            · simp only [h0, ↓reduceDIte]; linarith [(abs_lt.1 hMx).1]
            · simp only [h0, ↓reduceDIte]; exact hx.1 (by omega) (by omega)
          · by_cases hlt : j < rootsPrev.length
            · simp only [hlt, ↓reduceDIte]; exact hx.2 hlt
            · simp only [hlt, ↓reduceDIte]; linarith [(abs_lt.1 hMx).2]
        have hξM_eq : ξ = ξM := by
          rcases lt_trichotomy ξ ξM with h1 | h1 | h1
          · exfalso
            have := hltL ξ ⟨hξ_inM.1, h1⟩
            rw [hξ_root, sign_zero, hLM] at this
            rw [← this, zero_mul] at hopp; exact absurd hopp (by decide)
          · exact h1
          · exfalso
            have := hgtR ξ ⟨h1, hξ_inM.2⟩
            rw [hξ_root, sign_zero, hRM] at this
            rw [← this, mul_zero] at hopp; exact absurd hopp (by decide)
        rw [hξM_eq]
        exact ⟨fun hlt ↦ ⟨(hltL x ⟨hx_inM.1, hlt⟩).trans hLM, hsdL x hx_inM hlt⟩,
          fun hgt ↦ ⟨(hgtR x ⟨hgt, hx_inM.2⟩).trans hRM, hsdR x hx_inM hgt⟩⟩
      exact ⟨ξ, fun _ ↦ ⟨hint₀ ξ hξ_oo, hξ_root,
        fun x hx hlt ↦ (hbracket x hx).1 hlt, fun x hx hgt ↦ (hbracket x hx).2 hgt⟩⟩
    · exact ⟨0, fun h ↦ absurd h hi_act⟩
  choose rootOf hrootOf using hactive_root
  -- Prove `rootLtInInterval` agrees with `rootOf i₁ < rootOf i₂` on `active`.
  have hcmp : ∀ i₁ ∈ active, ∀ i₂ ∈ active,
      rootLtInInterval m colI i₁ i₂ = true ↔ rootOf i₁ < rootOf i₂ := by
    intro i₁ h1 i₂ h2
    have h1' := h1; have h2' := h2
    simp only [active, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq,
      bne_iff_ne] at h1' h2'
    obtain ⟨hi₁, ⟨hli₁, hlc₁⟩, _⟩ := h1'
    obtain ⟨hi₂, ⟨hli₂, hlc₂⟩, _⟩ := h2'
    have hli₁' : (sys.polys.getD i₁ []).length = k + 1 := hli₁
    have hli₂' : (sys.polys.getD i₂ []).length = k + 1 := hli₂
    obtain ⟨_, hξ₁_root, hlt₁, hgt₁⟩ := hrootOf i₁ h1
    obtain ⟨hξ₂_int, hξ₂_root, _, _⟩ := hrootOf i₂ h2
    obtain ⟨hsd₁_ne, _⟩ := deriv_nz_on_interval hclosed φ hk hprev hj hi₁ hli₁' hlc₁
    have hlast₂ : φ ((sys.polys.getD i₂ []).getLastD 0) ≠ 0 :=
      fun h0 ↦ hlc₂ (by change SignType.sign (φ ((sys.polys.getD i₂ []).getLastD 0)) = 0
                        rw [h0, sign_zero])
    obtain ⟨hpr_lt, hpr_eq⟩ := hclosed.prem_ok i₁ hi₁ i₂ hi₂ (by omega) (by omega)
    have hpr_len : m.len (sys.premIdx i₁ i₂) ≤ k := by
      change (sys.polys.getD (sys.premIdx i₁ i₂) []).length ≤ k
      rw [hpr_eq, premPoly1_length _ _ (by omega) (by omega)]; omega
    have hcol_prem : colI (m.premIdx i₁ i₂) = SignType.sign ((P i₁).eval (rootOf i₂)) := by
      change colsPrev.getD (2 * j) (fun _ ↦ 0) (sys.premIdx i₁ i₂) = _
      rw [hprev.on_interval j hj (rootOf i₂) hξ₂_int (sys.premIdx i₁ i₂) hpr_lt (by omega)]
      change SignType.sign ((evalPoly1 φ (sys.polys.getD (sys.premIdx i₁ i₂) [])).eval _) = _
      rw [hpr_eq]
      exact (sign_eval_eq_sign_eval_premPoly1 φ _ _ (by omega) (by omega) hlast₂ hξ₂_root).symm
    simp only [rootLtInInterval_eq_true_iff, hcol_prem]
    constructor
    · intro heq
      rcases lt_trichotomy (rootOf i₁) (rootOf i₂) with hlt | hEq | hgt
      · exact hlt
      · rw [← hEq, hξ₁_root, sign_zero] at heq
        exact absurd heq.symm hsd₁_ne
      · have hneg := (hlt₁ (rootOf i₂) hξ₂_int hgt).2
        rw [heq] at hneg
        cases hc : colI (m.derivIdx i₁) with
        | zero => exact absurd hc hsd₁_ne
        | pos => rw [hc] at hneg; exact absurd hneg (by decide)
        | neg => rw [hc] at hneg; exact absurd hneg (by decide)
    · intro hlt
      exact (hgt₁ (rootOf i₂) hξ₂_int hlt).2
  -- Apply `groupByOrder_spec` to `activeSub = active.pmap Subtype.mk (fun _ h ↦ h)`.
  let activeSub : List { i : ℕ // i ∈ active } := active.pmap Subtype.mk (fun _ h ↦ h)
  have hmap_sub : classes =
      (groupByOrder (fun a b : { i // i ∈ active } ↦ rootLtInInterval m colI a.1 b.1)
        activeSub).map (List.map Subtype.val) := by
    have haux : ∀ (l : List ℕ) (hl : ∀ x ∈ l, x ∈ active),
        groupByOrder (rootLtInInterval m colI) l =
          (groupByOrder (fun a b : { i // i ∈ active } ↦ rootLtInInterval m colI a.1 b.1)
            (l.pmap Subtype.mk hl)).map (List.map Subtype.val) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ih =>
        have ih' := ih (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))
        change insertClass (rootLtInInterval m colI) x (groupByOrder (rootLtInInterval m colI) xs) =
          (insertClass (fun a b : { i // i ∈ active } ↦ rootLtInInterval m colI a.1 b.1)
            ⟨x, hl x (List.mem_cons_self ..)⟩
            (groupByOrder (fun a b : { i // i ∈ active } ↦ rootLtInInterval m colI a.1 b.1)
              (xs.pmap Subtype.mk (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))))).map
            (List.map Subtype.val)
        rw [ih']
        generalize groupByOrder (fun a b : { i // i ∈ active } ↦
          rootLtInInterval m colI a.1 b.1) _ = cs
        induction cs with
        | nil => rfl
        | cons c cs ihc =>
          cases c with
          | nil => simpa using ihc
          | cons y ys =>
            simp only [List.map_cons, insertClass_cons_cons]
            split_ifs <;> simp [ihc]
    exact haux active (fun _ h ↦ h)
  obtain ⟨hneS, heqS, hsortS, hmemS⟩ :=
    groupByOrder_spec (fun a b : { i // i ∈ active } ↦ rootLtInInterval m colI a.1 b.1)
      (fun a ↦ rootOf a.1) (fun a b ↦ hcmp a.1 a.2 b.1 b.2) activeSub
  set classesSub :=
    groupByOrder (fun a b : { i // i ∈ active } ↦ rootLtInInterval m colI a.1 b.1) activeSub
  set newRoots : List R := classesSub.map (classVal (fun a ↦ rootOf a.1))
  have hlen_classes : classes.length = newRoots.length := by
    simp [hmap_sub, classesSub, newRoots]
  have hclass_val : ∀ v (hv : v < newRoots.length), ∀ i ∈ classes.getD v [],
      i ∈ active ∧ rootOf i = newRoots[v] := by
    intro v hv i hi
    have hv' : v < classesSub.length := by simpa [newRoots] using hv
    rw [getD_eq_getElem _ _ (by rw [hlen_classes]; exact hv)] at hi
    simp only [hmap_sub, classesSub, List.getElem_map, List.mem_map] at hi
    rcases hi with ⟨a, ha, rfl⟩
    refine ⟨a.2, ?_⟩
    have := heqS classesSub[v] (List.getElem_mem hv') a ha
    simpa [newRoots] using this
  have hfind_active : ∀ i ∈ active,
      ∃ hw : findClassIdx classes i < newRoots.length,
        rootOf i = newRoots[findClassIdx classes i]'hw := by
    intro i hi
    have hmem_c : ∃ c ∈ classes, i ∈ c := by
      have hsub : (⟨i, hi⟩ : { x // x ∈ active }) ∈ activeSub :=
        List.mem_pmap.2 ⟨i, hi, rfl⟩
      rcases (hmemS ⟨i, hi⟩).2 hsub with ⟨c, hc, hic⟩
      exact ⟨c.map Subtype.val, by rw [hmap_sub]; exact List.mem_map.2 ⟨c, hc, rfl⟩,
        List.mem_map.2 ⟨⟨i, hi⟩, hic, rfl⟩⟩
    obtain ⟨hlt, hin⟩ := findClassIdx_spec classes i hmem_c
    have hlt' : findClassIdx classes i < newRoots.length := by rwa [← hlen_classes]
    exact ⟨hlt', (hclass_val _ hlt' i hin).2⟩
  have hnonactive : ∀ i < m.size, m.len i = k + 1 → lcSign i ≠ 0 →
      hasRootInInterval m lcSign k colsPrev j i = false →
      ∀ x : R, InOpenInterval rootsPrev j x →
        (P i).eval x ≠ 0 ∧
        SignType.sign ((P i).eval x) = constIntervalSign m lcSign k colsPrev colI j i := by
    intro i hi hli hlc hno x hx
    have hli' : (sys.polys.getD i []).length = k + 1 := hli
    obtain ⟨M, hMpos, hMM₀, hMroots, hMcauchy⟩ :=
      exists_uniform_sentinel m.size P rootsPrev (max M₀ (|x| + 1))
    obtain ⟨habM, hintM, hendM⟩ :=
      endpoints_match_sentinel hclosed φ hk hprev hj hMpos hMroots hMcauchy
    obtain ⟨hLM, hRM⟩ := hendM i hi hli' hlc
    obtain ⟨hsd_ne, hderiv⟩ := deriv_nz_on_interval hclosed φ hk hprev hj hi hli' hlc
    set aM : R := if h0 : j = 0 then -M else rootsPrev[j - 1]'(by omega)
    set bM : R := if hlt : j < rootsPrev.length then rootsPrev[j]'hlt else M
    have hnotopp : SignType.sign ((P i).eval aM) * SignType.sign ((P i).eval bM) ≠ -1 := by
      change SignType.sign ((evalPoly1 φ (sys.polys.getD i [])).eval aM) *
        SignType.sign ((evalPoly1 φ (sys.polys.getD i [])).eval bM) ≠ -1
      rw [hLM, hRM]
      intro hEq
      exact (hasRootInInterval_eq_false_iff m lcSign k colsPrev j i).1 hno hEq
    have hana := (mono_interval_analysis (P i) habM hsd_ne
      (fun y hy ↦ hderiv y (hintM y hy))).2 hnotopp
    have hMx : |x| < M := by have := lt_of_le_of_lt (le_max_right M₀ (|x| + 1)) hMM₀; linarith
    have hx_inM : x ∈ Set.Ioo (if h0 : j = 0 then -M else rootsPrev[j - 1]'(by omega))
        (if hlt : j < rootsPrev.length then rootsPrev[j]'hlt else M) := by
      constructor
      · by_cases h0 : j = 0
        · simp only [h0, ↓reduceDIte]; linarith [(abs_lt.1 hMx).1]
        · simp only [h0, ↓reduceDIte]; exact hx.1 (by omega) (by omega)
      · by_cases hlt : j < rootsPrev.length
        · simp only [hlt, ↓reduceDIte]; exact hx.2 hlt
        · simp only [hlt, ↓reduceDIte]; linarith [(abs_lt.1 hMx).2]
    refine ⟨hana.1 x hx_inM, ?_⟩
    rw [hana.2 x hx_inM, hLM, hRM]
    change (if leftEndSign m lcSign k colsPrev j i ≠ 0 then
        leftEndSign m lcSign k colsPrev j i
      else if rightEndSign m lcSign k colsPrev j i ≠ 0 then
        rightEndSign m lcSign k colsPrev j i
      else colI (m.derivIdx i)) = constIntervalSign m lcSign k colsPrev colI j i
    rw [constIntervalSign_apply]
    by_cases h1 : leftEndSign m lcSign k colsPrev j i = 0 <;>
      by_cases h2 : rightEndSign m lcSign k colsPrev j i = 0 <;>
      simp [h1, h2]
  refine ⟨newRoots, hsortS, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hr
    have hv' : v < classesSub.length := by simpa [newRoots] using hv
    have hc_ne := hneS classesSub[v] (List.getElem_mem hv')
    cases hcv : classesSub[v] with
    | nil => exact absurd hcv hc_ne
    | cons a as =>
      have hval : newRoots[v] = rootOf a.1 := by simp [newRoots, hcv]
      rw [hval]
      exact (hrootOf a.1 a.2).1
  · intro r hr_int
    constructor
    · intro hr_mem
      obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hr_mem
      have hv' : v < classesSub.length := by simpa [newRoots] using hv
      have hc_ne := hneS classesSub[v] (List.getElem_mem hv')
      cases hcv : classesSub[v] with
      | nil => exact absurd hcv hc_ne
      | cons a as =>
        have hval : newRoots[v] = rootOf a.1 := by simp [newRoots, hcv]
        rw [hval]
        have ha := a.2
        simp only [active, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq,
          bne_iff_ne] at ha
        obtain ⟨ha_lt, ⟨ha_len, ha_lc⟩, _⟩ := ha
        have ha_len' : (sys.polys.getD a.1 []).length = k + 1 := ha_len
        have hlast : φ ((sys.polys.getD a.1 []).getLastD 0) ≠ 0 :=
          fun h0 ↦ ha_lc (by change SignType.sign (φ ((sys.polys.getD a.1 []).getLastD 0)) = 0
                             rw [h0, sign_zero])
        exact ⟨a.1, ha_lt, by omega,
          evalPoly1_ne_zero_of_last_ne_zero φ _ (by omega) hlast, (hrootOf a.1 a.2).2.1⟩
    · rintro ⟨i, hi, hlen, hpne, hroot⟩
      have hr_not_prev : r ∉ rootsPrev := by
        intro hmem
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hmem
        by_cases htj : t < j
        · have hgt := hr_int.1 (by omega) (by omega)
          rcases eq_or_lt_of_le (show t ≤ j - 1 by omega) with rfl | hlt
          · exact lt_irrefl _ hgt
          · exact lt_asymm hgt
              (List.pairwise_iff_getElem.1 hprev.sorted t (j - 1) ht (by omega) hlt)
        · have hlt := hr_int.2 (by omega)
          rcases eq_or_lt_of_le (Nat.le_of_not_lt htj) with rfl | hgt
          · exact lt_irrefl _ hlt
          · exact lt_asymm hlt (List.pairwise_iff_getElem.1 hprev.sorted j t (by omega) ht hgt)
      have hli : m.len i = k + 1 := by
        by_contra hne_len
        exact hr_not_prev ((hprev.mem_roots r).2 ⟨i, hi, by omega, hpne, hroot⟩)
      have hli' : (sys.polys.getD i []).length = k + 1 := hli
      have hlc : lcSign i ≠ 0 := by
        intro hlc0
        have hlast0 : φ ((sys.polys.getD i []).getLastD 0) = 0 := sign_eq_zero_iff.1 hlc0
        obtain ⟨hd_lt, hd_eq⟩ := hclosed.drop_ok i hi (by omega)
        have hdrop_eval : P (sys.dropIdx i) = P i := by
          change evalPoly1 φ (sys.polys.getD (sys.dropIdx i) []) = _
          rw [hd_eq]; exact evalPoly1_dropLast_of_last_eq_zero φ _ (by omega) hlast0
        have hdrop_len : m.len (sys.dropIdx i) ≤ k := by
          change (sys.polys.getD (sys.dropIdx i) []).length ≤ k
          rw [hd_eq, List.length_dropLast, hli']; omega
        exact hr_not_prev ((hprev.mem_roots r).2
          ⟨sys.dropIdx i, hd_lt, by omega, by rwa [hdrop_eval], by rwa [hdrop_eval]⟩)
      have hhas : hasRootInInterval m lcSign k colsPrev j i = true := by
        by_contra hfalse
        have hbf : hasRootInInterval m lcSign k colsPrev j i = false :=
          Bool.eq_false_iff.2 hfalse
        exact (hnonactive i hi hli hlc hbf r hr_int).1 hroot
      have hi_act : i ∈ active := by
        simp only [active, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq,
          bne_iff_ne]
        exact ⟨hi, ⟨hli, hlc⟩, hhas⟩
      have hr_eq : r = rootOf i := by
        obtain ⟨_, _, hlt_i, hgt_i⟩ := hrootOf i hi_act
        obtain ⟨hsd_ne, _⟩ := deriv_nz_on_interval hclosed φ hk hprev hj hi hli' hlc
        rcases lt_trichotomy r (rootOf i) with hlt | hEq | hgt
        · have h1 := (hlt_i r hr_int hlt).2
          rw [hroot, sign_zero] at h1
          cases hs : colI (m.derivIdx i) with
          | zero => exact absurd hs hsd_ne
          | neg => simp [hs] at h1
          | pos => simp [hs] at h1
        · exact hEq
        · have h1 := (hgt_i r hr_int hgt).2
          rw [hroot, sign_zero] at h1
          exact absurd h1.symm hsd_ne
      obtain ⟨hw_lt, hw_eq⟩ := hfind_active i hi_act
      rw [hr_eq, hw_eq]
      exact List.getElem_mem hw_lt
  · rw [splitIntervalCols_length]
    change 2 * classes.length + 1 = 2 * newRoots.length + 1
    omega
  · intro v hv i hi hlen
    have hv_idx : 2 * v + 1 < 2 * (intervalRootClasses m lcSign k colsPrev j).length + 1 := by
      change 2 * v + 1 < 2 * classes.length + 1; omega
    have hget : (splitIntervalCols m lcSign k colsPrev j).getD (2 * v + 1) (fun _ ↦ 0) i =
        if m.len i == k + 1 then
          if lcSign i == 0 then colI (m.dropIdx i)
          else if hasRootInInterval m lcSign k colsPrev j i then
            let w := findClassIdx classes i
            let sL := leftEndSign m lcSign k colsPrev j i
            let sR := rightEndSign m lcSign k colsPrev j i
            if 2 * v + 1 < 2 * w + 1 then sL
            else if 2 * v + 1 == 2 * w + 1 then 0
            else sR
          else constIntervalSign m lcSign k colsPrev colI j i
        else colI i :=
      splitIntervalCols_getD m lcSign k colsPrev j (2 * v + 1) hv_idx i
    rw [hget]
    have hrv_int : InOpenInterval rootsPrev j newRoots[v] := by
      have hv' : v < classesSub.length := by simpa [newRoots] using hv
      have hc_ne := hneS classesSub[v] (List.getElem_mem hv')
      cases hcv : classesSub[v] with
      | nil => exact absurd hcv hc_ne
      | cons a as =>
        have hval : newRoots[v] = rootOf a.1 := by simp [newRoots, hcv]
        rw [hval]; exact (hrootOf a.1 a.2).1
    by_cases hli : m.len i = k + 1
    · have hli' : (sys.polys.getD i []).length = k + 1 := hli
      rw [show (m.len i == k + 1) = true by simp [hli], ite_eq_left rfl]
      by_cases hlc : lcSign i = 0
      · rw [show (lcSign i == 0) = true by simp [hlc], ite_eq_left rfl]
        have hlast0 : φ ((sys.polys.getD i []).getLastD 0) = 0 := sign_eq_zero_iff.1 hlc
        obtain ⟨hd_lt, hd_eq⟩ := hclosed.drop_ok i hi (by omega)
        have hd_len : m.len (sys.dropIdx i) ≤ k := by
          change (sys.polys.getD (sys.dropIdx i) []).length ≤ k
          rw [hd_eq, List.length_dropLast, hli']; omega
        change colsPrev.getD (2 * j) (fun _ ↦ 0) (sys.dropIdx i) = _
        rw [hprev.on_interval j hj newRoots[v] hrv_int (sys.dropIdx i) hd_lt (by omega)]
        change SignType.sign ((evalPoly1 φ (sys.polys.getD (sys.dropIdx i) [])).eval _) = _
        rw [hd_eq, evalPoly1_dropLast_of_last_eq_zero φ _ (by omega) hlast0]
      · rw [show (lcSign i == 0) = false by simp [hlc], ite_eq_right Bool.false_ne_true]
        by_cases hhas : hasRootInInterval m lcSign k colsPrev j i = true
        · rw [ite_eq_left hhas]
          have hi_act : i ∈ active := by
            simp only [active, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq,
              bne_iff_ne]
            exact ⟨hi, ⟨hli, hlc⟩, hhas⟩
          obtain ⟨hw_lt, hw_eq⟩ := hfind_active i hi_act
          set w := findClassIdx classes i
          obtain ⟨_, hξ_root, hltL, hgtR⟩ := hrootOf i hi_act
          by_cases hlt : v < w
          · rw [ite_eq_left (by omega : 2 * v + 1 < 2 * w + 1)]
            have hval_lt : newRoots[v] < rootOf i := by
              rw [hw_eq]; exact List.pairwise_iff_getElem.1 hsortS v w hv hw_lt hlt
            exact (hltL newRoots[v] hrv_int hval_lt).1.symm
          · rw [ite_eq_right (by omega : ¬ 2 * v + 1 < 2 * w + 1)]
            by_cases heq_vw : v = w
            · rw [show (2 * v + 1 == 2 * w + 1) = true by simp [heq_vw], ite_eq_left rfl]
              have hrv_eq : newRoots[v] = rootOf i := by rw [hw_eq]; congr 1
              change _ = SignType.sign ((P i).eval newRoots[v])
              rw [hrv_eq, hξ_root, sign_zero]
            · rw [show (2 * v + 1 == 2 * w + 1) = false by simp; omega,
                ite_eq_right Bool.false_ne_true]
              have hval_gt : rootOf i < newRoots[v] := by
                rw [hw_eq]; exact List.pairwise_iff_getElem.1 hsortS w v hw_lt hv (by omega)
              exact (hgtR newRoots[v] hrv_int hval_gt).1.symm
        · rw [ite_eq_right hhas]
          have hbf : hasRootInInterval m lcSign k colsPrev j i = false :=
            Bool.eq_false_iff.2 hhas
          exact (hnonactive i hi hli hlc hbf newRoots[v] hrv_int).2.symm
    · rw [show (m.len i == k + 1) = false by simp [hli], ite_eq_right Bool.false_ne_true]
      exact hprev.on_interval j hj newRoots[v] hrv_int i hi (by omega)
  · intro v hv x hx_prev hx_new i hi hlen
    have hv_idx : 2 * v < 2 * (intervalRootClasses m lcSign k colsPrev j).length + 1 := by
      change 2 * v < 2 * classes.length + 1; omega
    have hget : (splitIntervalCols m lcSign k colsPrev j).getD (2 * v) (fun _ ↦ 0) i =
        if m.len i == k + 1 then
          if lcSign i == 0 then colI (m.dropIdx i)
          else if hasRootInInterval m lcSign k colsPrev j i then
            let w := findClassIdx classes i
            let sL := leftEndSign m lcSign k colsPrev j i
            let sR := rightEndSign m lcSign k colsPrev j i
            if 2 * v < 2 * w + 1 then sL
            else if 2 * v == 2 * w + 1 then 0
            else sR
          else constIntervalSign m lcSign k colsPrev colI j i
        else colI i :=
      splitIntervalCols_getD m lcSign k colsPrev j (2 * v) hv_idx i
    rw [hget]
    by_cases hli : m.len i = k + 1
    · have hli' : (sys.polys.getD i []).length = k + 1 := hli
      rw [show (m.len i == k + 1) = true by simp [hli], ite_eq_left rfl]
      by_cases hlc : lcSign i = 0
      · rw [show (lcSign i == 0) = true by simp [hlc], ite_eq_left rfl]
        have hlast0 : φ ((sys.polys.getD i []).getLastD 0) = 0 := sign_eq_zero_iff.1 hlc
        obtain ⟨hd_lt, hd_eq⟩ := hclosed.drop_ok i hi (by omega)
        have hd_len : m.len (sys.dropIdx i) ≤ k := by
          change (sys.polys.getD (sys.dropIdx i) []).length ≤ k
          rw [hd_eq, List.length_dropLast, hli']; omega
        change colsPrev.getD (2 * j) (fun _ ↦ 0) (sys.dropIdx i) = _
        rw [hprev.on_interval j hj x hx_prev (sys.dropIdx i) hd_lt (by omega)]
        change SignType.sign ((evalPoly1 φ (sys.polys.getD (sys.dropIdx i) [])).eval _) = _
        rw [hd_eq, evalPoly1_dropLast_of_last_eq_zero φ _ (by omega) hlast0]
      · rw [show (lcSign i == 0) = false by simp [hlc], ite_eq_right Bool.false_ne_true]
        by_cases hhas : hasRootInInterval m lcSign k colsPrev j i = true
        · rw [ite_eq_left hhas]
          have hi_act : i ∈ active := by
            simp only [active, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq,
              bne_iff_ne]
            exact ⟨hi, ⟨hli, hlc⟩, hhas⟩
          obtain ⟨hw_lt, hw_eq⟩ := hfind_active i hi_act
          set w := findClassIdx classes i
          obtain ⟨_, _, hltL, hgtR⟩ := hrootOf i hi_act
          by_cases hle : v ≤ w
          · rw [ite_eq_left (by omega : 2 * v < 2 * w + 1)]
            have hx_lt_v : x < newRoots[v]'(by omega) := hx_new.2 (by omega)
            have hval_lt : x < rootOf i := by
              rw [hw_eq]
              rcases eq_or_lt_of_le hle with rfl | hlt
              · exact hx_lt_v
              · exact lt_trans hx_lt_v (List.pairwise_iff_getElem.1 hsortS v w (by omega) hw_lt hlt)
            exact (hltL x hx_prev hval_lt).1.symm
          · rw [ite_eq_right (by omega : ¬ 2 * v < 2 * w + 1),
              show (2 * v == 2 * w + 1) = false by simp; omega, ite_eq_right Bool.false_ne_true]
            have hv_gt : newRoots[v - 1]'(by omega) < x := hx_new.1 (by omega) (by omega)
            have hval_gt : rootOf i < x := by
              rw [hw_eq]
              rcases eq_or_lt_of_le (show w ≤ v - 1 by omega) with hw_eq' | hlt
              · have hget_eq : newRoots[findClassIdx classes i]'hw_lt =
                    newRoots[v - 1]'(by omega) := by
                  congr 1
                rwa [hget_eq]
              · exact lt_trans (List.pairwise_iff_getElem.1 hsortS w (v - 1) hw_lt (by omega) hlt)
                  hv_gt
            exact (hgtR x hx_prev hval_gt).1.symm
        · rw [ite_eq_right hhas]
          have hbf : hasRootInInterval m lcSign k colsPrev j i = false :=
            Bool.eq_false_iff.2 hhas
          exact (hnonactive i hi hli hlc hbf x hx_prev).2.symm
    · rw [show (m.len i == k + 1) = false by simp [hli], ite_eq_right Bool.false_ne_true]
      exact hprev.on_interval j hj x hx_prev i hi (by omega)

/-- Inductive degree step: `extendSignTable` extends a valid sign table from formal degree `k - 1`
to formal degree `k`. -/
theorem isSignTableFor_extend {A R : Type*} [CommRing A]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {D : ℕ} {sys : ClosedSystem A} (hclosed : IsClosedAbove D 0 sys) (φ : A →+* R)
    {k : ℕ} (hk : 1 ≤ k)
    {rootsPrev : List R} {colsPrev : List (ℕ → SignType)}
    (hprev : IsSignTableFor sys.toMeta (fun i ↦ evalPoly1 φ (sys.polys.getD i [])) (k - 1)
      rootsPrev colsPrev) :
    ∃ roots : List R,
      IsSignTableFor sys.toMeta (fun i ↦ evalPoly1 φ (sys.polys.getD i [])) k
        roots
        (extendSignTable sys.toMeta
          (fun i ↦ SignType.sign (φ ((sys.polys.getD i []).getLastD 0))) k colsPrev) := by
  set m := sys.toMeta
  set P : ℕ → Polynomial R := fun t ↦ evalPoly1 φ (sys.polys.getD t [])
  set lcSign : ℕ → SignType := fun t ↦ SignType.sign (φ ((sys.polys.getD t []).getLastD 0))
  choose newR hnewR using fun j : Fin (rootsPrev.length + 1) ↦
    isSignTableFor_splitInterval hclosed φ hk hprev (Nat.le_of_lt_succ j.2)
  have hgo : ∀ n (hn : n ≤ rootsPrev.length),
      ∃ Rpref : List R,
        Rpref.Pairwise (· < ·) ∧
        (∀ r ∈ Rpref, ∀ hlt : n < rootsPrev.length, r < rootsPrev[n]'hlt) ∧
        (∀ r : R, (∀ hlt : n < rootsPrev.length, r < rootsPrev[n]'hlt) →
          (r ∈ Rpref ↔ ∃ i < m.size, m.len i ≤ k + 1 ∧ P i ≠ 0 ∧ (P i).eval r = 0)) ∧
        (extendSignTable.go m lcSign k colsPrev n).length = 2 * Rpref.length + 1 ∧
        (∀ t (ht : t < Rpref.length), ∀ i < m.size, m.len i ≤ k + 1 →
          (extendSignTable.go m lcSign k colsPrev n).getD (2 * t + 1) (fun _ ↦ 0) i =
            SignType.sign ((P i).eval Rpref[t])) ∧
        (∀ t ≤ Rpref.length, ∀ x : R,
          (∀ hlt : n < rootsPrev.length, x < rootsPrev[n]'hlt) →
          InOpenInterval Rpref t x →
          ∀ i < m.size, m.len i ≤ k + 1 →
            (extendSignTable.go m lcSign k colsPrev n).getD (2 * t) (fun _ ↦ 0) i =
              SignType.sign ((P i).eval x)) := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨hs, hint, hmem, hlen, hat, hon⟩ := hnewR ⟨0, Nat.succ_pos _⟩
      refine ⟨newR ⟨0, Nat.succ_pos _⟩, hs, fun r hr hlt ↦ (hint r hr).2 hlt, ?_, hlen, hat, ?_⟩
      · intro r hr
        exact hmem r ⟨fun h _ ↦ absurd h (Nat.lt_irrefl 0), hr⟩
      · intro t ht x hx hxin i hi hli
        exact hon t ht x ⟨fun h _ ↦ absurd h (Nat.lt_irrefl 0), hx⟩ hxin i hi hli
    | succ n ih =>
      intro hn
      have hn_lt : n < rootsPrev.length := by omega
      obtain ⟨Rp, hp_sort, hp_lt, hp_mem, hp_len, hp_at, hp_on⟩ := ih (by omega)
      obtain ⟨Rn_sort, Rn_int, Rn_mem, Rn_len, Rn_at, Rn_on⟩ :=
        hnewR ⟨n + 1, Nat.succ_le_succ hn⟩
      set Rn := newR ⟨n + 1, Nat.succ_le_succ hn⟩
      set rn := rootsPrev[n]'hn_lt
      let Rfull := Rp ++ [rn] ++ Rn
      have hRn_gt : ∀ r ∈ Rn, rn < r := fun r hr ↦ (Rn_int r hr).1 (Nat.succ_pos n) hn_lt
      have hRn_lt : ∀ r ∈ Rn, ∀ hlt : n + 1 < rootsPrev.length, r < rootsPrev[n + 1]'hlt :=
        fun r hr hlt ↦ (Rn_int r hr).2 hlt
      have hfull_sort : Rfull.Pairwise (· < ·) := by
        rw [show Rfull = Rp ++ (rn :: Rn) by simp [Rfull]]
        rw [List.pairwise_append]
        refine ⟨hp_sort, List.pairwise_cons.2 ⟨hRn_gt, Rn_sort⟩, fun a ha b hb ↦ ?_⟩
        rcases List.mem_cons.1 hb with rfl | hb'
        · exact hp_lt a ha hn_lt
        · exact lt_trans (hp_lt a ha hn_lt) (hRn_gt b hb')
      have hfull_lt : ∀ r ∈ Rfull, ∀ hlt : n + 1 < rootsPrev.length, r < rootsPrev[n + 1]'hlt := by
        intro r hr hlt
        have hrn_lt : rn < rootsPrev[n + 1]'hlt :=
          List.pairwise_iff_getElem.1 hprev.sorted n (n + 1) hn_lt hlt (Nat.lt_succ_self n)
        simp only [Rfull, List.mem_append, List.mem_singleton] at hr
        rcases hr with (h1 | rfl) | h2
        · exact lt_trans (hp_lt r h1 hn_lt) hrn_lt
        · exact hrn_lt
        · exact hRn_lt r h2 hlt
      have hgo_eq : extendSignTable.go m lcSign k colsPrev (n + 1) =
          extendSignTable.go m lcSign k colsPrev n ++
            [extendRootCol m lcSign k (colsPrev.getD (2 * n + 1) (fun _ ↦ 0))] ++
            splitIntervalCols m lcSign k colsPrev (n + 1) := rfl
      have hfull_len : (extendSignTable.go m lcSign k colsPrev (n + 1)).length =
          2 * Rfull.length + 1 := by
        rw [hgo_eq, List.length_append, List.length_append, List.length_singleton, hp_len, Rn_len]
        simp only [Rfull, List.length_append, List.length_singleton]
        omega
      have hrn_col : ∀ i < m.size, m.len i ≤ k + 1 →
          extendRootCol m lcSign k (colsPrev.getD (2 * n + 1) (fun _ ↦ 0)) i =
            SignType.sign ((P i).eval rn) := by
        intro i hi hli
        rw [extendRootCol_apply]
        by_cases hEq : m.len i = k + 1
        · rw [show (m.len i == k + 1) = true by simp [hEq], ite_eq_left rfl]
          exact evalAtRootCol_eq hclosed φ hk
            (fun q hq hql ↦ hprev.at_root n hn_lt q hq (by
              change (sys.polys.getD q []).length ≤ k - 1 + 1; omega))
            (by
              obtain ⟨i₀, hi₀, hlen₀, hne₀, hr₀⟩ :=
                (hprev.mem_roots rn).1 (List.getElem_mem hn_lt)
              change (sys.polys.getD i₀ []).length ≤ k - 1 + 1 at hlen₀
              exact ⟨i₀, hi₀, by omega, hne₀, hr₀⟩)
            hi hEq
        · rw [show (m.len i == k + 1) = false by simp [hEq], ite_eq_right Bool.false_ne_true]
          exact hprev.at_root n hn_lt i hi (by omega)
      refine ⟨Rfull, hfull_sort, hfull_lt, ?_, hfull_len, ?_, ?_⟩
      · intro r hr_lt
        rcases lt_trichotomy r rn with hlt | rfl | hgt
        · simp only [Rfull, List.mem_append, List.mem_singleton]
          have h1 : r ≠ rn := ne_of_lt hlt
          have h2 : r ∉ Rn := fun h ↦ lt_asymm hlt (hRn_gt r h)
          simp only [h1, h2, or_false]
          exact hp_mem r (fun _ ↦ hlt)
        · simp only [Rfull, List.mem_append, List.mem_singleton, or_true, true_or, true_iff]
          obtain ⟨i₀, hi₀, hlen₀, hne₀, hr₀⟩ := (hprev.mem_roots rn).1 (List.getElem_mem hn_lt)
          exact ⟨i₀, hi₀, by omega, hne₀, hr₀⟩
        · simp only [Rfull, List.mem_append, List.mem_singleton]
          have h1 : r ∉ Rp := fun h ↦ lt_asymm hgt (hp_lt r h hn_lt)
          have h2 : r ≠ rn := ne_of_gt hgt
          simp only [h1, h2, false_or]
          exact Rn_mem r ⟨fun _ _ ↦ hgt, hr_lt⟩
      · intro t ht i hi hli
        have ht_len : Rfull.length = Rp.length + 1 + Rn.length := by simp [Rfull]; omega
        rw [hgo_eq]
        by_cases h1 : t < Rp.length
        · have hidx1 : 2 * t + 1 < (extendSignTable.go m lcSign k colsPrev n).length := by
            rw [hp_len]; omega
          rw [getD_append_left _ _ _ _ (by simp; omega), getD_append_left _ _ _ _ hidx1,
            hp_at t h1 i hi hli]
          congr 2
          simp only [Rfull, List.append_assoc, List.getElem_append_left h1]
        · by_cases h2 : t = Rp.length
          · subst h2
            have hidx_eq : 2 * Rp.length + 1 =
                (extendSignTable.go m lcSign k colsPrev n).length := hp_len.symm
            rw [getD_append_left _ _ _ _ (by simp [hp_len]), hidx_eq, getD_append_singleton_self,
              hrn_col i hi hli]
            congr 2
            simp only [Rfull,
              List.getElem_append_left (by simp : Rp.length < (Rp ++ [rn]).length),
              List.getElem_append_right (le_refl Rp.length)]
            simp
          · set v := t - (Rp.length + 1)
            have hv : v < Rn.length := by omega
            have hpref_len : (extendSignTable.go m lcSign k colsPrev n ++
                [extendRootCol m lcSign k (colsPrev.getD (2 * n + 1) (fun _ ↦ 0))]).length =
                2 * Rp.length + 2 := by simp [hp_len]
            rw [getD_eq_getElem _ _ (by rw [← hgo_eq, hfull_len]; omega),
              List.getElem_append_right (by rw [hpref_len]; omega),
              ← getD_eq_getElem _ (fun _ ↦ 0) (by rw [Rn_len, hpref_len]; omega)]
            have hsub : 2 * t + 1 - (extendSignTable.go m lcSign k colsPrev n ++
                [extendRootCol m lcSign k (colsPrev.getD (2 * n + 1) (fun _ ↦ 0))]).length =
                2 * v + 1 := by rw [hpref_len]; omega
            rw [hsub, Rn_at v hv i hi hli]
            congr 2
            have hRf : Rfull[t] = Rn[v] := by
              simp only [Rfull]
              rw [List.getElem_append_right (by simp; omega)]
              congr 1; simp; omega
            rw [hRf]
      · intro t ht x hx_lt hx_int i hi hli
        have ht_len : Rfull.length = Rp.length + 1 + Rn.length := by simp [Rfull]; omega
        rw [hgo_eq]
        by_cases h1 : t ≤ Rp.length
        · have hidx1 : 2 * t < (extendSignTable.go m lcSign k colsPrev n).length := by
            rw [hp_len]; omega
          rw [getD_append_left _ _ _ _ (by simp; omega), getD_append_left _ _ _ _ hidx1]
          have hx_rn : x < rn := by
            have hlt_t : x < Rfull[t]'(by omega) := hx_int.2 (by omega)
            rcases eq_or_lt_of_le h1 with rfl | hltp
            · have : Rfull[Rp.length]'(by omega) = rn := by
                simp only [Rfull,
                  List.getElem_append_left (by simp : Rp.length < (Rp ++ [rn]).length),
                  List.getElem_append_right (le_refl Rp.length)]
                simp
              rwa [this] at hlt_t
            · have : Rfull[t]'(by omega) = Rp[t]'hltp := by
                simp only [Rfull, List.append_assoc, List.getElem_append_left hltp]
              rw [this] at hlt_t
              exact lt_trans hlt_t (hp_lt _ (List.getElem_mem hltp) hn_lt)
          have hx_Rp : InOpenInterval Rp t x := by
            refine ⟨fun h0 hlt' ↦ ?_, fun hlt' ↦ ?_⟩
            · have h2 := hx_int.1 h0 (by omega)
              have : Rfull[t - 1]'(by omega) = Rp[t - 1]'hlt' := by
                simp only [Rfull, List.append_assoc, List.getElem_append_left hlt']
              rwa [← this]
            · have h2 := hx_int.2 (by omega)
              have : Rfull[t]'(by omega) = Rp[t]'hlt' := by
                simp only [Rfull, List.append_assoc, List.getElem_append_left hlt']
              rwa [← this]
          exact hp_on t h1 x (fun _ ↦ hx_rn) hx_Rp i hi hli
        · set v := t - (Rp.length + 1)
          have hv : v ≤ Rn.length := by omega
          have hpref_len : (extendSignTable.go m lcSign k colsPrev n ++
              [extendRootCol m lcSign k (colsPrev.getD (2 * n + 1) (fun _ ↦ 0))]).length =
              2 * Rp.length + 2 := by simp [hp_len]
          rw [getD_eq_getElem _ _ (by rw [← hgo_eq, hfull_len]; omega),
            List.getElem_append_right (by rw [hpref_len]; omega),
            ← getD_eq_getElem _ (fun _ ↦ 0) (by rw [Rn_len, hpref_len]; omega)]
          have hsub : 2 * t - (extendSignTable.go m lcSign k colsPrev n ++
              [extendRootCol m lcSign k (colsPrev.getD (2 * n + 1) (fun _ ↦ 0))]).length =
              2 * v := by rw [hpref_len]; omega
          rw [hsub]
          have hx_gt_rn : rn < x := by
            have h2 := hx_int.1 (by omega) (by omega)
            by_cases hv0 : v = 0
            · have hteq : t - 1 = Rp.length := by omega
              have : Rfull[t - 1]'(by omega) = rn := by
                simp only [Rfull, hteq,
                  List.getElem_append_left (by simp : Rp.length < (Rp ++ [rn]).length),
                  List.getElem_append_right (le_refl Rp.length)]
                simp
              rwa [this] at h2
            · have : Rfull[t - 1]'(by omega) = Rn[v - 1]'(by omega) := by
                simp only [Rfull]
                rw [List.getElem_append_right (by simp; omega)]
                congr 1; simp; omega
              rw [this] at h2
              exact lt_trans (hRn_gt _ (List.getElem_mem (by omega : v - 1 < Rn.length))) h2
          have hx_Rn : InOpenInterval Rn v x := by
            refine ⟨fun h0 hlt' ↦ ?_, fun hlt' ↦ ?_⟩
            · have h2 := hx_int.1 (by omega) (by omega)
              have : Rfull[t - 1]'(by omega) = Rn[v - 1]'hlt' := by
                simp only [Rfull]
                rw [List.getElem_append_right (by simp; omega)]
                congr 1; simp; omega
              rwa [← this]
            · have h2 := hx_int.2 (by omega)
              have : Rfull[t]'(by omega) = Rn[v]'hlt' := by
                simp only [Rfull]
                rw [List.getElem_append_right (by simp; omega)]
                congr 1; simp; omega
              rwa [← this]
          exact Rn_on v hv x ⟨fun _ _ ↦ hx_gt_rn, hx_lt⟩ hx_Rn i hi hli
  have hdiv : colsPrev.length / 2 = rootsPrev.length := by rw [hprev.cols_len]; omega
  obtain ⟨roots, hsort, _, hmem, hlen, hat, hon⟩ := hgo rootsPrev.length (le_refl _)
  refine ⟨roots, hsort, fun r ↦ hmem r (fun h ↦ absurd h (Nat.lt_irrefl _)), ?_, ?_, ?_⟩
  · simpa [extendSignTable_eq_go, hdiv] using hlen
  · intro t ht i hi hli
    simpa [extendSignTable_eq_go, hdiv] using hat t ht i hi hli
  · intro t ht x hx i hi hli
    simpa [extendSignTable_eq_go, hdiv] using
      hon t ht x (fun h ↦ absurd h (Nat.lt_irrefl _)) hx i hi hli

/-- Main 1D Hörmander Theorem: for any valid closed system `sys` up to formal degree `D`,
`computeSignTable sys.toMeta lcSign D` is a genuine sign table over any real closed field `R`. -/
theorem isSignTableFor_computeSignTable {A R : Type*} [CommRing A]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {D : ℕ} {sys : ClosedSystem A} (hclosed : IsClosedAbove D 0 sys) (φ : A →+* R) :
    ∀ k ≤ D, ∃ roots : List R,
      IsSignTableFor sys.toMeta (fun i ↦ evalPoly1 φ (sys.polys.getD i [])) k
        roots
        (computeSignTable sys.toMeta
          (fun i ↦ SignType.sign (φ ((sys.polys.getD i []).getLastD 0))) k)
  | 0, _ => by
    refine ⟨[], List.Pairwise.nil, ?_, by simp [computeSignTable],
      fun j hj ↦ absurd hj (Nat.not_lt_zero j), ?_⟩
    · intro r
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨i, hi, hlen, hpne, hroot⟩
      have hpos := hclosed.len_pos i hi
      have hlen' : (sys.polys.getD i []).length ≤ 1 := hlen
      have h1 : (sys.polys.getD i []).length = 1 := by omega
      cases hcs : sys.polys.getD i [] with
      | nil =>
        have h0 : (sys.polys.getD i []).length = 0 := by rw [hcs]; rfl
        omega
      | cons c tail =>
        cases tail with
        | cons b ts =>
          have h2 : (sys.polys.getD i []).length = ts.length + 2 := by rw [hcs]; rfl
          omega
        | nil =>
          rw [hcs] at hpne hroot
          simp only [evalPoly1_cons, evalPoly1_nil, mul_zero, add_zero, Polynomial.eval_C] at hroot
          exact hpne (by simp [hroot])
    · intro j hj x _ i hi hlen
      have hj0 : j = 0 := Nat.le_zero.1 hj
      subst hj0
      have hpos := hclosed.len_pos i hi
      have hlen' : (sys.polys.getD i []).length ≤ 1 := hlen
      have h1 : (sys.polys.getD i []).length = 1 := by omega
      have hlen_m : sys.toMeta.len i = 1 := h1
      change (if sys.toMeta.len i == 1 then
        SignType.sign (φ ((sys.polys.getD i []).getLastD 0)) else 0) = _
      rw [hlen_m, beq_self_eq_true, ite_eq_left rfl]
      cases hcs : sys.polys.getD i [] with
      | nil =>
        have h0 : (sys.polys.getD i []).length = 0 := by rw [hcs]; rfl
        omega
      | cons c tail =>
        cases tail with
        | cons b ts =>
          have h2 : (sys.polys.getD i []).length = ts.length + 2 := by rw [hcs]; rfl
          omega
        | nil => simp [evalPoly1_cons, evalPoly1_nil]
  | k + 1, hk => by
    obtain ⟨rootsPrev, hprev⟩ := isSignTableFor_computeSignTable hclosed φ k (by omega)
    exact isSignTableFor_extend hclosed φ (Nat.succ_pos k) hprev

end SignTable

end

end Papers.arxiv_2209_03602.Hormander
