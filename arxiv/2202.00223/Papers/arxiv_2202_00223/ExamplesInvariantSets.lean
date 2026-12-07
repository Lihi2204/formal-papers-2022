module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouria Ramazi, Mohammad Hossein Roohi,
   "Characterizing Oscillations in Heterogeneous Populations of Coordinators and
   Anticoordinators", arXiv:2202.00223, https://arxiv.org/abs/2202.00223. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00223.Examples

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Revisiting the 42-Agent Example: Acceptable Pairs and Invariant Sets (Section 5)

This module formalizes Section 5 of Ramazi and Roohi
(`arXiv:2202.00223v2`, `arXiv:2202.00223`) on `examplePop`, together with the explicit refutation of
the literal `benchB` (`\o`) conclusion in Lemma  (`main.tex` line 919) and the
degenerate `(0, 0) ∈ PsiSet examplePop` boundary case (`main.tex` lines 1397 and 1485), all under
standard Lean axioms:

* Exact characterization `DeltaSet examplePop 1 = {0, 1, 3}`, verification that `(1, 0)` and
  `(1, 3)` fail `PsiSet examplePop`, and verification of `(1, 1) ∈ PsiSet examplePop` producing the
  36-state positively invariant set `ISetPsi examplePop 1 1 = ISet examplePop 1 5 3 1` containing
  `exampleInit0` and `tab1PeriodicTraj`.
* Explicit counterexample `not_lem90_literal_benchB` along `tab1PeriodicTraj` (`t = 13`, where
  `benchB (tab1PeriodicTraj 13) = 5 > 3 = etaCoordBench examplePop 1 1`).
* Exact characterization `DeltaSet examplePop 0 = {0, 3, 5}` and
  `PsiSet examplePop = {(0, 0), (1, 1), (0, 3), (0, 5)}`, including `ISetPsi examplePop 0 0 = ∅`,
  `ISetPsi examplePop 0 3 = {tab2State0, tab2State1, tab2State2, tab2State3}`,
  `ISetPsi examplePop 0 5 = {exampleEquil}`, and `∀ ζ δ, 2 ≤ ζ → (ζ, δ) ∉ PsiSet examplePop`.
-/

public section

namespace Papers.arxiv_2202_00223

section PrivateHelpers

private lemma exAnti_eq (i : Fin examplePop.b) :
    i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ ∨ i = ⟨3, by decide⟩ := by
  have hb : examplePop.b = 4 := examplePop_b
  have hi : i.val < 4 := hb ▸ i.isLt
  rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3) with h | h | h | h
  · left; exact Fin.ext h
  · right; left; exact Fin.ext h
  · right; right; left; exact Fin.ext h
  · right; right; right; exact Fin.ext h

private lemma exCoord_eq (j : Fin examplePop.b') :
    j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ ∨ j = ⟨2, by decide⟩ ∨
      j = ⟨3, by decide⟩ ∨ j = ⟨4, by decide⟩ := by
  have hb' : examplePop.b' = 5 := examplePop_b'
  have hj : j.val < 5 := hb' ▸ j.isLt
  rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4) with
    h | h | h | h | h
  · left; exact Fin.ext h
  · right; left; exact Fin.ext h
  · right; right; left; exact Fin.ext h
  · right; right; right; left; exact Fin.ext h
  · right; right; right; right; exact Fin.ext h

private lemma ex_tauAnti_0 : examplePop.tauAnti ⟨0, by decide⟩ = (18 : ℕ) := by
  simpa using examplePop_tauAnti_vals.1

private lemma ex_tauAnti_1 : examplePop.tauAnti ⟨1, by decide⟩ = (9 : ℕ) := by
  simpa using examplePop_tauAnti_vals.2.1

private lemma ex_tauAnti_2 : examplePop.tauAnti ⟨2, by decide⟩ = (8 : ℕ) := by
  simpa using examplePop_tauAnti_vals.2.2.1

private lemma ex_tauAnti_3 : examplePop.tauAnti ⟨3, by decide⟩ = (7 : ℕ) := by
  simpa using examplePop_tauAnti_vals.2.2.2

private lemma ex_tauCoord_0 : examplePop.tauCoord ⟨0, by decide⟩ = (5 : ℕ) := by
  simpa using examplePop_tauCoord_vals.1

private lemma ex_tauCoord_1 : examplePop.tauCoord ⟨1, by decide⟩ = (10 : ℕ) := by
  simpa using examplePop_tauCoord_vals.2.1

private lemma ex_tauCoord_2 : examplePop.tauCoord ⟨2, by decide⟩ = (14 : ℕ) := by
  simpa using examplePop_tauCoord_vals.2.2.1

private lemma ex_tauCoord_3 : examplePop.tauCoord ⟨3, by decide⟩ = (19 : ℕ) := by
  simpa using examplePop_tauCoord_vals.2.2.2.1

private lemma ex_tauCoord_4 : examplePop.tauCoord ⟨4, by decide⟩ = (25 : ℕ) := by
  simpa using examplePop_tauCoord_vals.2.2.2.2

private lemma examplePop_sumNAntiLt (k : ℕ) :
    examplePop.sumNAntiLt k = match k with
      | 0 => 0 | 1 => 4 | 2 => 7 | 3 => 8 | _ => 11 := by
  rcases k with _ | _ | _ | _ | k
  · decide
  · decide
  · decide
  · decide
  · change ∑ i ∈ Finset.univ.filter (fun i : Fin examplePop.b ↦ i.val < k + 4),
        examplePop.nAnti i = 11
    have hb : examplePop.b = 4 := examplePop_b
    have hflt : Finset.univ.filter (fun i : Fin examplePop.b ↦ i.val < k + 4) = Finset.univ := by
      ext i; simp [show i.val < k + 4 by have := i.isLt; omega]
    rw [hflt]; decide

private lemma examplePop_sumNCoordLt (k : ℕ) :
    examplePop.sumNCoordLt k = match k with
      | 0 => 0 | 1 => 3 | 2 => 5 | 3 => 15 | 4 => 16 | _ => 31 := by
  rcases k with _ | _ | _ | _ | _ | k
  · decide
  · decide
  · decide
  · decide
  · decide
  · change ∑ j ∈ Finset.univ.filter (fun j : Fin examplePop.b' ↦ j.val < k + 5),
        examplePop.nCoord j = 31
    have hb' : examplePop.b' = 5 := examplePop_b'
    have hflt : Finset.univ.filter (fun j : Fin examplePop.b' ↦ j.val < k + 5) = Finset.univ := by
      ext j; simp [show j.val < k + 5 by have := j.isLt; omega]
    rw [hflt]; decide

private lemma benchB_eq_of {P : Population} {x : State P} {q : ℕ}
    (hq1 : 1 ≤ q) (hq2 : q ≤ P.b + 1)
    (hzero : ∀ i : Fin P.b, q ≤ i.val + 1 → x.xAnti i = 0)
    (hprev : 1 < q → ∃ h : q - 2 < P.b, x.xAnti ⟨q - 2, h⟩ ≠ 0) :
    benchB x = q := by
  have hle : benchB x ≤ q := (benchB_le_iff x hq1 hq2).mpr hzero
  have hge : q ≤ benchB x := by
    rcases eq_or_lt_of_le hq1 with rfl | hgt
    · have := (benchB_spec x).1; omega
    · obtain ⟨h, hne⟩ := hprev hgt
      by_contra hlt
      exact hne ((benchB_spec x).2.2 ⟨q - 2, h⟩ (by dsimp; omega))
  omega

private lemma benchC_eq_of {P : Population} {x : State P} {q' : ℕ}
    (hq1 : 1 ≤ q') (hq2 : q' ≤ P.b' + 1)
    (hzero : ∀ j : Fin P.b', q' ≤ j.val + 1 → x.xCoord j = 0)
    (hprev : 1 < q' → ∃ h : q' - 2 < P.b', x.xCoord ⟨q' - 2, h⟩ ≠ 0) :
    benchC x = q' := by
  have hle : benchC x ≤ q' := (benchC_le_iff x hq1 hq2).mpr hzero
  have hge : q' ≤ benchC x := by
    rcases eq_or_lt_of_le hq1 with rfl | hgt
    · have := (benchC_spec x).1; omega
    · obtain ⟨h, hne⟩ := hprev hgt
      by_contra hlt
      exact hne ((benchC_spec x).2.2 ⟨q' - 2, h⟩ (by dsimp; omega))
  omega

private lemma benchD_eq_of {P : Population} {x : State P} {p' : ℕ} (hp' : p' ≤ P.b')
    (hfull : ∀ j : Fin P.b', j.val < p' → x.xCoord j = P.nCoord j)
    (hnext : p' < P.b' → ∃ h : p' < P.b', x.xCoord ⟨p', h⟩ ≠ P.nCoord ⟨p', h⟩) :
    benchD x = p' := by
  have hge : p' ≤ benchD x := (le_benchD_iff x hp').mpr hfull
  have hle : benchD x ≤ p' := by
    rcases eq_or_lt_of_le hp' with rfl | hlt
    · exact benchD_le x
    · obtain ⟨h, hne⟩ := hnext hlt
      by_contra hgt
      exact hne (benchD_spec x ⟨p', h⟩ (by dsimp; omega))
  omega

private lemma ua_le (i : Fin examplePop.b) {x y : State examplePop} {τ : ℕ}
    (hτ : examplePop.tauAnti i = (τ : ℝ)) (hnum : x.numA ≤ τ)
    (hcoord : y.xCoord = x.xCoord)
    (hrest : ∀ r : Fin examplePop.b, r ≠ i → y.xAnti r = x.xAnti r)
    (hi : (y.xAnti i = examplePop.nAnti i ∧
        x.numA + (examplePop.nAnti i - x.xAnti i) ≤ τ + 1) ∨
      (x.xAnti i ≤ y.xAnti i ∧ y.xAnti i ≤ examplePop.nAnti i ∧
        x.numA + (y.xAnti i - x.xAnti i) = τ + 1)) :
    updateAllAnti i x = y := by
  have hnumR : (x.numA : ℝ) ≤ examplePop.tauAnti i := by rw [hτ]; exact_mod_cast hnum
  obtain ⟨_, _, hdisj, hsum⟩ := updateAllAnti_le i x hnumR
  set u := updateAllAnti i x
  have hu_le : u.xAnti i ≤ examplePop.nAnti i := u.hxAnti i
  have hfl : ⌊examplePop.tauAnti i⌋ = (τ : ℤ) := by rw [hτ, Int.floor_natCast]
  rw [hfl] at hdisj
  have hu_eq : u.xAnti i = y.xAnti i := by
    rcases hdisj with huN | huFl <;> rcases hi with ⟨hyN, hle⟩ | ⟨hxy, hyN, hyFl⟩ <;> omega
  ext k
  · by_cases hk : k = i
    · subst hk; exact hu_eq
    · exact (updateAllAnti_xAnti_ne i x hk).trans (hrest k hk).symm
  · exact congrFun ((updateAllAnti_xCoord i x).trans hcoord.symm) k

private lemma ua_gt (i : Fin examplePop.b) {x y : State examplePop} {τ : ℕ}
    (hτ : examplePop.tauAnti i = (τ : ℝ)) (hnum : τ + 1 < x.numA)
    (hcoord : y.xCoord = x.xCoord)
    (hrest : ∀ r : Fin examplePop.b, r ≠ i → y.xAnti r = x.xAnti r)
    (hi : (y.xAnti i = 0 ∧ τ + 1 + x.xAnti i ≤ x.numA) ∨
      (y.xAnti i ≤ x.xAnti i ∧ x.numA + y.xAnti i = τ + 1 + x.xAnti i)) :
    updateAllAnti i x = y := by
  have hnumR : examplePop.tauAnti i + 1 < (x.numA : ℝ) := by rw [hτ]; exact_mod_cast hnum
  obtain ⟨_, hgt, hdisj, hsum⟩ := updateAllAnti_gt i x hnumR
  set u := updateAllAnti i x
  have hfl : ⌊examplePop.tauAnti i⌋ = (τ : ℤ) := by rw [hτ, Int.floor_natCast]
  have hu_fl : (τ : ℤ) + 1 ≤ (u.numA : ℤ) := by
    rw [← hfl]; exact Int.add_one_le_of_lt (Int.floor_lt.mpr hgt)
  rw [hfl] at hdisj
  have hu_eq : u.xAnti i = y.xAnti i := by
    rcases hdisj with hu0 | huFl <;> rcases hi with ⟨hy0, hle⟩ | ⟨hyx, hyEq⟩ <;> omega
  ext k
  · by_cases hk : k = i
    · subst hk; exact hu_eq
    · exact (updateAllAnti_xAnti_ne i x hk).trans (hrest k hk).symm
  · exact congrFun ((updateAllAnti_xCoord i x).trans hcoord.symm) k

private lemma uc_nCoord (j : Fin examplePop.b') {x y : State examplePop} {τ : ℕ}
    (hτ : examplePop.tauCoord j = (τ : ℝ))
    (hcond : τ + 1 ≤ x.numA ∨ (x.xCoord j = 0 ∧ τ ≤ x.numA))
    (hanti : y.xAnti = x.xAnti)
    (hrest : ∀ l : Fin examplePop.b', l ≠ j → y.xCoord l = x.xCoord l)
    (hj : y.xCoord j = examplePop.nCoord j) :
    updateAllCoord j x = y := by
  have hcondR : examplePop.tauCoord j + 1 ≤ (x.numA : ℝ) ∨
      (x.xCoord j = 0 ∧ examplePop.tauCoord j ≤ (x.numA : ℝ)) := by
    rcases hcond with h | ⟨h0, hle⟩
    · left; rw [hτ]; exact_mod_cast h
    · right; refine ⟨h0, ?_⟩; rw [hτ]; exact_mod_cast hle
  have h1 := (updateAllCoord_eq_nCoord j x hcondR).1
  ext k
  · exact congrFun ((updateAllCoord_xAnti j x).trans hanti.symm) k
  · by_cases hk : k = j
    · subst hk; exact h1.trans hj.symm
    · exact (updateAllCoord_xCoord_ne j x hk).trans (hrest k hk).symm

private lemma uc_zero (j : Fin examplePop.b') {x y : State examplePop} {τ : ℕ}
    (hτ : examplePop.tauCoord j = (τ : ℝ))
    (hcond : x.numA < τ ∨ (0 < x.xCoord j ∧ x.numA < τ + 1))
    (hanti : y.xAnti = x.xAnti)
    (hrest : ∀ l : Fin examplePop.b', l ≠ j → y.xCoord l = x.xCoord l)
    (hj : y.xCoord j = 0) :
    updateAllCoord j x = y := by
  have hcondR : (x.numA : ℝ) < examplePop.tauCoord j ∨
      (0 < x.xCoord j ∧ (x.numA : ℝ) < examplePop.tauCoord j + 1) := by
    rcases hcond with h | ⟨h0, hlt⟩
    · left; rw [hτ]; exact_mod_cast h
    · right; refine ⟨h0, ?_⟩; rw [hτ]; exact_mod_cast hlt
  have h1 := (updateAllCoord_eq_zero j x hcondR).1
  ext k
  · exact congrFun ((updateAllCoord_xAnti j x).trans hanti.symm) k
  · by_cases hk : k = j
    · subst hk; exact h1.trans hj.symm
    · exact (updateAllCoord_xCoord_ne j x hk).trans (hrest k hk).symm

private lemma ua_self_nAnti (i : Fin examplePop.b) (x : State examplePop) {τ : ℕ}
    (hτ : examplePop.tauAnti i = (τ : ℝ)) (hx : x.xAnti i = examplePop.nAnti i)
    (hnum : x.numA ≤ τ + 1) : updateAllAnti i x = x :=
  updateAllAnti_eq_self_of_xAnti_eq_nAnti i x hx (by rw [hτ]; exact_mod_cast hnum)

private lemma ua_self_zero (i : Fin examplePop.b) (x : State examplePop) {τ : ℕ}
    (hτ : examplePop.tauAnti i = (τ : ℝ)) (hx : x.xAnti i = 0)
    (hnum : τ < x.numA) : updateAllAnti i x = x :=
  updateAllAnti_eq_self_of_xAnti_eq_zero i x hx (by rw [hτ]; exact_mod_cast hnum)

private lemma uc_self_nCoord (j : Fin examplePop.b') (x : State examplePop) {τ : ℕ}
    (hτ : examplePop.tauCoord j = (τ : ℝ)) (hx : x.xCoord j = examplePop.nCoord j)
    (hnum : τ + 1 ≤ x.numA) : updateAllCoord j x = x :=
  updateAllCoord_eq_self_of_xCoord_eq_nCoord j x hx (by rw [hτ]; exact_mod_cast hnum)

private lemma uc_self_zero (j : Fin examplePop.b') (x : State examplePop) {τ : ℕ}
    (hτ : examplePop.tauCoord j = (τ : ℝ)) (hx : x.xCoord j = 0)
    (hnum : x.numA < τ) : updateAllCoord j x = x :=
  updateAllCoord_eq_self_of_xCoord_eq_zero j x hx (by rw [hτ]; exact_mod_cast hnum)

private lemma antiRTL_examplePop_eq (x0 x1 x2 x3 x4 : State examplePop)
    (h1 : updateAllAnti ⟨3, by decide⟩ x0 = x1)
    (h2 : updateAllAnti ⟨2, by decide⟩ x1 = x2)
    (h3 : updateAllAnti ⟨1, by decide⟩ x2 = x3)
    (h4 : updateAllAnti ⟨0, by decide⟩ x3 = x4) :
    antiRTL x0 = x4 := by
  rw [antiRTL_def, examplePop_b]
  have s1 : antiRTLSteps 1 x0 = x1 := by rw [antiRTLSteps_succ x0 (by decide)]; exact h1
  have s2 : antiRTLSteps 2 x0 = x2 := by rw [antiRTLSteps_succ x0 (by decide), s1]; exact h2
  have s3 : antiRTLSteps 3 x0 = x3 := by rw [antiRTLSteps_succ x0 (by decide), s2]; exact h3
  rw [antiRTLSteps_succ x0 (by decide), s3]; exact h4

private lemma coordRTL_examplePop_eq (x0 x1 x2 x3 x4 x5 : State examplePop)
    (h1 : updateAllCoord ⟨0, by decide⟩ x0 = x1)
    (h2 : updateAllCoord ⟨1, by decide⟩ x1 = x2)
    (h3 : updateAllCoord ⟨2, by decide⟩ x2 = x3)
    (h4 : updateAllCoord ⟨3, by decide⟩ x3 = x4)
    (h5 : updateAllCoord ⟨4, by decide⟩ x4 = x5) :
    coordRTL x0 = x5 := by
  rw [coordRTL_def, examplePop_b']
  have s1 : coordRTLPrefix 1 x0 = x1 := by rw [coordRTLPrefix_succ x0 (by decide)]; exact h1
  have s2 : coordRTLPrefix 2 x0 = x2 := by rw [coordRTLPrefix_succ x0 (by decide), s1]; exact h2
  have s3 : coordRTLPrefix 3 x0 = x3 := by rw [coordRTLPrefix_succ x0 (by decide), s2]; exact h3
  have s4 : coordRTLPrefix 4 x0 = x4 := by rw [coordRTLPrefix_succ x0 (by decide), s3]; exact h4
  rw [coordRTLPrefix_succ x0 (by decide), s4]; exact h5

private lemma coordLTR_examplePop_eq (x0 x1 x2 x3 x4 x5 : State examplePop)
    (h1 : updateAllCoord ⟨4, by decide⟩ x0 = x1)
    (h2 : updateAllCoord ⟨3, by decide⟩ x1 = x2)
    (h3 : updateAllCoord ⟨2, by decide⟩ x2 = x3)
    (h4 : updateAllCoord ⟨1, by decide⟩ x3 = x4)
    (h5 : updateAllCoord ⟨0, by decide⟩ x4 = x5) :
    coordLTR x0 = x5 := by
  rw [coordLTR_def, examplePop_b']
  have s1 : coordLTRSteps 1 x0 = x1 := by rw [coordLTRSteps_succ x0 (by decide)]; exact h1
  have s2 : coordLTRSteps 2 x0 = x2 := by rw [coordLTRSteps_succ x0 (by decide), s1]; exact h2
  have s3 : coordLTRSteps 3 x0 = x3 := by rw [coordLTRSteps_succ x0 (by decide), s2]; exact h3
  have s4 : coordLTRSteps 4 x0 = x4 := by rw [coordLTRSteps_succ x0 (by decide), s3]; exact h4
  rw [coordLTRSteps_succ x0 (by decide), s4]; exact h5

private lemma antiLTRFrom_1_examplePop_eq (x0 x1 x2 x3 x4 : State examplePop)
    (h1 : updateAllAnti ⟨0, by decide⟩ x0 = x1)
    (h2 : updateAllAnti ⟨1, by decide⟩ x1 = x2)
    (h3 : updateAllAnti ⟨2, by decide⟩ x2 = x3)
    (h4 : updateAllAnti ⟨3, by decide⟩ x3 = x4) :
    antiLTRFrom 1 x0 = x4 := by
  rw [antiLTRFrom_def, examplePop_b]
  have s1 : antiLTRRange 0 1 x0 = x1 := by rw [antiLTRRange_succ x0 (by decide)]; exact h1
  have s2 : antiLTRRange 0 2 x0 = x2 := by rw [antiLTRRange_succ x0 (by decide), s1]; exact h2
  have s3 : antiLTRRange 0 3 x0 = x3 := by rw [antiLTRRange_succ x0 (by decide), s2]; exact h3
  rw [antiLTRRange_succ x0 (by decide), s3]; exact h4

private lemma antiLTRFrom_2_examplePop_eq (x0 x1 x2 x3 : State examplePop)
    (h1 : updateAllAnti ⟨1, by decide⟩ x0 = x1)
    (h2 : updateAllAnti ⟨2, by decide⟩ x1 = x2)
    (h3 : updateAllAnti ⟨3, by decide⟩ x2 = x3) :
    antiLTRFrom 2 x0 = x3 := by
  rw [antiLTRFrom_def, examplePop_b]
  have s1 : antiLTRRange 1 1 x0 = x1 := by rw [antiLTRRange_succ x0 (by decide)]; exact h1
  have s2 : antiLTRRange 1 2 x0 = x2 := by rw [antiLTRRange_succ x0 (by decide), s1]; exact h2
  rw [antiLTRRange_succ x0 (by decide), s2]; exact h3

private lemma exAnti_ne {i : Fin examplePop.b} {x y : State examplePop}
    (h0 : i ≠ ⟨0, by decide⟩ → y.xAnti ⟨0, by decide⟩ = x.xAnti ⟨0, by decide⟩)
    (h1 : i ≠ ⟨1, by decide⟩ → y.xAnti ⟨1, by decide⟩ = x.xAnti ⟨1, by decide⟩)
    (h2 : i ≠ ⟨2, by decide⟩ → y.xAnti ⟨2, by decide⟩ = x.xAnti ⟨2, by decide⟩)
    (h3 : i ≠ ⟨3, by decide⟩ → y.xAnti ⟨3, by decide⟩ = x.xAnti ⟨3, by decide⟩) :
    ∀ r : Fin examplePop.b, r ≠ i → y.xAnti r = x.xAnti r := by
  intro r hr
  rcases exAnti_eq r with rfl | rfl | rfl | rfl
  · exact h0 hr.symm
  · exact h1 hr.symm
  · exact h2 hr.symm
  · exact h3 hr.symm

private lemma exCoord_ne {j : Fin examplePop.b'} {x y : State examplePop}
    (h0 : j ≠ ⟨0, by decide⟩ → y.xCoord ⟨0, by decide⟩ = x.xCoord ⟨0, by decide⟩)
    (h1 : j ≠ ⟨1, by decide⟩ → y.xCoord ⟨1, by decide⟩ = x.xCoord ⟨1, by decide⟩)
    (h2 : j ≠ ⟨2, by decide⟩ → y.xCoord ⟨2, by decide⟩ = x.xCoord ⟨2, by decide⟩)
    (h3 : j ≠ ⟨3, by decide⟩ → y.xCoord ⟨3, by decide⟩ = x.xCoord ⟨3, by decide⟩)
    (h4 : j ≠ ⟨4, by decide⟩ → y.xCoord ⟨4, by decide⟩ = x.xCoord ⟨4, by decide⟩) :
    ∀ l : Fin examplePop.b', l ≠ j → y.xCoord l = x.xCoord l := by
  intro l hl
  rcases exCoord_eq l with rfl | rfl | rfl | rfl | rfl
  · exact h0 hl.symm
  · exact h1 hl.symm
  · exact h2 hl.symm
  · exact h3 hl.symm
  · exact h4 hl.symm

private lemma ySeed_eq_mk (ζ δ a0 a1 a2 a3 c0 c1 c2 c3 c4 : ℕ)
    (ha0 : a0 = if 0 < ζ then 4 else 0) (ha1 : a1 = if 1 < ζ then 3 else 0)
    (ha2 : a2 = if 2 < ζ then 1 else 0) (ha3 : a3 = if 3 < ζ then 3 else 0)
    (hc0 : c0 = if 0 < δ then 3 else 0) (hc1 : c1 = if 1 < δ then 2 else 0)
    (hc2 : c2 = if 2 < δ then 10 else 0) (hc3 : c3 = if 3 < δ then 1 else 0)
    (hc4 : c4 = if 4 < δ then 15 else 0)
    (pa0 : a0 ≤ 4) (pa1 : a1 ≤ 3) (pa2 : a2 ≤ 1) (pa3 : a3 ≤ 3)
    (pc0 : c0 ≤ 3) (pc1 : c1 ≤ 2) (pc2 : c2 ≤ 10) (pc3 : c3 ≤ 1) (pc4 : c4 ≤ 15) :
    ySeed examplePop ζ δ =
      mkExampleState a0 a1 a2 a3 c0 c1 c2 c3 c4 pa0 pa1 pa2 pa3 pc0 pc1 pc2 pc3 pc4 := by
  ext k
  · rcases exAnti_eq k with rfl | rfl | rfl | rfl <;> rw [ySeed_xAnti] <;> dsimp only
    · rw [examplePop_nAnti_vals.1]; exact ha0.symm
    · rw [examplePop_nAnti_vals.2.1]; exact ha1.symm
    · rw [examplePop_nAnti_vals.2.2.1]; exact ha2.symm
    · rw [examplePop_nAnti_vals.2.2.2]; exact ha3.symm
  · rcases exCoord_eq k with rfl | rfl | rfl | rfl | rfl <;> rw [ySeed_xCoord] <;> dsimp only
    · rw [examplePop_nCoord_vals.1]; exact hc0.symm
    · rw [examplePop_nCoord_vals.2.1]; exact hc1.symm
    · rw [examplePop_nCoord_vals.2.2.1]; exact hc2.symm
    · rw [examplePop_nCoord_vals.2.2.2.1]; exact hc3.symm
    · rw [examplePop_nCoord_vals.2.2.2.2]; exact hc4.symm

private lemma zSeed_eq_mk (ζ δ a0 a1 a2 a3 c0 c1 c2 c3 c4 : ℕ)
    (ha0 : a0 = if 0 < etaBench examplePop ζ δ - 1 then 4 else 0)
    (ha1 : a1 = if 1 < etaBench examplePop ζ δ - 1 then 3 else 0)
    (ha2 : a2 = if 2 < etaBench examplePop ζ δ - 1 then 1 else 0)
    (ha3 : a3 = if 3 < etaBench examplePop ζ δ - 1 then 3 else 0)
    (hc0 : c0 = if 0 < etaCoordBench examplePop ζ δ - 1 then 3 else 0)
    (hc1 : c1 = if 1 < etaCoordBench examplePop ζ δ - 1 then 2 else 0)
    (hc2 : c2 = if 2 < etaCoordBench examplePop ζ δ - 1 then 10 else 0)
    (hc3 : c3 = if 3 < etaCoordBench examplePop ζ δ - 1 then 1 else 0)
    (hc4 : c4 = if 4 < etaCoordBench examplePop ζ δ - 1 then 15 else 0)
    (pa0 : a0 ≤ 4) (pa1 : a1 ≤ 3) (pa2 : a2 ≤ 1) (pa3 : a3 ≤ 3)
    (pc0 : c0 ≤ 3) (pc1 : c1 ≤ 2) (pc2 : c2 ≤ 10) (pc3 : c3 ≤ 1) (pc4 : c4 ≤ 15) :
    zSeed examplePop ζ δ =
      mkExampleState a0 a1 a2 a3 c0 c1 c2 c3 c4 pa0 pa1 pa2 pa3 pc0 pc1 pc2 pc3 pc4 := by
  ext k
  · rcases exAnti_eq k with rfl | rfl | rfl | rfl <;> rw [zSeed_xAnti] <;> dsimp only
    · rw [examplePop_nAnti_vals.1]; exact ha0.symm
    · rw [examplePop_nAnti_vals.2.1]; exact ha1.symm
    · rw [examplePop_nAnti_vals.2.2.1]; exact ha2.symm
    · rw [examplePop_nAnti_vals.2.2.2]; exact ha3.symm
  · rcases exCoord_eq k with rfl | rfl | rfl | rfl | rfl <;> rw [zSeed_xCoord] <;> dsimp only
    · rw [examplePop_nCoord_vals.1]; exact hc0.symm
    · rw [examplePop_nCoord_vals.2.1]; exact hc1.symm
    · rw [examplePop_nCoord_vals.2.2.1]; exact hc2.symm
    · rw [examplePop_nCoord_vals.2.2.2.1]; exact hc3.symm
    · rw [examplePop_nCoord_vals.2.2.2.2]; exact hc4.symm

private lemma uc_full_all (s3 s4 s5 s6 s7 s8 : State examplePop)
    (h1 : updateAllCoord ⟨0, by decide⟩ s3 = s4)
    (h2 : updateAllCoord ⟨1, by decide⟩ s4 = s5)
    (h3 : updateAllCoord ⟨2, by decide⟩ s5 = s6)
    (h4 : updateAllCoord ⟨3, by decide⟩ s6 = s7)
    (h5 : updateAllCoord ⟨4, by decide⟩ s7 = s8) :
    coordRTL s3 = s8 :=
  coordRTL_examplePop_eq s3 s4 s5 s6 s7 s8 h1 h2 h3 h4 h5

private lemma yTilde_2_0_eq :
    yTilde examplePop 2 0 = mkExampleState 4 3 1 1 3 2 10 1 15 := by
  let s0 := mkExampleState 4 3 0 0 0 0 0 0 0
  let s1 := mkExampleState 4 3 0 1 0 0 0 0 0
  let s2 := mkExampleState 4 3 1 1 0 0 0 0 0
  let s3 := mkExampleState 4 3 1 1 3 0 0 0 0
  let s4 := mkExampleState 4 3 1 1 3 2 0 0 0
  let s5 := mkExampleState 4 3 1 1 3 2 10 0 0
  let s6 := mkExampleState 4 3 1 1 3 2 10 1 0
  let s7 := mkExampleState 4 3 1 1 3 2 10 1 15
  have hy0 : ySeed examplePop 2 0 = s0 := ySeed_eq_mk 2 0 4 3 0 0 0 0 0 0 0
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hhat : yHat examplePop 2 0 = s2 := by
    rw [yHat_def, hy0]
    refine antiRTL_examplePop_eq s0 s1 s2 s2 s2 ?_ ?_ ?_ ?_
    · exact ua_le ⟨3, by decide⟩ ex_tauAnti_3 (by simp [s0]) rfl
        (exAnti_ne (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h))
        (Or.inr ⟨by decide, by decide,
          by have hs0 : s0.numA = 7 := by simp [s0]
             rw [hs0]; change 7 + (1 - 0) = 8; rfl⟩)
    · exact ua_le ⟨2, by decide⟩ ex_tauAnti_2 (by simp [s1]) rfl
        (exAnti_ne (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl))
        (Or.inl ⟨rfl, by have hs1 : s1.numA = 8 := by simp [s1]
                         rw [hs1, examplePop_nAnti_vals.2.2.1]; change 8 + (1 - 0) ≤ 9; omega⟩)
    · exact ua_self_nAnti ⟨1, by decide⟩ s2 ex_tauAnti_1 rfl (by simp [s2])
    · exact ua_self_nAnti ⟨0, by decide⟩ s2 ex_tauAnti_0 rfl (by simp [s2])
  rw [yTilde_def, hhat]
  refine uc_full_all s2 s3 s4 s5 s6 s7 ?_ ?_ ?_ ?_ ?_
  · exact uc_nCoord ⟨0, by decide⟩ ex_tauCoord_0 (Or.inr ⟨rfl, by simp [s2]⟩) rfl
      (exCoord_ne (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))
      rfl
  · exact uc_nCoord ⟨1, by decide⟩ ex_tauCoord_1 (Or.inr ⟨rfl, by simp [s3]⟩) rfl
      (exCoord_ne (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))
      rfl
  · exact uc_nCoord ⟨2, by decide⟩ ex_tauCoord_2 (Or.inr ⟨rfl, by simp [s4]⟩) rfl
      (exCoord_ne (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl))
      rfl
  · exact uc_nCoord ⟨3, by decide⟩ ex_tauCoord_3 (Or.inr ⟨rfl, by simp [s5]⟩) rfl
      (exCoord_ne (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl))
      rfl
  · exact uc_nCoord ⟨4, by decide⟩ ex_tauCoord_4 (Or.inr ⟨rfl, by simp [s6]⟩) rfl
      (exCoord_ne (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h))
      rfl

private lemma yTilde_2_1_eq :
    yTilde examplePop 2 1 = mkExampleState 4 3 0 0 3 2 0 0 0 := by
  let s0 := mkExampleState 4 3 0 0 3 0 0 0 0
  let s1 := mkExampleState 4 3 0 0 3 2 0 0 0
  have hy0 : ySeed examplePop 2 1 = s0 := ySeed_eq_mk 2 1 4 3 0 0 3 0 0 0 0
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hhat : yHat examplePop 2 1 = s0 := by
    rw [yHat_def, hy0]
    exact antiRTL_examplePop_eq s0 s0 s0 s0 s0
      (ua_self_zero ⟨3, by decide⟩ s0 ex_tauAnti_3 rfl (by simp [s0]))
      (ua_self_zero ⟨2, by decide⟩ s0 ex_tauAnti_2 rfl (by simp [s0]))
      (ua_self_nAnti ⟨1, by decide⟩ s0 ex_tauAnti_1 rfl (by simp [s0]))
      (ua_self_nAnti ⟨0, by decide⟩ s0 ex_tauAnti_0 rfl (by simp [s0]))
  rw [yTilde_def, hhat]
  refine uc_full_all s0 s0 s1 s1 s1 s1
    (uc_self_nCoord ⟨0, by decide⟩ s0 ex_tauCoord_0 rfl (by simp [s0])) ?_
    (uc_self_zero ⟨2, by decide⟩ s1 ex_tauCoord_2 rfl (by simp [s1]))
    (uc_self_zero ⟨3, by decide⟩ s1 ex_tauCoord_3 rfl (by simp [s1]))
    (uc_self_zero ⟨4, by decide⟩ s1 ex_tauCoord_4 rfl (by simp [s1]))
  exact uc_nCoord ⟨1, by decide⟩ ex_tauCoord_1 (Or.inr ⟨rfl, by simp [s0]⟩) rfl
    (exCoord_ne (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)) rfl

private lemma yTilde_3_0_eq :
    yTilde examplePop 3 0 = mkExampleState 4 3 1 0 3 2 0 0 0 := by
  let s0 := mkExampleState 4 3 1 0 0 0 0 0 0
  let s1 := mkExampleState 4 3 1 0 3 0 0 0 0
  let s2 := mkExampleState 4 3 1 0 3 2 0 0 0
  have hy0 : ySeed examplePop 3 0 = s0 := ySeed_eq_mk 3 0 4 3 1 0 0 0 0 0 0
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hhat : yHat examplePop 3 0 = s0 := by
    rw [yHat_def, hy0]
    exact antiRTL_examplePop_eq s0 s0 s0 s0 s0
      (ua_self_zero ⟨3, by decide⟩ s0 ex_tauAnti_3 rfl (by simp [s0]))
      (ua_self_nAnti ⟨2, by decide⟩ s0 ex_tauAnti_2 rfl (by simp [s0]))
      (ua_self_nAnti ⟨1, by decide⟩ s0 ex_tauAnti_1 rfl (by simp [s0]))
      (ua_self_nAnti ⟨0, by decide⟩ s0 ex_tauAnti_0 rfl (by simp [s0]))
  rw [yTilde_def, hhat]
  refine uc_full_all s0 s1 s2 s2 s2 s2 ?_ ?_
    (uc_self_zero ⟨2, by decide⟩ s2 ex_tauCoord_2 rfl (by simp [s2]))
    (uc_self_zero ⟨3, by decide⟩ s2 ex_tauCoord_3 rfl (by simp [s2]))
    (uc_self_zero ⟨4, by decide⟩ s2 ex_tauCoord_4 rfl (by simp [s2]))
  · exact uc_nCoord ⟨0, by decide⟩ ex_tauCoord_0 (Or.inr ⟨rfl, by simp [s0]⟩) rfl
      (exCoord_ne (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))
      rfl
  · exact uc_nCoord ⟨1, by decide⟩ ex_tauCoord_1 (Or.inr ⟨rfl, by simp [s1]⟩) rfl
      (exCoord_ne (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))
      rfl

end PrivateHelpers

/-! ### Section 5: Computing $\Delta(\zeta)$ and $\Psi$ for `examplePop` -/

/-- For $\zeta = 1$, $\Delta(1) = \{0, 1, 3\}$ (`main.tex` line 1302). -/
theorem DeltaSet_examplePop_1 : DeltaSet examplePop 1 = ({0, 1, 3} : Set ℕ) := by
  ext δ
  rw [mem_DeltaSet_iff, examplePop_b', examplePop_sumNAntiLt, examplePop_sumNCoordLt]
  rcases examplePop_tauAntiExt_vals with ⟨_, hA1, _⟩
  rcases examplePop_tauCoordExt_vals with ⟨hC0, hC1, hC2, hC3, hC4, hC5, _⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hδ, hlo, hhi⟩
    rcases (by omega : δ = 0 ∨ δ = 1 ∨ δ = 2 ∨ δ = 3 ∨ δ = 4 ∨ δ = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · rw [hC2] at hlo; norm_num at hlo
    · simp
    · rw [hA1] at hhi; norm_num at hhi
    · rw [hA1] at hhi; norm_num at hhi
  · rintro (rfl | rfl | rfl)
    · refine ⟨by decide, ?_, ?_⟩ <;> [rw [hC0]; rw [hA1]] <;> norm_num
    · refine ⟨by decide, ?_, ?_⟩ <;> [rw [hC1]; rw [hA1]] <;> norm_num
    · refine ⟨by decide, ?_, ?_⟩ <;> [rw [hC3]; rw [hA1]] <;> norm_num

/-- Evaluation of $\tilde{\mathbf{y}}^{1,0}$ and exclusion $(1, 0) \notin \Psi$. -/
theorem yTilde_examplePop_1_0 :
    yTilde examplePop 1 0 = mkExampleState 4 2 1 3 3 2 10 1 15 ∧
      (1, 0) ∉ PsiSet examplePop := by
  let s0 := mkExampleState 4 0 0 0 0 0 0 0 0
  let s1 := mkExampleState 4 0 0 3 0 0 0 0 0
  let s2 := mkExampleState 4 0 1 3 0 0 0 0 0
  let s3 := mkExampleState 4 2 1 3 0 0 0 0 0
  let s4 := mkExampleState 4 2 1 3 3 0 0 0 0
  let s5 := mkExampleState 4 2 1 3 3 2 0 0 0
  let s6 := mkExampleState 4 2 1 3 3 2 10 0 0
  let s7 := mkExampleState 4 2 1 3 3 2 10 1 0
  let s8 := mkExampleState 4 2 1 3 3 2 10 1 15
  have hy0 : ySeed examplePop 1 0 = s0 := ySeed_eq_mk 1 0 4 0 0 0 0 0 0 0 0
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hhat : yHat examplePop 1 0 = s3 := by
    rw [yHat_def, hy0]
    refine antiRTL_examplePop_eq s0 s1 s2 s3 s3 ?_ ?_ ?_ ?_
    · exact ua_le ⟨3, by decide⟩ ex_tauAnti_3 (by simp [s0]) rfl
        (exAnti_ne (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h))
        (Or.inl ⟨rfl,
          by have hs0 : s0.numA = 4 := by simp [s0]
             rw [hs0, examplePop_nAnti_vals.2.2.2]; change 4 + (3 - 0) ≤ 8; omega⟩)
    · exact ua_le ⟨2, by decide⟩ ex_tauAnti_2 (by simp [s1]) rfl
        (exAnti_ne (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl))
        (Or.inl ⟨rfl,
          by have hs1 : s1.numA = 7 := by simp [s1]
             rw [hs1, examplePop_nAnti_vals.2.2.1]; change 7 + (1 - 0) ≤ 9; omega⟩)
    · exact ua_le ⟨1, by decide⟩ ex_tauAnti_1 (by simp [s2]) rfl
        (exAnti_ne (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl))
        (Or.inr ⟨by decide, by decide,
          by have hs2 : s2.numA = 8 := by simp [s2]
             rw [hs2]; change 8 + (2 - 0) = 10; rfl⟩)
    · exact ua_self_nAnti ⟨0, by decide⟩ s3 ex_tauAnti_0 rfl (by simp [s3])
  have htilde : yTilde examplePop 1 0 = s8 := by
    rw [yTilde_def, hhat]
    refine uc_full_all s3 s4 s5 s6 s7 s8 ?_ ?_ ?_ ?_ ?_
    · exact uc_nCoord ⟨0, by decide⟩ ex_tauCoord_0 (Or.inr ⟨rfl, by simp [s3]⟩) rfl
        (exCoord_ne (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun _ ↦ rfl)) rfl
    · exact uc_nCoord ⟨1, by decide⟩ ex_tauCoord_1 (Or.inr ⟨rfl, by simp [s4]⟩) rfl
        (exCoord_ne (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun _ ↦ rfl)) rfl
    · exact uc_nCoord ⟨2, by decide⟩ ex_tauCoord_2 (Or.inr ⟨rfl, by simp [s5]⟩) rfl
        (exCoord_ne (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl)
          (fun _ ↦ rfl)) rfl
    · exact uc_nCoord ⟨3, by decide⟩ ex_tauCoord_3 (Or.inr ⟨rfl, by simp [s6]⟩) rfl
        (exCoord_ne (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h)
          (fun _ ↦ rfl)) rfl
    · exact uc_nCoord ⟨4, by decide⟩ ex_tauCoord_4 (Or.inr ⟨rfl, by simp [s7]⟩) rfl
        (exCoord_ne (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun h ↦ absurd rfl h)) rfl
  refine ⟨htilde, fun hmem ↦ ?_⟩
  have hhi := ((mem_PsiSet_iff examplePop (1, 0)).mp hmem).2.2.2
  rw [htilde, examplePop_tauAntiExt_vals.2.1] at hhi
  have hnum : s8.numA = 41 := by simp [s8]
  rw [hnum] at hhi
  norm_num at hhi

/-- Evaluation of $\tilde{\mathbf{y}}^{1,3}$ and exclusion $(1, 3) \notin \Psi$. -/
theorem yTilde_examplePop_1_3 :
    yTilde examplePop 1 3 = mkExampleState 4 0 0 0 3 2 10 1 0 ∧
      (1, 3) ∉ PsiSet examplePop := by
  let s0 := mkExampleState 4 0 0 0 3 2 10 0 0
  let s1 := mkExampleState 4 0 0 0 3 2 10 1 0
  have hy0 : ySeed examplePop 1 3 = s0 := ySeed_eq_mk 1 3 4 0 0 0 3 2 10 0 0
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hhat : yHat examplePop 1 3 = s0 := by
    rw [yHat_def, hy0]
    exact antiRTL_examplePop_eq s0 s0 s0 s0 s0
      (ua_self_zero ⟨3, by decide⟩ s0 ex_tauAnti_3 rfl (by simp [s0]))
      (ua_self_zero ⟨2, by decide⟩ s0 ex_tauAnti_2 rfl (by simp [s0]))
      (ua_self_zero ⟨1, by decide⟩ s0 ex_tauAnti_1 rfl (by simp [s0]))
      (ua_self_nAnti ⟨0, by decide⟩ s0 ex_tauAnti_0 rfl (by simp [s0]))
  have htilde : yTilde examplePop 1 3 = s1 := by
    rw [yTilde_def, hhat]
    refine uc_full_all s0 s0 s0 s0 s1 s1
      (uc_self_nCoord ⟨0, by decide⟩ s0 ex_tauCoord_0 rfl (by simp [s0]))
      (uc_self_nCoord ⟨1, by decide⟩ s0 ex_tauCoord_1 rfl (by simp [s0]))
      (uc_self_nCoord ⟨2, by decide⟩ s0 ex_tauCoord_2 rfl (by simp [s0])) ?_
      (uc_self_zero ⟨4, by decide⟩ s1 ex_tauCoord_4 rfl (by simp [s1]))
    exact uc_nCoord ⟨3, by decide⟩ ex_tauCoord_3 (Or.inr ⟨rfl, by simp [s0]⟩) rfl
      (exCoord_ne (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl))
      rfl
  refine ⟨htilde, fun hmem ↦ ?_⟩
  have hhi := ((mem_PsiSet_iff examplePop (1, 3)).mp hmem).2.2.2
  rw [htilde, examplePop_tauAntiExt_vals.2.1] at hhi
  have hnum : s1.numA = 20 := by simp [s1]
  rw [hnum] at hhi
  norm_num at hhi

/-- Exact evaluation of $\hat{\mathbf{y}}^{1,1}, \tilde{\mathbf{y}}^{1,1}, \eta, \eta',
\hat{\mathbf{z}}^{1,1}, \tilde{\mathbf{z}}^{1,1}, \zeta'$, and membership $(1, 1) \in \Psi$. -/
theorem benchmarks_examplePop_1_1 :
    yHat examplePop 1 1 = mkExampleState 4 1 1 1 3 0 0 0 0 ∧
      yTilde examplePop 1 1 = mkExampleState 4 1 1 1 3 2 0 0 0 ∧
      (1, 1) ∈ PsiSet examplePop ∧
      etaBench examplePop 1 1 = 5 ∧
      etaCoordBench examplePop 1 1 = 3 ∧
      zHat examplePop 1 1 = mkExampleState 4 0 0 0 3 2 0 0 0 ∧
      zTilde examplePop 1 1 = mkExampleState 4 0 0 0 3 0 0 0 0 ∧
      zetaCoordBench examplePop 1 1 = 1 := by
  let s0 := mkExampleState 4 0 0 0 3 0 0 0 0
  let s1 := mkExampleState 4 0 0 1 3 0 0 0 0
  let s2 := mkExampleState 4 0 1 1 3 0 0 0 0
  let s3 := mkExampleState 4 1 1 1 3 0 0 0 0
  let s4 := mkExampleState 4 1 1 1 3 2 0 0 0
  have hy0 : ySeed examplePop 1 1 = s0 := ySeed_eq_mk 1 1 4 0 0 0 3 0 0 0 0
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hhat : yHat examplePop 1 1 = s3 := by
    rw [yHat_def, hy0]
    refine antiRTL_examplePop_eq s0 s1 s2 s3 s3 ?_ ?_ ?_ ?_
    · exact ua_le ⟨3, by decide⟩ ex_tauAnti_3 (by simp [s0]) rfl
        (exAnti_ne (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h))
        (Or.inr ⟨by decide, by decide,
          by have hs0 : s0.numA = 7 := by simp [s0]
             rw [hs0]; change 7 + (1 - 0) = 8; rfl⟩)
    · exact ua_le ⟨2, by decide⟩ ex_tauAnti_2 (by simp [s1]) rfl
        (exAnti_ne (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl))
        (Or.inl ⟨rfl,
          by have hs1 : s1.numA = 8 := by simp [s1]
             rw [hs1, examplePop_nAnti_vals.2.2.1]; change 8 + (1 - 0) ≤ 9; omega⟩)
    · exact ua_le ⟨1, by decide⟩ ex_tauAnti_1 (by simp [s2]) rfl
        (exAnti_ne (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl))
        (Or.inr ⟨by decide, by decide,
          by have hs2 : s2.numA = 9 := by simp [s2]
             rw [hs2]; change 9 + (1 - 0) = 10; rfl⟩)
    · exact ua_self_nAnti ⟨0, by decide⟩ s3 ex_tauAnti_0 rfl (by simp [s3])
  have htilde : yTilde examplePop 1 1 = s4 := by
    rw [yTilde_def, hhat]
    refine uc_full_all s3 s3 s4 s4 s4 s4
      (uc_self_nCoord ⟨0, by decide⟩ s3 ex_tauCoord_0 rfl (by simp [s3])) ?_
      (uc_self_zero ⟨2, by decide⟩ s4 ex_tauCoord_2 rfl (by simp [s4]))
      (uc_self_zero ⟨3, by decide⟩ s4 ex_tauCoord_3 rfl (by simp [s4]))
      (uc_self_zero ⟨4, by decide⟩ s4 ex_tauCoord_4 rfl (by simp [s4]))
    exact uc_nCoord ⟨1, by decide⟩ ex_tauCoord_1 (Or.inr ⟨rfl, by simp [s3]⟩) rfl
      (exCoord_ne (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))
      rfl
  have hpsi : (1, 1) ∈ PsiSet examplePop := by
    rw [mem_PsiSet_iff]
    have hnum : s4.numA = 12 := by simp [s4]
    refine ⟨by decide, ?_, ?_, ?_⟩
    · rw [DeltaSet_examplePop_1]; simp
    · rw [htilde, hnum, examplePop_tauAntiExt_vals.2.2.1]; norm_num
    · rw [htilde, hnum, examplePop_tauAntiExt_vals.2.1]; norm_num
  have heta : etaBench examplePop 1 1 = 5 := by
    rw [etaBench_def, hhat]
    have hb : examplePop.b = 4 := examplePop_b
    refine benchB_eq_of (by decide) (by decide) (fun i hi ↦ by omega)
      (fun _ ↦ ⟨by decide, by decide⟩)
  have hetaC : etaCoordBench examplePop 1 1 = 3 := by
    rw [etaCoordBench_def, htilde]
    refine benchC_eq_of (by decide) (by decide)
      (fun j hj ↦ by
        rcases exCoord_eq j with rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd hj (by decide) | rfl)
      (fun _ ↦ ⟨by decide, by decide⟩)
  let z0 := mkExampleState 4 3 1 3 3 2 0 0 0
  let z1 := mkExampleState 4 0 1 3 3 2 0 0 0
  let z2 := mkExampleState 4 0 0 3 3 2 0 0 0
  let z3 := mkExampleState 4 0 0 0 3 2 0 0 0
  have hz0 : zSeed examplePop 1 1 = z0 := by
    refine zSeed_eq_mk 1 1 4 3 1 3 3 2 0 0 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) <;>
    simp [heta, hetaC]
  have hzhat : zHat examplePop 1 1 = z3 := by
    rw [zHat_def, hz0]
    refine antiLTRFrom_2_examplePop_eq z0 z1 z2 z3 ?_ ?_ ?_
    · exact ua_gt ⟨1, by decide⟩ ex_tauAnti_1 (by simp [z0]) rfl
        (exAnti_ne (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl))
        (Or.inl ⟨rfl, by decide⟩)
    · exact ua_gt ⟨2, by decide⟩ ex_tauAnti_2 (by simp [z1]) rfl
        (exAnti_ne (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl))
        (Or.inl ⟨rfl, by decide⟩)
    · exact ua_gt ⟨3, by decide⟩ ex_tauAnti_3 (by simp [z2]) rfl
        (exAnti_ne (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h))
        (Or.inl ⟨rfl, by decide⟩)
  have hztilde : zTilde examplePop 1 1 = s0 := by
    rw [zTilde_def, hzhat]
    refine coordLTR_examplePop_eq z3 z3 z3 z3 s0 s0
      (uc_self_zero ⟨4, by decide⟩ z3 ex_tauCoord_4 rfl (by simp [z3]))
      (uc_self_zero ⟨3, by decide⟩ z3 ex_tauCoord_3 rfl (by simp [z3]))
      (uc_self_zero ⟨2, by decide⟩ z3 ex_tauCoord_2 rfl (by simp [z3])) ?_
      (uc_self_nCoord ⟨0, by decide⟩ s0 ex_tauCoord_0 rfl (by simp [s0]))
    exact uc_zero ⟨1, by decide⟩ ex_tauCoord_1 (Or.inl (by simp [z3])) rfl
      (exCoord_ne (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))
      rfl
  have hzetaC : zetaCoordBench examplePop 1 1 = 1 := by
    rw [zetaCoordBench_def, hztilde]
    refine benchD_eq_of (by decide)
      (fun j hj ↦ by
        rcases exCoord_eq j with rfl | rfl | rfl | rfl | rfl <;> first | rfl | (simp at hj))
      (fun _ ↦ ⟨by decide, by decide⟩)
  exact ⟨hhat, htilde, hpsi, heta, hetaC, hzhat, hztilde, hzetaC⟩

/-- Explicit inequality description of $\mathcal{I}_{1,1} = \mathcal{I}_{1,5,3,1}$
(`main.tex` lines 1365–1371). -/
theorem ISetPsi_examplePop_1_1_eq :
    ISetPsi examplePop 1 1 =
      { x ∈ XSet examplePop 1 5 3 1 |
        x.xAnti ⟨3, by decide⟩ ≤ 1 ∧
        x.xAnti ⟨1, by decide⟩ + x.xAnti ⟨2, by decide⟩ + x.xAnti ⟨3, by decide⟩ ≤ 3 } := by
  have hb := benchmarks_examplePop_1_1
  rw [ISetPsi_def, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.2.2]
  ext x
  rw [mem_ISet_iff, Set.mem_ofPred_eq]
  have hf2 : ⌊examplePop.tauAntiExt 2⌋ = 9 := examplePop_floor_tauAntiExt.2.2.1
  have hf3 : ⌊examplePop.tauAntiExt 3⌋ = 8 := examplePop_floor_tauAntiExt.2.2.2.1
  have hf4 : ⌊examplePop.tauAntiExt 4⌋ = 7 := examplePop_floor_tauAntiExt.2.2.2.2.1
  have hc1 : examplePop.sumNCoordLt 1 = 3 := examplePop_sumNCoordLt 1
  have hc2 : examplePop.sumNCoordLt 2 = 5 := examplePop_sumNCoordLt 2
  have ha1 : examplePop.sumNAntiLt 1 = 4 := examplePop_sumNAntiLt 1
  have hsum24 : sumXAntiIcc x 2 4 =
      x.xAnti ⟨1, by decide⟩ + x.xAnti ⟨2, by decide⟩ + x.xAnti ⟨3, by decide⟩ := by
    change ∑ i ∈ Finset.univ.filter
      (fun i : Fin examplePop.b ↦ 2 ≤ i.val + 1 ∧ i.val + 1 ≤ 4), x.xAnti i = _
    have hflt : Finset.univ.filter (fun i : Fin examplePop.b ↦ 2 ≤ i.val + 1 ∧ i.val + 1 ≤ 4) =
        {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
      ext i; rcases exAnti_eq i with rfl | rfl | rfl | rfl <;> decide
    rw [hflt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    omega
  have hsum34 : sumXAntiIcc x 3 4 = x.xAnti ⟨2, by decide⟩ + x.xAnti ⟨3, by decide⟩ := by
    change ∑ i ∈ Finset.univ.filter
      (fun i : Fin examplePop.b ↦ 3 ≤ i.val + 1 ∧ i.val + 1 ≤ 4), x.xAnti i = _
    have hflt : Finset.univ.filter (fun i : Fin examplePop.b ↦ 3 ≤ i.val + 1 ∧ i.val + 1 ≤ 4) =
        {⟨2, by decide⟩, ⟨3, by decide⟩} := by
      ext i; rcases exAnti_eq i with rfl | rfl | rfl | rfl <;> decide
    rw [hflt, Finset.sum_insert (by decide), Finset.sum_singleton]
  have hsum44 : sumXAntiIcc x 4 4 = x.xAnti ⟨3, by decide⟩ := by
    change ∑ i ∈ Finset.univ.filter
      (fun i : Fin examplePop.b ↦ 4 ≤ i.val + 1 ∧ i.val + 1 ≤ 4), x.xAnti i = _
    have hflt : Finset.univ.filter (fun i : Fin examplePop.b ↦ 4 ≤ i.val + 1 ∧ i.val + 1 ≤ 4) =
        {⟨3, by decide⟩} := by
      ext i; rcases exAnti_eq i with rfl | rfl | rfl | rfl <;> decide
    rw [hflt, Finset.sum_singleton]
  have hx3 : x.xAnti ⟨2, by decide⟩ ≤ 1 := by
    simpa [examplePop_nAnti_vals.2.2.1] using x.hxAnti ⟨2, by decide⟩
  constructor
  · rintro ⟨hx, hLR⟩
    have hL4 := (hLR 4 (by decide) (by decide)).1
    have hL2 := (hLR 2 (by decide) (by decide)).1
    rw [condL_iff, hc1, ha1, hsum44, hf4] at hL4
    rw [condL_iff, hc1, ha1, hsum24, hf2] at hL2
    exact ⟨hx, by omega, by omega⟩
  · rintro ⟨hx, h4, h24⟩
    refine ⟨hx, fun i hi1 hi2 ↦ ?_⟩
    rcases (by omega : i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl
    · rw [condL_iff, condR_iff, hc1, hc2, ha1, hsum24, hf2]
      have hn : examplePop.sumNAntiIcc (2 + 1) (5 - 1) = 4 := by decide
      rw [hn]; exact ⟨by omega, by omega⟩
    · rw [condL_iff, condR_iff, hc1, hc2, ha1, hsum34, hf3]
      have hn : examplePop.sumNAntiIcc (3 + 1) (5 - 1) = 3 := by decide
      rw [hn]; exact ⟨by omega, by omega⟩
    · rw [condL_iff, condR_iff, hc1, hc2, ha1, hsum44, hf4]
      have hn : examplePop.sumNAntiIcc (4 + 1) (5 - 1) = 0 := by decide
      rw [hn]; exact ⟨by omega, by omega⟩

private lemma mem_ISetPsi_1_1_of_coords (x : State examplePop)
    (ha0 : x.xAnti ⟨0, by decide⟩ = 4)
    (hc0 : x.xCoord ⟨0, by decide⟩ = 3)
    (hc2 : x.xCoord ⟨2, by decide⟩ = 0)
    (hc3 : x.xCoord ⟨3, by decide⟩ = 0)
    (hc4 : x.xCoord ⟨4, by decide⟩ = 0)
    (h4 : x.xAnti ⟨3, by decide⟩ ≤ 1)
    (h24 : x.xAnti ⟨1, by decide⟩ + x.xAnti ⟨2, by decide⟩ + x.xAnti ⟨3, by decide⟩ ≤ 3) :
    x ∈ ISetPsi examplePop 1 1 := by
  rw [ISetPsi_examplePop_1_1_eq]
  have hb : examplePop.b = 4 := examplePop_b
  refine ⟨⟨fun i hi ↦ by
      rcases exAnti_eq i with rfl | rfl | rfl | rfl
      · exact ha0.trans examplePop_nAnti_vals.1.symm
      · simp at hi
      · simp at hi
      · simp at hi,
    fun i hi ↦ by omega,
    fun j hj ↦ by
      rcases exCoord_eq j with rfl | rfl | rfl | rfl | rfl
      · exact hc0.trans examplePop_nCoord_vals.1.symm
      · simp at hj
      · simp at hj
      · simp at hj
      · simp at hj,
    fun j hj ↦ by
      rcases exCoord_eq j with rfl | rfl | rfl | rfl | rfl
      · simp at hj
      · simp at hj
      · exact hc2
      · exact hc3
      · exact hc4⟩, h4, h24⟩

/-- The positively invariant set $\mathcal{I}_{1,1} = \mathcal{I}_{1,5,3,1}$ has exact cardinality
`36` (`main.tex` line 1372) and contains `exampleInit0` and every state of `tab1PeriodicTraj`. -/
theorem ISetPsi_examplePop_1_1_card_and_traj :
    (∃ S : Finset (State examplePop), S.card = 36 ∧
        (S : Set (State examplePop)) = ISetPsi examplePop 1 1) ∧
      exampleInit0 ∈ ISetPsi examplePop 1 1 ∧
      (∀ k : Fin 17, tab1State k ∈ ISetPsi examplePop 1 1) ∧
      (∀ t : ℕ, tab1PeriodicTraj t ∈ ISetPsi examplePop 1 1) := by
  let P0 : Finset (Fin 4 × Fin 2 × Fin 2 × Fin 3) :=
    Finset.univ.filter fun p ↦ p.1.val + p.2.1.val + p.2.2.1.val ≤ 3
  let f : Fin 4 × Fin 2 × Fin 2 × Fin 3 → State examplePop := fun p ↦
    mkExampleState 4 p.1.val p.2.1.val p.2.2.1.val 3 p.2.2.2.val 0 0 0
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hinj : Function.Injective f := by
    intro p q hpq
    have ha1 := congrArg (fun x : State examplePop ↦ x.xAnti ⟨1, by decide⟩) hpq
    have ha2 := congrArg (fun x : State examplePop ↦ x.xAnti ⟨2, by decide⟩) hpq
    have ha3 := congrArg (fun x : State examplePop ↦ x.xAnti ⟨3, by decide⟩) hpq
    have hc1 := congrArg (fun x : State examplePop ↦ x.xCoord ⟨1, by decide⟩) hpq
    ext <;> [exact ha1; exact ha2; exact ha3; exact hc1]
  have hP0_card : P0.card = 36 := by decide
  have hset : ((P0.image f : Finset (State examplePop)) : Set (State examplePop)) =
      ISetPsi examplePop 1 1 := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      P0]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hfp : (f p).xAnti ⟨3, by decide⟩ = p.2.2.1.val := rfl
      have hfp1 : (f p).xAnti ⟨1, by decide⟩ = p.1.val := rfl
      have hfp2 : (f p).xAnti ⟨2, by decide⟩ = p.2.1.val := rfl
      exact mem_ISetPsi_1_1_of_coords (f p) rfl rfl rfl rfl rfl
        (by rw [hfp]; omega) (by rw [hfp1, hfp2, hfp]; omega)
    · intro hx
      rw [ISetPsi_examplePop_1_1_eq] at hx
      rcases hx with ⟨⟨hxA0, _, hxC0, hxC5⟩, h4, h24⟩
      have hx1 : x.xAnti ⟨1, by decide⟩ < 4 := by
        have := x.hxAnti ⟨1, by decide⟩; rw [examplePop_nAnti_vals.2.1] at this; omega
      have hx2 : x.xAnti ⟨2, by decide⟩ < 2 := by
        have := x.hxAnti ⟨2, by decide⟩; rw [examplePop_nAnti_vals.2.2.1] at this; omega
      have hx3 : x.xAnti ⟨3, by decide⟩ < 2 := Nat.lt_succ_of_le h4
      have hxc1 : x.xCoord ⟨1, by decide⟩ < 3 := by
        have := x.hxCoord ⟨1, by decide⟩; rw [examplePop_nCoord_vals.2.1] at this; omega
      refine ⟨(⟨x.xAnti ⟨1, by decide⟩, hx1⟩, ⟨x.xAnti ⟨2, by decide⟩, hx2⟩,
          ⟨x.xAnti ⟨3, by decide⟩, hx3⟩, ⟨x.xCoord ⟨1, by decide⟩, hxc1⟩), h24, ?_⟩
      ext k
      · rcases exAnti_eq k with rfl | rfl | rfl | rfl
        · exact ((hxA0 ⟨0, by decide⟩ (by decide)).trans examplePop_nAnti_vals.1).symm
        · rfl
        · rfl
        · rfl
      · rcases exCoord_eq k with rfl | rfl | rfl | rfl | rfl
        · exact ((hxC0 ⟨0, by decide⟩ (by decide)).trans examplePop_nCoord_vals.1).symm
        · rfl
        · exact (hxC5 ⟨2, by decide⟩ (by decide)).symm
        · exact (hxC5 ⟨3, by decide⟩ (by decide)).symm
        · exact (hxC5 ⟨4, by decide⟩ (by decide)).symm
  have hinit : exampleInit0 ∈ ISetPsi examplePop 1 1 :=
    mem_ISetPsi_1_1_of_coords exampleInit0 rfl rfl rfl rfl rfl (by decide) (by decide)
  have htab : ∀ k : Fin 17, tab1State k ∈ ISetPsi examplePop 1 1 := by
    intro k
    refine mem_ISetPsi_1_1_of_coords (tab1State k) (by fin_cases k <;> rfl)
      (by fin_cases k <;> rfl) (by fin_cases k <;> rfl) (by fin_cases k <;> rfl)
      (by fin_cases k <;> rfl) (by fin_cases k <;> decide) (by fin_cases k <;> decide)
  exact ⟨⟨P0.image f, (Finset.card_image_of_injective P0 hinj).trans hP0_card, hset⟩,
    hinit, htab, fun t ↦ by rw [tab1PeriodicTraj_def]; exact htab _⟩

/-- Corollary  instantiated at `(1, 1)` on `examplePop` gives
the interval `[6, 13]` (`6 ≤ (traj t).numA ≤ 13`), while membership in `ISetPsi examplePop 1 1`
ensures at least `7` $\mathtt{A}$-players (`n_1 + n'_1 = 7`). -/
theorem examplePop_1_1_numA_bounds {traj : ℕ → State examplePop} (htraj : IsTrajectory traj)
    (h0 : traj 0 ∈ ISetPsi examplePop 1 1) (t : ℕ) :
    6 ≤ (traj t).numA ∧ (traj t).numA ≤ 13 ∧ 7 ≤ (traj t).numA := by
  have hb := benchmarks_examplePop_1_1
  have hcor := cor_exremumNumberOfAPlayers hb.2.2.1 htraj h0 t
  rw [hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.2.2] at hcor
  rcases examplePop_ceil_tauCoordExt with ⟨_, hC1, _, hC3, _⟩
  rcases examplePop_floor_tauAntiExt with ⟨_, hA1, _, _, _, hA5⟩
  rw [hC1, hA5, hC3, hA1] at hcor
  have hmem : traj t ∈ ISetPsi examplePop 1 1 :=
    (isPosInvariant_iff_trajectory _).mp (th1 hb.2.2.1) traj htraj h0 t
  rw [ISetPsi_examplePop_1_1_eq] at hmem
  have hxA0 : (traj t).xAnti ⟨0, by decide⟩ = 4 :=
    (hmem.1.1 ⟨0, by decide⟩ (by decide)).trans examplePop_nAnti_vals.1
  have hxC0 : (traj t).xCoord ⟨0, by decide⟩ = 3 :=
    (hmem.1.2.2.1 ⟨0, by decide⟩ (by decide)).trans examplePop_nCoord_vals.1
  have hleA : (traj t).xAnti ⟨0, by decide⟩ ≤ ∑ i, (traj t).xAnti i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
  have hleC : (traj t).xCoord ⟨0, by decide⟩ ≤ ∑ j, (traj t).xCoord j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
  have hnum_def := State.numA_def (traj t)
  omega

/-- Refutation of the literal `benchB` (`\o`) conclusion in Lemma  (`main.tex`
line 919): along `tab1PeriodicTraj` starting in `ISetPsi examplePop 1 1`, `1 ≤ benchA` holds at
every step, yet at `t = 13` we have `benchB (tab1PeriodicTraj 13) = 5 > 3 = etaCoordBench`. -/
theorem tab1PeriodicTraj_benchB_at_13 :
    (∀ t : ℕ, 1 ≤ benchA (tab1PeriodicTraj t)) ∧
      benchB (tab1PeriodicTraj 13) = 5 ∧ etaCoordBench examplePop 1 1 = 3 := by
  have htraj := ISetPsi_examplePop_1_1_card_and_traj.2.2.2
  refine ⟨fun t ↦ ?_, ?_, benchmarks_examplePop_1_1.2.2.2.2.1⟩
  · have ht := htraj t
    rw [ISetPsi_examplePop_1_1_eq] at ht
    exact (le_benchA_iff _ (by decide)).mpr ht.1.1
  · have hb : examplePop.b = 4 := examplePop_b
    refine benchB_eq_of (by decide) (by decide) (fun i hi ↦ by omega) (fun _ ↦ ⟨by decide, ?_⟩)
    rw [tab1PeriodicTraj_def]
    decide

/-- Formal negation of the literal Lemma  statement (`benchB ≤ etaCoordBench`). -/
theorem not_lem90_literal_benchB :
    ¬ ∀ (P : Population) (ζ δ : ℕ), (ζ, δ) ∈ PsiSet P →
      ∀ (traj : ℕ → State P), IsTrajectory traj → traj 0 ∈ ISetPsi P ζ δ →
      ∀ (T : ℕ), (∀ t ≤ T, ζ ≤ benchA (traj t)) →
      ∀ t ≤ T, benchB (traj t) ≤ etaCoordBench P ζ δ := by
  intro hall
  have h0 : tab1PeriodicTraj 0 ∈ ISetPsi examplePop 1 1 :=
    ISetPsi_examplePop_1_1_card_and_traj.2.2.2 0
  have h13 := hall examplePop 1 1 benchmarks_examplePop_1_1.2.2.1 tab1PeriodicTraj
    isTrajectory_tab1PeriodicTraj h0 13 (fun t _ ↦ tab1PeriodicTraj_benchB_at_13.1 t) 13 le_rfl
  rw [tab1PeriodicTraj_benchB_at_13.2.1, tab1PeriodicTraj_benchB_at_13.2.2] at h13
  omega

/-- Section 5 erratum (`main.tex` line 1397): under the literal definition of $\Delta(\zeta)$ with
$\tau'_0 = -2$ (`main.tex` line 627), $\delta = 0$ satisfies $\Delta(0)$, so
$\Delta(0) = \{0, 3, 5\}$ rather than $\{3, 5\}$. -/
theorem DeltaSet_examplePop_0 : DeltaSet examplePop 0 = ({0, 3, 5} : Set ℕ) := by
  ext δ
  rw [mem_DeltaSet_iff, examplePop_b', examplePop_sumNAntiLt, examplePop_sumNCoordLt]
  rcases examplePop_tauAntiExt_vals with ⟨hA0, _⟩
  rcases examplePop_tauCoordExt_vals with ⟨hC0, hC1, hC2, hC3, hC4, hC5, _⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hδ, hlo, hhi⟩
    rcases (by omega : δ = 0 ∨ δ = 1 ∨ δ = 2 ∨ δ = 3 ∨ δ = 4 ∨ δ = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · rw [hC1] at hlo; norm_num at hlo
    · rw [hC2] at hlo; norm_num at hlo
    · simp
    · rw [hC4] at hlo; norm_num at hlo
    · simp
  · rintro (rfl | rfl | rfl)
    · refine ⟨by decide, ?_, ?_⟩ <;> [rw [hC0]; rw [hA0]] <;> norm_num
    · refine ⟨by decide, ?_, ?_⟩ <;> [rw [hC3]; rw [hA0]] <;> norm_num
    · refine ⟨by decide, ?_, ?_⟩ <;> [rw [hC5]; rw [hA0]] <;> norm_num

/-- Section 5 erratum (`main.tex` lines 1397 and 1485): $(0, 0) \in \Psi$ for `examplePop`,
giving benchmarks $(0, 5, 6, 5)$ and the empty invariant set $\mathcal{I}_{0,0} = \emptyset$. -/
theorem benchmarks_examplePop_0_0 :
    yHat examplePop 0 0 = mkExampleState 4 3 1 3 0 0 0 0 0 ∧
      yTilde examplePop 0 0 = mkExampleState 4 3 1 3 3 2 10 1 15 ∧
      (0, 0) ∈ PsiSet examplePop ∧
      etaBench examplePop 0 0 = 5 ∧
      etaCoordBench examplePop 0 0 = 6 ∧
      zHat examplePop 0 0 = exampleEquil ∧
      zTilde examplePop 0 0 = exampleEquil ∧
      zetaCoordBench examplePop 0 0 = 5 ∧
      ISetPsi examplePop 0 0 = ∅ := by
  let s0 := mkExampleState 0 0 0 0 0 0 0 0 0
  let s1 := mkExampleState 0 0 0 3 0 0 0 0 0
  let s2 := mkExampleState 0 0 1 3 0 0 0 0 0
  let s3 := mkExampleState 0 3 1 3 0 0 0 0 0
  let s4 := mkExampleState 4 3 1 3 0 0 0 0 0
  let s5 := mkExampleState 4 3 1 3 3 0 0 0 0
  let s6 := mkExampleState 4 3 1 3 3 2 0 0 0
  let s7 := mkExampleState 4 3 1 3 3 2 10 0 0
  let s8 := mkExampleState 4 3 1 3 3 2 10 1 0
  let s9 := mkExampleState 4 3 1 3 3 2 10 1 15
  have hy0 : ySeed examplePop 0 0 = s0 := ySeed_eq_mk 0 0 0 0 0 0 0 0 0 0 0
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hhat : yHat examplePop 0 0 = s4 := by
    rw [yHat_def, hy0]
    refine antiRTL_examplePop_eq s0 s1 s2 s3 s4 ?_ ?_ ?_ ?_
    · exact ua_le ⟨3, by decide⟩ ex_tauAnti_3 (by simp [s0]) rfl
        (exAnti_ne (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h))
        (Or.inl ⟨rfl, by
          have hs0 : s0.numA = 0 := by simp [s0]
          rw [hs0, examplePop_nAnti_vals.2.2.2]; change 0 + (3 - 0) ≤ 8; omega⟩)
    · exact ua_le ⟨2, by decide⟩ ex_tauAnti_2 (by simp [s1]) rfl
        (exAnti_ne (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl))
        (Or.inl ⟨rfl, by
          have hs1 : s1.numA = 3 := by simp [s1]
          rw [hs1, examplePop_nAnti_vals.2.2.1]; change 3 + (1 - 0) ≤ 9; omega⟩)
    · exact ua_le ⟨1, by decide⟩ ex_tauAnti_1 (by simp [s2]) rfl
        (exAnti_ne (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl))
        (Or.inl ⟨rfl, by
          have hs2 : s2.numA = 4 := by simp [s2]
          rw [hs2, examplePop_nAnti_vals.2.1]; change 4 + (3 - 0) ≤ 10; omega⟩)
    · exact ua_le ⟨0, by decide⟩ ex_tauAnti_0 (by simp [s3]) rfl
        (exAnti_ne (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))
        (Or.inl ⟨rfl, by
          have hs3 : s3.numA = 7 := by simp [s3]
          rw [hs3, examplePop_nAnti_vals.1]; change 7 + (4 - 0) ≤ 19; omega⟩)
  have htilde : yTilde examplePop 0 0 = s9 := by
    rw [yTilde_def, hhat]
    refine uc_full_all s4 s5 s6 s7 s8 s9 ?_ ?_ ?_ ?_ ?_
    · exact uc_nCoord ⟨0, by decide⟩ ex_tauCoord_0 (Or.inr ⟨rfl, by simp [s4]⟩) rfl
        (exCoord_ne (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun _ ↦ rfl)) rfl
    · exact uc_nCoord ⟨1, by decide⟩ ex_tauCoord_1 (Or.inr ⟨rfl, by simp [s5]⟩) rfl
        (exCoord_ne (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun _ ↦ rfl)) rfl
    · exact uc_nCoord ⟨2, by decide⟩ ex_tauCoord_2 (Or.inr ⟨rfl, by simp [s6]⟩) rfl
        (exCoord_ne (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl)
          (fun _ ↦ rfl)) rfl
    · exact uc_nCoord ⟨3, by decide⟩ ex_tauCoord_3 (Or.inr ⟨rfl, by simp [s7]⟩) rfl
        (exCoord_ne (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h)
          (fun _ ↦ rfl)) rfl
    · exact uc_nCoord ⟨4, by decide⟩ ex_tauCoord_4 (Or.inr ⟨rfl, by simp [s8]⟩) rfl
        (exCoord_ne (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun h ↦ absurd rfl h)) rfl
  have hpsi : (0, 0) ∈ PsiSet examplePop := by
    rw [mem_PsiSet_iff]
    have hnum : s9.numA = 42 := by simp [s9]
    refine ⟨by decide, ?_, ?_, ?_⟩
    · rw [DeltaSet_examplePop_0]; simp
    · rw [htilde, hnum, examplePop_tauAntiExt_vals.2.1]; norm_num
    · rw [htilde, hnum, examplePop_tauAntiExt_vals.1]; norm_num
  have heta : etaBench examplePop 0 0 = 5 := by
    rw [etaBench_def, hhat]
    have hb : examplePop.b = 4 := examplePop_b
    refine benchB_eq_of (by decide) (by decide) (fun i hi ↦ by omega)
      (fun _ ↦ ⟨by decide, by decide⟩)
  have hetaC : etaCoordBench examplePop 0 0 = 6 := by
    rw [etaCoordBench_def, htilde]
    have hb' : examplePop.b' = 5 := examplePop_b'
    refine benchC_eq_of (by decide) (by decide) (fun j hj ↦ by omega)
      (fun _ ↦ ⟨by decide, by decide⟩)
  let z1 := mkExampleState 0 3 1 3 3 2 10 1 15
  let z2 := mkExampleState 0 0 1 3 3 2 10 1 15
  let z3 := mkExampleState 0 0 0 3 3 2 10 1 15
  have hz0 : zSeed examplePop 0 0 = s9 := by
    refine zSeed_eq_mk 0 0 4 3 1 3 3 2 10 1 15 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) <;>
    simp [heta, hetaC]
  have hzhat : zHat examplePop 0 0 = exampleEquil := by
    rw [zHat_def, hz0]
    refine antiLTRFrom_1_examplePop_eq s9 z1 z2 z3 exampleEquil ?_ ?_ ?_ ?_
    · exact ua_gt ⟨0, by decide⟩ ex_tauAnti_0 (by simp [s9]) rfl
        (exAnti_ne (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))
        (Or.inl ⟨rfl, by decide⟩)
    · exact ua_gt ⟨1, by decide⟩ ex_tauAnti_1 (by simp [z1]) rfl
        (exAnti_ne (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl))
        (Or.inl ⟨rfl, by decide⟩)
    · exact ua_gt ⟨2, by decide⟩ ex_tauAnti_2 (by simp [z2]) rfl
        (exAnti_ne (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl))
        (Or.inl ⟨rfl, by decide⟩)
    · exact ua_gt ⟨3, by decide⟩ ex_tauAnti_3 (by simp [z3]) rfl
        (exAnti_ne (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h))
        (Or.inl ⟨rfl, by decide⟩)
  have hztilde : zTilde examplePop 0 0 = exampleEquil := by
    rw [zTilde_def, hzhat]
    have hnum : exampleEquil.numA = 31 := exampleEquil_numA
    exact coordLTR_examplePop_eq exampleEquil exampleEquil exampleEquil exampleEquil
        exampleEquil exampleEquil
      (uc_self_nCoord ⟨4, by decide⟩ exampleEquil ex_tauCoord_4 rfl (by omega))
      (uc_self_nCoord ⟨3, by decide⟩ exampleEquil ex_tauCoord_3 rfl (by omega))
      (uc_self_nCoord ⟨2, by decide⟩ exampleEquil ex_tauCoord_2 rfl (by omega))
      (uc_self_nCoord ⟨1, by decide⟩ exampleEquil ex_tauCoord_1 rfl (by omega))
      (uc_self_nCoord ⟨0, by decide⟩ exampleEquil ex_tauCoord_0 rfl (by omega))
  have hzetaC : zetaCoordBench examplePop 0 0 = 5 := by
    rw [zetaCoordBench_def, hztilde]
    have hb' : examplePop.b' = 5 := examplePop_b'
    exact benchD_eq_of (by decide)
      (fun j _ ↦ by rcases exCoord_eq j with rfl | rfl | rfl | rfl | rfl <;> rfl)
      (fun h ↦ by omega)
  have hempty : ISetPsi examplePop 0 0 = ∅ := by
    rw [ISetPsi_def, heta, hetaC, hzetaC, Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hL1 := (((mem_ISet_iff _ _ _ _ _ _).mp hx).2 1 (by decide) (by decide)).1
    have hc5 : examplePop.sumNCoordLt 5 = 31 := by decide
    have ha0 : examplePop.sumNAntiLt 0 = 0 := by decide
    rw [condL_iff, hc5, ha0, examplePop_floor_tauAntiExt.2.1] at hL1
    omega
  exact ⟨hhat, htilde, hpsi, heta, hetaC, hzhat, hztilde, hzetaC, hempty⟩

/-- Exact evaluation for $(0, 3) \in \Psi$, yielding benchmarks $(0, 2, 5, 3)$ and
$\mathcal{I}_{0,3} = \mathcal{I}_{0,2,5,3} =
\{\mathtt{tab2State0}, \dots, \mathtt{tab2State3}\}$. -/
theorem benchmarks_examplePop_0_3 :
    yTilde examplePop 0 3 = tab2State1 ∧
      (0, 3) ∈ PsiSet examplePop ∧
      etaBench examplePop 0 3 = 2 ∧
      etaCoordBench examplePop 0 3 = 5 ∧
      zHat examplePop 0 3 = tab2State2 ∧
      zTilde examplePop 0 3 = tab2State3 ∧
      zetaCoordBench examplePop 0 3 = 3 ∧
      ISetPsi examplePop 0 3 = {tab2State0, tab2State1, tab2State2, tab2State3} := by
  let s0 := mkExampleState 0 0 0 0 3 2 10 0 0
  have hy0 : ySeed examplePop 0 3 = s0 := ySeed_eq_mk 0 3 0 0 0 0 3 2 10 0 0
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hhat : yHat examplePop 0 3 = tab2State0 := by
    rw [yHat_def, hy0]
    refine antiRTL_examplePop_eq s0 s0 s0 s0 tab2State0
      (ua_self_zero ⟨3, by decide⟩ s0 ex_tauAnti_3 rfl (by simp [s0]))
      (ua_self_zero ⟨2, by decide⟩ s0 ex_tauAnti_2 rfl (by simp [s0]))
      (ua_self_zero ⟨1, by decide⟩ s0 ex_tauAnti_1 rfl (by simp [s0])) ?_
    exact ua_le ⟨0, by decide⟩ ex_tauAnti_0 (by simp [s0]) rfl
      (exAnti_ne (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))
      (Or.inl ⟨rfl,
        by have hs0 : s0.numA = 15 := by simp [s0]
           rw [hs0, examplePop_nAnti_vals.1]; change 15 + (4 - 0) ≤ 19; omega⟩)
  have htilde : yTilde examplePop 0 3 = tab2State1 := by
    rw [yTilde_def, hhat]
    have ht0 : tab2State0.numA = 19 := tab2State_numA.1
    have ht1 : tab2State1.numA = 20 := tab2State_numA.2.1
    refine uc_full_all tab2State0 tab2State0 tab2State0 tab2State0 tab2State1 tab2State1
      (uc_self_nCoord ⟨0, by decide⟩ tab2State0 ex_tauCoord_0 rfl (by omega))
      (uc_self_nCoord ⟨1, by decide⟩ tab2State0 ex_tauCoord_1 rfl (by omega))
      (uc_self_nCoord ⟨2, by decide⟩ tab2State0 ex_tauCoord_2 rfl (by omega)) ?_
      (uc_self_zero ⟨4, by decide⟩ tab2State1 ex_tauCoord_4 rfl (by omega))
    exact uc_nCoord ⟨3, by decide⟩ ex_tauCoord_3 (Or.inr ⟨rfl, by omega⟩) rfl
      (exCoord_ne (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl))
      rfl
  have hpsi : (0, 3) ∈ PsiSet examplePop := by
    rw [mem_PsiSet_iff]
    have ht1 : tab2State1.numA = 20 := tab2State_numA.2.1
    refine ⟨by decide, ?_, ?_, ?_⟩
    · rw [DeltaSet_examplePop_0]; simp
    · rw [htilde, ht1, examplePop_tauAntiExt_vals.2.1]; norm_num
    · rw [htilde, ht1, examplePop_tauAntiExt_vals.1]; norm_num
  have heta : etaBench examplePop 0 3 = 2 := by
    rw [etaBench_def, hhat]
    refine benchB_eq_of (by decide) (by decide)
      (fun i hi ↦ by
        rcases exAnti_eq i with rfl | rfl | rfl | rfl <;>
          first | exact absurd hi (by decide) | rfl)
      (fun _ ↦ ⟨by decide, by decide⟩)
  have hetaC : etaCoordBench examplePop 0 3 = 5 := by
    rw [etaCoordBench_def, htilde]
    refine benchC_eq_of (by decide) (by decide)
      (fun j hj ↦ by
        rcases exCoord_eq j with rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd hj (by decide) | rfl)
      (fun _ ↦ ⟨by decide, by decide⟩)
  have hz0 : zSeed examplePop 0 3 = tab2State1 := by
    refine zSeed_eq_mk 0 3 4 0 0 0 3 2 10 1 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) <;>
    simp [heta, hetaC]
  have hzhat : zHat examplePop 0 3 = tab2State2 := by
    rw [zHat_def, hz0]
    have ht1 : tab2State1.numA = 20 := tab2State_numA.2.1
    have ht2 : tab2State2.numA = 19 := tab2State_numA.2.2.1
    refine antiLTRFrom_1_examplePop_eq tab2State1 tab2State2 tab2State2 tab2State2 tab2State2 ?_
      (ua_self_zero ⟨1, by decide⟩ tab2State2 ex_tauAnti_1 rfl (by omega))
      (ua_self_zero ⟨2, by decide⟩ tab2State2 ex_tauAnti_2 rfl (by omega))
      (ua_self_zero ⟨3, by decide⟩ tab2State2 ex_tauAnti_3 rfl (by omega))
    exact ua_gt ⟨0, by decide⟩ ex_tauAnti_0 (by omega) rfl
      (exAnti_ne (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))
      (Or.inr ⟨by decide, by decide⟩)
  have hztilde : zTilde examplePop 0 3 = tab2State3 := by
    rw [zTilde_def, hzhat]
    have ht2 : tab2State2.numA = 19 := tab2State_numA.2.2.1
    have ht3 : tab2State3.numA = 18 := tab2State_numA.2.2.2
    refine coordLTR_examplePop_eq tab2State2 tab2State2 tab2State3 tab2State3 tab2State3 tab2State3
      (uc_self_zero ⟨4, by decide⟩ tab2State2 ex_tauCoord_4 rfl (by omega)) ?_
      (uc_self_nCoord ⟨2, by decide⟩ tab2State3 ex_tauCoord_2 rfl (by omega))
      (uc_self_nCoord ⟨1, by decide⟩ tab2State3 ex_tauCoord_1 rfl (by omega))
      (uc_self_nCoord ⟨0, by decide⟩ tab2State3 ex_tauCoord_0 rfl (by omega))
    exact uc_zero ⟨3, by decide⟩ ex_tauCoord_3 (Or.inr ⟨by decide, by omega⟩) rfl
      (exCoord_ne (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl))
      rfl
  have hzetaC : zetaCoordBench examplePop 0 3 = 3 := by
    rw [zetaCoordBench_def, hztilde]
    refine benchD_eq_of (by decide)
      (fun j hj ↦ by
        rcases exCoord_eq j with rfl | rfl | rfl | rfl | rfl <;> first | rfl | (simp at hj))
      (fun _ ↦ ⟨by decide, by decide⟩)
  have hiset : ISetPsi examplePop 0 3 = {tab2State0, tab2State1, tab2State2, tab2State3} := by
    rw [ISetPsi_def, heta, hetaC, hzetaC]
    ext x
    rw [mem_ISet_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    have hsum11 : sumXAntiIcc x 1 1 = x.xAnti ⟨0, by decide⟩ := by
      change ∑ i ∈ Finset.univ.filter
        (fun i : Fin examplePop.b ↦ 1 ≤ i.val + 1 ∧ i.val + 1 ≤ 1), x.xAnti i = _
      have hflt : Finset.univ.filter
          (fun i : Fin examplePop.b ↦ 1 ≤ i.val + 1 ∧ i.val + 1 ≤ 1) = {⟨0, by decide⟩} := by
        ext i; rcases exAnti_eq i with rfl | rfl | rfl | rfl <;> decide
      rw [hflt, Finset.sum_singleton]
    have hn : examplePop.sumNAntiIcc 2 1 = 0 := by decide
    have hs4 : examplePop.sumNCoordLt (5 - 1) = 16 := by decide
    constructor
    · rintro ⟨⟨_, hxA2, hxC0, hxC5⟩, hLR⟩
      have hR1 := (hLR 1 (by decide) (by decide)).2
      have ha0 : examplePop.sumNAntiLt 0 = 0 := by decide
      rw [condR_iff, hs4, ha0, hsum11, examplePop_floor_tauAntiExt.2.1, hn] at hR1
      have hxa0 : x.xAnti ⟨0, by decide⟩ = 3 ∨ x.xAnti ⟨0, by decide⟩ = 4 := by
        have := x.hxAnti ⟨0, by decide⟩; rw [examplePop_nAnti_vals.1] at this; omega
      have hxc3 : x.xCoord ⟨3, by decide⟩ = 0 ∨ x.xCoord ⟨3, by decide⟩ = 1 := by
        have := x.hxCoord ⟨3, by decide⟩; rw [examplePop_nCoord_vals.2.2.2.1] at this; omega
      rcases hxa0 with h3 | h4 <;> rcases hxc3 with hc0 | hc1
      · right; right; right
        ext k
        · rcases exAnti_eq k with rfl | rfl | rfl | rfl
          · exact h3
          · exact hxA2 ⟨1, by decide⟩ (by decide)
          · exact hxA2 ⟨2, by decide⟩ (by decide)
          · exact hxA2 ⟨3, by decide⟩ (by decide)
        · rcases exCoord_eq k with rfl | rfl | rfl | rfl | rfl
          · exact (hxC0 ⟨0, by decide⟩ (by decide)).trans examplePop_nCoord_vals.1
          · exact (hxC0 ⟨1, by decide⟩ (by decide)).trans examplePop_nCoord_vals.2.1
          · exact (hxC0 ⟨2, by decide⟩ (by decide)).trans examplePop_nCoord_vals.2.2.1
          · exact hc0
          · exact hxC5 ⟨4, by decide⟩ (by decide)
      · right; right; left
        ext k
        · rcases exAnti_eq k with rfl | rfl | rfl | rfl
          · exact h3
          · exact hxA2 ⟨1, by decide⟩ (by decide)
          · exact hxA2 ⟨2, by decide⟩ (by decide)
          · exact hxA2 ⟨3, by decide⟩ (by decide)
        · rcases exCoord_eq k with rfl | rfl | rfl | rfl | rfl
          · exact (hxC0 ⟨0, by decide⟩ (by decide)).trans examplePop_nCoord_vals.1
          · exact (hxC0 ⟨1, by decide⟩ (by decide)).trans examplePop_nCoord_vals.2.1
          · exact (hxC0 ⟨2, by decide⟩ (by decide)).trans examplePop_nCoord_vals.2.2.1
          · exact hc1
          · exact hxC5 ⟨4, by decide⟩ (by decide)
      · left
        ext k
        · rcases exAnti_eq k with rfl | rfl | rfl | rfl
          · exact h4
          · exact hxA2 ⟨1, by decide⟩ (by decide)
          · exact hxA2 ⟨2, by decide⟩ (by decide)
          · exact hxA2 ⟨3, by decide⟩ (by decide)
        · rcases exCoord_eq k with rfl | rfl | rfl | rfl | rfl
          · exact (hxC0 ⟨0, by decide⟩ (by decide)).trans examplePop_nCoord_vals.1
          · exact (hxC0 ⟨1, by decide⟩ (by decide)).trans examplePop_nCoord_vals.2.1
          · exact (hxC0 ⟨2, by decide⟩ (by decide)).trans examplePop_nCoord_vals.2.2.1
          · exact hc0
          · exact hxC5 ⟨4, by decide⟩ (by decide)
      · right; left
        ext k
        · rcases exAnti_eq k with rfl | rfl | rfl | rfl
          · exact h4
          · exact hxA2 ⟨1, by decide⟩ (by decide)
          · exact hxA2 ⟨2, by decide⟩ (by decide)
          · exact hxA2 ⟨3, by decide⟩ (by decide)
        · rcases exCoord_eq k with rfl | rfl | rfl | rfl | rfl
          · exact (hxC0 ⟨0, by decide⟩ (by decide)).trans examplePop_nCoord_vals.1
          · exact (hxC0 ⟨1, by decide⟩ (by decide)).trans examplePop_nCoord_vals.2.1
          · exact (hxC0 ⟨2, by decide⟩ (by decide)).trans examplePop_nCoord_vals.2.2.1
          · exact hc1
          · exact hxC5 ⟨4, by decide⟩ (by decide)
    · have hs3 : examplePop.sumNCoordLt 3 = 15 := by decide
      have ha0 : examplePop.sumNAntiLt 0 = 0 := by decide
      rintro (rfl | rfl | rfl | rfl)
      all_goals
        refine ⟨⟨fun i hi ↦ by omega,
          fun i hi ↦ by
            rcases exAnti_eq i with rfl | rfl | rfl | rfl <;>
              first | exact absurd hi (by decide) | rfl,
          fun j hj ↦ by
            rcases exCoord_eq j with rfl | rfl | rfl | rfl | rfl
            · exact examplePop_nCoord_vals.1.symm
            · exact examplePop_nCoord_vals.2.1.symm
            · exact examplePop_nCoord_vals.2.2.1.symm
            · exact absurd hj (by decide)
            · exact absurd hj (by decide),
          fun j hj ↦ by
            rcases exCoord_eq j with rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd hj (by decide) | rfl⟩,
          fun i hi1 hi2 ↦ ?_⟩
        have hi_eq : i = 1 := by omega
        subst hi_eq
        rw [condL_iff, condR_iff, hs3, hs4, ha0, hsum11, examplePop_floor_tauAntiExt.2.1, hn]
        first
        | (change ((15 + 0 + 4 : ℕ) : ℤ) ≤ 18 + 1 ∧ 18 + 1 ≤ ((16 + 0 + 4 + 0 : ℕ) : ℤ); omega)
        | (change ((15 + 0 + 3 : ℕ) : ℤ) ≤ 18 + 1 ∧ 18 + 1 ≤ ((16 + 0 + 3 + 0 : ℕ) : ℤ); omega)
  exact ⟨htilde, hpsi, heta, hetaC, hzhat, hztilde, hzetaC, hiset⟩

/-- Exact evaluation for $(0, 5) \in \Psi$, yielding benchmarks $(0, 1, 6, 5)$ and
$\mathcal{I}_{0,5} = \mathcal{I}_{0,1,6,5} = \{\mathtt{exampleEquil}\}$ (`main.tex` line 1480). -/
theorem benchmarks_examplePop_0_5 :
    yTilde examplePop 0 5 = exampleEquil ∧
      (0, 5) ∈ PsiSet examplePop ∧
      etaBench examplePop 0 5 = 1 ∧
      etaCoordBench examplePop 0 5 = 6 ∧
      zHat examplePop 0 5 = exampleEquil ∧
      zTilde examplePop 0 5 = exampleEquil ∧
      zetaCoordBench examplePop 0 5 = 5 ∧
      ISetPsi examplePop 0 5 = {exampleEquil} := by
  have hy0 : ySeed examplePop 0 5 = exampleEquil := ySeed_eq_mk 0 5 0 0 0 0 3 2 10 1 15
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hnum : exampleEquil.numA = 31 := exampleEquil_numA
  have ha1 : updateAllAnti ⟨3, by decide⟩ exampleEquil = exampleEquil :=
    ua_self_zero ⟨3, by decide⟩ exampleEquil ex_tauAnti_3 rfl (by omega)
  have ha2 : updateAllAnti ⟨2, by decide⟩ exampleEquil = exampleEquil :=
    ua_self_zero ⟨2, by decide⟩ exampleEquil ex_tauAnti_2 rfl (by omega)
  have ha3 : updateAllAnti ⟨1, by decide⟩ exampleEquil = exampleEquil :=
    ua_self_zero ⟨1, by decide⟩ exampleEquil ex_tauAnti_1 rfl (by omega)
  have ha4 : updateAllAnti ⟨0, by decide⟩ exampleEquil = exampleEquil :=
    ua_self_zero ⟨0, by decide⟩ exampleEquil ex_tauAnti_0 rfl (by omega)
  have hc1 : updateAllCoord ⟨0, by decide⟩ exampleEquil = exampleEquil :=
    uc_self_nCoord ⟨0, by decide⟩ exampleEquil ex_tauCoord_0 rfl (by omega)
  have hc2 : updateAllCoord ⟨1, by decide⟩ exampleEquil = exampleEquil :=
    uc_self_nCoord ⟨1, by decide⟩ exampleEquil ex_tauCoord_1 rfl (by omega)
  have hc3 : updateAllCoord ⟨2, by decide⟩ exampleEquil = exampleEquil :=
    uc_self_nCoord ⟨2, by decide⟩ exampleEquil ex_tauCoord_2 rfl (by omega)
  have hc4 : updateAllCoord ⟨3, by decide⟩ exampleEquil = exampleEquil :=
    uc_self_nCoord ⟨3, by decide⟩ exampleEquil ex_tauCoord_3 rfl (by omega)
  have hc5 : updateAllCoord ⟨4, by decide⟩ exampleEquil = exampleEquil :=
    uc_self_nCoord ⟨4, by decide⟩ exampleEquil ex_tauCoord_4 rfl (by omega)
  have hhat : yHat examplePop 0 5 = exampleEquil := by
    rw [yHat_def, hy0]
    exact antiRTL_examplePop_eq exampleEquil exampleEquil exampleEquil exampleEquil exampleEquil
      ha1 ha2 ha3 ha4
  have htilde : yTilde examplePop 0 5 = exampleEquil := by
    rw [yTilde_def, hhat]; exact uc_full_all _ _ _ _ _ _ hc1 hc2 hc3 hc4 hc5
  have hpsi : (0, 5) ∈ PsiSet examplePop := by
    rw [mem_PsiSet_iff]
    refine ⟨by decide, ?_, ?_, ?_⟩
    · rw [DeltaSet_examplePop_0]; simp
    · rw [htilde, hnum, examplePop_tauAntiExt_vals.2.1]; norm_num
    · rw [htilde, hnum, examplePop_tauAntiExt_vals.1]; norm_num
  have heta : etaBench examplePop 0 5 = 1 := by
    rw [etaBench_def, hhat]
    exact benchB_eq_of (by decide) (by decide)
      (fun i _ ↦ by rcases exAnti_eq i with rfl | rfl | rfl | rfl <;> rfl) (fun h ↦ by omega)
  have hetaC : etaCoordBench examplePop 0 5 = 6 := by
    rw [etaCoordBench_def, htilde]
    have hb' : examplePop.b' = 5 := examplePop_b'
    exact benchC_eq_of (by decide) (by decide) (fun j hj ↦ by omega)
      (fun _ ↦ ⟨by decide, by decide⟩)
  have hz0 : zSeed examplePop 0 5 = exampleEquil := by
    refine zSeed_eq_mk 0 5 0 0 0 0 3 2 10 1 15 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) <;>
    simp [heta, hetaC]
  have hzhat : zHat examplePop 0 5 = exampleEquil := by
    rw [zHat_def, hz0]
    exact antiLTRFrom_1_examplePop_eq exampleEquil exampleEquil exampleEquil exampleEquil
      exampleEquil ha4 ha3 ha2 ha1
  have hztilde : zTilde examplePop 0 5 = exampleEquil := by
    rw [zTilde_def, hzhat]
    exact coordLTR_examplePop_eq exampleEquil exampleEquil exampleEquil exampleEquil exampleEquil
      exampleEquil hc5 hc4 hc3 hc2 hc1
  have hzetaC : zetaCoordBench examplePop 0 5 = 5 := by
    rw [zetaCoordBench_def, hztilde]
    have hb' : examplePop.b' = 5 := examplePop_b'
    exact benchD_eq_of (by decide)
      (fun j _ ↦ by rcases exCoord_eq j with rfl | rfl | rfl | rfl | rfl <;> rfl)
      (fun h ↦ by omega)
  have hiset : ISetPsi examplePop 0 5 = {exampleEquil} := by
    rw [ISetPsi_def, heta, hetaC, hzetaC, ISet_example_equil]
  exact ⟨htilde, hpsi, heta, hetaC, hzhat, hztilde, hzetaC, hiset⟩

/-- No pair $(\zeta, \delta)$ with $\zeta \ge 2$ belongs to $\Psi$ (`main.tex` line 1484). -/
theorem not_mem_PsiSet_examplePop_of_ge_two {ζ δ : ℕ} (hζ : 2 ≤ ζ) :
    (ζ, δ) ∉ PsiSet examplePop := by
  intro hmem
  rcases (mem_PsiSet_iff examplePop (ζ, δ)).mp hmem with ⟨hζb, hδD, hlo, hhi⟩
  rw [examplePop_b] at hζb
  have hδ := (mem_DeltaSet_iff examplePop ζ δ).mp hδD
  rw [examplePop_b'] at hδ
  rcases (by omega : ζ = 2 ∨ ζ = 3 ∨ ζ = 4) with rfl | rfl | rfl
  · rw [examplePop_sumNAntiLt, examplePop_tauAntiExt_vals.2.2.1] at hδ
    rcases (by omega : δ = 0 ∨ δ = 1 ∨ δ = 2 ∨ δ = 3 ∨ δ = 4 ∨ δ = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · rw [yTilde_2_0_eq, examplePop_tauAntiExt_vals.2.2.1] at hhi
      have hnum : (mkExampleState 4 3 1 1 3 2 10 1 15).numA = 40 := by simp
      rw [hnum] at hhi; norm_num at hhi
    · rw [yTilde_2_1_eq, examplePop_tauAntiExt_vals.2.2.1] at hhi
      have hnum : (mkExampleState 4 3 0 0 3 2 0 0 0).numA = 12 := by simp
      rw [hnum] at hhi; norm_num at hhi
    all_goals
      have h2 := hδ.2.2
      rw [examplePop_sumNCoordLt] at h2
      norm_num at h2
  · rw [examplePop_sumNAntiLt, examplePop_tauAntiExt_vals.2.2.2.1] at hδ
    rcases (by omega : δ = 0 ∨ δ = 1 ∨ δ = 2 ∨ δ = 3 ∨ δ = 4 ∨ δ = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · rw [yTilde_3_0_eq, examplePop_tauAntiExt_vals.2.2.2.1] at hhi
      have hnum : (mkExampleState 4 3 1 0 3 2 0 0 0).numA = 13 := by simp
      rw [hnum] at hhi; norm_num at hhi
    all_goals
      have h2 := hδ.2.2
      rw [examplePop_sumNCoordLt] at h2
      norm_num at h2
  · rw [examplePop_sumNAntiLt, examplePop_tauAntiExt_vals.2.2.2.2.1] at hδ
    have h2 := hδ.2.2
    rcases (by omega : δ = 0 ∨ δ = 1 ∨ δ = 2 ∨ δ = 3 ∨ δ = 4 ∨ δ = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [examplePop_sumNCoordLt] at h2; norm_num at h2

/-- Complete characterization of $\Psi$ on `examplePop`:
$\Psi = \{(0, 0), (1, 1), (0, 3), (0, 5)\}$ (correcting `main.tex` line 1485 by including
$(0, 0)$). -/
theorem PsiSet_examplePop_eq :
    PsiSet examplePop = ({(0, 0), (1, 1), (0, 3), (0, 5)} : Set (ℕ × ℕ)) := by
  ext ⟨ζ, δ⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro hmem
    by_cases hζ2 : 2 ≤ ζ
    · exact absurd hmem (not_mem_PsiSet_examplePop_of_ge_two hζ2)
    · rcases (by omega : ζ = 0 ∨ ζ = 1) with rfl | rfl
      · have hδ := ((mem_PsiSet_iff examplePop (0, δ)).mp hmem).2.1
        rw [DeltaSet_examplePop_0] at hδ
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hδ
        rcases hδ with rfl | rfl | rfl <;> simp
      · have hδ := ((mem_PsiSet_iff examplePop (1, δ)).mp hmem).2.1
        rw [DeltaSet_examplePop_1] at hδ
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hδ
        rcases hδ with rfl | rfl | rfl
        · exact absurd hmem yTilde_examplePop_1_0.2
        · simp
        · exact absurd hmem yTilde_examplePop_1_3.2
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact benchmarks_examplePop_0_0.2.2.1
    · exact benchmarks_examplePop_1_1.2.2.1
    · exact benchmarks_examplePop_0_3.2.1
    · exact benchmarks_examplePop_0_5.2.1

end Papers.arxiv_2202_00223
