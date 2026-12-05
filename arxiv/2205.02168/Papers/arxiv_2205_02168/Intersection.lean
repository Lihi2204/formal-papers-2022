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

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Papers.arxiv_2205_02168.AlgebraicCharBase
public import Papers.arxiv_2205_02168.CharacterisationsPPAD
public import Papers.arxiv_2205_02168.CharacterisationsPPADS
public import Papers.arxiv_2205_02168.CharacterisationsRevRes
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.ProofSystems

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2205_02168.AppendixBase
import Papers.arxiv_2205_02168.CharacterisationsPPAPLS
import Papers.arxiv_2205_02168.Collapse
import Papers.arxiv_2205_02168.CollapseSOPL
import Papers.arxiv_2205_02168.GridCNFs
import Papers.arxiv_2205_02168.IntersectionBase
import Papers.arxiv_2205_02168.NullstellensatzDesign
import Papers.arxiv_2205_02168.ResVsSA
import Papers.arxiv_2205_02168.RevResAlgebraic
import Papers.arxiv_2205_02168.RevResSimulations
import Papers.arxiv_2205_02168.SoDReduction

/-!
# Characterisations, Intersection Theorems, and Corollaries 1–2 (Sections 1 & 8)

This module proves:
- **Theorem 3 (`theorem_characterisations`, `corollary_characterisations`, `main.tex:435-443`)**:
  exact linear and polylogarithmic equivalences between `uNS` and `PPAD^{dt}`, `uSA` and
  `PPADS^{dt}`, `RevRes` and `SOPL^{dt}`, and `RevResT` and `EOPL^{dt}`.
- **Theorem `thm:intersection-formal` (`theorem_intersection_formal`, `main.tex:1814-1823`)** and
  **Theorem 6 (`theorem_intersection`, `main.tex:477-481`)**: quantitative and linear-complexity
  intersection theorems `RevRes(F) = Θ(Res(F) + uSA(F))` and
  `RevResT(F) = Θ(Res(F) + uNS(F))` (correcting the `uSA(F)` typo on the second clause at
  `main.tex:1822`).
- **Corollary 1 (`corollary_pls_not_subset_ppads`, `main.tex:447-449`)**:
  `PLS^{dt} ⊈ PPADS^{dt}` (witnessed by `sodSeq`).
- **Corollary 2 (`corollary_sopl_not_subset_ppa`, `main.tex:450-452`)**:
  `SOPL^{dt} ⊈ PPA^{dt}` (witnessed by `soplSeq`).
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL Cslib.BitString

public section

/-! ## Elementary arithmetic helpers -/

private theorem clog_le_linear_mul (a b : ℕ) :
    Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [Nat.clog_le_iff_le_pow (by decide), pow_add]
      exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) a) (Nat.le_pow_clog (by decide) b)

private theorem clog_pow_le_mul (a k : ℕ) : Nat.clog 2 (a ^ k) ≤ k * Nat.clog 2 a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    refine le_trans (clog_le_linear_mul _ _) ?_
    have : (k + 1) * Nat.clog 2 a = k * Nat.clog 2 a + Nat.clog 2 a := Nat.succ_mul _ _
    omega

private theorem clog_add_one_le (a : ℕ) : Nat.clog 2 (a + 1) ≤ Nat.clog 2 a + 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [Nat.clog_le_iff_le_pow (by decide), pow_succ]
    have h1 : a ≤ 2 ^ Nat.clog 2 a := Nat.le_pow_clog (by decide) a
    have h2 : 1 ≤ 2 ^ Nat.clog 2 a := Nat.one_le_pow _ _ (by decide)
    omega

private theorem exists_pow_gt_mul_pow (A p : ℕ) :
    ∃ E : ℕ, 4 ≤ E ∧ A * E ^ p < 2 ^ (E - 2) := by
  induction p generalizing A with
  | zero =>
    refine ⟨A + 4, by omega, ?_⟩
    have h1 : A + 2 < 2 ^ (A + 2) := Nat.lt_two_pow_self
    have h2 : A + 4 - 2 = A + 2 := by omega
    rw [pow_zero, mul_one, h2]
    omega
  | succ p ih =>
    obtain ⟨F, hF4, hFlt⟩ := ih (A * 2 ^ (p + 1))
    refine ⟨2 * F, by omega, ?_⟩
    have hFl : F < 2 ^ F := Nat.lt_two_pow_self
    have hpos : 0 < 2 ^ (F - 2) := Nat.two_pow_pos _
    have hmul : A * (2 * F) ^ (p + 1) = (A * 2 ^ (p + 1) * F ^ p) * F := by
      rw [mul_pow, pow_succ]; ring
    have hpow : 2 ^ (F - 2) * 2 ^ F = 2 ^ (2 * F - 2) := by
      rw [← pow_add]; congr 1; omega
    rw [hmul, ← hpow]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right F (Nat.le_of_lt hFlt))
      (Nat.mul_lt_mul_of_pos_left hFl hpos)

/-! ## Theorem 3 (`main.tex:435-443`): Unified proof-complexity characterisations -/

/-- **Theorem 3 (pointwise linear form, `main.tex:435-443`)**: For every unsatisfiable
duplicate-free CNF formula `φ` over a finite variable type, the proof complexities `uNS`, `uSA`,
`RevRes`, and `RevResT` are linearly equivalent to the black-box pointer complexities of
`PPAD`, `PPADS`, `SOPL`, and `EOPL`, respectively. -/
public theorem theorem_characterisations {V : Type*} [Finite V] [DecidableEq V] {φ : CNF V}
    (hφ : ¬ φ.Satisfiable) (hnd : ∀ c ∈ φ, c.Nodup) :
    (ppadPtrComplexity (searchProblemOfCNF φ hφ) ≤ 2 * uNSComplexity φ ∧
      uNSComplexity φ ≤ 16 * ppadPtrComplexity (searchProblemOfCNF φ hφ) + 2) ∧
    (ppadsPtrComplexity (searchProblemOfCNF φ hφ) ≤ uSAComplexity φ ∧
      uSAComplexity φ ≤ 21 * ppadsPtrComplexity (searchProblemOfCNF φ hφ) + 3) ∧
    (soplPtrComplexity (searchProblemOfCNF φ hφ) ≤ revResComplexity φ + 1 ∧
      revResComplexity φ ≤ 20 * soplPtrComplexity (searchProblemOfCNF φ hφ) + 30) ∧
    (eoplPtrComplexity (searchProblemOfCNF φ hφ) ≤ revResTComplexity φ + 1 ∧
      revResTComplexity φ ≤ 20 * eoplPtrComplexity (searchProblemOfCNF φ hφ) + 30) := by
  have h1 := theorem_unaryns_ppad hφ hnd
  have h2 := theorem_unarysa_ppads hφ hnd
  have h3 := theorem_revres_sopl hφ
  exact ⟨h1, h2, ⟨h3.1, h3.2.1⟩, ⟨h3.2.2.1, h3.2.2.2⟩⟩

/-- **Theorem 3 (polylogarithmic class form, `main.tex:435-443`)**: For any sequence `φ_n` of
`poly(log n)`-width unsatisfiable duplicate-free CNFs,
- `S(φ_n) ∈ PPAD^{dt}` iff `uNS(φ_n) = poly(log n)`,
- `S(φ_n) ∈ PPADS^{dt}` iff `uSA(φ_n) = poly(log n)`,
- `S(φ_n) ∈ SOPL^{dt}` iff `RevRes(φ_n) = poly(log n)`,
- `S(φ_n) ∈ EOPL^{dt}` iff `RevResT(φ_n) = poly(log n)`. -/
public theorem corollary_characterisations {N : ℕ → ℕ} (φ : ∀ n, CNF (Fin (N n)))
    (hφ : ∀ n, ¬ (φ n).Satisfiable) (hnd : ∀ n, ∀ c ∈ φ n, c.Nodup)
    (hwidth : IsPolyLogIn N (fun n => maxClauseWidth (φ n))) :
    let R : QuerySearchProblemSeq := {
      inputLen := N
      Output := fun n => Fin (φ n).length
      problem := fun n => searchProblemOfCNF (φ n) (hφ n)
    }
    (PPADdt R ↔ IsPolyLogIn N (fun n => uNSComplexity (φ n))) ∧
    (PPADSdt R ↔ IsPolyLogIn N (fun n => uSAComplexity (φ n))) ∧
    (SOPLdt R ↔ IsPolyLogIn N (fun n => revResComplexity (φ n))) ∧
    (EOPLdt R ↔ IsPolyLogIn N (fun n => revResTComplexity (φ n))) := by
  intro R
  have h1 := corollary_unaryns_ppad φ hφ hnd hwidth
  have h2 := corollary_unarysa_ppads φ hφ hnd hwidth
  have h3 := corollary_revres_sopl φ hφ hwidth
  exact ⟨h1, h2, h3.1, h3.2⟩

/-! ## Theorem `thm:intersection-formal` (`main.tex:1814-1823`) and Theorem 6 (`main.tex:477-481`)
-/

/-- **Theorem `thm:intersection-formal` (`main.tex:1814-1823`)**:
1. From a width-`d₁`, size-`s₁` Resolution refutation and a degree-`d₂`, size-`s₂` unary
   Sherali–Adams refutation of `φ`, there is a width-`O(d)`, size-`s^{O(1)} 2^{O(d)}` `RevRes`
   refutation of `φ` (`d = max d₁ d₂`, `s = max s₁ s₂`).
2. From a width-`d₁`, size-`s₁` Resolution refutation and a degree-`d₂`, size-`s₂` unary
   Nullstellensatz refutation of `φ`, there is a width-`O(d)`, size-`s^{O(1)} 2^{O(d)}` `RevResT`
   refutation of `φ`.
3. In particular, `RevRes(φ) = Θ(Res(φ) + uSA(φ))` and `RevResT(φ) = Θ(Res(φ) + uNS(φ))`
   (note: `main.tex:1822` has a literal typo printing `uSA(F)` in place of `uNS(F)` in the
   second equivalence; the proof at `main.tex:1837` and Theorem 6 at `main.tex:480` use `uNS(F)`).
-/
public theorem theorem_intersection_formal {V : Type*} [Finite V] [DecidableEq V] {φ : CNF V}
    (hφ : ¬ φ.Satisfiable) (hnd : ∀ c ∈ φ, c.Nodup) :
    (∀ (d₁ d₂ s₁ s₂ : ℕ) (ls : List (Clause V)) (π_sa : UnarySARefutation φ),
      φ.IsProof ls → [] ∈ ls → ls.length ≤ s₁ → maxClauseWidth ls ≤ d₁ →
      π_sa.degree ≤ d₂ → π_sa.size ≤ s₂ →
      let d := max d₁ d₂
      let s := max s₁ s₂
      ∃ π : RevResDeriv V, π.IsRefutation φ ∧
        π.width ≤ 30 * (d + 1) ∧
        π.size ≤ 500 * (s ^ 3 + 1) ^ 8 * (6 * (d + 1) + 1) ^ 2 * 2 ^ (60 * (d + 1))) ∧
    (∀ (d₁ d₂ s₁ s₂ : ℕ) (ls : List (Clause V)) (π_ns : UnaryNSRefutation φ),
      φ.IsProof ls → [] ∈ ls → ls.length ≤ s₁ → maxClauseWidth ls ≤ d₁ →
      π_ns.degree ≤ d₂ → π_ns.size ≤ s₂ →
      let d := max d₁ d₂
      let s := max s₁ s₂
      ∃ π : RevResDeriv V, π.IsRefutationT φ ∧
        π.width ≤ 140 * (2 * d + 1) ∧
        π.size ≤ 500 * (1 + s * s ^ 3 * (s ^ 3 + 2) + 1) ^ 8 *
          (28 * (2 * d + 1) + 1) ^ 2 * 2 ^ (280 * (2 * d + 1))) ∧
    (resComplexity φ ≤ revResComplexity φ ∧
      uSAComplexity φ ≤ 2 * revResComplexity φ + 2 ∧
      revResComplexity φ ≤ 115 * (resComplexity φ + uSAComplexity φ) + 140) ∧
    (resComplexity φ ≤ revResTComplexity φ ∧
      uNSComplexity φ ≤ 2 * revResTComplexity φ + 2 ∧
      revResTComplexity φ ≤ 850 * (resComplexity φ + uNSComplexity φ) + 460) := by
  have hpart1 :
      ∀ (d₁ d₂ s₁ s₂ : ℕ) (ls : List (Clause V)) (π_sa : UnarySARefutation φ),
        φ.IsProof ls → [] ∈ ls → ls.length ≤ s₁ → maxClauseWidth ls ≤ d₁ →
        π_sa.degree ≤ d₂ → π_sa.size ≤ s₂ →
        let d := max d₁ d₂
        let s := max s₁ s₂
        ∃ π : RevResDeriv V, π.IsRefutation φ ∧
          π.width ≤ 30 * (d + 1) ∧
          π.size ≤ 500 * (s ^ 3 + 1) ^ 8 * (6 * (d + 1) + 1) ^ 2 * 2 ^ (60 * (d + 1)) := by
    intro d₁ d₂ s₁ s₂ ls π_sa hls hnil hlen hw hdeg hsize d s
    have : NeZero ls.length := ⟨by intro h; simp [List.eq_nil_of_length_eq_zero h] at hnil⟩
    have : NeZero π_sa.size := ⟨by simp only [UnarySARefutation.size_eq_add]; omega⟩
    have : NeZero (max ls.length π_sa.size ^ 3) := ⟨by
      have hpos : 0 < π_sa.size := Nat.pos_of_ne_zero (NeZero.ne _)
      have hmax : 0 < max ls.length π_sa.size := lt_of_lt_of_le hpos (le_max_right _ _)
      positivity⟩
    obtain ⟨F₁, hF₁⟩ := res_to_sod_ptrFormulation hφ hls hnil
    obtain ⟨F₂, hF₂⟩ := lemma_unary_sa_to_ppads hφ π_sa
    have hF₁' : F₁.HasDepth (d + 1) :=
      ⟨fun u => le_trans (hF₁.1 u) (by have := le_max_left d₁ d₂; omega),
       fun u => le_trans (hF₁.2 u) (by have := le_max_left d₁ d₂; omega)⟩
    have hF₂' : F₂.HasDepth (d + 1) :=
      ⟨fun v => le_trans (hF₂.1 v) (by have := le_max_right d₁ d₂; omega),
       fun v => le_trans (hF₂.2.1 v) (by have := le_max_right d₁ d₂; omega),
       fun v => le_trans (hF₂.2.2 v) (by have := le_max_right d₁ d₂; omega)⟩
    obtain ⟨F_sopl, hF_sopl⟩ := theorem_collapse_sod_sol F₁ F₂ hF₁' hF₂'
    have hF_sopl' : F_sopl.HasDepth (6 * (d + 1)) := by simpa using hF_sopl
    obtain ⟨π, href, hw', hs'⟩ := theorem_sopl_to_revres hφ F_sopl hF_sopl'
    have hmax_s : max ls.length π_sa.size ≤ s := max_le_max hlen hsize
    refine ⟨π, href, by omega, le_trans hs' ?_⟩
    have hpow3 : (max ls.length π_sa.size) ^ 3 ≤ s ^ 3 := Nat.pow_le_pow_left hmax_s 3
    have hpow8 : ((max ls.length π_sa.size) ^ 3 + 1) ^ 8 ≤ (s ^ 3 + 1) ^ 8 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hpow3 1) 8
    have h10 : 10 * (6 * (d + 1)) = 60 * (d + 1) := by ring
    rw [h10]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow8))
  have hpart2 :
      ∀ (d₁ d₂ s₁ s₂ : ℕ) (ls : List (Clause V)) (π_ns : UnaryNSRefutation φ),
        φ.IsProof ls → [] ∈ ls → ls.length ≤ s₁ → maxClauseWidth ls ≤ d₁ →
        π_ns.degree ≤ d₂ → π_ns.size ≤ s₂ →
        let d := max d₁ d₂
        let s := max s₁ s₂
        ∃ π : RevResDeriv V, π.IsRefutationT φ ∧
          π.width ≤ 140 * (2 * d + 1) ∧
          π.size ≤ 500 * (1 + s * s ^ 3 * (s ^ 3 + 2) + 1) ^ 8 *
            (28 * (2 * d + 1) + 1) ^ 2 * 2 ^ (280 * (2 * d + 1)) := by
    intro d₁ d₂ s₁ s₂ ls π_ns hls hnil hlen hw hdeg hsize d s
    have : NeZero ls.length := ⟨by intro h; simp [List.eq_nil_of_length_eq_zero h] at hnil⟩
    have : NeZero π_ns.size := ⟨by simp only [UnaryNSRefutation.size_eq_add_sum]; omega⟩
    obtain ⟨F₁, hF₁⟩ := res_to_sod_ptrFormulation hφ hls hnil
    obtain ⟨F₂, hF₂⟩ := lemma_unary_ns_to_ppad hφ π_ns
    have hF₁' : F₁.HasDepth (2 * d + 1) :=
      ⟨fun u => le_trans (hF₁.1 u) (by have := le_max_left d₁ d₂; omega),
       fun u => le_trans (hF₁.2 u) (by have := le_max_left d₁ d₂; omega)⟩
    have hF₂' : F₂.HasDepth (2 * d + 1) :=
      ⟨fun v => le_trans (hF₂.1 v) (by have := le_max_right d₁ d₂; omega),
       fun v => le_trans (hF₂.2.1 v) (by have := le_max_right d₁ d₂; omega),
       fun v => le_trans (hF₂.2.2 v) (by have := le_max_right d₁ d₂; omega)⟩
    obtain ⟨F_eopl, hF_eopl⟩ := theorem_collapse_sod_eol F₁ F₂ hF₁' hF₂'
    have hF_eopl' : F_eopl.HasDepth (28 * (2 * d + 1)) := by simpa using hF_eopl
    obtain ⟨π, hrefT, hw', hs'⟩ := theorem_eopl_to_revrest hφ F_eopl hF_eopl'
    have hmax_s : max ls.length π_ns.size ≤ s := max_le_max hlen hsize
    have hns_s : π_ns.size ≤ s := le_trans hsize (le_max_right _ _)
    have hpow3 : (max ls.length π_ns.size) ^ 3 ≤ s ^ 3 := Nat.pow_le_pow_left hmax_s 3
    have hL_le : 1 + π_ns.size * (max ls.length π_ns.size) ^ 3 *
        ((max ls.length π_ns.size) ^ 3 + 2) ≤ 1 + s * s ^ 3 * (s ^ 3 + 2) :=
      Nat.add_le_add_left
        (Nat.mul_le_mul (Nat.mul_le_mul hns_s hpow3) (Nat.add_le_add_right hpow3 2)) 1
    refine ⟨π, hrefT, by omega, le_trans hs' ?_⟩
    have hpow8 : (1 + π_ns.size * (max ls.length π_ns.size) ^ 3 *
        ((max ls.length π_ns.size) ^ 3 + 2) + 1) ^ 8 ≤
        (1 + s * s ^ 3 * (s ^ 3 + 2) + 1) ^ 8 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hL_le 1) 8
    have h10 : 10 * (28 * (2 * d + 1)) = 280 * (2 * d + 1) := by ring
    rw [h10]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow8))
  -- Nonemptiness of all five proof-complexity sets for unsatisfiable `φ`.
  obtain ⟨π0, hπ0T⟩ := exists_revResT_refutation hφ
  have hπ0 : π0.IsRefutation φ :=
    ⟨hπ0T.1, by rcases hπ0T.2 with ⟨r, hr, _⟩; rw [hr]; exact Multiset.mem_cons_self _ _⟩
  have hrrT_ne :
      { c : ℕ |
          ∃ π : RevResDeriv V, π.IsRefutationT φ ∧ Nat.clog 2 π.size + π.width ≤ c }.Nonempty :=
    ⟨Nat.clog 2 π0.size + π0.width, π0, hπ0T, le_rfl⟩
  have hrr_ne :
      { c : ℕ |
          ∃ π : RevResDeriv V, π.IsRefutation φ ∧ Nat.clog 2 π.size + π.width ≤ c }.Nonempty :=
    ⟨Nat.clog 2 π0.size + π0.width, π0, hπ0, le_rfl⟩
  have hres_ne :
      { c : ℕ | ∃ ls : List (Clause V),
        φ.IsProof ls ∧ [] ∈ ls ∧ Nat.clog 2 ls.length + maxClauseWidth ls ≤ c }.Nonempty := by
    obtain ⟨ls, hls, hnil, _, _⟩ := resolution_of_revRes π0 hπ0
    exact ⟨Nat.clog 2 ls.length + maxClauseWidth ls, ls, hls, hnil, le_rfl⟩
  have huSA_ne :
      { c : ℕ | ∃ π : UnarySARefutation φ, Nat.clog 2 π.size + π.degree ≤ c }.Nonempty := by
    obtain ⟨π, _, _⟩ := unarySA_of_revRes hnd π0 hπ0
    exact ⟨Nat.clog 2 π.size + π.degree, π, le_rfl⟩
  have huNS_ne :
      { c : ℕ | ∃ π : UnaryNSRefutation φ, Nat.clog 2 π.size + π.degree ≤ c }.Nonempty := by
    obtain ⟨π, _, _⟩ := unaryNS_of_revResT hnd π0 hπ0T
    exact ⟨Nat.clog 2 π.size + π.degree, π, le_rfl⟩
  -- Helper: bound `Nat.clog 2 (1 + a * 2 ^ b)`.
  have hclog_1_add_mul_pow : ∀ a b : ℕ, Nat.clog 2 (1 + a * 2 ^ b) ≤ Nat.clog 2 a + b + 2 := by
    intro a b
    rw [Nat.clog_le_iff_le_pow (by decide)]
    have ha : a ≤ 2 ^ Nat.clog 2 a := Nat.le_pow_clog (by decide) a
    have hpos : 1 ≤ 2 ^ Nat.clog 2 a * 2 ^ b := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    have hmul : a * 2 ^ b ≤ 2 ^ Nat.clog 2 a * 2 ^ b := Nat.mul_le_mul_right _ ha
    have h4 : 2 ^ (Nat.clog 2 a + b + 2) = 4 * (2 ^ Nat.clog 2 a * 2 ^ b) := by
      rw [pow_add, pow_add]; ring
    omega
  refine ⟨hpart1, hpart2, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · -- `resComplexity φ ≤ revResComplexity φ`
    rcases Nat.sInf_mem hrr_ne with ⟨π, href, hπ⟩
    obtain ⟨ls, hls, hnil, hlen, hw⟩ := resolution_of_revRes π href
    have hle : resComplexity φ ≤ Nat.clog 2 ls.length + maxClauseWidth ls :=
      Nat.sInf_le ⟨ls, hls, hnil, le_rfl⟩
    have hc : Nat.clog 2 ls.length ≤ Nat.clog 2 π.size := Nat.clog_mono_right 2 hlen
    change Nat.clog 2 π.size + π.width ≤ revResComplexity φ at hπ
    omega
  · -- `uSAComplexity φ ≤ 2 * revResComplexity φ + 2`
    rcases Nat.sInf_mem hrr_ne with ⟨π, href, hπ⟩
    obtain ⟨π_sa, hdeg, hsize⟩ := unarySA_of_revRes hnd π href
    have hle : uSAComplexity φ ≤ Nat.clog 2 π_sa.size + π_sa.degree :=
      Nat.sInf_le ⟨π_sa, le_rfl⟩
    have hc : Nat.clog 2 π_sa.size ≤ Nat.clog 2 π.size + π.width + 2 :=
      le_trans (Nat.clog_mono_right 2 hsize) (hclog_1_add_mul_pow _ _)
    change Nat.clog 2 π.size + π.width ≤ revResComplexity φ at hπ
    omega
  · -- `revResComplexity φ ≤ 115 * (resComplexity φ + uSAComplexity φ) + 140`
    rcases Nat.sInf_mem hres_ne with ⟨ls, hls, hnil, hres⟩
    rcases Nat.sInf_mem huSA_ne with ⟨π_sa, huSA⟩
    change Nat.clog 2 ls.length + maxClauseWidth ls ≤ resComplexity φ at hres
    change Nat.clog 2 π_sa.size + π_sa.degree ≤ uSAComplexity φ at huSA
    obtain ⟨π, href, hw, hs⟩ := hpart1 (maxClauseWidth ls) π_sa.degree ls.length π_sa.size
      ls π_sa hls hnil le_rfl le_rfl le_rfl le_rfl
    set d := max (maxClauseWidth ls) π_sa.degree
    set s := max ls.length π_sa.size
    have hclog_s : Nat.clog 2 s ≤ Nat.clog 2 ls.length + Nat.clog 2 π_sa.size := by
      dsimp only [s]
      rcases max_choice ls.length π_sa.size with h | h <;> rw [h] <;> omega
    have hclog_500 : Nat.clog 2 500 ≤ 9 := by decide
    have hclog_sz : Nat.clog 2 π.size ≤ 24 * Nat.clog 2 s + 74 * d + 100 := by
      refine le_trans (Nat.clog_mono_right 2 hs) ?_
      refine le_trans (clog_le_linear_mul _ _) ?_
      refine le_trans (Nat.add_le_add (clog_le_linear_mul _ _) (by
        rw [Nat.clog_pow _ _ (by decide)])) ?_
      refine le_trans (Nat.add_le_add (Nat.add_le_add (clog_le_linear_mul _ _)
        (clog_pow_le_mul _ 2)) le_rfl) ?_
      have h1 : Nat.clog 2 ((s ^ 3 + 1) ^ 8) ≤ 8 * (3 * Nat.clog 2 s + 1) :=
        le_trans (clog_pow_le_mul _ 8)
          (Nat.mul_le_mul_left 8 (le_trans (clog_add_one_le _)
            (Nat.add_le_add_right (clog_pow_le_mul s 3) 1)))
      have h2 : Nat.clog 2 (6 * (d + 1) + 1) ≤ 6 * (d + 1) + 1 :=
        (Nat.clog_le_iff_le_pow (by decide)).mpr (le_of_lt Nat.lt_two_pow_self)
      omega
    have hle : revResComplexity φ ≤ Nat.clog 2 π.size + π.width :=
      Nat.sInf_le ⟨π, href, le_rfl⟩
    omega
  · -- `resComplexity φ ≤ revResTComplexity φ`
    rcases Nat.sInf_mem hrrT_ne with ⟨π, hrefT, hπ⟩
    have href : π.IsRefutation φ :=
      ⟨hrefT.1, by rcases hrefT.2 with ⟨r, hr, _⟩; rw [hr]; exact Multiset.mem_cons_self _ _⟩
    obtain ⟨ls, hls, hnil, hlen, hw⟩ := resolution_of_revRes π href
    have hle : resComplexity φ ≤ Nat.clog 2 ls.length + maxClauseWidth ls :=
      Nat.sInf_le ⟨ls, hls, hnil, le_rfl⟩
    have hc : Nat.clog 2 ls.length ≤ Nat.clog 2 π.size := Nat.clog_mono_right 2 hlen
    change Nat.clog 2 π.size + π.width ≤ revResTComplexity φ at hπ
    omega
  · -- `uNSComplexity φ ≤ 2 * revResTComplexity φ + 2`
    rcases Nat.sInf_mem hrrT_ne with ⟨π, hrefT, hπ⟩
    obtain ⟨π_ns, hdeg, hsize⟩ := unaryNS_of_revResT hnd π hrefT
    have hle : uNSComplexity φ ≤ Nat.clog 2 π_ns.size + π_ns.degree :=
      Nat.sInf_le ⟨π_ns, le_rfl⟩
    have hc : Nat.clog 2 π_ns.size ≤ Nat.clog 2 π.size + π.width + 2 :=
      le_trans (Nat.clog_mono_right 2 hsize) (hclog_1_add_mul_pow _ _)
    change Nat.clog 2 π.size + π.width ≤ revResTComplexity φ at hπ
    omega
  · -- `revResTComplexity φ ≤ 850 * (resComplexity φ + uNSComplexity φ) + 460`
    rcases Nat.sInf_mem hres_ne with ⟨ls, hls, hnil, hres⟩
    rcases Nat.sInf_mem huNS_ne with ⟨π_ns, huNS⟩
    change Nat.clog 2 ls.length + maxClauseWidth ls ≤ resComplexity φ at hres
    change Nat.clog 2 π_ns.size + π_ns.degree ≤ uNSComplexity φ at huNS
    obtain ⟨π, hrefT, hw, hs⟩ := hpart2 (maxClauseWidth ls) π_ns.degree ls.length π_ns.size
      ls π_ns hls hnil le_rfl le_rfl le_rfl le_rfl
    set d := max (maxClauseWidth ls) π_ns.degree
    set s := max ls.length π_ns.size
    have hclog_s : Nat.clog 2 s ≤ Nat.clog 2 ls.length + Nat.clog 2 π_ns.size := by
      dsimp only [s]
      rcases max_choice ls.length π_ns.size with h | h <;> rw [h] <;> omega
    have hclog_500 : Nat.clog 2 500 ≤ 9 := by decide
    have hs1 : 1 ≤ s := by
      have : 1 ≤ π_ns.size := by simp only [UnaryNSRefutation.size_eq_add_sum]; omega
      exact le_trans this (le_max_right _ _)
    have hL_ub : 1 + s * s ^ 3 * (s ^ 3 + 2) + 1 ≤ 5 * s ^ 7 := by
      have h1 : 1 ≤ s ^ 7 := Nat.one_le_pow _ _ hs1
      have h2 : s ^ 4 ≤ s ^ 7 := Nat.pow_le_pow_right hs1 (by decide)
      calc 1 + s * s ^ 3 * (s ^ 3 + 2) + 1 = s ^ 7 + 2 * s ^ 4 + 2 := by ring
        _ ≤ s ^ 7 + 2 * s ^ 7 + 2 * s ^ 7 := by omega
        _ = 5 * s ^ 7 := by ring
    have hclog_L8 : Nat.clog 2 ((1 + s * s ^ 3 * (s ^ 3 + 2) + 1) ^ 8) ≤
        56 * Nat.clog 2 s + 19 := by
      have hpow8 : (1 + s * s ^ 3 * (s ^ 3 + 2) + 1) ^ 8 ≤ 5 ^ 8 * s ^ 56 := by
        calc (1 + s * s ^ 3 * (s ^ 3 + 2) + 1) ^ 8 ≤ (5 * s ^ 7) ^ 8 :=
              Nat.pow_le_pow_left hL_ub 8
          _ = 5 ^ 8 * (s ^ 7) ^ 8 := mul_pow 5 (s ^ 7) 8
          _ = 5 ^ 8 * s ^ 56 := by rw [← pow_mul]
      refine le_trans (Nat.clog_mono_right 2 hpow8) ?_
      refine le_trans (clog_le_linear_mul (5 ^ 8) (s ^ 56)) ?_
      have h58 : Nat.clog 2 (5 ^ 8) ≤ 19 := by decide
      have h56 := clog_pow_le_mul s 56
      omega
    have hclog_28 : Nat.clog 2 (28 * (2 * d + 1) + 1) ≤ d + 6 := by
      rw [Nat.clog_le_iff_le_pow (by decide)]
      have hd_pow : d + 1 ≤ 2 ^ d := Nat.succ_le_of_lt Nat.lt_two_pow_self
      have h64 : 2 ^ (d + 6) = 64 * 2 ^ d := by rw [pow_add]; ring
      omega
    have hclog_sz : Nat.clog 2 π.size ≤ 56 * Nat.clog 2 s + 562 * d + 320 := by
      refine le_trans (Nat.clog_mono_right 2 hs) ?_
      refine le_trans (clog_le_linear_mul _ _) ?_
      refine le_trans (Nat.add_le_add (clog_le_linear_mul _ _) (by
        rw [Nat.clog_pow _ _ (by decide)])) ?_
      refine le_trans (Nat.add_le_add (Nat.add_le_add (clog_le_linear_mul _ _)
        (clog_pow_le_mul _ 2)) le_rfl) ?_
      omega
    have hle : revResTComplexity φ ≤ Nat.clog 2 π.size + π.width :=
      Nat.sInf_le ⟨π, hrefT, le_rfl⟩
    omega

/-- **Theorem 6 (`thm:intersection-thm`, `main.tex:477-481`)**: For every unsatisfiable
duplicate-free CNF formula `φ` over a finite variable type,
`RevRes(φ) = Θ(Res(φ) + uSA(φ))` and `RevResT(φ) = Θ(Res(φ) + uNS(φ))`. -/
public theorem theorem_intersection {V : Type*} [Finite V] [DecidableEq V] {φ : CNF V}
    (hφ : ¬ φ.Satisfiable) (hnd : ∀ c ∈ φ, c.Nodup) :
    (resComplexity φ ≤ revResComplexity φ ∧
      uSAComplexity φ ≤ 2 * revResComplexity φ + 2 ∧
      revResComplexity φ ≤ 115 * (resComplexity φ + uSAComplexity φ) + 140) ∧
    (resComplexity φ ≤ revResTComplexity φ ∧
      uNSComplexity φ ≤ 2 * revResTComplexity φ + 2 ∧
      revResTComplexity φ ≤ 850 * (resComplexity φ + uNSComplexity φ) + 460) := by
  have h := theorem_intersection_formal hφ hnd
  exact ⟨h.2.2.1, h.2.2.2⟩

/-! ## Unary SA evaluation bound and `TFNP^{dt}` membership of `sodSeq` and `soplSeq` -/

private theorem unarySA_to_realSA_eval_le {V : Type*} [DecidableEq V] {φ : CNF V}
    (π : UnarySARefutation φ) :
    ∃ πR : SARefutation φ, πR.HasDegree π.degree ∧
      ∀ x : V → Bool, 1 + πR.junta.eval x ≤ (π.size : ℝ) := by
  classical
  let polyR : Fin φ.length → MvPolynomial V ℝ := fun i => toMvPoly (mapMLIntToReal (π.poly i))
  let juntaR : ConicalJunta V := {
    terms := π.junta.terms.map fun p => ((p.1 : ℝ), p.2)
    nonneg := fun p hp => by
      rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
      exact Nat.cast_nonneg q.1
  }
  have heval_map : ∀ (q : MLPoly V ℤ) (x : V → Bool),
      evalML (mapMLIntToReal q) x = (evalML (R := ℤ) q x : ℝ) := by
    intro q x
    simp only [mapMLIntToReal_eq_mapRange, evalML_eq_sum]
    rw [Finsupp.sum_mapRange_index (by intro _; simp)]
    simp only [Finsupp.sum, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  have hjunta_eval : ∀ x : V → Bool,
      juntaR.eval x = (evalML (R := ℤ) π.junta.toMLPoly x : ℝ) := by
    intro x
    simp only [juntaR, ConicalJunta.eval_eq_sum, IntConicalJunta.toMLPoly_eq_sum]
    rw [List.map_map]
    dsimp only [Function.comp_def]
    induction π.junta.terms with
    | nil => simp [evalML_zero]
    | cons p tl ih =>
      simp only [List.map_cons, List.sum_cons, evalML_add, Int.cast_add]
      rw [ih]; congr 1
      have hsmul : evalML (R := ℤ) ((p.1 : ℤ) • termML p.2) x =
          (p.1 : ℤ) * evalML (R := ℤ) (termML p.2) x := by
        simp only [evalML_eq_sum]
        rw [Finsupp.sum_smul_index' (by intro _; simp)]
        simp only [Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by ring
      rw [hsmul, evalML_termML]
      split_ifs <;> simp
  have hdeg_toMv : ∀ (q : MLPoly V ℤ), (toMvPoly (mapMLIntToReal q)).totalDegree ≤ degML q := by
    intro q
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro m hm
    simp only [toMvPoly_eq_sum] at hm
    rw [Finsupp.sum, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
    obtain ⟨S, hS, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hSq : S ∈ q.support := Finsupp.support_mapRange hS
    have hdeg_term : (MvPolynomial.C (mapMLIntToReal q S) *
        ∏ v ∈ S, (MvPolynomial.X v : MvPolynomial V ℝ)).totalDegree ≤ S.card := by
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      have hprod_le : ∀ T : Finset V,
          (∏ v ∈ T, (MvPolynomial.X v : MvPolynomial V ℝ)).totalDegree ≤ T.card := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.X a : MvPolynomial V ℝ)
            (∏ v ∈ s, (MvPolynomial.X v : MvPolynomial V ℝ))
          have h2 : (MvPolynomial.X a : MvPolynomial V ℝ).totalDegree ≤ 1 :=
            (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
          calc (MvPolynomial.X a * ∏ v ∈ s, (MvPolynomial.X v : MvPolynomial V ℝ)).totalDegree
              ≤ (MvPolynomial.X a : MvPolynomial V ℝ).totalDegree +
                  (∏ v ∈ s, (MvPolynomial.X v : MvPolynomial V ℝ)).totalDegree := h1
            _ ≤ 1 + s.card := Nat.add_le_add h2 ih
            _ = s.card + 1 := Nat.add_comm 1 s.card
      exact hprod_le S
    have hm_le : m.sum (fun _ k => k) ≤ (MvPolynomial.C (mapMLIntToReal q S) *
        ∏ v ∈ S, (MvPolynomial.X v : MvPolynomial V ℝ)).totalDegree :=
      MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    exact le_trans hm_le (le_trans hdeg_term (degML_le_iff.mp le_rfl S hSq))
  refine ⟨⟨polyR, juntaR, fun x => ?_⟩, ⟨?_, ?_⟩, fun x => ?_⟩
  · have href := congrArg (fun p : MLPoly V ℤ => (evalML (R := ℤ) p x : ℝ)) π.refutes
    rw [evalML_sum, evalML_add, evalML_single, Int.cast_sum, Int.cast_add] at href
    simp only [Finset.notMem_empty, false_implies, implies_true, ↓reduceIte, mul_one,
      Int.cast_one] at href
    rw [hjunta_eval x, ← href]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, eval_toMvPoly_bitPoint, heval_map, eval_toBoolPoly_eq_evalML_clauseNegML,
      ← mapMLIntToReal_clauseNegML, heval_map, evalML_mulML, Int.cast_mul]
  · intro i hne
    have hpi : π.poly i ≠ 0 := by
      intro h0
      apply hne
      dsimp only [polyR]
      have hm0 : mapMLIntToReal (π.poly i) = 0 := by
        rw [h0]; ext S; simp [mapMLIntToReal_eq_mapRange]
      rw [hm0]; simp [toMvPoly_eq_sum]
    have hsup := Finset.le_sup (f := fun j : Fin φ.length =>
      if π.poly j = 0 then 0 else degML (π.poly j) + (φ.get j).length) (Finset.mem_univ i)
    have hle : degML (π.poly i) + (φ.get i).length ≤ π.degree := by
      have h1 : (if π.poly i = 0 then 0 else degML (π.poly i) + (φ.get i).length) ≤ π.degree :=
        le_trans hsup (le_max_left _ π.junta.degree)
      rwa [ite_eq_right hpi] at h1
    exact le_trans (Nat.add_le_add_right (hdeg_toMv (π.poly i)) _) hle
  · have hfold : juntaR.degree = π.junta.degree := by
      simp only [juntaR, ConicalJunta.degree_eq_foldr, IntConicalJunta.degree_eq_foldr]
      induction π.junta.terms with
      | nil => simp
      | cons p tl ih => simp [ih]
    rw [hfold]; exact le_max_right _ _
  · have hterm_le : ∀ (L : List (ℕ × List (Literal V))),
        ((L.map fun p => (p.1 : ℝ) *
          if ∀ l ∈ p.2, Literal.eval x l = true then (1 : ℝ) else 0).sum) ≤
        ((L.map fun p => p.1 * unaryNormML (termML (R := ℤ) p.2)).sum : ℝ) := by
      intro L
      induction L with
      | nil => simp
      | cons p tl ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        refine add_le_add ?_ ih
        by_cases hsat : ∀ l ∈ p.2, Literal.eval x l = true
        · rw [ite_eq_left hsat, mul_one]
          have hne0 : termML (R := ℤ) p.2 ≠ 0 := by
            intro h0
            have := congrArg (fun q => evalML q x) h0
            rw [evalML_termML, evalML_zero, ite_eq_left hsat] at this
            exact one_ne_zero this
          have hnorm1 : 1 ≤ unaryNormML (termML (R := ℤ) p.2) := by
            obtain ⟨S, hS⟩ := Finsupp.support_nonempty_iff.mpr hne0
            have hpos : 0 < (termML (R := ℤ) p.2 S).natAbs :=
              Int.natAbs_pos.mpr (Finsupp.mem_support_iff.mp hS)
            have hle : (termML (R := ℤ) p.2 S).natAbs ≤ unaryNormML (termML (R := ℤ) p.2) :=
              Finset.single_le_sum (f := fun T => (termML (R := ℤ) p.2 T).natAbs)
                (fun _ _ => Nat.zero_le _) hS
            omega
          exact_mod_cast Nat.le_mul_of_pos_right p.1 hnorm1
        · rw [ite_eq_right hsat, mul_zero]; exact Nat.cast_nonneg _
    have hje : juntaR.eval x ≤
        ((π.junta.terms.map fun p => p.1 * unaryNormML (termML (R := ℤ) p.2)).sum : ℝ) := by
      simp only [juntaR, ConicalJunta.eval_eq_sum]
      rw [List.map_map]
      exact hterm_le π.junta.terms
    have hsz : 1 + (π.junta.terms.map fun p => p.1 * unaryNormML (termML (R := ℤ) p.2)).sum ≤
        π.size := by
      simp only [UnarySARefutation.size_eq_add]; omega
    have hszR : (1 : ℝ) +
        ((π.junta.terms.map fun p => p.1 * unaryNormML (termML (R := ℤ) p.2)).sum : ℝ) ≤
        (π.size : ℝ) := by exact_mod_cast hsz
    linarith

private def readBitsDTLocal {ι : Type*} : ∀ {k : ℕ}, (Fin k → ι) → DecisionTree ι (Fin k → Bool)
  | 0, _ => DecisionTree.leaf Fin.elim0
  | _ + 1, vars =>
    DecisionTree.node (vars 0)
      ((readBitsDTLocal (fun i => vars i.succ)).map fun rest => Fin.cons false rest)
      ((readBitsDTLocal (fun i => vars i.succ)).map fun rest => Fin.cons true rest)

private theorem eval_readBitsDTLocal {ι : Type*} :
    ∀ {k : ℕ} (vars : Fin k → ι) (x : ι → Bool),
      (readBitsDTLocal vars).eval x = fun t => x (vars t)
  | 0, _, _ => funext fun t => Fin.elim0 t
  | _ + 1, vars, x => by
    simp only [readBitsDTLocal, DecisionTree.eval_node]
    cases hx : x (vars 0) <;>
      simp only [DecisionTree.eval_map, eval_readBitsDTLocal] <;>
      funext t <;> refine Fin.cases ?_ ?_ t <;> simp [hx]

private theorem depth_readBitsDTLocal_le {ι : Type*} :
    ∀ {k : ℕ} (vars : Fin k → ι), (readBitsDTLocal vars).depth ≤ k
  | 0, _ => by simp [readBitsDTLocal, DecisionTree.depth_leaf]
  | k + 1, vars => by
    simp only [readBitsDTLocal, DecisionTree.depth_node, DecisionTree.depth_map, max_self]
    exact Nat.add_le_add_right (depth_readBitsDTLocal_le (fun i => vars i.succ)) 1

/-- `sodSeq ∈ TFNP^{dt}` (`PLS^{dt}`). -/
public theorem inTFNPdt_sodSeq : InTFNPdt sodSeq := by
  refine ⟨2, 1, fun m (u : Fin (m + 1) × Fin (m + 1)) => ?_⟩
  let n := m + 1
  let e : Fin (sodSeq.inputLen m) ≃ SoDVar n := (Fintype.equivFin (SoDVar n)).symm
  let readSucc (v : Fin n × Fin n) : DecisionTree (Fin (sodSeq.inputLen m)) (Option (Fin n)) :=
    (readBitsDTLocal (fun t : Fin (ptrBits n) => e.symm (v, t))).map (decodeOpt n)
  have hread_eval : ∀ (v : Fin n × Fin n) (x : Fin (sodSeq.inputLen m) → Bool),
      (readSucc v).eval x = sodSucc (x ∘ e.symm) v := fun v x => by
    simp only [readSucc, sodSucc_eq_decodeOpt]
    rw [DecisionTree.eval_map, eval_readBitsDTLocal]
    rfl
  have hread_depth : ∀ v, (readSucc v).depth ≤ ptrBits n := fun v => by
    dsimp only [readSucc]; rw [DecisionTree.depth_map]; exact depth_readBitsDTLocal_le _
  let T : DecisionTree (Fin (sodSeq.inputLen m)) Bool :=
    (readSucc u).bind fun sOpt =>
      match sOpt with
      | none => DecisionTree.leaf (decide (u.1.val = 0 ∧ u.2.val = 0))
      | some k =>
        if hlt : u.1.val + 1 < n then
          (readSucc (⟨u.1.val + 1, hlt⟩, k)).map fun sOpt' => decide (sOpt' = none)
        else DecisionTree.leaf true
  refine ⟨T, ?_, fun x => ?_⟩
  · have hT_d : T.depth ≤ 2 * ptrBits n := by
      dsimp only [T]
      refine le_trans (DecisionTree.depth_bind_le _ _ (d := ptrBits n) fun sOpt => ?_)
        (by have := hread_depth u; omega)
      cases sOpt with
      | none => simp [DecisionTree.depth_leaf]
      | some k =>
        split_ifs
        · rw [DecisionTree.depth_map]; exact hread_depth _
        · simp [DecisionTree.depth_leaf]
    have hcard : n ≤ sodSeq.inputLen m := by
      change n ≤ Fintype.card (SoDVar n)
      simp only [Fintype.card_prod, Fintype.card_fin]
      have hn1 : 1 ≤ n := Nat.succ_pos m
      have hpb : 1 ≤ ptrBits n := Nat.clog_pos (by decide) (by omega)
      have h1 : n ≤ n * n := Nat.le_mul_of_pos_right n hn1
      have h2 : n * n ≤ n * n * ptrBits n := Nat.le_mul_of_pos_right _ hpb
      omega
    have hpb_le : ptrBits n ≤ Nat.clog 2 (sodSeq.inputLen m + 2) :=
      Nat.clog_mono_right 2 (by omega)
    rw [pow_one]; omega
  · change T.eval x = true ↔ sodRel (x ∘ e.symm) u
    dsimp only [T]
    rw [DecisionTree.eval_bind, hread_eval]
    simp only [sodRel_iff, sodActive_iff]
    cases hs : sodSucc (x ∘ e.symm) u with
    | none =>
      simp [DecisionTree.eval_leaf]
    | some k =>
      dsimp only
      by_cases hlt : u.1.val + 1 < n
      · rw [dite_eq_left hlt, DecisionTree.eval_map, hread_eval]
        have hne : u.1.val + 1 ≠ n := by omega
        cases hs' : sodSucc (x ∘ e.symm) (⟨u.1.val + 1, hlt⟩, k) <;>
          simp [hlt, hne, hs']
      · rw [dite_eq_right hlt, DecisionTree.eval_leaf]
        have hlast : u.1.val + 1 = n := by have := u.1.isLt; omega
        simp [hlast]

private def idFormulationLocal {ι O : Type*} (R : TotalSearchProblem ι O) : Formulation R R where
  f j := DecisionTree.node j (DecisionTree.leaf false) (DecisionTree.leaf true)
  g o := DecisionTree.leaf o
  correct x o ho := by
    have hx : (fun j => (DecisionTree.node j (DecisionTree.leaf false)
        (DecisionTree.leaf true)).eval x) = x := by
      funext j; cases h : x j <;> simp [DecisionTree.eval_node, DecisionTree.eval_leaf, h]
    simpa [DecisionTree.eval_leaf, hx] using ho

/-- `PLS^{dt}` contains `sodSeq`. -/
public theorem plsDt_sodSeq : PLSdt sodSeq := by
  refine ⟨inTFNPdt_sodSeq, 2, 1, fun n => ?_⟩
  have hle : dtComplexity sodSeq (sodSeq.problem n) ≤
      (idFormulationLocal (sodSeq.problem n)).complexity :=
    dtComplexity_le (idFormulationLocal (sodSeq.problem n))
  have hid_d : (idFormulationLocal (sodSeq.problem n)).depth ≤ 1 := by
    rw [Formulation.depth_le_iff]
    exact ⟨fun _ => by simp [idFormulationLocal, DecisionTree.depth_node, DecisionTree.depth_leaf],
      fun _ => by simp [idFormulationLocal, DecisionTree.depth_leaf]⟩
  have hc_le : Nat.clog 2 (sodSeq.inputLen n) ≤ Nat.clog 2 (sodSeq.inputLen n + 2) :=
    Nat.clog_mono_right 2 (by omega)
  have hpos : 1 ≤ Nat.clog 2 (sodSeq.inputLen n + 2) := Nat.clog_pos (by decide) (by omega)
  simp only [Formulation.complexity_eq_add_depth] at hle
  simp only [Fintype.card_fin] at hle
  dsimp only
  rw [pow_one]
  omega

/-- `soplSeq ∈ TFNP^{dt}` (`SOPL^{dt}`). -/
public theorem inTFNPdt_soplSeq : InTFNPdt soplSeq := by
  refine ⟨4, 1, fun m (u : Fin (m + 1) × Fin (m + 1)) => ?_⟩
  let n := m + 1
  let e : Fin (soplSeq.inputLen m) ≃ GridVar n := (Fintype.equivFin (GridVar n)).symm
  let readS (v : Fin n × Fin n) : DecisionTree (Fin (soplSeq.inputLen m)) (Option (Fin n)) :=
    (readBitsDTLocal (fun t : Fin (ptrBits n) => e.symm (false, v, t))).map (decodeOpt n)
  let readP (v : Fin n × Fin n) : DecisionTree (Fin (soplSeq.inputLen m)) (Option (Fin n)) :=
    (readBitsDTLocal (fun t : Fin (ptrBits n) => e.symm (true, v, t))).map (decodeOpt n)
  have hS_eval : ∀ v x, (readS v).eval x = gridSucc (x ∘ e.symm) v := fun v x => by
    simp only [readS, gridSucc_eq_decodeOpt]; rw [DecisionTree.eval_map, eval_readBitsDTLocal]; rfl
  have hP_eval : ∀ v x, (readP v).eval x = gridPred (x ∘ e.symm) v := fun v x => by
    simp only [readP, gridPred_eq_decodeOpt]; rw [DecisionTree.eval_map, eval_readBitsDTLocal]; rfl
  have hS_d : ∀ v, (readS v).depth ≤ ptrBits n := fun v => by
    dsimp only [readS]; rw [DecisionTree.depth_map]; exact depth_readBitsDTLocal_le _
  have hP_d : ∀ v, (readP v).depth ≤ ptrBits n := fun v => by
    dsimp only [readP]; rw [DecisionTree.depth_map]; exact depth_readBitsDTLocal_le _
  let actDT : DecisionTree (Fin (soplSeq.inputLen m)) Bool :=
    (readS u).bind fun sOpt =>
      match sOpt with
      | none => DecisionTree.leaf false
      | some k =>
        if hlt : u.1.val + 1 < n then
          (readP (⟨u.1.val + 1, hlt⟩, k)).map fun pOpt => decide (pOpt = some u.2)
        else DecisionTree.leaf true
  let predDT : DecisionTree (Fin (soplSeq.inputLen m)) Bool :=
    if hpos : 0 < u.1.val then
      (readP u).bind fun pOpt =>
        match pOpt with
        | none => DecisionTree.leaf false
        | some a =>
          (readS (⟨u.1.val - 1, by omega⟩, a)).map fun sOpt => decide (sOpt = some u.2)
    else DecisionTree.leaf false
  have hact_eval : ∀ x, actDT.eval x = true ↔ gridActive (x ∘ e.symm) u := fun x => by
    simp only [actDT, gridActive_iff]
    rw [DecisionTree.eval_bind, hS_eval]
    by_cases hlt : u.1.val + 1 < n
    · rw [dite_eq_left hlt]
      cases hs : gridSucc (x ∘ e.symm) u with
      | none => simp [DecisionTree.eval_leaf]
      | some k =>
        dsimp only
        rw [dite_eq_left hlt, DecisionTree.eval_map, hP_eval]
        simp
    · rw [dite_eq_right hlt]
      cases hs : gridSucc (x ∘ e.symm) u with
      | none => simp [DecisionTree.eval_leaf]
      | some k => dsimp only; rw [dite_eq_right hlt, DecisionTree.eval_leaf]; simp
  have hpred_eval : ∀ x, predDT.eval x = true ↔ gridHasPred (x ∘ e.symm) u := fun x => by
    simp only [predDT, gridHasPred_iff]
    by_cases hpos : 0 < u.1.val
    · rw [dite_eq_left hpos, DecisionTree.eval_bind, hP_eval]
      cases hp : gridPred (x ∘ e.symm) u with
      | none => simp [DecisionTree.eval_leaf]
      | some a =>
        rw [DecisionTree.eval_map, hS_eval]
        simp [hpos]
    · rw [dite_eq_right hpos, DecisionTree.eval_leaf]
      simp [hpos]
  have hact_d : actDT.depth ≤ 2 * ptrBits n := by
    dsimp only [actDT]
    refine le_trans (DecisionTree.depth_bind_le _ _ (d := ptrBits n) fun sOpt => ?_)
      (by have := hS_d u; omega)
    cases sOpt with
    | none => simp [DecisionTree.depth_leaf]
    | some k =>
      split_ifs
      · rw [DecisionTree.depth_map]; exact hP_d _
      · simp [DecisionTree.depth_leaf]
  have hpred_d : predDT.depth ≤ 2 * ptrBits n := by
    dsimp only [predDT]
    split_ifs
    · refine le_trans (DecisionTree.depth_bind_le _ _ (d := ptrBits n) fun pOpt => ?_)
        (by have := hP_d u; omega)
      cases pOpt with
      | none => simp [DecisionTree.depth_leaf]
      | some a => rw [DecisionTree.depth_map]; exact hS_d _
    · simp [DecisionTree.depth_leaf]
  let T : DecisionTree (Fin (soplSeq.inputLen m)) Bool :=
    actDT.bind fun isAct =>
      predDT.map fun hasPr =>
        (decide (u.1.val = 0 ∧ u.2.val = 0) && !isAct) ||
        (decide (u.1.val + 1 = n) && isAct) ||
        (!isAct && hasPr)
  refine ⟨T, ?_, fun x => ?_⟩
  · have hT_d : T.depth ≤ 4 * ptrBits n := by
      dsimp only [T]
      refine le_trans (DecisionTree.depth_bind_le _ _ (d := 2 * ptrBits n) fun _ => ?_) (by omega)
      rw [DecisionTree.depth_map]; exact hpred_d
    have hcard : n ≤ soplSeq.inputLen m := by
      change n ≤ Fintype.card (GridVar n)
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      have hn1 : 1 ≤ n := Nat.succ_pos m
      have hpb : 1 ≤ ptrBits n := Nat.clog_pos (by decide) (by omega)
      have h1 : n ≤ 2 * (n * n) := by
        have := Nat.le_mul_of_pos_right n hn1; omega
      have h2 : 2 * (n * n) ≤ 2 * (n * n * ptrBits n) :=
        Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ hpb)
      omega
    have hpb_le : ptrBits n ≤ Nat.clog 2 (soplSeq.inputLen m + 2) :=
      Nat.clog_mono_right 2 (by omega)
    rw [pow_one]; omega
  · change T.eval x = true ↔ soplRel (x ∘ e.symm) u
    dsimp only [T]
    rw [DecisionTree.eval_bind, DecisionTree.eval_map]
    simp only [soplRel_iff, gridProperSink_iff]
    rw [← hact_eval x, ← hpred_eval x]
    cases actDT.eval x <;> cases predDT.eval x <;> simp

/-- `SOPL^{dt}` contains `soplSeq`. -/
public theorem soplDt_soplSeq : SOPLdt soplSeq := by
  refine ⟨inTFNPdt_soplSeq, 2, 1, fun n => ?_⟩
  have hle :
      dtComplexity soplSeq (soplSeq.problem n) ≤
        (idFormulationLocal (soplSeq.problem n)).complexity :=
    dtComplexity_le (idFormulationLocal (soplSeq.problem n))
  have hid_d : (idFormulationLocal (soplSeq.problem n)).depth ≤ 1 := by
    rw [Formulation.depth_le_iff]
    exact ⟨fun _ => by simp [idFormulationLocal, DecisionTree.depth_node, DecisionTree.depth_leaf],
      fun _ => by simp [idFormulationLocal, DecisionTree.depth_leaf]⟩
  have hc_le : Nat.clog 2 (soplSeq.inputLen n) ≤ Nat.clog 2 (soplSeq.inputLen n + 2) :=
    Nat.clog_mono_right 2 (by omega)
  have hpos : 1 ≤ Nat.clog 2 (soplSeq.inputLen n + 2) := Nat.clog_pos (by decide) (by omega)
  simp only [Formulation.complexity_eq_add_depth] at hle
  simp only [Fintype.card_fin] at hle
  dsimp only
  rw [pow_one]
  omega

private theorem exists_sod_to_seq_formulation {N k : ℕ} [NeZero N] (h : k + 1 = N) :
    ∃ F : Formulation (sodProblem N) (sodSeq.problem k), F.HasDepth 1 := by
  subst h
  let F := (sodProblem (k + 1)).toReindexFormulation (Fintype.equivFin (SoDVar (k + 1))).symm
  have hF : F.HasDepth 1 :=
    ⟨fun _ => by simp [F, TotalSearchProblem.toReindexFormulation_f,
        DecisionTree.depth_node, DecisionTree.depth_leaf],
      fun _ => by simp [F, TotalSearchProblem.toReindexFormulation_g, DecisionTree.depth_leaf]⟩
  exact ⟨F, hF⟩

private theorem exists_sopl_to_seq_formulation {N k : ℕ} [NeZero N] (h : k + 1 = N) :
    ∃ F : Formulation (soplProblem N) (soplSeq.problem k), F.HasDepth 1 := by
  subst h
  let F := (soplProblem (k + 1)).toReindexFormulation (Fintype.equivFin (GridVar (k + 1))).symm
  have hF : F.HasDepth 1 :=
    ⟨fun _ => by simp [F, TotalSearchProblem.toReindexFormulation_f,
        DecisionTree.depth_node, DecisionTree.depth_leaf],
      fun _ => by simp [F, TotalSearchProblem.toReindexFormulation_g, DecisionTree.depth_leaf]⟩
  exact ⟨F, hF⟩

private theorem two_mul_add_one_le_two_pow : ∀ t ≥ 4, 2 * t + 1 ≤ 2 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ r hr ih => rw [pow_succ]; omega

private theorem three_mul_add_one_le_two_pow : ∀ t ≥ 4, 3 * t + 1 ≤ 2 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ r hr ih => rw [pow_succ]; omega

/-! ## Corollary 1 (`cor:pls-ppads`, `main.tex:447-449`): `PLS^{dt} ⊈ PPADS^{dt}` -/

private theorem sod_ppads_arith {C k E L fComp fDepth deg sz : ℕ}
    (hE4 : 4 ≤ E)
    (hFc : fComp ≤ C * (6 * E) ^ k)
    (hlogL : Nat.clog 2 L ≤ fComp)
    (hFd : fDepth ≤ fComp)
    (hpb_n : ptrBits (2 ^ E) ≤ E + 1)
    (hpb_nn : ptrBits (2 ^ E * 2 ^ E) ≤ 2 * E + 1)
    (hdeg : deg ≤ 5 * max (2 * ((fDepth + 1) * (4 * ptrBits (2 ^ E * 2 ^ E))))
      (finBits L * (2 * ((fDepth + 1) * (4 * ptrBits (2 ^ E * 2 ^ E))))))
    (hsz : sz ≤ 1 + 2 * L * 2 ^ (15 * max (2 * ((fDepth + 1) * (4 * ptrBits (2 ^ E * 2 ^ E))))
      (finBits L * (2 * ((fDepth + 1) * (4 * ptrBits (2 ^ E * 2 ^ E)))))))
    (hEbig :
      let C1 := C + 1
      let A_ptr := 20 * C1 ^ 2 * 6 ^ (2 * k)
      let A_d := 5 * A_ptr
      let A_D := 2 * (6 * A_d + 1)
      let A_sz := C1 * 6 ^ k + 15 * A_ptr + 2
      (max (max (30 * A_d + 1) (1536 * A_D ^ 2 + 16 * A_D + 5)) (A_sz + 1)) * E ^ (4 * k + 6) <
        2 ^ (E - 2)) :
    30 * deg ≤ 2 ^ E ∧
    1536 * ((max deg (2 * deg * ptrBits (2 ^ E * 2 ^ E)) + 1) * ptrBits (2 ^ E)) ^ 2 +
      16 * ((max deg (2 * deg * ptrBits (2 ^ E * 2 ^ E)) + 1) * ptrBits (2 ^ E)) + 4 < 2 ^ E ∧
    (sz : ℝ) < (7 / 5 : ℝ) ^ (2 ^ E) := by
  dsimp only at hEbig
  obtain ⟨C1, hC1_def⟩ : ∃ x, x = C + 1 := ⟨_, rfl⟩
  obtain ⟨A_ptr, hA_ptr_def⟩ : ∃ x, x = 20 * C1 ^ 2 * 6 ^ (2 * k) := ⟨_, rfl⟩
  obtain ⟨A_d, hA_d_def⟩ : ∃ x, x = 5 * A_ptr := ⟨_, rfl⟩
  obtain ⟨A_D, hA_D_def⟩ : ∃ x, x = 2 * (6 * A_d + 1) := ⟨_, rfl⟩
  obtain ⟨A_sz, hA_sz_def⟩ : ∃ x, x = C1 * 6 ^ k + 15 * A_ptr + 2 := ⟨_, rfl⟩
  obtain ⟨A_big, hA_big_def⟩ :
      ∃ x, x = max (max (30 * A_d + 1) (1536 * A_D ^ 2 + 16 * A_D + 5)) (A_sz + 1) := ⟨_, rfl⟩
  have hEbig' : A_big * E ^ (4 * k + 6) < 2 ^ (E - 2) := by
    rw [hA_big_def, hA_sz_def, hA_D_def, hA_d_def, hA_ptr_def, hC1_def]; exact hEbig
  set d_ptr := max (2 * ((fDepth + 1) * (4 * ptrBits (2 ^ E * 2 ^ E))))
    (finBits L * (2 * ((fDepth + 1) * (4 * ptrBits (2 ^ E * 2 ^ E)))))
  have hE1 : 1 ≤ E := by omega
  have hEk1 : 1 ≤ E ^ k := Nat.one_le_pow _ _ hE1
  have h6k1 : 1 ≤ 6 ^ k := Nat.one_le_pow _ _ (by decide)
  have hC1_pos : 1 ≤ C1 := by omega
  have hE_pow_mono : ∀ a b : ℕ, a ≤ b → E ^ a ≤ E ^ b :=
    fun a b hab => Nat.pow_le_pow_right hE1 hab
  have hFc_E : fComp ≤ C * 6 ^ k * E ^ k := by
    calc fComp ≤ C * (6 * E) ^ k := hFc
      _ = C * (6 ^ k * E ^ k) := by rw [mul_pow]
      _ = C * 6 ^ k * E ^ k := by ring
  have hFc1 : fComp + 1 ≤ C1 * 6 ^ k * E ^ k := by
    calc fComp + 1 ≤ C * 6 ^ k * E ^ k + 1 := Nat.add_le_add_right hFc_E 1
      _ ≤ C * 6 ^ k * E ^ k + 6 ^ k * E ^ k := Nat.add_le_add_left (Nat.mul_pos h6k1 hEk1) _
      _ = C1 * 6 ^ k * E ^ k := by rw [hC1_def]; ring
  have hpb_nn_E : 4 * ptrBits (2 ^ E * 2 ^ E) ≤ 10 * E := by omega
  have hd_inner : 2 * ((fDepth + 1) * (4 * ptrBits (2 ^ E * 2 ^ E))) ≤
      20 * C1 * 6 ^ k * E ^ (k + 1) := by
    have h1 : fDepth + 1 ≤ C1 * 6 ^ k * E ^ k := by omega
    have h2 := Nat.mul_le_mul h1 hpb_nn_E
    have h3 : 2 * (C1 * 6 ^ k * E ^ k * (10 * E)) = 20 * C1 * 6 ^ k * E ^ (k + 1) := by
      rw [pow_succ]; ring
    exact h3 ▸ Nat.mul_le_mul_left 2 h2
  have hd_ptr_E : d_ptr ≤ A_ptr * E ^ (2 * k + 1) := by
    dsimp only [d_ptr]; rw [hA_ptr_def]
    apply max_le
    · have hc : C1 ≤ C1 ^ 2 := by simpa [sq] using Nat.le_mul_of_pos_right C1 hC1_pos
      have hb : 6 ^ k ≤ 6 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
      have he : E ^ (k + 1) ≤ E ^ (2 * k + 1) := hE_pow_mono (k + 1) (2 * k + 1) (by omega)
      exact le_trans hd_inner (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 20 hc) hb) he)
    · have hfb_E : finBits L ≤ C1 * 6 ^ k * E ^ k := by simp only [finBits_eq_clog]; omega
      have hprod := Nat.mul_le_mul hfb_E hd_inner
      have heq : (C1 * 6 ^ k * E ^ k) * (20 * C1 * 6 ^ k * E ^ (k + 1)) =
          20 * C1 ^ 2 * 6 ^ (2 * k) * E ^ (2 * k + 1) := by
        have h62 : 6 ^ k * 6 ^ k = 6 ^ (2 * k) := by rw [← pow_add, two_mul]
        have hE2 : E ^ k * E ^ (k + 1) = E ^ (2 * k + 1) := by
          rw [← pow_add, show k + (k + 1) = 2 * k + 1 by omega]
        calc (C1 * 6 ^ k * E ^ k) * (20 * C1 * 6 ^ k * E ^ (k + 1))
            = 20 * (C1 * C1) * (6 ^ k * 6 ^ k) * (E ^ k * E ^ (k + 1)) := by ring
          _ = 20 * C1 ^ 2 * 6 ^ (2 * k) * E ^ (2 * k + 1) := by rw [← sq, h62, hE2]
      exact heq ▸ hprod
  have hdeg_E : deg ≤ A_d * E ^ (2 * k + 1) := by
    rw [hA_d_def]
    have := Nat.mul_le_mul_left 5 hd_ptr_E
    have heq : 5 * (A_ptr * E ^ (2 * k + 1)) = 5 * A_ptr * E ^ (2 * k + 1) := by ring
    omega
  have h2pow_le_n : 2 ^ (E - 2) ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (by omega)
  have h30d : 30 * deg ≤ 2 ^ E := by
    have h1 : 30 * deg ≤ 30 * A_d * E ^ (2 * k + 1) := by
      have := Nat.mul_le_mul_left 30 hdeg_E
      have heq : 30 * (A_d * E ^ (2 * k + 1)) = 30 * A_d * E ^ (2 * k + 1) := by ring
      omega
    have h30_le : 30 * A_d ≤ A_big := by
      rw [hA_big_def]
      exact le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have h2 : 30 * A_d * E ^ (2 * k + 1) ≤ A_big * E ^ (4 * k + 6) :=
      Nat.mul_le_mul h30_le (hE_pow_mono (2 * k + 1) (4 * k + 6) (by omega))
    omega
  set D := (max deg (2 * deg * ptrBits (2 ^ E * 2 ^ E)) + 1) * ptrBits (2 ^ E)
  have hD_E : D ≤ A_D * E ^ (2 * k + 3) := by
    have hpb_nn3 : ptrBits (2 ^ E * 2 ^ E) ≤ 3 * E := by omega
    have hpb_n2 : ptrBits (2 ^ E) ≤ 2 * E := by omega
    have hmul1 : 2 * deg * ptrBits (2 ^ E * 2 ^ E) ≤ 6 * A_d * E ^ (2 * k + 2) := by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hdeg_E) hpb_nn3
      have heq : 2 * (A_d * E ^ (2 * k + 1)) * (3 * E) = 6 * A_d * E ^ (2 * k + 2) := by
        rw [pow_succ]; ring
      exact heq ▸ h1
    have hdeg2 : deg ≤ 6 * A_d * E ^ (2 * k + 2) :=
      le_trans hdeg_E (Nat.mul_le_mul (by omega) (hE_pow_mono (2 * k + 1) (2 * k + 2) (by omega)))
    have hmax1 : max deg (2 * deg * ptrBits (2 ^ E * 2 ^ E)) + 1 ≤
        (6 * A_d + 1) * E ^ (2 * k + 2) := by
      have hm := max_le hdeg2 hmul1
      have h1 : 1 ≤ E ^ (2 * k + 2) := Nat.one_le_pow _ _ hE1
      have heq : (6 * A_d + 1) * E ^ (2 * k + 2) =
          6 * A_d * E ^ (2 * k + 2) + E ^ (2 * k + 2) := by ring
      omega
    have hprod := Nat.mul_le_mul hmax1 hpb_n2
    have heq : (6 * A_d + 1) * E ^ (2 * k + 2) * (2 * E) = A_D * E ^ (2 * k + 3) := by
      rw [hA_D_def, pow_succ]; ring
    exact heq ▸ hprod
  have hapx : 1536 * D ^ 2 + 16 * D + 4 < 2 ^ E := by
    have hDsq : D ^ 2 ≤ A_D ^ 2 * E ^ (4 * k + 6) := by
      calc D ^ 2 ≤ (A_D * E ^ (2 * k + 3)) ^ 2 := Nat.pow_le_pow_left hD_E 2
        _ = A_D ^ 2 * (E ^ (2 * k + 3)) ^ 2 := mul_pow _ _ 2
        _ = A_D ^ 2 * E ^ (4 * k + 6) := by
            rw [← pow_mul, show (2 * k + 3) * 2 = 4 * k + 6 by ring]
    have hD1 : D ≤ A_D * E ^ (4 * k + 6) :=
      le_trans hD_E (Nat.mul_le_mul_left A_D (hE_pow_mono (2 * k + 3) (4 * k + 6) (by omega)))
    have h1E : 1 ≤ E ^ (4 * k + 6) := Nat.one_le_pow _ _ hE1
    have hsum : 1536 * D ^ 2 + 16 * D + 4 ≤ (1536 * A_D ^ 2 + 16 * A_D + 4) * E ^ (4 * k + 6) := by
      have h1 := Nat.mul_le_mul_left 1536 hDsq
      have h2 := Nat.mul_le_mul_left 16 hD1
      have heq : (1536 * A_D ^ 2 + 16 * A_D + 4) * E ^ (4 * k + 6) =
          1536 * (A_D ^ 2 * E ^ (4 * k + 6)) + 16 * (A_D * E ^ (4 * k + 6)) +
            4 * E ^ (4 * k + 6) := by ring
      omega
    have hbig : (1536 * A_D ^ 2 + 16 * A_D + 4) * E ^ (4 * k + 6) < A_big * E ^ (4 * k + 6) := by
      have hlt : 1536 * A_D ^ 2 + 16 * A_D + 4 < A_big := by
        rw [hA_big_def]
        exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) (le_max_left _ _))
      exact Nat.mul_lt_mul_of_pos_right hlt h1E
    omega
  have hsz_nat : sz ≤ 2 ^ (A_sz * E ^ (2 * k + 1)) := by
    have hL_le : L ≤ 2 ^ (C1 * 6 ^ k * E ^ k) :=
      le_trans (Nat.le_pow_clog (by decide) L)
        (Nat.pow_le_pow_right (by decide) (by omega))
    have h15_le : 2 ^ (15 * d_ptr) ≤ 2 ^ (15 * A_ptr * E ^ (2 * k + 1)) := by
      refine Nat.pow_le_pow_right (by decide) ?_
      have := Nat.mul_le_mul_left 15 hd_ptr_E
      have heq : 15 * (A_ptr * E ^ (2 * k + 1)) = 15 * A_ptr * E ^ (2 * k + 1) := by ring
      omega
    have hprod_pos : 1 ≤ 2 ^ (C1 * 6 ^ k * E ^ k) * 2 ^ (15 * A_ptr * E ^ (2 * k + 1)) :=
      Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    have hstep1 : sz ≤ 4 * (2 ^ (C1 * 6 ^ k * E ^ k) * 2 ^ (15 * A_ptr * E ^ (2 * k + 1))) := by
      have h1 := Nat.mul_le_mul hL_le h15_le
      have h2 : 2 * L * 2 ^ (15 * d_ptr) = 2 * (L * 2 ^ (15 * d_ptr)) := by ring
      omega
    have hstep2 : 4 * (2 ^ (C1 * 6 ^ k * E ^ k) * 2 ^ (15 * A_ptr * E ^ (2 * k + 1))) =
        2 ^ (C1 * 6 ^ k * E ^ k + 15 * A_ptr * E ^ (2 * k + 1) + 2) := by
      rw [pow_add, pow_add]; ring
    have hexp_le : C1 * 6 ^ k * E ^ k + 15 * A_ptr * E ^ (2 * k + 1) + 2 ≤
        A_sz * E ^ (2 * k + 1) := by
      have h1 : C1 * 6 ^ k * E ^ k ≤ C1 * 6 ^ k * E ^ (2 * k + 1) :=
        Nat.mul_le_mul_left _ (hE_pow_mono k (2 * k + 1) (by omega))
      have h2 : 1 ≤ E ^ (2 * k + 1) := Nat.one_le_pow _ _ hE1
      have heq : A_sz * E ^ (2 * k + 1) =
          C1 * 6 ^ k * E ^ (2 * k + 1) + 15 * A_ptr * E ^ (2 * k + 1) +
            2 * E ^ (2 * k + 1) := by rw [hA_sz_def]; ring
      omega
    exact le_trans hstep1 (hstep2 ▸ Nat.pow_le_pow_right (by decide) hexp_le)
  have hexp_lt : A_sz * E ^ (2 * k + 1) < 2 ^ (E - 2) := by
    have hAsz_le : A_sz ≤ A_big := by
      rw [hA_big_def]; exact le_trans (Nat.le_succ _) (le_max_right _ _)
    have h1 := Nat.mul_le_mul hAsz_le (hE_pow_mono (2 * k + 1) (4 * k + 6) (by omega))
    omega
  have hsz_lt : (sz : ℝ) < (2 : ℝ) ^ (2 ^ (E - 2)) := by
    have hnat_lt : sz < 2 ^ (2 ^ (E - 2)) :=
      lt_of_le_of_lt hsz_nat (Nat.pow_lt_pow_right (by decide) hexp_lt)
    exact_mod_cast hnat_lt
  have hlb_ge : (2 : ℝ) ^ (2 ^ (E - 2)) ≤ (7 / 5 : ℝ) ^ (2 ^ E) := by
    have hcube : (2 : ℝ) ≤ (7 / 5 : ℝ) ^ 3 := by norm_num
    have h1 : (2 : ℝ) ^ (2 ^ (E - 2)) ≤ ((7 / 5 : ℝ) ^ 3) ^ (2 ^ (E - 2)) :=
      pow_le_pow_left₀ (by norm_num) hcube _
    rw [← pow_mul] at h1
    have h3le : 3 * 2 ^ (E - 2) ≤ 2 ^ E := by
      have h4eq : 4 * 2 ^ (E - 2) = 2 ^ E := by
        have : E = 2 + (E - 2) := by omega
        conv_rhs => rw [this, pow_add]
        rfl
      omega
    exact le_trans h1 (pow_le_pow_right₀ (by norm_num) h3le)
  exact ⟨h30d, hapx, lt_of_lt_of_le hsz_lt hlb_ge⟩

/-- `sodSeq` is not in `PPADS^{dt}`. -/
public theorem not_ppadsDt_sodSeq : ¬ PPADSdt sodSeq := by
  rintro ⟨_, C, k, hC⟩
  let C1 := C + 1
  let A_ptr : ℕ := 20 * C1 ^ 2 * 6 ^ (2 * k)
  let A_d : ℕ := 5 * A_ptr
  let A_D : ℕ := 2 * (6 * A_d + 1)
  let A_sz : ℕ := C1 * 6 ^ k + 15 * A_ptr + 2
  let A_big : ℕ := max (max (30 * A_d + 1) (1536 * A_D ^ 2 + 16 * A_D + 5)) (A_sz + 1)
  obtain ⟨E, hE4, hEbig⟩ := exists_pow_gt_mul_pow A_big (4 * k + 6)
  let n : ℕ := 2 ^ E
  have hn2 : 2 ≤ n := by
    have : 2 ^ 4 ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) hE4
    dsimp only [n]; omega
  have : NeZero n := ⟨by omega⟩
  have : NeZero (n * n) := ⟨by positivity⟩
  let idx : ℕ := n * n - 1
  have hidx1 : idx + 1 = n * n := by
    have : 1 ≤ n * n := Nat.mul_pos (by omega) (by omega)
    dsimp only [idx]; omega
  have hpb_n : ptrBits n ≤ E + 1 := by
    simp only [ptrBits_eq_clog, n]
    refine le_trans (clog_add_one_le (2 ^ E)) ?_
    rw [Nat.clog_pow _ _ (by decide)]
  have hpb_nn : ptrBits (n * n) ≤ 2 * E + 1 := by
    have hnn : n * n = 2 ^ (2 * E) := by dsimp only [n]; rw [← pow_add, two_mul]
    rw [ptrBits_eq_clog, hnn]
    refine le_trans (clog_add_one_le (2 ^ (2 * E))) ?_
    rw [Nat.clog_pow _ _ (by decide)]
  have hB_le : Nat.clog 2 (sodSeq.inputLen idx + 2) ≤ 6 * E := by
    have hcard : sodSeq.inputLen idx = n * n * (n * n) * ptrBits (n * n) := by
      change Fintype.card (SoDVar (idx + 1)) = _
      rw [hidx1]
      simp only [Fintype.card_prod, Fintype.card_fin]
    rw [hcard, Nat.clog_le_iff_le_pow (by decide)]
    have hpb_pow : ptrBits (n * n) ≤ 2 ^ E := le_trans hpb_nn (two_mul_add_one_le_two_pow E hE4)
    have h1 : n * n * (n * n) * ptrBits (n * n) ≤ 2 ^ (5 * E) := by
      have hnn4 : n * n * (n * n) = 2 ^ (4 * E) := by
        dsimp only [n]; simp only [← pow_add]; congr 1; omega
      rw [hnn4]
      calc 2 ^ (4 * E) * ptrBits (n * n) ≤ 2 ^ (4 * E) * 2 ^ E := Nat.mul_le_mul_left _ hpb_pow
        _ = 2 ^ (5 * E) := by rw [← pow_add]; congr 1; omega
    have h2 : 2 ^ (5 * E) + 2 ≤ 2 ^ (6 * E) := by
      have h6 : 2 ^ (6 * E) = 2 ^ (5 * E) * 2 ^ E := by rw [← pow_add]; congr 1; omega
      have hE16 : 16 ≤ 2 ^ E := by
        have : 2 ^ 4 ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) hE4; omega
      have h5pos : 1 ≤ 2 ^ (5 * E) := Nat.one_le_pow _ _ (by decide)
      rw [h6]; nlinarith
    omega
  obtain ⟨m', F, hFc⟩ := exists_formulation_of_dtComplexity_le (hC idx)
  let L := m' + 1
  have hlogL : Nat.clog 2 L ≤ F.complexity := by
    rcases eq_or_ne L 1 with hL1 | hLne
    · rw [hL1]; simp
    · have hcard_line : L ≤ Fintype.card (LineVar L) := by
        simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
        have hfb : 1 ≤ finBits L := Nat.clog_pos (by decide) (by omega)
        nlinarith
      have h1 : Nat.clog 2 L ≤ Nat.clog 2 (Fintype.card (LineVar L)) :=
        Nat.clog_mono_right 2 hcard_line
      have hcard_eq : Fintype.card (Fin (solSeq.inputLen m')) = Fintype.card (LineVar L) := by
        simp [solSeq_inputLen, L]
      simp only [Formulation.complexity_eq_add_depth] at hFc ⊢
      rw [hcard_eq] at hFc ⊢
      omega
  have hFd_le : F.depth ≤ F.complexity := by simp only [Formulation.complexity_eq_add_depth]; omega
  obtain ⟨F_self, hF_self⟩ := sodCNF_self_formulation (n * n)
  obtain ⟨F_reidx, hF_reidx⟩ := exists_sod_to_seq_formulation hidx1
  let F_sol_bit : Formulation (searchProblemOfCNF (sodCNF (n * n)) (not_satisfiable_sodCNF (n * n)))
      (solProblem L) :=
    ((F_self.comp F_reidx).comp F).comp
      ((solProblem L).ofReindexFormulation (Fintype.equivFin (LineVar L)).symm)
  have hF_reidx_un : (F_self.comp F_reidx).HasDepth (4 * ptrBits (n * n)) := by
    have h1 := Formulation.comp_hasDepth hF_self hF_reidx
    exact ⟨fun j => le_trans (h1.1 j) (by omega), fun o => le_trans (h1.2 o) (by omega)⟩
  have hF_mid :
      ((F_self.comp F_reidx).comp F).HasDepth ((F.depth + 1) * (4 * ptrBits (n * n))) := by
    have h1 := Formulation.comp_hasDepth hF_reidx_un (F.depth_le_iff.mp le_rfl)
    have hmul : F.depth * (4 * ptrBits (n * n)) + 4 * ptrBits (n * n) =
        (F.depth + 1) * (4 * ptrBits (n * n)) := by ring
    exact hmul ▸ h1
  have hF_sol_bit_d : F_sol_bit.HasDepth (2 * ((F.depth + 1) * (4 * ptrBits (n * n)))) := by
    have h2 : ((solProblem L).ofReindexFormulation
        (Fintype.equivFin (LineVar L)).symm).HasDepth 1 :=
      ⟨fun _ => by simp [TotalSearchProblem.ofReindexFormulation_f,
        DecisionTree.depth_node, DecisionTree.depth_leaf],
       fun _ => by simp [TotalSearchProblem.ofReindexFormulation_g, DecisionTree.depth_leaf]⟩
    simpa [Nat.one_mul, two_mul] using Formulation.comp_hasDepth hF_mid h2
  let Fptr := ofSoLFormulation F_sol_bit
  have hFptr_d := ofSoLFormulation_hasDepth F_sol_bit hF_sol_bit_d
  obtain ⟨π_uSA, hdeg_uSA, hsize_uSA⟩ :=
    lemma_ppads_to_unary_sa (not_satisfiable_sodCNF (n * n)) (sodCNF_nodup (n * n)) Fptr hFptr_d
  obtain ⟨πR, hdegR, hevalR⟩ := unarySA_to_realSA_eval_le π_uSA
  have hFc_6E : F.complexity ≤ C * (6 * E) ^ k :=
    le_trans hFc (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hB_le k))
  obtain ⟨h30d, hapx, hsz_lt⟩ :=
    sod_ppads_arith hE4 hFc_6E hlogL hFd_le hpb_n hpb_nn hdeg_uSA hsize_uSA hEbig
  obtain ⟨x, hx⟩ := lemma_sa_lb_eval hn2 πR hdegR h30d hapx
  have hx_sz : (7 / 5 : ℝ) ^ n ≤ (π_uSA.size : ℝ) := le_trans hx (hevalR x)
  linarith

/-- **Corollary 1 (`cor:pls-ppads`, `main.tex:447-449`)**: `PLS^{dt} ⊈ PPADS^{dt}`. -/
public theorem corollary_pls_not_subset_ppads :
    ∃ R : QuerySearchProblemSeq, PLSdt R ∧ ¬ PPADSdt R :=
  ⟨sodSeq, plsDt_sodSeq, not_ppadsDt_sodSeq⟩

/-! ## Corollary 2 (`cor:sopl-ppa`, `main.tex:450-452`): `SOPL^{dt} ⊈ PPA^{dt}` -/

private theorem sopl_ppa_arith {C k E L fComp fDepth : ℕ}
    (hE4 : 4 ≤ E)
    (hFc : fComp ≤ C * (9 * E) ^ k)
    (hfbL : finBits (2 * L) ≤ fComp)
    (hFd : fDepth ≤ fComp)
    (hpb_m : ptrBits (2 ^ E) ≤ E + 1)
    (hfb_m : finBits (2 ^ E) ≤ E)
    (hpb_n : ptrBits ((2 ^ E) ^ 3) ≤ 3 * E + 1)
    (hEbig :
      let C1 := C + 1
      let A_ptr := 64 * C1 ^ 2 * 9 ^ (2 * k)
      let A_d := 3 * A_ptr
      let A_D := 2 * (24 * A_d + 52)
      (max (2 * A_D + 14) ((A_D + 6) ^ 2) + 1) * E ^ (4 * k + 4) < 2 ^ (E - 2)) :
    let m := 2 ^ E
    let n := m ^ 3
    let d_ptr := max (2 * ((fDepth + 1) * (8 * ptrBits n)))
      (finBits (2 * L) * (2 * ((fDepth + 1) * (8 * ptrBits n))))
    let d := 3 * d_ptr
    let D := 24 * ptrBits m * d + 52 * ptrBits m
    2 * D + 4 * ptrBits m + 6 ≤ m ∧
    triNum (D + 4 * finBits m + 2) ≤ m - 1 := by
  dsimp only at hEbig ⊢
  obtain ⟨C1, hC1_def⟩ : ∃ x, x = C + 1 := ⟨_, rfl⟩
  obtain ⟨A_ptr, hA_ptr_def⟩ : ∃ x, x = 64 * C1 ^ 2 * 9 ^ (2 * k) := ⟨_, rfl⟩
  obtain ⟨A_d, hA_d_def⟩ : ∃ x, x = 3 * A_ptr := ⟨_, rfl⟩
  obtain ⟨A_D, hA_D_def⟩ : ∃ x, x = 2 * (24 * A_d + 52) := ⟨_, rfl⟩
  obtain ⟨A_big, hA_big_def⟩ : ∃ x, x = max (2 * A_D + 14) ((A_D + 6) ^ 2) + 1 := ⟨_, rfl⟩
  have hEbig' : A_big * E ^ (4 * k + 4) < 2 ^ (E - 2) := by
    rw [hA_big_def, hA_D_def, hA_d_def, hA_ptr_def, hC1_def]; exact hEbig
  set m := 2 ^ E
  set n := m ^ 3
  set d_ptr := max (2 * ((fDepth + 1) * (8 * ptrBits n)))
    (finBits (2 * L) * (2 * ((fDepth + 1) * (8 * ptrBits n))))
  have hE1 : 1 ≤ E := by omega
  have hC1_pos : 1 ≤ C1 := by omega
  have h9k1 : 1 ≤ 9 ^ k := Nat.one_le_pow _ _ (by decide)
  have hEk1 : 1 ≤ E ^ k := Nat.one_le_pow _ _ hE1
  have hE_pow_mono : ∀ a b : ℕ, a ≤ b → E ^ a ≤ E ^ b :=
    fun a b hab => Nat.pow_le_pow_right hE1 hab
  have hFc_E : fComp ≤ C * 9 ^ k * E ^ k := by
    calc fComp ≤ C * (9 * E) ^ k := hFc
      _ = C * (9 ^ k * E ^ k) := by rw [mul_pow]
      _ = C * 9 ^ k * E ^ k := by ring
  have hFc1 : fComp + 1 ≤ C1 * 9 ^ k * E ^ k := by
    calc fComp + 1 ≤ C * 9 ^ k * E ^ k + 1 := Nat.add_le_add_right hFc_E 1
      _ ≤ C * 9 ^ k * E ^ k + 9 ^ k * E ^ k := Nat.add_le_add_left (Nat.mul_pos h9k1 hEk1) _
      _ = C1 * 9 ^ k * E ^ k := by rw [hC1_def]; ring
  have h8pb : 8 * ptrBits n ≤ 32 * E := by omega
  have hd_inner : 2 * ((fDepth + 1) * (8 * ptrBits n)) ≤ 64 * C1 * 9 ^ k * E ^ (k + 1) := by
    have h1 : fDepth + 1 ≤ C1 * 9 ^ k * E ^ k := by omega
    have h2 := Nat.mul_le_mul h1 h8pb
    have h3 : 2 * (C1 * 9 ^ k * E ^ k * (32 * E)) = 64 * C1 * 9 ^ k * E ^ (k + 1) := by
      rw [pow_succ]; ring
    exact h3 ▸ Nat.mul_le_mul_left 2 h2
  have hd_ptr_E : d_ptr ≤ A_ptr * E ^ (2 * k + 1) := by
    dsimp only [d_ptr]; rw [hA_ptr_def]
    apply max_le
    · have hc : C1 ≤ C1 ^ 2 := by simpa [sq] using Nat.le_mul_of_pos_right C1 hC1_pos
      have hb : 9 ^ k ≤ 9 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
      have he : E ^ (k + 1) ≤ E ^ (2 * k + 1) := hE_pow_mono (k + 1) (2 * k + 1) (by omega)
      exact le_trans hd_inner (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 64 hc) hb) he)
    · have hfb_E : finBits (2 * L) ≤ C1 * 9 ^ k * E ^ k := by omega
      have hprod := Nat.mul_le_mul hfb_E hd_inner
      have heq : (C1 * 9 ^ k * E ^ k) * (64 * C1 * 9 ^ k * E ^ (k + 1)) =
          64 * C1 ^ 2 * 9 ^ (2 * k) * E ^ (2 * k + 1) := by
        have h92 : 9 ^ k * 9 ^ k = 9 ^ (2 * k) := by rw [← pow_add, two_mul]
        have hE2 : E ^ k * E ^ (k + 1) = E ^ (2 * k + 1) := by
          rw [← pow_add, show k + (k + 1) = 2 * k + 1 by omega]
        calc (C1 * 9 ^ k * E ^ k) * (64 * C1 * 9 ^ k * E ^ (k + 1))
            = 64 * (C1 * C1) * (9 ^ k * 9 ^ k) * (E ^ k * E ^ (k + 1)) := by ring
          _ = 64 * C1 ^ 2 * 9 ^ (2 * k) * E ^ (2 * k + 1) := by rw [← sq, h92, hE2]
      exact heq ▸ hprod
  set d := 3 * d_ptr
  have hd_E : d ≤ A_d * E ^ (2 * k + 1) := by
    dsimp only [d]; rw [hA_d_def]
    have := Nat.mul_le_mul_left 3 hd_ptr_E
    have heq : 3 * (A_ptr * E ^ (2 * k + 1)) = 3 * A_ptr * E ^ (2 * k + 1) := by ring
    omega
  set D := 24 * ptrBits m * d + 52 * ptrBits m
  have hD_E : D ≤ A_D * E ^ (2 * k + 2) := by
    have hpb2 : ptrBits m ≤ 2 * E := by omega
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 24 hpb2) hd_E
    have h2 : 52 * ptrBits m ≤ 104 * E ^ (2 * k + 2) := by
      have : E ≤ E ^ (2 * k + 2) := by simpa using hE_pow_mono 1 (2 * k + 2) (by omega)
      omega
    have heq1 : 24 * (2 * E) * (A_d * E ^ (2 * k + 1)) = 48 * A_d * E ^ (2 * k + 2) := by
      rw [pow_succ]; ring
    have heq2 : A_D * E ^ (2 * k + 2) = 48 * A_d * E ^ (2 * k + 2) + 104 * E ^ (2 * k + 2) := by
      rw [hA_D_def]; ring
    omega
  have h2pow_lt_m : 2 ^ (E - 2) ≤ m - 1 := by
    have h4eq : 4 * 2 ^ (E - 2) = m := by
      dsimp only [m]
      have : E = 2 + (E - 2) := by omega
      conv_rhs => rw [this, pow_add]
      rfl
    have hpos : 1 ≤ 2 ^ (E - 2) := Nat.one_le_pow _ _ (by decide)
    omega
  constructor
  · have h1 : 2 * D ≤ 2 * A_D * E ^ (4 * k + 4) := by
      have hD4 := le_trans hD_E
        (Nat.mul_le_mul_left A_D (hE_pow_mono (2 * k + 2) (4 * k + 4) (by omega)))
      have := Nat.mul_le_mul_left 2 hD4
      have heq : 2 * (A_D * E ^ (4 * k + 4)) = 2 * A_D * E ^ (4 * k + 4) := by ring
      omega
    have h2 : 4 * ptrBits m + 6 ≤ 14 * E ^ (4 * k + 4) := by
      have : E ≤ E ^ (4 * k + 4) := by simpa using hE_pow_mono 1 (4 * k + 4) (by omega)
      omega
    have h3 : (2 * A_D + 14) * E ^ (4 * k + 4) ≤ A_big * E ^ (4 * k + 4) :=
      Nat.mul_le_mul_right _ (by rw [hA_big_def]; exact le_trans (le_max_left _ _) (Nat.le_succ _))
    have heq : (2 * A_D + 14) * E ^ (4 * k + 4) =
        2 * A_D * E ^ (4 * k + 4) + 14 * E ^ (4 * k + 4) := by ring
    omega
  · have htri_le : ∀ t : ℕ, triNum t ≤ t ^ 2 := by
      intro t; simp only [triNum_eq_div]
      rcases eq_or_ne t 0 with rfl | ht
      · simp
      · have h1 : t * (t + 1) ≤ 2 * (t ^ 2) := by
          rcases Nat.exists_eq_succ_of_ne_zero ht with ⟨r, rfl⟩
          change (r + 1) * (r + 1 + 1) ≤ 2 * (r + 1) ^ 2
          have h2 : 2 * (r + 1) ^ 2 = (r + 1) * (r + 1 + 1) + (r + 1) * r := by ring
          rw [h2]; exact Nat.le_add_right _ _
        exact Nat.div_le_of_le_mul h1
    have hbase : D + 4 * finBits m + 2 ≤ (A_D + 6) * E ^ (2 * k + 2) := by
      have hE2 : E ≤ E ^ (2 * k + 2) := by simpa using hE_pow_mono 1 (2 * k + 2) (by omega)
      have heq : (A_D + 6) * E ^ (2 * k + 2) =
          A_D * E ^ (2 * k + 2) + 6 * E ^ (2 * k + 2) := by ring
      omega
    have hsq : (D + 4 * finBits m + 2) ^ 2 ≤ (A_D + 6) ^ 2 * E ^ (4 * k + 4) := by
      calc (D + 4 * finBits m + 2) ^ 2 ≤ ((A_D + 6) * E ^ (2 * k + 2)) ^ 2 :=
            Nat.pow_le_pow_left hbase 2
        _ = (A_D + 6) ^ 2 * (E ^ (2 * k + 2)) ^ 2 := mul_pow _ _ 2
        _ = (A_D + 6) ^ 2 * E ^ (4 * k + 4) := by
            rw [← pow_mul, show (2 * k + 2) * 2 = 4 * k + 4 by ring]
    have h3 : (A_D + 6) ^ 2 * E ^ (4 * k + 4) ≤ A_big * E ^ (4 * k + 4) :=
      Nat.mul_le_mul_right _ (by rw [hA_big_def]; exact le_trans (le_max_right _ _) (Nat.le_succ _))
    exact le_trans (htri_le _) (le_trans hsq (by omega))

/-- `soplSeq` is not in `PPA^{dt}`. -/
public theorem not_ppaDt_soplSeq : ¬ PPAdt soplSeq := by
  rintro ⟨_, C, k, hC⟩
  let C1 := C + 1
  let A_ptr : ℕ := 64 * C1 ^ 2 * 9 ^ (2 * k)
  let A_d : ℕ := 3 * A_ptr
  let A_D : ℕ := 2 * (24 * A_d + 52)
  let A_big : ℕ := max (2 * A_D + 14) ((A_D + 6) ^ 2) + 1
  obtain ⟨E, hE4, hEbig⟩ := exists_pow_gt_mul_pow A_big (4 * k + 4)
  let m : ℕ := 2 ^ E
  let n : ℕ := m ^ 3
  have hm2 : 2 ≤ m := by
    have : 2 ^ 4 ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) hE4
    dsimp only [m]; omega
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by dsimp only [n]; positivity⟩
  let idx : ℕ := n - 1
  have hidx1 : idx + 1 = n := by
    have : 1 ≤ n := Nat.one_le_pow 3 m (by omega)
    dsimp only [idx]; omega
  have hpb_m : ptrBits m ≤ E + 1 := by
    simp only [ptrBits_eq_clog, m]
    refine le_trans (clog_add_one_le (2 ^ E)) ?_
    rw [Nat.clog_pow _ _ (by decide)]
  have hfb_m : finBits m ≤ E := by
    simp only [finBits_eq_clog, m]; rw [Nat.clog_pow _ _ (by decide)]
  have hn_pow : n = 2 ^ (3 * E) := by
    dsimp only [n, m]; rw [← pow_mul]; congr 1; omega
  have hpb_n : ptrBits n ≤ 3 * E + 1 := by
    rw [ptrBits_eq_clog, hn_pow]
    refine le_trans (clog_add_one_le (2 ^ (3 * E))) ?_
    rw [Nat.clog_pow _ _ (by decide)]
  have hB_le : Nat.clog 2 (soplSeq.inputLen idx + 2) ≤ 9 * E := by
    have hcard : soplSeq.inputLen idx = 2 * n * n * ptrBits n := by
      change Fintype.card (GridVar (idx + 1)) = _
      rw [hidx1]
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      ring
    rw [hcard, Nat.clog_le_iff_le_pow (by decide)]
    have hpb_pow : ptrBits n ≤ 2 ^ E := le_trans hpb_n (three_mul_add_one_le_two_pow E hE4)
    have h1 : 2 * n * n * ptrBits n ≤ 2 ^ (7 * E + 1) := by
      have hnn : 2 * n * n = 2 ^ (6 * E + 1) := by
        rw [hn_pow, mul_assoc, ← pow_add, ← pow_succ']
        congr 1; omega
      rw [hnn]
      calc 2 ^ (6 * E + 1) * ptrBits n ≤ 2 ^ (6 * E + 1) * 2 ^ E :=
            Nat.mul_le_mul_left _ hpb_pow
        _ = 2 ^ (7 * E + 1) := by rw [← pow_add]; congr 1; omega
    have h2 : 2 ^ (7 * E + 1) + 2 ≤ 2 ^ (9 * E) := by
      have h79 : 7 * E + 2 ≤ 9 * E := by omega
      have hstep : 2 ^ (7 * E + 1) + 2 ≤ 2 ^ (7 * E + 2) := by
        have hpos : 2 ≤ 2 ^ (7 * E + 1) :=
          le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
        conv_rhs => rw [pow_succ]
        omega
      exact le_trans hstep (Nat.pow_le_pow_right (by decide) h79)
    omega
  obtain ⟨m', F, hFc⟩ := exists_formulation_of_dtComplexity_le (hC idx)
  let L := m' + 1
  have hfb_le : finBits (2 * L) ≤ F.complexity := by
    have hcard_lonely : 2 * L ≤ Fintype.card (LonelyVar L) := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      have hfb : 1 ≤ finBits (2 * L) := Nat.clog_pos (by decide) (by omega)
      exact Nat.le_mul_of_pos_right _ hfb
    have h1 : finBits (2 * L) ≤ Nat.clog 2 (Fintype.card (LonelyVar L)) :=
      Nat.clog_mono_right 2 hcard_lonely
    have hcard_eq : Fintype.card (Fin (lonelySeq.inputLen m')) = Fintype.card (LonelyVar L) := by
      simp [lonelySeq_inputLen, L]
    simp only [Formulation.complexity_eq_add_depth] at hFc ⊢
    rw [hcard_eq] at hFc ⊢
    omega
  have hFd_le : F.depth ≤ F.complexity := by simp only [Formulation.complexity_eq_add_depth]; omega
  obtain ⟨F_self, hF_self⟩ := soplCNF_self_formulation n
  obtain ⟨F_reidx, hF_reidx⟩ := exists_sopl_to_seq_formulation hidx1
  let F_lonely_bit :
      Formulation (searchProblemOfCNF (soplCNF n) (not_satisfiable_soplCNF n)) (lonelyProblem L) :=
    ((F_self.comp F_reidx).comp F).comp
      ((lonelyProblem L).ofReindexFormulation (Fintype.equivFin (LonelyVar L)).symm)
  have hF_reidx_un : (F_self.comp F_reidx).HasDepth (8 * ptrBits n) := by
    have h1 := Formulation.comp_hasDepth hF_self hF_reidx
    exact ⟨fun j => le_trans (h1.1 j) (by omega), fun o => le_trans (h1.2 o) (by omega)⟩
  have hF_mid : ((F_self.comp F_reidx).comp F).HasDepth ((F.depth + 1) * (8 * ptrBits n)) := by
    have h1 := Formulation.comp_hasDepth hF_reidx_un (F.depth_le_iff.mp le_rfl)
    have hmul : F.depth * (8 * ptrBits n) + 8 * ptrBits n = (F.depth + 1) * (8 * ptrBits n) := by
      ring
    exact hmul ▸ h1
  have hF_lonely_d : F_lonely_bit.HasDepth (2 * ((F.depth + 1) * (8 * ptrBits n))) := by
    have h2 : ((lonelyProblem L).ofReindexFormulation
        (Fintype.equivFin (LonelyVar L)).symm).HasDepth 1 :=
      ⟨fun _ => by simp [TotalSearchProblem.ofReindexFormulation_f,
        DecisionTree.depth_node, DecisionTree.depth_leaf],
       fun _ => by simp [TotalSearchProblem.ofReindexFormulation_g, DecisionTree.depth_leaf]⟩
    simpa [Nat.one_mul, two_mul] using Formulation.comp_hasDepth hF_mid h2
  let Fptr := ofLonelyFormulation F_lonely_bit
  have hFptr_d := ofLonelyFormulation_hasDepth F_lonely_bit hF_lonely_d
  have href := lonely_ptrFormulation_to_f2_ns (not_satisfiable_soplCNF n) (soplCNF_nodup n)
    Fptr hFptr_d
  have hFc_9E : F.complexity ≤ C * (9 * E) ^ k :=
    le_trans hFc (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hB_le k))
  obtain ⟨hsod_cond, hsol_cond⟩ :=
    sopl_ppa_arith hE4 hFc_9E hfb_le hFd_le hpb_m hfb_m hpb_n hEbig
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact lemma_fns_lb_sopl (ZMod 2) hm2 le_rfl hsod_cond hsol_cond href

/-- **Corollary 2 (`cor:sopl-ppa`, `main.tex:450-452`)**: `SOPL^{dt} ⊈ PPA^{dt}`. -/
public theorem corollary_sopl_not_subset_ppa :
    ∃ R : QuerySearchProblemSeq, SOPLdt R ∧ ¬ PPAdt R :=
  ⟨soplSeq, soplDt_soplSeq, not_ppaDt_soplSeq⟩

end

end Papers.arxiv_2205_02168
