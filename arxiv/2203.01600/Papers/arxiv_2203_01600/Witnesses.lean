module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agata Ciabattoni, Timo Lang, Revantha
   Ramanayake, "A theory of cut-restriction: first steps", arXiv:2203.01600,
   https://arxiv.org/abs/2203.01600. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01600.BiIntCutRestriction
public import Papers.arxiv_2203_01600.S5CutRestriction

/-!
# Intended-Domain Non-Vacuity Witnesses

This module constructs concrete, non-degenerate intended-domain witnesses (over `α = ℕ`, with
distinct propositional variables `0 ≠ 1`) establishing joint non-vacuity and non-triviality of the
main predicates and theorems for both `BiInt` and `S5`:

* `Papers.arxiv_2203_01600.BiInt.witness_singleNonAnalyticCut`: an explicit `BiInt` derivation
  of `{p₁} ⇒ {p₁}` ending in a genuinely non-analytic cut on `p₀ ⊃ p₁` (using `⊃_R` on the left and
  `⊃_L` on the right) whose immediate subderivations are locally analytic.
* `Papers.arxiv_2203_01600.BiInt.not_provable_atom_zero_one`: `p₀ ⇒ p₁` is unprovable in `BiInt`,
  confirming non-triviality of `BiInt.Provable`.
* `Papers.arxiv_2203_01600.S5.witness_singleNonAnalyticCut`: an explicit `S5` derivation of
  `{p₁} ⇒ {p₁}` ending in a genuinely non-analytic cut on `□(p₀ ⊃ p₀)` (using rule `5` on the left
  and rule `T` on the right) whose immediate subderivations are locally analytic.
* `Papers.arxiv_2203_01600.S5.not_provable_atom_zero_one`: `p₀ ⇒ p₁` is unprovable in `S5`,
  confirming non-triviality of `S5.Provable`.
-/

public section

namespace Papers.arxiv_2203_01600

namespace BiInt

/-- Joint non-vacuity witness for `BiInt.cut_restriction` (Theorem `thm:main`):
there exists a concrete `BiInt`-derivation of `{p₁} ⇒ {p₁}` over `ℕ` that satisfies
`IsSingleNonAnalyticCut`, uses `⊃_R` and `⊃_L` on a non-analytic cut formula `p₀ ⊃ p₁`, and is not
itself locally analytic. -/
theorem witness_singleNonAnalyticCut :
    ∃ d : Proof ({Formula.atom (1 : ℕ)}) ({Formula.atom (1 : ℕ)}),
      d.IsSingleNonAnalyticCut ∧ ¬ d.IsLocallyAnalytic := by
  let p0 : Formula ℕ := .atom 0
  let p1 : Formula ℕ := .atom 1
  let C : Formula ℕ := .imp p0 p1
  let d1_pre : Proof (p0 ::ₘ {p1}) {p1} := (Proof.init (1 : ℕ)).wConsLeft p0
  let d1 : Proof {p1} (C ::ₘ {p1}) :=
    (Proof.w 0 {p1} (Proof.impR d1_pre)).cast (Multiset.add_zero {p1})
      (Multiset.singleton_add C {p1})
  let d2_l : Proof {p1} (p0 ::ₘ {p1}) := (Proof.init (1 : ℕ)).wConsRight p0
  let d2_r : Proof (p1 ::ₘ {p1}) {p1} := (Proof.init (1 : ℕ)).wConsLeft p1
  let d2 : Proof (C ::ₘ {p1}) {p1} := Proof.impL d2_l d2_r
  let d : Proof {p1} {p1} := Proof.cut C d1 d2
  have hnotAnal : ¬ IsAnalyticCut C {p1} {p1} := by
    intro hanal
    rw [isAnalyticCut_iff, Sequent.hasSubformula_iff] at hanal
    rcases hanal with ⟨B, hB, hCB⟩ | ⟨B, hB, hCB⟩
    · rw [Multiset.mem_singleton] at hB
      subst hB
      dsimp only [C, p1] at hCB
      cases hCB
    · rw [Multiset.mem_singleton] at hB
      subst hB
      dsimp only [C, p1] at hCB
      cases hCB
  refine ⟨d, ?_, ?_⟩
  · dsimp only [d]
    rw [Proof.isSingleNonAnalyticCut_cut_iff]
    refine ⟨hnotAnal, ?_, ?_⟩
    · dsimp only [d1, d1_pre]
      rw [Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_w, Proof.isLocallyAnalytic_impR]
      exact Proof.isLocallyAnalytic_wConsLeft p0 (Proof.isLocallyAnalytic_init 1)
    · dsimp only [d2, d2_l, d2_r]
      rw [Proof.isLocallyAnalytic_impL]
      exact ⟨Proof.isLocallyAnalytic_wConsRight p0 (Proof.isLocallyAnalytic_init 1),
        Proof.isLocallyAnalytic_wConsLeft p1 (Proof.isLocallyAnalytic_init 1)⟩
  · dsimp only [d]
    rw [Proof.isLocallyAnalytic_cut_iff]
    rintro ⟨hanal, _, _⟩
    exact hnotAnal hanal

/-- Non-triviality witness for `BiInt.Provable`: the sequent `p₀ ⇒ p₁` is not provable in `BiInt`
(distinguishing `BiInt.Provable` from the universal predicate). -/
theorem not_provable_atom_zero_one :
    ¬ Provable (⟨{Formula.atom (0 : ℕ)}, {Formula.atom (1 : ℕ)}⟩ : Sequent ℕ) := by
  rw [provable_iff]
  rintro ⟨d⟩
  have hsound := sound d (fun n ↦ decide (n = 0)) (fun F hF ↦ by
    rw [Multiset.mem_singleton] at hF
    subst hF
    rfl)
  rcases hsound with ⟨B, hB, hvB⟩
  rw [Multiset.mem_singleton] at hB
  subst hB
  simp only [eval, decide_eq_true_eq] at hvB
  omega

/-- Non-vacuity witness for `BiInt.NonInitRuleInstance`: both non-empty antecedent-context and
non-empty succedent-context rule instances are inhabited over `ℕ`. -/
theorem witness_nonInitRuleInstance :
    ∃ r : NonInitRuleInstance ℕ, r.antContext ≠ 0 ∧ r.sucContext ≠ 0 :=
  ⟨.cut {.atom 0} {.atom 1} (.atom 0),
    Multiset.singleton_ne_zero _, Multiset.singleton_ne_zero _⟩

end BiInt

namespace S5

/-- Joint non-vacuity witness for `S5.cut_restriction` (Section 4.1):
there exists a concrete `S5`-derivation of `{p₁} ⇒ {p₁}` over `ℕ` ending in a genuinely
non-analytic cut on the boxed formula `□(p₀ ⊃ p₀)` (using rule `5` on the left and rule `T` on the
right) whose immediate subderivations are locally analytic. -/
theorem witness_singleNonAnalyticCut :
    ∃ d : Proof ({Formula.atom (1 : ℕ)}) ({Formula.atom (1 : ℕ)}),
      d.IsSingleNonAnalyticCut ∧ ¬ d.IsLocallyAnalytic := by
  let p0 : Formula ℕ := .atom 0
  let p1 : Formula ℕ := .atom 1
  let I : Formula ℕ := .imp p0 p0
  let C : Formula ℕ := .box I
  let d0 : Proof 0 {I} :=
    (Proof.impR ((Proof.init (0 : ℕ)).cast (Multiset.cons_zero p0).symm
      (Multiset.cons_zero p0).symm)).cast rfl (Multiset.cons_zero I)
  let dbox : Proof 0 {C} :=
    (Proof.boxR (Γ := 0) (Θ := 0) (A := I)
      (d0.cast (Multiset.map_zero Formula.box).symm
        (show {I} = I ::ₘ (0 : Multiset (Formula ℕ)).map Formula.box by
          simp only [Multiset.map_zero, Multiset.cons_zero]))).cast
      (Multiset.map_zero Formula.box)
      (show C ::ₘ (0 : Multiset (Formula ℕ)).map Formula.box = {C} by
        simp only [Multiset.map_zero, Multiset.cons_zero])
  let d1 : Proof {p1} (C ::ₘ {p1}) :=
    (Proof.w {p1} {p1} dbox).cast (Multiset.zero_add {p1}) (Multiset.singleton_add C {p1})
  let d2 : Proof (C ::ₘ {p1}) {p1} :=
    Proof.boxL ((Proof.init (1 : ℕ)).wConsLeft I)
  let d : Proof {p1} {p1} := Proof.cut C d1 d2
  have hnotAnal : ¬ IsAnalyticCut C {p1} {p1} := by
    intro hanal
    rw [isAnalyticCut_iff, Sequent.hasSubformula_iff] at hanal
    rcases hanal with ⟨B, hB, hCB⟩ | ⟨B, hB, hCB⟩
    · rw [Multiset.mem_singleton] at hB
      subst hB
      dsimp only [C, p1] at hCB
      cases hCB
    · rw [Multiset.mem_singleton] at hB
      subst hB
      dsimp only [C, p1] at hCB
      cases hCB
  refine ⟨d, ?_, ?_⟩
  · dsimp only [d]
    rw [Proof.isSingleNonAnalyticCut_cut_iff]
    refine ⟨hnotAnal, ?_, ?_⟩
    · dsimp only [d1, dbox, d0]
      rw [Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_w,
        Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_boxR,
        Proof.isLocallyAnalytic_cast, Proof.isLocallyAnalytic_cast,
        Proof.isLocallyAnalytic_impR, Proof.isLocallyAnalytic_cast]
      exact Proof.isLocallyAnalytic_init 0
    · dsimp only [d2]
      rw [Proof.isLocallyAnalytic_boxL]
      exact Proof.isLocallyAnalytic_wConsLeft I (Proof.isLocallyAnalytic_init 1)
  · dsimp only [d]
    rw [Proof.isLocallyAnalytic_cut_iff]
    rintro ⟨hanal, _, _⟩
    exact hnotAnal hanal

/-- Non-triviality witness for `S5.Provable`: the sequent `p₀ ⇒ p₁` is not provable in `S5`. -/
theorem not_provable_atom_zero_one :
    ¬ Provable (⟨{Formula.atom (0 : ℕ)}, {Formula.atom (1 : ℕ)}⟩ : Sequent ℕ) := by
  rw [provable_iff]
  rintro ⟨d⟩
  have hsound := sound d (fun n ↦ decide (n = 0)) (fun F hF ↦ by
    rw [Multiset.mem_singleton] at hF
    subst hF
    rfl)
  rcases hsound with ⟨B, hB, hvB⟩
  rw [Multiset.mem_singleton] at hB
  subst hB
  simp only [eval, decide_eq_true_eq] at hvB
  omega

/-- Non-vacuity witness for `S5.NonInitRuleInstance`: both non-empty antecedent-context and
non-empty succedent-context rule instances are inhabited over `ℕ`. -/
theorem witness_nonInitRuleInstance :
    ∃ r : NonInitRuleInstance ℕ, r.antContext ≠ 0 ∧ r.sucContext ≠ 0 :=
  ⟨.cut {.atom 0} {.atom 1} (.atom 0),
    Multiset.singleton_ne_zero _, Multiset.singleton_ne_zero _⟩

end S5

end Papers.arxiv_2203_01600
