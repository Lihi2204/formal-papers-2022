module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Louis Brady, Pavlos Xenitidis, "Systems of difference equations, symmetries and integrability
conditions", arXiv:2209.00524 (v1), https://arxiv.org/abs/2209.00524. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2209_00524.Example3TodaSymm
import Mathlib.Tactic.FieldSimp

/-!
# Example 3: Pairwise Commutativity of Generalized Symmetries for the Discrete Toda System

This module formalizes the pairwise commutativity claim in Section 3.2.2 (,
line 676) of Louis Brady and Pavlos Xenitidis, *"Systems of difference equations, symmetries and
integrability conditions"* (`arXiv:2209.00524v1`), under standard Lean axioms, proving `[F, G] = 0`
for all six pairs among `todaSym1` (eq. (47)), `todaSym2` (eq. (48)), `todaSym3`
(eqs. (49a)–(49b)), and `todaSym4` (eqs. (50a)–(50b)).

## Main declarations

- `IsTodaSymmRegJet`, `isTodaSymmRegJet_of_regularNLine`: jet-level horizontal regularity.
- `toda_comm_2_4`: unconditional commutativity (`CommuteSymm todaSym2 todaSym4`).
- `toda_comm_1_2`, `toda_comm_1_4`: pairwise commutativity on regular jets `IsTodaSymmRegJet`
  (see `Example3TodaComm13` and `Example3TodaComm34` for `toda_comm_1_3`, `toda_comm_2_3`,
  and `toda_comm_3_4`).

## Source correspondence

- `main.tex` (`arXiv:2209.00524v1`), Section 3.2.2
  (, line 676: pairwise commutativity of the four explicit symmetries).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2209_00524

open scoped BigOperators

section Commutativity

/-- Jet-level regularity condition ensuring every denominator appearing in `todaSym1`, `todaSym3`,
and their shifted prolongations along stencils up to `(-4, 0)..(4, 0)` is non-zero. -/
def IsTodaSymmRegJet (J : ℤ × ℤ → Fin 2 → ℝ) : Prop :=
  ∀ k : ℤ, -3 ≤ k → k ≤ 3 → J (k - 1, 0) 0 - J (k + 1, 0) 1 ≠ 0

theorem isTodaSymmRegJet_of_regularNLine {u : ℤ × ℤ → Fin 2 → ℝ}
    (hreg : IsTodaRegularNLine u) (n m : ℤ) :
    IsTodaSymmRegJet (JetFn.jetOf u (n, m)) := by
  intro k _ _
  have h := hreg (n + k) m
  have e1 : n + k - 1 = n + (k - 1) := by ring
  have e2 : n + k + 1 = n + (k + 1) := by ring
  rw [e1, e2] at h
  change u (n + (k - 1), m + 0) 0 - u (n + (k + 1), m + 0) 1 ≠ 0
  rw [add_zero]
  exact h

private lemma hasDerivAt_pert (J : ℤ × ℤ → Fin 2 → ℝ) (p : ℤ × ℤ) (j : Fin 2)
    (r : ℤ × ℤ) (a : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ J r a + if r = p ∧ a = j then t else 0)
      (if r = p ∧ a = j then (1 : ℝ) else 0) 0 := by
  by_cases h : r = p ∧ a = j
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (J r a)
  · simp only [h, ↓reduceIte, add_zero]
    exact hasDerivAt_const 0 (J r a)

lemma symmBracket_eq_sum_of_stencil (F G : JetFn 2 (Fin 2 → ℝ)) (i : Fin 2)
    {S : Finset (ℤ × ℤ)} (hFG : F.stencil ∪ G.stencil ⊆ S)
    (nm : ℤ × ℤ) (J : ℤ × ℤ → Fin 2 → ℝ) :
    (F.symmBracket G).toFun nm J i =
      ∑ p ∈ S, ∑ j : Fin 2,
        (F.shift p.1 p.2).toFun nm J j * ((G.comp i).partialDeriv p j).toFun nm J -
      ∑ p ∈ S, ∑ j : Fin 2,
        (G.shift p.1 p.2).toFun nm J j * ((F.comp i).partialDeriv p j).toFun nm J := by
  let u : ℤ × ℤ → Fin 2 → ℝ := fun r ↦ J (r.1 - nm.1, r.2 - nm.2)
  have hj : JetFn.jetOf u nm = J := by
    ext ⟨a, b⟩ c
    change u (nm.1 + a, nm.2 + b) c = J (a, b) c
    dsimp only [u]
    rw [add_sub_cancel_left, add_sub_cancel_left]
  have hB : (F.symmBracket G).toFun nm J i =
      (F.prolongVecField (G.comp i)).eval u nm - (G.prolongVecField (F.comp i)).eval u nm := by
    rw [← JetFn.symmBracket_eval_apply F G u nm i, JetFn.eval_def, hj]
  have h1 := JetFn.prolongVecField_eval_eq_sum F (G.comp i)
    (Finset.Subset.trans (by rfl) (Finset.subset_union_right.trans hFG)) u nm
  have h2 := JetFn.prolongVecField_eval_eq_sum G (F.comp i)
    (Finset.Subset.trans (by rfl) (Finset.subset_union_left.trans hFG)) u nm
  rw [hB, h1, h2]
  simp only [JetFn.eval_def, hj]

lemma symmBracket_eq_zero_of_components {F G : JetFn 2 (Fin 2 → ℝ)}
    {nm : ℤ × ℤ} {J : ℤ × ℤ → Fin 2 → ℝ}
    (h0 : (F.symmBracket G).toFun nm J 0 = 0)
    (h1 : (F.symmBracket G).toFun nm J 1 = 0) :
    (F.symmBracket G).toFun nm J = 0 := by
  ext i
  rcases i with ⟨_ | _ | i, hi⟩
  · exact h0
  · exact h1
  · omega

private lemma partialDeriv_comp_eq_deriv (F : JetFn 2 (Fin 2 → ℝ)) (i : Fin 2)
    (p : ℤ × ℤ) (j : Fin 2) (nm : ℤ × ℤ) (J : ℤ × ℤ → Fin 2 → ℝ) :
    ((F.comp i).partialDeriv p j).toFun nm J =
      deriv (fun t : ℝ ↦ F.toFun nm (fun r a ↦ J r a + if r = p ∧ a = j then t else 0) i) 0 := by
  rw [JetFn.partialDeriv_toFun]
  rfl

lemma partialDeriv_todaSym1_0 (nm : ℤ × ℤ) (J : ℤ × ℤ → Fin 2 → ℝ)
    (h10 : J (-1, 0) 0 - J (1, 0) 1 ≠ 0) (p : ℤ × ℤ) (j : Fin 2) :
    ((todaSym1.comp 0).partialDeriv p j).toFun nm J =
      if p = (0, 0) ∧ j = 0 then 1 / (J (-1, 0) 0 - J (1, 0) 1)
      else if p = (-1, 0) ∧ j = 0 then
        -(J (0, 0) 0 - J (1, 0) 1) / (J (-1, 0) 0 - J (1, 0) 1) ^ 2
      else if p = (1, 0) ∧ j = 1 then
        (J (0, 0) 0 - J (-1, 0) 0) / (J (-1, 0) 0 - J (1, 0) 1) ^ 2
      else 0 := by
  rw [partialDeriv_comp_eq_deriv]
  simp only [todaSym1_toFun_zero]
  have ha := (hasDerivAt_pert J p j (0, 0) 0).fun_sub (hasDerivAt_pert J p j (1, 0) 1)
  have hb := (hasDerivAt_pert J p j (-1, 0) 0).fun_sub (hasDerivAt_pert J p j (1, 0) 1)
  have hdiv := ha.fun_div hb (by simpa using h10)
  rw [hdiv.deriv]
  by_cases h00 : p = (0, 0) ∧ j = 0
  · rcases h00 with ⟨rfl, rfl⟩; norm_num; field_simp [h10]
  · simp only [h00, ↓reduceIte]
    by_cases hm10 : p = (-1, 0) ∧ j = 0
    · rcases hm10 with ⟨rfl, rfl⟩; simp
    · simp only [hm10, ↓reduceIte]
      by_cases h11 : p = (1, 0) ∧ j = 1
      · rcases h11 with ⟨rfl, rfl⟩; simp
      · simp only [h11, ↓reduceIte]
        have h00' : ¬((0, 0) = p ∧ 0 = j) := fun ⟨h1, h2⟩ ↦ h00 ⟨h1.symm, h2.symm⟩
        have hm10' : ¬((-1, 0) = p ∧ 0 = j) := fun ⟨h1, h2⟩ ↦ hm10 ⟨h1.symm, h2.symm⟩
        have h11' : ¬((1, 0) = p ∧ 1 = j) := fun ⟨h1, h2⟩ ↦ h11 ⟨h1.symm, h2.symm⟩
        simp [h00', hm10', h11']

lemma partialDeriv_todaSym1_1 (nm : ℤ × ℤ) (J : ℤ × ℤ → Fin 2 → ℝ)
    (h10 : J (-1, 0) 0 - J (1, 0) 1 ≠ 0) (p : ℤ × ℤ) (j : Fin 2) :
    ((todaSym1.comp 1).partialDeriv p j).toFun nm J =
      if p = (0, 0) ∧ j = 1 then -1 / (J (-1, 0) 0 - J (1, 0) 1)
      else if p = (-1, 0) ∧ j = 0 then
        (J (0, 0) 1 - J (1, 0) 1) / (J (-1, 0) 0 - J (1, 0) 1) ^ 2
      else if p = (1, 0) ∧ j = 1 then
        (J (-1, 0) 0 - J (0, 0) 1) / (J (-1, 0) 0 - J (1, 0) 1) ^ 2
      else 0 := by
  rw [partialDeriv_comp_eq_deriv]
  simp only [todaSym1_toFun_one]
  have ha := (hasDerivAt_pert J p j (-1, 0) 0).fun_sub (hasDerivAt_pert J p j (0, 0) 1)
  have hb := (hasDerivAt_pert J p j (-1, 0) 0).fun_sub (hasDerivAt_pert J p j (1, 0) 1)
  have hdiv := ha.fun_div hb (by simpa using h10)
  rw [hdiv.deriv]
  by_cases h01 : p = (0, 0) ∧ j = 1
  · rcases h01 with ⟨rfl, rfl⟩; norm_num; field_simp [h10]; ring
  · simp only [h01, ↓reduceIte]
    by_cases hm10 : p = (-1, 0) ∧ j = 0
    · rcases hm10 with ⟨rfl, rfl⟩; simp
    · simp only [hm10, ↓reduceIte]
      by_cases h11 : p = (1, 0) ∧ j = 1
      · rcases h11 with ⟨rfl, rfl⟩; simp
      · simp only [h11, ↓reduceIte]
        have h01' : ¬((0, 0) = p ∧ 1 = j) := fun ⟨h1, h2⟩ ↦ h01 ⟨h1.symm, h2.symm⟩
        have hm10' : ¬((-1, 0) = p ∧ 0 = j) := fun ⟨h1, h2⟩ ↦ hm10 ⟨h1.symm, h2.symm⟩
        have h11' : ¬((1, 0) = p ∧ 1 = j) := fun ⟨h1, h2⟩ ↦ h11 ⟨h1.symm, h2.symm⟩
        simp [h01', hm10', h11']

lemma partialDeriv_todaSym2_0 (nm : ℤ × ℤ) (J : ℤ × ℤ → Fin 2 → ℝ)
    (p : ℤ × ℤ) (j : Fin 2) :
    ((todaSym2.comp 0).partialDeriv p j).toFun nm J =
      if p = (0, 0) ∧ j = 0 then -(J (1, 0) 0 + J (1, 0) 1 - 2 * J (0, 0) 0)
      else if p = (1, 0) ∧ j = 0 then J (1, 0) 1 - J (0, 0) 0
      else if p = (1, 0) ∧ j = 1 then J (1, 0) 0 - J (0, 0) 0
      else 0 := by
  rw [partialDeriv_comp_eq_deriv]
  simp only [todaSym3a_toFun_zero]
  have ha := (hasDerivAt_pert J p j (1, 0) 0).fun_sub (hasDerivAt_pert J p j (0, 0) 0)
  have hb := (hasDerivAt_pert J p j (1, 0) 1).fun_sub (hasDerivAt_pert J p j (0, 0) 0)
  rw [(ha.fun_mul hb).deriv]
  by_cases h00 : p = (0, 0) ∧ j = 0
  · rcases h00 with ⟨rfl, rfl⟩; norm_num; ring
  · simp only [h00, ↓reduceIte]
    by_cases h10 : p = (1, 0) ∧ j = 0
    · rcases h10 with ⟨rfl, rfl⟩; simp
    · simp only [h10, ↓reduceIte]
      by_cases h11 : p = (1, 0) ∧ j = 1
      · rcases h11 with ⟨rfl, rfl⟩; simp
      · simp only [h11, ↓reduceIte]
        have h00' : ¬((0, 0) = p ∧ 0 = j) := fun ⟨h1, h2⟩ ↦ h00 ⟨h1.symm, h2.symm⟩
        have h10' : ¬((1, 0) = p ∧ 0 = j) := fun ⟨h1, h2⟩ ↦ h10 ⟨h1.symm, h2.symm⟩
        have h11' : ¬((1, 0) = p ∧ 1 = j) := fun ⟨h1, h2⟩ ↦ h11 ⟨h1.symm, h2.symm⟩
        simp [h00', h10', h11']

lemma partialDeriv_todaSym2_1 (nm : ℤ × ℤ) (J : ℤ × ℤ → Fin 2 → ℝ)
    (p : ℤ × ℤ) (j : Fin 2) :
    ((todaSym2.comp 1).partialDeriv p j).toFun nm J =
      if p = (0, 0) ∧ j = 1 then -(J (-1, 0) 0 + J (-1, 0) 1 - 2 * J (0, 0) 1)
      else if p = (-1, 0) ∧ j = 0 then J (-1, 0) 1 - J (0, 0) 1
      else if p = (-1, 0) ∧ j = 1 then J (-1, 0) 0 - J (0, 0) 1
      else 0 := by
  rw [partialDeriv_comp_eq_deriv]
  simp only [todaSym3a_toFun_one]
  have ha := (hasDerivAt_pert J p j (-1, 0) 0).fun_sub (hasDerivAt_pert J p j (0, 0) 1)
  have hb := (hasDerivAt_pert J p j (-1, 0) 1).fun_sub (hasDerivAt_pert J p j (0, 0) 1)
  rw [(ha.fun_mul hb).deriv]
  by_cases h01 : p = (0, 0) ∧ j = 1
  · rcases h01 with ⟨rfl, rfl⟩; norm_num; ring
  · simp only [h01, ↓reduceIte]
    by_cases hm10 : p = (-1, 0) ∧ j = 0
    · rcases hm10 with ⟨rfl, rfl⟩; simp
    · simp only [hm10, ↓reduceIte]
      by_cases hm11 : p = (-1, 0) ∧ j = 1
      · rcases hm11 with ⟨rfl, rfl⟩; simp
      · simp only [hm11, ↓reduceIte]
        have h01' : ¬((0, 0) = p ∧ 1 = j) := fun ⟨h1, h2⟩ ↦ h01 ⟨h1.symm, h2.symm⟩
        have hm10' : ¬((-1, 0) = p ∧ 0 = j) := fun ⟨h1, h2⟩ ↦ hm10 ⟨h1.symm, h2.symm⟩
        have hm11' : ¬((-1, 0) = p ∧ 1 = j) := fun ⟨h1, h2⟩ ↦ hm11 ⟨h1.symm, h2.symm⟩
        simp [h01', hm10', hm11']

private lemma sum_three_stencil (f : ℤ × ℤ → ℝ) :
    ∑ p ∈ ({(-1, 0), (0, 0), (1, 0)} : Finset (ℤ × ℤ)), f p =
      f (-1, 0) + f (0, 0) + f (1, 0) := by
  simp [add_assoc]

private lemma sum_five_stencil (f : ℤ × ℤ → ℝ) :
    ∑ p ∈ ({(-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0)} : Finset (ℤ × ℤ)), f p =
      f (-2, 0) + f (-1, 0) + f (0, 0) + f (1, 0) + f (2, 0) := by
  simp [add_assoc]

/-- Commutator `[todaSym1, todaSym2] = 0` on every jet configuration with non-vanishing shifted
denominators (Section 3.2.2, line 676). -/
theorem toda_comm_1_2 (nm : ℤ × ℤ) {J : ℤ × ℤ → Fin 2 → ℝ} (hJ : IsTodaSymmRegJet J) :
    (todaSym1.symmBracket todaSym2).toFun nm J = 0 := by
  have hd_m1 := hJ (-1) (by omega) (by omega)
  have hd0 := hJ 0 (by omega) (by omega)
  have hd1 := hJ 1 (by omega) (by omega)
  simp only [show (-1 : ℤ) - 1 = -2 by ring, show (-1 : ℤ) + 1 = 0 by ring] at hd_m1
  simp only [zero_sub, zero_add] at hd0
  simp only [show (1 : ℤ) - 1 = 0 by ring, show (1 : ℤ) + 1 = 2 by ring] at hd1
  have hsub : todaSym1.stencil ∪ todaSym2.stencil ⊆ {(-1, 0), (0, 0), (1, 0)} := by
    intro p hp
    simp only [Finset.mem_union, todaSym3a_stencil, todaSym1_stencil] at hp
    rcases hp with h | h <;> exact h
  apply symmBracket_eq_zero_of_components
  · rw [symmBracket_eq_sum_of_stencil todaSym1 todaSym2 0 hsub,
      sum_three_stencil, sum_three_stencil]
    simp only [Fin.sum_univ_two]
    simp only [partialDeriv_todaSym2_0, partialDeriv_todaSym1_0 nm J hd0, JetFn.shift_toFun,
      todaSym1_toFun_zero, todaSym1_toFun_one,
      todaSym3a_toFun_zero, todaSym3a_toFun_one]
    norm_num
    field_simp [hd0, hd1]
    ring
  · rw [symmBracket_eq_sum_of_stencil todaSym1 todaSym2 1 hsub,
      sum_three_stencil, sum_three_stencil]
    simp only [Fin.sum_univ_two]
    simp only [partialDeriv_todaSym2_1, partialDeriv_todaSym1_1 nm J hd0, JetFn.shift_toFun,
      todaSym1_toFun_zero, todaSym1_toFun_one,
      todaSym3a_toFun_zero, todaSym3a_toFun_one]
    norm_num
    field_simp [hd0, hd_m1]
    ring

lemma partialDeriv_todaSym4_0 (nm : ℤ × ℤ) (J : ℤ × ℤ → Fin 2 → ℝ)
    (p : ℤ × ℤ) (j : Fin 2) :
    ((todaSym4.comp 0).partialDeriv p j).toFun nm J =
      if p = (0, 0) ∧ j = 0 then
        (J (2, 0) 0 * J (2, 0) 1 - (J (2, 0) 0 + J (2, 0) 1 - J (0, 0) 1) * J (1, 0) 0 +
          (J (1, 0) 0 - J (0, 0) 1) * J (0, 0) 0) +
          (J (0, 0) 0 - J (1, 0) 1) * (J (1, 0) 0 - J (0, 0) 1)
      else if p = (0, 0) ∧ j = 1 then
        (J (0, 0) 0 - J (1, 0) 1) * (J (1, 0) 0 - J (0, 0) 0)
      else if p = (1, 0) ∧ j = 0 then
        (J (0, 0) 0 - J (1, 0) 1) * (J (0, 0) 0 - J (2, 0) 0 - J (2, 0) 1 + J (0, 0) 1)
      else if p = (1, 0) ∧ j = 1 then
        -(J (2, 0) 0 * J (2, 0) 1 - (J (2, 0) 0 + J (2, 0) 1 - J (0, 0) 1) * J (1, 0) 0 +
          (J (1, 0) 0 - J (0, 0) 1) * J (0, 0) 0)
      else if p = (2, 0) ∧ j = 0 then
        (J (0, 0) 0 - J (1, 0) 1) * (J (2, 0) 1 - J (1, 0) 0)
      else if p = (2, 0) ∧ j = 1 then
        (J (0, 0) 0 - J (1, 0) 1) * (J (2, 0) 0 - J (1, 0) 0)
      else 0 := by
  rw [partialDeriv_comp_eq_deriv]
  simp only [todaSym4_toFun_zero]
  have hA := (hasDerivAt_pert J p j (0, 0) 0).fun_sub (hasDerivAt_pert J p j (1, 0) 1)
  have hB1 := (hasDerivAt_pert J p j (2, 0) 0).fun_mul (hasDerivAt_pert J p j (2, 0) 1)
  have hB2 := (((hasDerivAt_pert J p j (2, 0) 0).fun_add
    (hasDerivAt_pert J p j (2, 0) 1)).fun_sub (hasDerivAt_pert J p j (0, 0) 1)).fun_mul
    (hasDerivAt_pert J p j (1, 0) 0)
  have hB3 := ((hasDerivAt_pert J p j (1, 0) 0).fun_sub
    (hasDerivAt_pert J p j (0, 0) 1)).fun_mul (hasDerivAt_pert J p j (0, 0) 0)
  rw [(hA.fun_mul ((hB1.fun_sub hB2).fun_add hB3)).deriv]
  by_cases h00 : p = (0, 0) ∧ j = 0
  · rcases h00 with ⟨rfl, rfl⟩; simp
  · simp only [h00, ↓reduceIte]
    by_cases h01 : p = (0, 0) ∧ j = 1
    · rcases h01 with ⟨rfl, rfl⟩
      simp only [Fin.isValue, zero_ne_one, and_false, ↓reduceIte, Prod.mk.injEq, one_ne_zero,
        and_true, sub_self, OfNat.ofNat_ne_zero, and_self, add_zero, zero_mul, mul_zero,
        zero_sub, neg_mul, one_mul, sub_neg_eq_add, zero_add, mul_eq_mul_left_iff]
      left; ring
    · simp only [h01, ↓reduceIte]
      by_cases h10 : p = (1, 0) ∧ j = 0
      · rcases h10 with ⟨rfl, rfl⟩
        simp only [Prod.mk.injEq, zero_ne_one, and_true, Fin.isValue, ↓reduceIte, one_ne_zero,
          and_false, sub_self, OfNat.ofNat_ne_one, add_zero, and_self, zero_mul, mul_zero,
          mul_one, zero_add, zero_sub, neg_sub, sub_zero, one_mul, mul_eq_mul_left_iff]
        left; ring
      · simp only [h10, ↓reduceIte]
        by_cases h11 : p = (1, 0) ∧ j = 1
        · rcases h11 with ⟨rfl, rfl⟩; simp
        · simp only [h11, ↓reduceIte]
          by_cases h20 : p = (2, 0) ∧ j = 0
          · rcases h20 with ⟨rfl, rfl⟩; simp
          · simp only [h20, ↓reduceIte]
            by_cases h21 : p = (2, 0) ∧ j = 1
            · rcases h21 with ⟨rfl, rfl⟩; simp
            · simp only [h21, ↓reduceIte]
              have h00' : ¬((0, 0) = p ∧ 0 = j) := fun ⟨h1, h2⟩ ↦ h00 ⟨h1.symm, h2.symm⟩
              have h01' : ¬((0, 0) = p ∧ 1 = j) := fun ⟨h1, h2⟩ ↦ h01 ⟨h1.symm, h2.symm⟩
              have h10' : ¬((1, 0) = p ∧ 0 = j) := fun ⟨h1, h2⟩ ↦ h10 ⟨h1.symm, h2.symm⟩
              have h11' : ¬((1, 0) = p ∧ 1 = j) := fun ⟨h1, h2⟩ ↦ h11 ⟨h1.symm, h2.symm⟩
              have h20' : ¬((2, 0) = p ∧ 0 = j) := fun ⟨h1, h2⟩ ↦ h20 ⟨h1.symm, h2.symm⟩
              have h21' : ¬((2, 0) = p ∧ 1 = j) := fun ⟨h1, h2⟩ ↦ h21 ⟨h1.symm, h2.symm⟩
              simp [h00', h01', h10', h11', h20', h21']

lemma partialDeriv_todaSym4_1 (nm : ℤ × ℤ) (J : ℤ × ℤ → Fin 2 → ℝ)
    (p : ℤ × ℤ) (j : Fin 2) :
    ((todaSym4.comp 1).partialDeriv p j).toFun nm J =
      if p = (0, 0) ∧ j = 1 then
        -(J (-2, 0) 0 * J (-2, 0) 1 - (J (-2, 0) 0 + J (-2, 0) 1 - J (0, 0) 0) * J (-1, 0) 1 +
          (J (-1, 0) 1 - J (0, 0) 0) * J (0, 0) 1) +
          (J (-1, 0) 0 - J (0, 0) 1) * (J (-1, 0) 1 - J (0, 0) 0)
      else if p = (0, 0) ∧ j = 0 then
        (J (-1, 0) 0 - J (0, 0) 1) * (J (-1, 0) 1 - J (0, 0) 1)
      else if p = (-1, 0) ∧ j = 1 then
        (J (-1, 0) 0 - J (0, 0) 1) * (J (0, 0) 1 - J (-2, 0) 0 - J (-2, 0) 1 + J (0, 0) 0)
      else if p = (-1, 0) ∧ j = 0 then
        (J (-2, 0) 0 * J (-2, 0) 1 - (J (-2, 0) 0 + J (-2, 0) 1 - J (0, 0) 0) * J (-1, 0) 1 +
          (J (-1, 0) 1 - J (0, 0) 0) * J (0, 0) 1)
      else if p = (-2, 0) ∧ j = 0 then
        (J (-1, 0) 0 - J (0, 0) 1) * (J (-2, 0) 1 - J (-1, 0) 1)
      else if p = (-2, 0) ∧ j = 1 then
        (J (-1, 0) 0 - J (0, 0) 1) * (J (-2, 0) 0 - J (-1, 0) 1)
      else 0 := by
  rw [partialDeriv_comp_eq_deriv]
  simp only [todaSym4_toFun_one]
  have hA := (hasDerivAt_pert J p j (-1, 0) 0).fun_sub (hasDerivAt_pert J p j (0, 0) 1)
  have hB1 := (hasDerivAt_pert J p j (-2, 0) 0).fun_mul (hasDerivAt_pert J p j (-2, 0) 1)
  have hB2 := (((hasDerivAt_pert J p j (-2, 0) 0).fun_add
    (hasDerivAt_pert J p j (-2, 0) 1)).fun_sub (hasDerivAt_pert J p j (0, 0) 0)).fun_mul
    (hasDerivAt_pert J p j (-1, 0) 1)
  have hB3 := ((hasDerivAt_pert J p j (-1, 0) 1).fun_sub
    (hasDerivAt_pert J p j (0, 0) 0)).fun_mul (hasDerivAt_pert J p j (0, 0) 1)
  rw [(hA.fun_mul ((hB1.fun_sub hB2).fun_add hB3)).deriv]
  by_cases h01 : p = (0, 0) ∧ j = 1
  · rcases h01 with ⟨rfl, rfl⟩; simp
  · simp only [h01, ↓reduceIte]
    by_cases h00 : p = (0, 0) ∧ j = 0
    · rcases h00 with ⟨rfl, rfl⟩
      simp only [Int.reduceNeg, Prod.mk.injEq, neg_eq_zero, one_ne_zero, and_true, Fin.isValue,
        ↓reduceIte, and_false, sub_self, OfNat.ofNat_ne_zero, add_zero, and_self, zero_mul,
        mul_zero, zero_sub, neg_mul, one_mul, sub_neg_eq_add, zero_add, mul_eq_mul_left_iff]
      left; ring
    · simp only [h00, ↓reduceIte]
      by_cases hm11 : p = (-1, 0) ∧ j = 1
      · rcases hm11 with ⟨rfl, rfl⟩
        simp only [Int.reduceNeg, Fin.isValue, zero_ne_one, and_false, ↓reduceIte, Prod.mk.injEq,
          zero_eq_neg, one_ne_zero, and_true, sub_self, neg_inj, OfNat.ofNat_ne_one, and_self,
          add_zero, zero_mul, mul_zero, mul_one, zero_add, zero_sub, neg_sub, sub_zero, one_mul,
          mul_eq_mul_left_iff]
        left; ring
      · simp only [hm11, ↓reduceIte]
        by_cases hm10 : p = (-1, 0) ∧ j = 0
        · rcases hm10 with ⟨rfl, rfl⟩; simp
        · simp only [hm10, ↓reduceIte]
          by_cases hm20 : p = (-2, 0) ∧ j = 0
          · rcases hm20 with ⟨rfl, rfl⟩; simp
          · simp only [hm20, ↓reduceIte]
            by_cases hm21 : p = (-2, 0) ∧ j = 1
            · rcases hm21 with ⟨rfl, rfl⟩; simp
            · simp only [hm21, ↓reduceIte]
              have h01' : ¬((0, 0) = p ∧ 1 = j) := fun ⟨h1, h2⟩ ↦ h01 ⟨h1.symm, h2.symm⟩
              have h00' : ¬((0, 0) = p ∧ 0 = j) := fun ⟨h1, h2⟩ ↦ h00 ⟨h1.symm, h2.symm⟩
              have hm11' : ¬((-1, 0) = p ∧ 1 = j) := fun ⟨h1, h2⟩ ↦ hm11 ⟨h1.symm, h2.symm⟩
              have hm10' : ¬((-1, 0) = p ∧ 0 = j) := fun ⟨h1, h2⟩ ↦ hm10 ⟨h1.symm, h2.symm⟩
              have hm20' : ¬((-2, 0) = p ∧ 0 = j) := fun ⟨h1, h2⟩ ↦ hm20 ⟨h1.symm, h2.symm⟩
              have hm21' : ¬((-2, 0) = p ∧ 1 = j) := fun ⟨h1, h2⟩ ↦ hm21 ⟨h1.symm, h2.symm⟩
              simp [h01', h00', hm11', hm10', hm20', hm21']

private lemma stencil_union_subset_five {s1 s2 : Finset (ℤ × ℤ)}
    (hs1 : s1 ⊆ {(-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0)})
    (hs2 : s2 ⊆ {(-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0)}) :
    s1 ∪ s2 ⊆ {(-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0)} :=
  Finset.union_subset hs1 hs2

/-- Unconditional commutator `[todaSym2, todaSym4] = 0` on all jet configurations
(Section 3.2.2, line 676). -/
theorem toda_comm_2_4 : CommuteSymm todaSym2 todaSym4 := by
  intro nm J
  have hsub : todaSym2.stencil ∪ todaSym4.stencil ⊆ {(-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0)} :=
    stencil_union_subset_five
      (by
        intro p hp
        simp only [todaSym3a_stencil, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
        tauto)
      (by simp [todaSym4_stencil])
  apply symmBracket_eq_zero_of_components
  · rw [symmBracket_eq_sum_of_stencil todaSym2 todaSym4 0 hsub, sum_five_stencil, sum_five_stencil]
    simp only [Fin.sum_univ_two]
    simp only [partialDeriv_todaSym4_0, partialDeriv_todaSym2_0, JetFn.shift_toFun,
      todaSym3a_toFun_zero, todaSym3a_toFun_one,
      todaSym4_toFun_zero, todaSym4_toFun_one]
    norm_num
    ring
  · rw [symmBracket_eq_sum_of_stencil todaSym2 todaSym4 1 hsub, sum_five_stencil, sum_five_stencil]
    simp only [Fin.sum_univ_two]
    simp only [partialDeriv_todaSym4_1, partialDeriv_todaSym2_1, JetFn.shift_toFun,
      todaSym3a_toFun_zero, todaSym3a_toFun_one,
      todaSym4_toFun_zero, todaSym4_toFun_one]
    norm_num
    ring

private lemma deriv_todaRatioProd
    (A D N1 M1 N2 M2 : ℝ) {A' D' N1' M1' N2' M2' : ℝ}
    (hD : D ≠ 0) (hM1 : M1 ≠ 0) (hM2 : M2 ≠ 0)
    {fA fD fN1 fM1 fN2 fM2 : ℝ → ℝ}
    (hA0 : fA 0 = A) (hD0 : fD 0 = D)
    (hN10 : fN1 0 = N1) (hM10 : fM1 0 = M1)
    (hN20 : fN2 0 = N2) (hM20 : fM2 0 = M2)
    (dA : HasDerivAt fA A' 0) (dD : HasDerivAt fD D' 0)
    (dN1 : HasDerivAt fN1 N1' 0) (dM1 : HasDerivAt fM1 M1' 0)
    (dN2 : HasDerivAt fN2 N2' 0) (dM2 : HasDerivAt fM2 M2' 0) :
    deriv (fun t ↦ (fA t / (fD t) ^ 2) * (fN1 t / fM1 t + fN2 t / fM2 t + 1)) 0 =
      ((A' * D - 2 * A * D') / D ^ 3) * (N1 / M1 + N2 / M2 + 1) +
        (A / D ^ 2) *
          ((N1' * M1 - N1 * M1') / M1 ^ 2 + (N2' * M2 - N2 * M2') / M2 ^ 2) := by
  have dDsq : HasDerivAt (fun t ↦ (fD t) ^ 2) (2 * D * D') 0 := by
    have h := dD.fun_mul dD
    rw [hD0] at h
    convert h using 1
    · ext t; exact sq (fD t)
    · ring
  have dPref : HasDerivAt (fun t ↦ fA t / (fD t) ^ 2) ((A' * D - 2 * A * D') / D ^ 3) 0 := by
    have h := dA.fun_div dDsq (by rw [hD0]; exact pow_ne_zero 2 hD)
    rw [hA0, hD0] at h
    convert h using 1
    field_simp [hD]
  have dR1 : HasDerivAt (fun t ↦ fN1 t / fM1 t) ((N1' * M1 - N1 * M1') / M1 ^ 2) 0 := by
    have h := dN1.fun_div dM1 (by rw [hM10]; exact hM1)
    rwa [hN10, hM10] at h
  have dR2 : HasDerivAt (fun t ↦ fN2 t / fM2 t) ((N2' * M2 - N2 * M2') / M2 ^ 2) 0 := by
    have h := dN2.fun_div dM2 (by rw [hM20]; exact hM2)
    rwa [hN20, hM20] at h
  have dSum : HasDerivAt (fun t ↦ fN1 t / fM1 t + fN2 t / fM2 t + 1)
      ((N1' * M1 - N1 * M1') / M1 ^ 2 + (N2' * M2 - N2 * M2') / M2 ^ 2) 0 := by
    simpa using (dR1.fun_add dR2).fun_add (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  have dAll := dPref.fun_mul dSum
  rw [hA0, hD0, hN10, hM10, hN20, hM20] at dAll
  exact dAll.deriv

lemma partialDeriv_todaSym3_0 (nm : ℤ × ℤ) (J : ℤ × ℤ → Fin 2 → ℝ)
    (h10 : J (-1, 0) 0 - J (1, 0) 1 ≠ 0)
    (h20 : J (2, 0) 1 - J (0, 0) 0 ≠ 0)
    (hm20 : J (0, 0) 1 - J (-2, 0) 0 ≠ 0)
    (p : ℤ × ℤ) (j : Fin 2) :
    ((todaSym3.comp 0).partialDeriv p j).toFun nm J =
      let a := J (0, 0) 0 - J (1, 0) 1
      let d := J (-1, 0) 0 - J (1, 0) 1
      let r1 := (J (0, 0) 0 - J (-1, 0) 0) / (J (2, 0) 1 - J (0, 0) 0)
      let r2 := (J (-1, 0) 0 - J (0, 0) 1) / (J (0, 0) 1 - J (-2, 0) 0)
      let w := r1 + r2 + 1
      if p = (-2, 0) ∧ j = 0 then
        (a / d ^ 2) * ((J (-1, 0) 0 - J (0, 0) 1) / (J (0, 0) 1 - J (-2, 0) 0) ^ 2)
      else if p = (-1, 0) ∧ j = 0 then
        (-2 * a / d ^ 3) * w +
          (a / d ^ 2) * (-1 / (J (2, 0) 1 - J (0, 0) 0) + 1 / (J (0, 0) 1 - J (-2, 0) 0))
      else if p = (0, 0) ∧ j = 0 then
        (1 / d ^ 2) * w +
          (a / d ^ 2) * ((J (2, 0) 1 - J (-1, 0) 0) / (J (2, 0) 1 - J (0, 0) 0) ^ 2)
      else if p = (0, 0) ∧ j = 1 then
        (a / d ^ 2) * ((J (-2, 0) 0 - J (-1, 0) 0) / (J (0, 0) 1 - J (-2, 0) 0) ^ 2)
      else if p = (1, 0) ∧ j = 1 then
        ((2 * J (0, 0) 0 - J (-1, 0) 0 - J (1, 0) 1) / d ^ 3) * w
      else if p = (2, 0) ∧ j = 1 then
        (a / d ^ 2) * (-(J (0, 0) 0 - J (-1, 0) 0) / (J (2, 0) 1 - J (0, 0) 0) ^ 2)
      else 0 := by
  rw [partialDeriv_comp_eq_deriv]
  simp only [todaSym3_toFun_zero]
  have dA := (hasDerivAt_pert J p j (0, 0) 0).fun_sub (hasDerivAt_pert J p j (1, 0) 1)
  have dD := (hasDerivAt_pert J p j (-1, 0) 0).fun_sub (hasDerivAt_pert J p j (1, 0) 1)
  have dN1 := (hasDerivAt_pert J p j (0, 0) 0).fun_sub (hasDerivAt_pert J p j (-1, 0) 0)
  have dM1 := (hasDerivAt_pert J p j (2, 0) 1).fun_sub (hasDerivAt_pert J p j (0, 0) 0)
  have dN2 := (hasDerivAt_pert J p j (-1, 0) 0).fun_sub (hasDerivAt_pert J p j (0, 0) 1)
  have dM2 := (hasDerivAt_pert J p j (0, 0) 1).fun_sub (hasDerivAt_pert J p j (-2, 0) 0)
  rw [deriv_todaRatioProd
    (J (0, 0) 0 - J (1, 0) 1) (J (-1, 0) 0 - J (1, 0) 1)
    (J (0, 0) 0 - J (-1, 0) 0) (J (2, 0) 1 - J (0, 0) 0)
    (J (-1, 0) 0 - J (0, 0) 1) (J (0, 0) 1 - J (-2, 0) 0)
    h10 h20 hm20
    (by simp only [ite_self, add_zero]) (by simp only [ite_self, add_zero])
    (by simp only [ite_self, add_zero]) (by simp only [ite_self, add_zero])
    (by simp only [ite_self, add_zero]) (by simp only [ite_self, add_zero])
    dA dD dN1 dM1 dN2 dM2]
  by_cases hm2 : p = (-2, 0) ∧ j = 0
  · rcases hm2 with ⟨rfl, rfl⟩; norm_num
  · simp only [hm2, ↓reduceIte]
    by_cases hm1 : p = (-1, 0) ∧ j = 0
    · rcases hm1 with ⟨rfl, rfl⟩
      norm_num; field_simp [h10, h20, hm20]; left; ring
    · simp only [hm1, ↓reduceIte]
      by_cases h00 : p = (0, 0) ∧ j = 0
      · rcases h00 with ⟨rfl, rfl⟩
        norm_num; field_simp [h10, h20, hm20]; exact Or.inl trivial
      · simp only [h00, ↓reduceIte]
        by_cases h01 : p = (0, 0) ∧ j = 1
        · rcases h01 with ⟨rfl, rfl⟩; norm_num
        · simp only [h01, ↓reduceIte]
          by_cases h11 : p = (1, 0) ∧ j = 1
          · rcases h11 with ⟨rfl, rfl⟩
            norm_num; field_simp [h10, h20, hm20]; left; ring
          · simp only [h11, ↓reduceIte]
            by_cases h21 : p = (2, 0) ∧ j = 1
            · rcases h21 with ⟨rfl, rfl⟩; norm_num
            · simp only [h21, ↓reduceIte]
              have hm2' : ¬((-2, 0) = p ∧ 0 = j) := fun ⟨h1, h2⟩ ↦ hm2 ⟨h1.symm, h2.symm⟩
              have hm1' : ¬((-1, 0) = p ∧ 0 = j) := fun ⟨h1, h2⟩ ↦ hm1 ⟨h1.symm, h2.symm⟩
              have h00' : ¬((0, 0) = p ∧ 0 = j) := fun ⟨h1, h2⟩ ↦ h00 ⟨h1.symm, h2.symm⟩
              have h01' : ¬((0, 0) = p ∧ 1 = j) := fun ⟨h1, h2⟩ ↦ h01 ⟨h1.symm, h2.symm⟩
              have h11' : ¬((1, 0) = p ∧ 1 = j) := fun ⟨h1, h2⟩ ↦ h11 ⟨h1.symm, h2.symm⟩
              have h21' : ¬((2, 0) = p ∧ 1 = j) := fun ⟨h1, h2⟩ ↦ h21 ⟨h1.symm, h2.symm⟩
              simp only [hm2', hm1', h00', h01', h11', h21', ↓reduceIte,
                sub_self, zero_mul, mul_zero, zero_div, add_zero]

lemma partialDeriv_todaSym3_1 (nm : ℤ × ℤ) (J : ℤ × ℤ → Fin 2 → ℝ)
    (h10 : J (-1, 0) 0 - J (1, 0) 1 ≠ 0)
    (h20 : J (2, 0) 1 - J (0, 0) 0 ≠ 0)
    (hm20 : J (0, 0) 1 - J (-2, 0) 0 ≠ 0)
    (p : ℤ × ℤ) (j : Fin 2) :
    ((todaSym3.comp 1).partialDeriv p j).toFun nm J =
      let a := J (-1, 0) 0 - J (0, 0) 1
      let d := J (-1, 0) 0 - J (1, 0) 1
      let r1 := (J (0, 0) 0 - J (1, 0) 1) / (J (2, 0) 1 - J (0, 0) 0)
      let r2 := (J (1, 0) 1 - J (0, 0) 1) / (J (0, 0) 1 - J (-2, 0) 0)
      let w := r1 + r2 + 1
      if p = (-2, 0) ∧ j = 0 then
        (a / d ^ 2) * ((J (1, 0) 1 - J (0, 0) 1) / (J (0, 0) 1 - J (-2, 0) 0) ^ 2)
      else if p = (-1, 0) ∧ j = 0 then
        ((2 * J (0, 0) 1 - J (-1, 0) 0 - J (1, 0) 1) / d ^ 3) * w
      else if p = (0, 0) ∧ j = 0 then
        (a / d ^ 2) * ((J (2, 0) 1 - J (1, 0) 1) / (J (2, 0) 1 - J (0, 0) 0) ^ 2)
      else if p = (0, 0) ∧ j = 1 then
        (-1 / d ^ 2) * w +
          (a / d ^ 2) * ((J (-2, 0) 0 - J (1, 0) 1) / (J (0, 0) 1 - J (-2, 0) 0) ^ 2)
      else if p = (1, 0) ∧ j = 1 then
        (2 * a / d ^ 3) * w +
          (a / d ^ 2) * (-1 / (J (2, 0) 1 - J (0, 0) 0) + 1 / (J (0, 0) 1 - J (-2, 0) 0))
      else if p = (2, 0) ∧ j = 1 then
        (a / d ^ 2) * (-(J (0, 0) 0 - J (1, 0) 1) / (J (2, 0) 1 - J (0, 0) 0) ^ 2)
      else 0 := by
  rw [partialDeriv_comp_eq_deriv]
  simp only [todaSym3_toFun_one]
  have dA := (hasDerivAt_pert J p j (-1, 0) 0).fun_sub (hasDerivAt_pert J p j (0, 0) 1)
  have dD := (hasDerivAt_pert J p j (-1, 0) 0).fun_sub (hasDerivAt_pert J p j (1, 0) 1)
  have dN1 := (hasDerivAt_pert J p j (0, 0) 0).fun_sub (hasDerivAt_pert J p j (1, 0) 1)
  have dM1 := (hasDerivAt_pert J p j (2, 0) 1).fun_sub (hasDerivAt_pert J p j (0, 0) 0)
  have dN2 := (hasDerivAt_pert J p j (1, 0) 1).fun_sub (hasDerivAt_pert J p j (0, 0) 1)
  have dM2 := (hasDerivAt_pert J p j (0, 0) 1).fun_sub (hasDerivAt_pert J p j (-2, 0) 0)
  rw [deriv_todaRatioProd
    (J (-1, 0) 0 - J (0, 0) 1) (J (-1, 0) 0 - J (1, 0) 1)
    (J (0, 0) 0 - J (1, 0) 1) (J (2, 0) 1 - J (0, 0) 0)
    (J (1, 0) 1 - J (0, 0) 1) (J (0, 0) 1 - J (-2, 0) 0)
    h10 h20 hm20
    (by simp only [ite_self, add_zero]) (by simp only [ite_self, add_zero])
    (by simp only [ite_self, add_zero]) (by simp only [ite_self, add_zero])
    (by simp only [ite_self, add_zero]) (by simp only [ite_self, add_zero])
    dA dD dN1 dM1 dN2 dM2]
  by_cases hm2 : p = (-2, 0) ∧ j = 0
  · rcases hm2 with ⟨rfl, rfl⟩; norm_num
  · simp only [hm2, ↓reduceIte]
    by_cases hm1 : p = (-1, 0) ∧ j = 0
    · rcases hm1 with ⟨rfl, rfl⟩
      norm_num; field_simp [h10, h20, hm20]; left; ring
    · simp only [hm1, ↓reduceIte]
      by_cases h00 : p = (0, 0) ∧ j = 0
      · rcases h00 with ⟨rfl, rfl⟩; norm_num
      · simp only [h00, ↓reduceIte]
        by_cases h01 : p = (0, 0) ∧ j = 1
        · rcases h01 with ⟨rfl, rfl⟩
          norm_num; field_simp [h10, h20, hm20]; left; ring
        · simp only [h01, ↓reduceIte]
          by_cases h11 : p = (1, 0) ∧ j = 1
          · rcases h11 with ⟨rfl, rfl⟩
            norm_num; field_simp [h10, h20, hm20]; left; ring
          · simp only [h11, ↓reduceIte]
            by_cases h21 : p = (2, 0) ∧ j = 1
            · rcases h21 with ⟨rfl, rfl⟩; norm_num
            · simp only [h21, ↓reduceIte]
              have hm2' : ¬((-2, 0) = p ∧ 0 = j) := fun ⟨h1, h2⟩ ↦ hm2 ⟨h1.symm, h2.symm⟩
              have hm1' : ¬((-1, 0) = p ∧ 0 = j) := fun ⟨h1, h2⟩ ↦ hm1 ⟨h1.symm, h2.symm⟩
              have h00' : ¬((0, 0) = p ∧ 0 = j) := fun ⟨h1, h2⟩ ↦ h00 ⟨h1.symm, h2.symm⟩
              have h01' : ¬((0, 0) = p ∧ 1 = j) := fun ⟨h1, h2⟩ ↦ h01 ⟨h1.symm, h2.symm⟩
              have h11' : ¬((1, 0) = p ∧ 1 = j) := fun ⟨h1, h2⟩ ↦ h11 ⟨h1.symm, h2.symm⟩
              have h21' : ¬((2, 0) = p ∧ 1 = j) := fun ⟨h1, h2⟩ ↦ h21 ⟨h1.symm, h2.symm⟩
              simp only [hm2', hm1', h00', h01', h11', h21', ↓reduceIte,
                sub_self, zero_mul, mul_zero, zero_div, add_zero]


/-- Commutator `[todaSym1, todaSym4] = 0` on regular jets (Section 3.2.2, line 676). -/
theorem toda_comm_1_4 (nm : ℤ × ℤ) {J : ℤ × ℤ → Fin 2 → ℝ} (hJ : IsTodaSymmRegJet J) :
    (todaSym1.symmBracket todaSym4).toFun nm J = 0 := by
  have hd_m1 := hJ (-1) (by omega) (by omega)
  have hd0 := hJ 0 (by omega) (by omega)
  have hd1 := hJ 1 (by omega) (by omega)
  have hd2 := hJ 2 (by omega) (by omega)
  have hd_m2 := hJ (-2) (by omega) (by omega)
  rw [show (-1 : ℤ) - 1 = -2 by ring, show (-1 : ℤ) + 1 = 0 by ring] at hd_m1
  rw [zero_sub, zero_add] at hd0
  rw [show (1 : ℤ) - 1 = 0 by ring, show (1 : ℤ) + 1 = 2 by ring] at hd1
  rw [show (2 : ℤ) - 1 = 1 by ring, show (2 : ℤ) + 1 = 3 by ring] at hd2
  rw [show (-2 : ℤ) - 1 = -3 by ring, show (-2 : ℤ) + 1 = -1 by ring] at hd_m2
  have hsub : todaSym1.stencil ∪ todaSym4.stencil ⊆ {(-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0)} :=
    stencil_union_subset_five
      (by
        intro p hp
        simp only [todaSym1_stencil, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
        tauto)
      (by simp [todaSym4_stencil])
  apply symmBracket_eq_zero_of_components
  · rw [symmBracket_eq_sum_of_stencil todaSym1 todaSym4 0 hsub,
      sum_five_stencil, sum_five_stencil]
    simp only [Fin.sum_univ_two]
    simp only [partialDeriv_todaSym4_0, partialDeriv_todaSym1_0 nm J hd0, JetFn.shift_toFun,
      todaSym1_toFun_zero, todaSym1_toFun_one,
      todaSym4_toFun_zero, todaSym4_toFun_one, zero_add]
    norm_num
    generalize J (-1, 0) 0 = um1 at *; generalize J (-1, 0) 1 = vm1 at *
    generalize J (0, 0) 0 = u0 at *; generalize J (0, 0) 1 = v0 at *
    generalize J (1, 0) 0 = u1 at *; generalize J (1, 0) 1 = v1 at *
    generalize J (2, 0) 0 = u2 at *; generalize J (2, 0) 1 = v2 at *
    generalize J (3, 0) 1 = v3 at *
    have hp1 :
        (u1 - v2) / (u0 - v2) * ((u0 - v1) * (u0 - u2 - v2 + v0)) +
          (u0 - v1) / (u0 - v2) * (-((u1 - v0) * u0) + ((u2 + v2 - v0) * u1 - u2 * v2)) =
        (u0 - v1) * (v0 - v2) := by
      field_simp [hd1]; ring
    have hp2 :
        (u2 - v3) / (u1 - v3) * ((u0 - v1) * (v2 - u1)) +
          (u1 - v2) / (u1 - v3) * ((u0 - v1) * (u2 - u1)) =
        -((u0 - v1) * (u1 - v2)) := by
      field_simp [hd2]; ring
    rw [hp1, hp2]
    field_simp [hd0]
    ring
  · rw [symmBracket_eq_sum_of_stencil todaSym1 todaSym4 1 hsub,
      sum_five_stencil, sum_five_stencil]
    simp only [Fin.sum_univ_two]
    simp only [partialDeriv_todaSym4_1, partialDeriv_todaSym1_1 nm J hd0, JetFn.shift_toFun,
      todaSym1_toFun_zero, todaSym1_toFun_one,
      todaSym4_toFun_zero, todaSym4_toFun_one, zero_add]
    norm_num
    generalize J (-3, 0) 0 = um3 at *; generalize J (-2, 0) 0 = um2 at *
    generalize J (-2, 0) 1 = vm2 at *; generalize J (-1, 0) 0 = um1 at *
    generalize J (-1, 0) 1 = vm1 at *; generalize J (0, 0) 0 = u0 at *
    generalize J (0, 0) 1 = v0 at *; generalize J (1, 0) 0 = u1 at *
    generalize J (1, 0) 1 = v1 at *
    have hm2 :
        (um2 - vm1) / (um3 - vm1) * ((um1 - v0) * (vm2 - vm1)) +
          (um3 - vm2) / (um3 - vm1) * ((um1 - v0) * (um2 - vm1)) =
        (um1 - v0) * (um2 - vm1) := by
      field_simp [hd_m2]; ring
    have hm1 :
        (um1 - v0) / (um2 - v0) *
            (um2 * vm2 - (um2 + vm2 - u0) * vm1 + (vm1 - u0) * v0) +
          (um2 - vm1) / (um2 - v0) * ((um1 - v0) * (v0 - um2 - vm2 + u0)) =
        (um1 - v0) * (u0 - um2) := by
      field_simp [hd_m1]; ring
    rw [hm2, hm1]
    field_simp [hd0]
    ring


end Commutativity

end Papers.arxiv_2209_00524
