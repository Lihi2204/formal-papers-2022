module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Angelo Gilio, Lluis Godo,
   Giuseppe Sanfilippo, "Compound conditionals as random quantities and Boolean algebras",
   arXiv:2204.14131, https://arxiv.org/abs/2204.14131. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14131.Comparison

import Mathlib.Algebra.BigOperators.Fin

/-!
# Canonical Conditional Extensions on `C(A)` and `P^* = \mu_P`

This module formalizes the probabilistic comparison results at the end of Section 6
(`\label{secComparison}`) and Appendix A3 of Tommaso Flaminio, Angelo Gilio, Lluis Godo, and
Giuseppe Sanfilippo, *"Compound conditionals as random quantities and Boolean algebras"*
(`arXiv:2204.14131`):

1. **Factorization of `P^*` on atoms (Lemma 6.4, `\label{canonical}`)**: `termProb_orderOmegaTerm`,
   `termProb_omegaTerm`, and the `(n - 1)`-factor product `termProb_omegaTerm_prod_pred`.
2. **Canonical strictly positive extension `\mu_P` on `\mathcal{C}(\mathbf{A})`**:
   `canonicalCondProbMeasure p hp`, strict positivity `canonicalCondProbMeasure_isStrictlyPositive`,
   Stalnaker ratio law `canonicalCondProbMeasure_basicTerm`, and atom-chain uniqueness
   `eq_canonicalCondProbMeasure_of_omegaTerm`.
3. **Coincidence `P^* = \mu_P` (Theorem 6.5, `\label{thmFinal}`)**:
   `termProb_eq_canonicalCondProbMeasure` and `condRandProbMeasure_eq_comap_canonical`, together
   with the explicit joint witness `comparison_set_fin_two_witness` on `Set (Fin 2)`.

## Main declarations

- `Papers.«arxiv-2204.14131».termProb_orderOmegaTerm`,
  `Papers.«arxiv-2204.14131».termProb_omegaTerm`,
  `Papers.«arxiv-2204.14131».termProb_omegaTerm_prod_pred`
- `Papers.«arxiv-2204.14131».canonicalAtomWeight`,
  `Papers.«arxiv-2204.14131».canonicalCondProbMeasure`,
  `Papers.«arxiv-2204.14131».canonicalCondProbMeasure_isStrictlyPositive`,
  `Papers.«arxiv-2204.14131».canonicalCondProbMeasure_basicTerm`,
  `Papers.«arxiv-2204.14131».eq_canonicalCondProbMeasure_of_omegaTerm`
- `Papers.«arxiv-2204.14131».termProb_eq_canonicalCondProbMeasure`,
  `Papers.«arxiv-2204.14131».condRandProbMeasure_eq_comap_canonical`
- `Papers.«arxiv-2204.14131».comparison_set_fin_two_witness`,
  `Papers.«arxiv-2204.14131».comparison_set_fin_three_witness`

## Source correspondence

- `main.tex` (`arXiv:2204.14131`):
  - Section 6, Lemma 6.4 (`\label{canonical}`, lines 1216–1223) and Appendix A3 (lines 1390–1430):
    `termProb_orderOmegaTerm`, `termProb_omegaTerm`, `termProb_omegaTerm_prod_pred`.
  - Section 6, Theorem 6.5 (`\label{thmFinal}`, lines 1225–1233): `canonicalCondProbMeasure`,
    `canonicalCondProbMeasure_isStrictlyPositive`, `canonicalCondProbMeasure_basicTerm`,
    `termProb_eq_canonicalCondProbMeasure`, `condRandProbMeasure_eq_comap_canonical`.
-/

public section

namespace Papers.arxiv_2204_14131

section CanonicalExtension

variable {A : Type*} [BooleanAlgebra A] [Finite A] [Nontrivial A]

/-- Factorization of the valuation `P^*(\omega_\sigma)` of an ordered atom-chain term as
`permWeight P \sigma`. -/
theorem termProb_orderOmegaTerm (P : CondProb A) {m : ℕ} {S : Finset (Atom A)}
    (hS : S.card = m) (σ : AtomOrder S m) :
    termProb P (orderOmegaTerm σ) = permWeight P σ := by
  rw [termProb_eq_condPrevTerm, condPrevTerm_orderOmegaTerm P hS σ]

/-- Factorization of `P^*(\omega_\pi)` for a full atom permutation `\pi` as
`\prod_i P(\alpha_i \mid \alpha_i \lor \dots \lor \alpha_n)`. -/
theorem termProb_omegaTerm (P : CondProb A) (π : AtomPerm A) :
    termProb P (omegaTerm π) = permWeight P π.toAtomOrder := by
  rw [termProb_eq_condPrevTerm, condPrevTerm_omegaTerm]

/-- Explicit `(n - 1)`-factor product form of `P^*(\omega_\pi)`, omitting the last unit factor
`P(\alpha_n \mid \alpha_n) = 1`. -/
theorem termProb_omegaTerm_prod_pred (P : CondProb A) (π : AtomPerm A) :
    termProb P (omegaTerm π) =
      ∏ i : Fin (Nat.card (Atom A) - 1),
        let hi : i.1 < Nat.card (Atom A) := lt_of_lt_of_le i.2 (Nat.sub_le _ _)
        P.eval (π ⟨i.1, hi⟩).1 (remEvent π.toAtomOrder ⟨i.1, hi⟩) := by
  have hpos : 0 < Nat.card (Atom A) := natCard_atom_pos A
  let m := Nat.card (Atom A) - 1
  have hm : Nat.card (Atom A) = m + 1 := by omega
  rw [termProb_omegaTerm, permWeight_def]
  have hcast : ∀ (k : ℕ) (hk : Nat.card (Atom A) = k),
      (∏ i : Fin (Nat.card (Atom A)), P.eval (π.toAtomOrder i).1.1 (remEvent π.toAtomOrder i)) =
        ∏ i : Fin k, P.eval (π.toAtomOrder (Fin.cast hk.symm i)).1.1
          (remEvent π.toAtomOrder (Fin.cast hk.symm i)) := by
    intro k hk; subst hk; rfl
  rw [hcast (m + 1) hm, Fin.prod_univ_castSucc]
  have hlast_rem :
      (remEvent π.toAtomOrder (Fin.cast hm.symm (Fin.last m))).1 =
        (π (Fin.cast hm.symm (Fin.last m))).1 := by
    rw [coe_remEvent, remVal_def]
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun j hj ↦ ?_
      have hkj : (Fin.cast hm.symm (Fin.last m)) ≤ j := (Finset.mem_filter.mp hj).2
      have hcv : (Fin.cast hm.symm (Fin.last m)).1 = m := by simp
      have hle_m : m ≤ j.1 := hcv ▸ hkj
      have hjeq : j = Fin.cast hm.symm (Fin.last m) := Fin.ext (by dsimp [m] at *; omega)
      subst hjeq
      rw [AtomPerm.toAtomOrder_apply_val]
    · have hsup := Finset.le_sup
        (f := fun j : Fin (Nat.card (Atom A)) ↦ (π.toAtomOrder j).1.1)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (Fin.cast hm.symm (Fin.last m)), le_rfl⟩)
      rwa [AtomPerm.toAtomOrder_apply_val] at hsup
  have hlast_one :
      P.eval (π.toAtomOrder (Fin.cast hm.symm (Fin.last m))).1.1
        (remEvent π.toAtomOrder (Fin.cast hm.symm (Fin.last m))) = 1 := by
    rw [AtomPerm.toAtomOrder_apply_val]
    exact P.eval_eq_one_of_le hlast_rem.le
  rw [hlast_one, mul_one]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [AtomPerm.toAtomOrder_apply_val]
  rfl

private theorem mkTerm_omegaTerm_le_iff_evalLex (π : AtomPerm A) (t : CondTerm A) :
    CondEventAlgebra.mkTerm (omegaTerm π) ≤ CondEventAlgebra.mkTerm t ↔
      evalLex π t = true := by
  constructor
  · intro hle
    by_contra hnt
    have htf : evalLex π t = false := Bool.eq_false_iff.mpr hnt
    have hdisj := (mkTerm_omegaTerm_le_or_disjoint π t).2 htf
    exact (isAtom_condEventAlgebra_omegaTerm π).ne_bot
      ((inf_eq_left.mpr hle).symm.trans (disjoint_iff.mp hdisj))
  · intro ht
    exact (mkTerm_omegaTerm_le_or_disjoint π t).1 ht

omit [Nontrivial A] in
/-- Atom-chain weight `\mu_P([\omega_\pi]_{\mathfrak{C}}) = \prod_i p(\alpha_i \mid
\alpha_i \lor \dots \lor \alpha_n)` for a strictly positive probability measure `p` on `A`. -/
noncomputable def canonicalAtomWeight (p : BooleanAlgebra.ProbMeasure A)
    (hp : p.IsStrictlyPositive) (π : AtomPerm A) : ℝ :=
  permWeight (CondProb.ofStrictlyPositive p hp) π.toAtomOrder

omit [Nontrivial A] in
theorem canonicalAtomWeight_nonneg (p : BooleanAlgebra.ProbMeasure A)
    (hp : p.IsStrictlyPositive) (π : AtomPerm A) : 0 ≤ canonicalAtomWeight p hp π :=
  permWeight_nonneg _ _

omit [Nontrivial A] in
theorem canonicalAtomWeight_pos (p : BooleanAlgebra.ProbMeasure A)
    (hp : p.IsStrictlyPositive) (π : AtomPerm A) : 0 < canonicalAtomWeight p hp π := by
  rw [canonicalAtomWeight, permWeight_def]
  refine Finset.prod_pos fun i _ ↦ ?_
  rw [AtomPerm.toAtomOrder_apply_val, CondProb.eval_ofStrictlyPositive,
    BooleanAlgebra.ProbMeasure.condProb_def]
  have hle : (π i).1 ≤ (remEvent π.toAtomOrder i).1 :=
    models_iff.mp ((models_remEvent_iff π.toAtomOrder i (π i)).mpr ⟨i, le_rfl, by simp⟩)
  rw [inf_eq_left.mpr hle]
  exact div_pos (hp.map_pos_iff.mpr (π i).2.ne_bot)
    (hp.map_pos_iff.mpr (remEvent π.toAtomOrder i).2)

theorem sum_canonicalAtomWeight_eq_one (p : BooleanAlgebra.ProbMeasure A)
    (hp : p.IsStrictlyPositive) :
    let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
    ∑ π : AtomPerm A, canonicalAtomWeight p hp π = 1 := by
  intro _
  let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
  have h := condPrevTerm_eq_sum_atomPerm (CondProb.ofStrictlyPositive p hp) .top
  rw [condPrevTerm_top] at h
  simpa [canonicalAtomWeight] using h.symm

/-- Canonical extension `\mu_P` of a strictly positive probability `p` on `A` to a finitely
additive probability measure on `\mathcal{C}(\mathbf{A})`. -/
noncomputable def canonicalCondProbMeasure (p : BooleanAlgebra.ProbMeasure A)
    (hp : p.IsStrictlyPositive) : BooleanAlgebra.ProbMeasure (CondEventAlgebra A) :=
  let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
  let _ := Classical.propDecidable
  BooleanAlgebra.ProbMeasure.ofDisjoint
    (fun y : CondEventAlgebra A ↦
      ∑ π : AtomPerm A,
        if CondEventAlgebra.mkTerm (omegaTerm π) ≤ y then canonicalAtomWeight p hp π else 0)
    (by simp [sum_canonicalAtomWeight_eq_one])
    (fun _ ↦ Finset.sum_nonneg fun π _ ↦ by
      split_ifs
      · exact canonicalAtomWeight_nonneg p hp π
      · exact le_rfl)
    (fun {x y} hxy ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      have hat := isAtom_condEventAlgebra_omegaTerm π
      rw [BooleanAlgebra.isAtom_le_sup_iff hat]
      by_cases hx : CondEventAlgebra.mkTerm (omegaTerm π) ≤ x
      · have hny : ¬ CondEventAlgebra.mkTerm (omegaTerm π) ≤ y := fun hy ↦
          hat.ne_bot (le_bot_iff.mp ((le_inf hx hy).trans hxy.eq_bot.le))
        simp [hx, hny]
      · by_cases hy : CondEventAlgebra.mkTerm (omegaTerm π) ≤ y
        · simp [hx, hy]
        · simp [hx, hy])

theorem canonicalCondProbMeasure_mkTerm (p : BooleanAlgebra.ProbMeasure A)
    (hp : p.IsStrictlyPositive) (t : CondTerm A) :
    canonicalCondProbMeasure p hp (CondEventAlgebra.mkTerm t) =
      termProb (CondProb.ofStrictlyPositive p hp) t := by
  classical
  let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
  rw [canonicalCondProbMeasure, BooleanAlgebra.ProbMeasure.ofDisjoint_apply,
    termProb_eq_sum_permWeight]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp only [mkTerm_omegaTerm_le_iff_evalLex, canonicalAtomWeight]

@[simp]
theorem canonicalCondProbMeasure_omegaTerm (p : BooleanAlgebra.ProbMeasure A)
    (hp : p.IsStrictlyPositive) (π : AtomPerm A) :
    canonicalCondProbMeasure p hp (CondEventAlgebra.mkTerm (omegaTerm π)) =
      canonicalAtomWeight p hp π := by
  rw [canonicalCondProbMeasure_mkTerm, termProb_omegaTerm, canonicalAtomWeight]

/-- Agreement of `\mu_P` with the conditional ratio on basic conditionals:
`\mu_P([(a \mid b)]_{\mathfrak{C}}) = p(a \sqcap b) / p(b)`. -/
@[simp]
theorem canonicalCondProbMeasure_basicTerm (p : BooleanAlgebra.ProbMeasure A)
    (hp : p.IsStrictlyPositive) (a : A) (b : NonBot A) :
    canonicalCondProbMeasure p hp (CondEventAlgebra.mkBasic a b) = p (a ⊓ b.1) / p b.1 := by
  rw [CondEventAlgebra.mkBasic_def, canonicalCondProbMeasure_mkTerm, termProb_basicTerm,
    CondProb.eval_ofStrictlyPositive, BooleanAlgebra.ProbMeasure.condProb_def]

private lemma inf_finset_sup_right {B ι : Type*} [BooleanAlgebra B] (s : Finset ι)
    (f : ι → B) (y : B) : s.sup f ⊓ y = s.sup fun i ↦ f i ⊓ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [Finset.sup_insert, inf_sup_right, ih]

/-- Strict positivity of `\mu_P` on `\mathcal{C}(\mathbf{A})`. -/
theorem canonicalCondProbMeasure_isStrictlyPositive (p : BooleanAlgebra.ProbMeasure A)
    (hp : p.IsStrictlyPositive) :
    (canonicalCondProbMeasure p hp).IsStrictlyPositive := by
  classical
  let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
  rw [BooleanAlgebra.ProbMeasure.isStrictlyPositive_iff]
  intro y hy
  by_contra hne
  have hex : ∃ π : AtomPerm A, CondEventAlgebra.mkTerm (omegaTerm π) ≤ y := by
    by_contra hnone
    push Not at hnone
    have hdisj : ∀ π : AtomPerm A, CondEventAlgebra.mkTerm (omegaTerm π) ⊓ y = ⊥ := by
      intro π
      have hat := isAtom_condEventAlgebra_omegaTerm π
      exact ((BooleanAlgebra.isAtom_iff_le_or_disjoint.mp hat).2 y).resolve_left (hnone π) |>.eq_bot
    have hybot : y = ⊥ := by
      calc
        y = ⊤ ⊓ y := (top_inf_eq y).symm
        _ = (Finset.univ : Finset (AtomPerm A)).sup
              (fun π ↦ CondEventAlgebra.mkTerm (omegaTerm π)) ⊓ y := by
          rw [sup_mkTerm_omegaTerm_eq_top]
        _ = (Finset.univ : Finset (AtomPerm A)).sup
              (fun π ↦ CondEventAlgebra.mkTerm (omegaTerm π) ⊓ y) :=
          inf_finset_sup_right _ _ _
        _ = ⊥ := by simp [hdisj]
    exact hne hybot
  obtain ⟨π, hle⟩ := hex
  have hpos := canonicalAtomWeight_pos p hp π
  have hle_m : canonicalAtomWeight p hp π ≤ canonicalCondProbMeasure p hp y := by
    rw [← canonicalCondProbMeasure_omegaTerm p hp π]
    exact (canonicalCondProbMeasure p hp).mono hle
  linarith

/-- Uniqueness of `\mu_P`: any probability measure on `\mathcal{C}(\mathbf{A})` assigning the
chain-product weights to every atom `[\omega_\pi]_{\mathfrak{C}}` equals `\mu_P`. -/
theorem eq_canonicalCondProbMeasure_of_omegaTerm (p : BooleanAlgebra.ProbMeasure A)
    (hp : p.IsStrictlyPositive) (μ : BooleanAlgebra.ProbMeasure (CondEventAlgebra A))
    (hω : ∀ π : AtomPerm A,
      μ (CondEventAlgebra.mkTerm (omegaTerm π)) = canonicalAtomWeight p hp π) :
    μ = canonicalCondProbMeasure p hp := by
  classical
  let _ : Fintype (AtomPerm A) := Fintype.ofFinite (AtomPerm A)
  ext y
  let S := Finset.univ.filter fun π : AtomPerm A ↦ CondEventAlgebra.mkTerm (omegaTerm π) ≤ y
  have hsup : S.sup (fun π ↦ CondEventAlgebra.mkTerm (omegaTerm π)) = y := by
    refine le_antisymm (Finset.sup_le fun π hπ ↦ (Finset.mem_filter.mp hπ).2) ?_
    calc
      y = ⊤ ⊓ y := (top_inf_eq y).symm
      _ = (Finset.univ : Finset (AtomPerm A)).sup
            (fun π ↦ CondEventAlgebra.mkTerm (omegaTerm π)) ⊓ y := by
        rw [sup_mkTerm_omegaTerm_eq_top]
      _ = (Finset.univ : Finset (AtomPerm A)).sup
            (fun π ↦ CondEventAlgebra.mkTerm (omegaTerm π) ⊓ y) :=
        inf_finset_sup_right _ _ _
      _ ≤ S.sup (fun π ↦ CondEventAlgebra.mkTerm (omegaTerm π)) := by
        refine Finset.sup_le fun π _ ↦ ?_
        by_cases hle : CondEventAlgebra.mkTerm (omegaTerm π) ≤ y
        · rw [inf_eq_left.mpr hle]
          exact Finset.le_sup (f := fun π' ↦ CondEventAlgebra.mkTerm (omegaTerm π'))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ π, hle⟩)
        · have hat := isAtom_condEventAlgebra_omegaTerm π
          have hd := ((BooleanAlgebra.isAtom_iff_le_or_disjoint.mp hat).2 y).resolve_left hle
          rw [hd.eq_bot]
          exact bot_le
  have hdisj : (S : Set (AtomPerm A)).PairwiseDisjoint
      fun π ↦ CondEventAlgebra.mkTerm (omegaTerm π) := by
    intro π₁ _ π₂ _ hne
    have hnf : evalLex π₁ (omegaTerm π₂) = false := by
      rw [Bool.eq_false_iff, ne_eq, evalLex_omegaTerm_iff]
      exact hne
    exact (mkTerm_omegaTerm_le_or_disjoint π₁ (omegaTerm π₂)).2 hnf
  have hμ := congrArg μ hsup
  rw [μ.map_finset_sup_disjoint S (fun π ↦ CondEventAlgebra.mkTerm (omegaTerm π)) hdisj] at hμ
  rw [← hμ, canonicalCondProbMeasure, BooleanAlgebra.ProbMeasure.ofDisjoint_apply,
    ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun π _ ↦ hω π

/-- Coincidence `P^*(t) = \mu_P([t]_{\mathfrak{C}})` for every strictly positive unconditional
probability `p` on `A` and every compound conditional `t \in \mathbb{T}(A)` under the canonical
identification `\mathcal{T}(\mathbf{A}) \simeq_o \mathcal{C}(\mathbf{A})`. -/
theorem termProb_eq_canonicalCondProbMeasure (p : BooleanAlgebra.ProbMeasure A)
    (hp : p.IsStrictlyPositive) (t : CondTerm A) :
    termProb (CondProb.ofStrictlyPositive p hp) t =
      canonicalCondProbMeasure p hp (condRandOrderIsoCondEvent (CondRandAlgebra.mk t)) := by
  rw [condRandOrderIsoCondEvent_mk, canonicalCondProbMeasure_mkTerm]

/-- Canonical bounded lattice homomorphism `CondRandAlgebra A → CondEventAlgebra A` backing
`condRandOrderIsoCondEvent`. -/
noncomputable def condRandToCondEvent :
    BoundedLatticeHom (CondRandAlgebra A) (CondEventAlgebra A) where
  toFun := condRandOrderIsoCondEvent
  map_sup' a b := map_sup condRandOrderIsoCondEvent a b
  map_inf' a b := map_inf condRandOrderIsoCondEvent a b
  map_top' := map_top condRandOrderIsoCondEvent
  map_bot' := map_bot condRandOrderIsoCondEvent

@[simp]
theorem condRandToCondEvent_apply (x : CondRandAlgebra A) :
    condRandToCondEvent x = condRandOrderIsoCondEvent x := by
  rfl

/-- Measure-transport form of `P^* = \mu_P`: the probability measure `P^*` on
`\mathcal{T}(\mathbf{A})` equals the pullback of `\mu_P` along
`condRandToCondEvent : BoundedLatticeHom (CondRandAlgebra A) (CondEventAlgebra A)`. -/
theorem condRandProbMeasure_eq_comap_canonical (p : BooleanAlgebra.ProbMeasure A)
    (hp : p.IsStrictlyPositive) :
    condRandProbMeasure (CondProb.ofStrictlyPositive p hp) =
      (canonicalCondProbMeasure p hp).comap condRandToCondEvent := by
  ext x
  induction x using CondRandAlgebra.ind with | h t =>
  rw [condRandProbMeasure_mk, BooleanAlgebra.ProbMeasure.comap_apply,
    condRandToCondEvent_apply, termProb_eq_canonicalCondProbMeasure]

end CanonicalExtension

/-! ### Joint-hypothesis domain witness on Set (Fin 2) -/

section DomainWitness

private noncomputable def coinAsymProbMeasure : BooleanAlgebra.ProbMeasure (Set (Fin 2)) :=
  BooleanAlgebra.ProbMeasure.ofWeights
    (fun i : Fin 2 ↦ if i = 0 then (1 / 3 : ℝ) else 2 / 3)
    (fun i ↦ by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num)

private lemma coinAsymProbMeasure_strictlyPositive : coinAsymProbMeasure.IsStrictlyPositive := by
  rw [coinAsymProbMeasure, BooleanAlgebra.ProbMeasure.isStrictlyPositive_ofWeights_iff]
  intro i
  fin_cases i <;> norm_num

/-- Non-degenerate domain witness on `Set (Fin 2)` with the asymmetric strictly positive
probability `p({0}) = 1/3`, `p({1}) = 2/3`, simultaneously verifying strict positivity of `\mu_P`
and the pullback identity `P^* = \mu_P \circ \Phi`. -/
theorem comparison_set_fin_two_witness :
    ∃ (p : BooleanAlgebra.ProbMeasure (Set (Fin 2))) (hp : p.IsStrictlyPositive)
      (e : CondRandAlgebra (Set (Fin 2)) ≃o CondEventAlgebra (Set (Fin 2))),
      p ({0} : Set (Fin 2)) = 1 / 3 ∧
      p ({1} : Set (Fin 2)) = 2 / 3 ∧
      (canonicalCondProbMeasure p hp).IsStrictlyPositive ∧
      (∀ x : CondRandAlgebra (Set (Fin 2)),
        condRandProbMeasure (CondProb.ofStrictlyPositive p hp) x =
          canonicalCondProbMeasure p hp (e x)) ∧
      canonicalCondProbMeasure p hp
        (CondEventAlgebra.mkBasic ({0} : Set (Fin 2)) ⟨Set.univ, top_ne_bot⟩) = 1 / 3 := by
  have h0 : coinAsymProbMeasure ({0} : Set (Fin 2)) = 1 / 3 := by
    rw [coinAsymProbMeasure, BooleanAlgebra.ProbMeasure.ofWeights_singleton]
    simp
  have h1 : coinAsymProbMeasure ({1} : Set (Fin 2)) = 2 / 3 := by
    rw [coinAsymProbMeasure, BooleanAlgebra.ProbMeasure.ofWeights_singleton]
    simp
  refine ⟨coinAsymProbMeasure, coinAsymProbMeasure_strictlyPositive, condRandOrderIsoCondEvent,
    h0, h1, canonicalCondProbMeasure_isStrictlyPositive coinAsymProbMeasure
      coinAsymProbMeasure_strictlyPositive,
    fun x ↦ by
      rw [condRandProbMeasure_eq_comap_canonical, BooleanAlgebra.ProbMeasure.comap_apply,
        condRandToCondEvent_apply],
    ?_⟩
  rw [canonicalCondProbMeasure_basicTerm]
  have huniv : coinAsymProbMeasure (Set.univ : Set (Fin 2)) = 1 :=
    coinAsymProbMeasure.map_top
  change coinAsymProbMeasure ({0} ∩ Set.univ) / coinAsymProbMeasure Set.univ = 1 / 3
  rw [Set.inter_univ, h0, huniv, div_one]

private noncomputable def threePointProbMeasure : BooleanAlgebra.ProbMeasure (Set (Fin 3)) :=
  BooleanAlgebra.ProbMeasure.ofWeights
    (fun i : Fin 3 ↦ if i = 0 then (1 / 6 : ℝ) else if i = 1 then 1 / 3 else 1 / 2)
    (fun i ↦ by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)

private lemma threePointProbMeasure_strictlyPositive :
    threePointProbMeasure.IsStrictlyPositive := by
  rw [threePointProbMeasure, BooleanAlgebra.ProbMeasure.isStrictlyPositive_ofWeights_iff]
  intro i
  fin_cases i <;> norm_num

/-- Non-degenerate 3-atom domain witness on `Set (Fin 3)` (`p({0}) = 1/6, p({1}) = 1/3,
p({2}) = 1/2`), verifying the two-conjunct atom chain `({0} \mid \top) \land ({1} \mid {1, 2})`
with `P^*(t) = \mu_P([t]_{\mathfrak{C}}) = 1 / 15` and strict positivity of `\mu_P`. -/
theorem comparison_set_fin_three_witness :
    ∃ (p : BooleanAlgebra.ProbMeasure (Set (Fin 3))) (hp : p.IsStrictlyPositive)
      (b12 : NonBot (Set (Fin 3))),
      b12.1 = ({1, 2} : Set (Fin 3)) ∧
      (canonicalCondProbMeasure p hp).IsStrictlyPositive ∧
      let t : CondTerm (Set (Fin 3)) :=
        .inf (basicTerm ({0} : Set (Fin 3)) ⟨Set.univ, top_ne_bot⟩)
          (basicTerm ({1} : Set (Fin 3)) b12)
      termProb (CondProb.ofStrictlyPositive p hp) t = 1 / 15 ∧
      canonicalCondProbMeasure p hp
        (condRandOrderIsoCondEvent (CondRandAlgebra.mk t)) = 1 / 15 := by
  have hb12 : ({1, 2} : Set (Fin 3)) ≠ ⊥ := by
    change ({1, 2} : Set (Fin 3)) ≠ ∅
    exact Set.nonempty_iff_ne_empty.mp ⟨1, by simp⟩
  let b12 : NonBot (Set (Fin 3)) := ⟨{1, 2}, hb12⟩
  let bTop : NonBot (Set (Fin 3)) := ⟨Set.univ, top_ne_bot⟩
  let P := CondProb.ofStrictlyPositive threePointProbMeasure threePointProbMeasure_strictlyPositive
  let t : CondTerm (Set (Fin 3)) :=
    .inf (basicTerm ({0} : Set (Fin 3)) bTop) (basicTerm ({1} : Set (Fin 3)) b12)
  have h0 : threePointProbMeasure ({0} : Set (Fin 3)) = 1 / 6 := by
    rw [threePointProbMeasure, BooleanAlgebra.ProbMeasure.ofWeights_singleton]
    simp
  have h1 : threePointProbMeasure ({1} : Set (Fin 3)) = 1 / 3 := by
    rw [threePointProbMeasure, BooleanAlgebra.ProbMeasure.ofWeights_singleton]
    simp
  have h2 : threePointProbMeasure ({2} : Set (Fin 3)) = 1 / 2 := by
    rw [threePointProbMeasure, BooleanAlgebra.ProbMeasure.ofWeights_singleton]
    simp
  have h12 : threePointProbMeasure ({1, 2} : Set (Fin 3)) = 5 / 6 := by
    have hd : Disjoint ({1} : Set (Fin 3)) {2} := by simp
    rw [show ({1, 2} : Set (Fin 3)) = {1} ⊔ {2} by ext k; simp [or_comm],
      threePointProbMeasure.map_sup_disjoint hd, h1, h2]
    norm_num
  have ht_val : termProb P t = 1 / 15 := by
    rw [termProb_eq_condPrevTerm]
    change condPrevTerm P (.inf (basicTerm {0} bTop) (basicTerm {1} b12)) = 1 / 15
    rw [condPrevTerm_inf_basicTerm P {0} {1} bTop b12]
    have hsup : (bTop.1 ⊔ b12.1 : Set (Fin 3)) = Set.univ := top_sup_eq _
    have hsub : (⟨bTop.1 ⊔ b12.1, fun h ↦ bTop.2 (le_bot_iff.mp (le_sup_left.trans h.le))⟩ :
        NonBot (Set (Fin 3))) = bTop := Subtype.ext hsup
    have he1 : ({0} ⊓ bTop.1 ⊓ {1} ⊓ b12.1 : Set (Fin 3)) = ⊥ := by ext k; fin_cases k <;> simp
    have he2 : (bTop.1ᶜ ⊓ {1} ⊓ b12.1 : Set (Fin 3)) = ⊥ := by
      ext k; fin_cases k <;> simp [bTop]
    have he3 : ({0} ⊓ bTop.1 ⊓ b12.1ᶜ : Set (Fin 3)) = {0} := by
      ext k; fin_cases k <;> simp [bTop, b12]
    rw [hsub, he1, he2, he3, P.eval_bot, mul_zero, zero_add, zero_add]
    have hp1 : P.eval ({1} : Set (Fin 3)) b12 = 2 / 5 := by
      rw [CondProb.eval_ofStrictlyPositive, BooleanAlgebra.ProbMeasure.condProb_def]
      change threePointProbMeasure ({1} ∩ {1, 2}) / threePointProbMeasure {1, 2} = 2 / 5
      rw [show ({1} ∩ {1, 2} : Set (Fin 3)) = {1} by ext k; fin_cases k <;> simp, h1, h12]
      norm_num
    have hp0 : P.eval ({0} : Set (Fin 3)) bTop = 1 / 6 := by
      rw [CondProb.eval_ofStrictlyPositive, BooleanAlgebra.ProbMeasure.condProb_def]
      change threePointProbMeasure ({0} ∩ Set.univ) / threePointProbMeasure Set.univ = 1 / 6
      rw [Set.inter_univ, h0, ← Set.top_eq_univ, threePointProbMeasure.map_top, div_one]
    rw [hp1, hp0]
    norm_num
  refine ⟨threePointProbMeasure, threePointProbMeasure_strictlyPositive, b12, rfl,
    canonicalCondProbMeasure_isStrictlyPositive threePointProbMeasure
      threePointProbMeasure_strictlyPositive, ht_val, ?_⟩
  rw [← termProb_eq_canonicalCondProbMeasure]
  exact ht_val

end DomainWitness

end Papers.arxiv_2204_14131
