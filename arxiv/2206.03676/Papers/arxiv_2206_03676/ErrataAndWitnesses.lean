module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-Jing Ma, Feng Wang, Xian-Yuan Wu,
   Kai-Yuan Cai, "Minimal Joint Entropy and Order-Preserving Couplings", arXiv:2206.03676 (v1),
   https://arxiv.org/abs/2206.03676. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03676.CicaleseUpperBound
public import Papers.arxiv_2206_03676.MainTheorem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Witnesses and Compiled-Source Discrepancy Counterexamples

Non-degenerate intended-domain witness constructions and compiling counterexamples to the
three literal statement discrepancies in Ya-Jing Ma, Feng Wang, Xian-Yuan Wu, and Kai-Yuan Cai,
*Minimal Joint Entropy and Order-Preserving Couplings* (`arXiv:2206.03676v1`).

## Main declarations

- `witnessP`, `witnessQ`, `witness_strict_entropy_drop`, `witness_mainTheorems_inhabited`,
  `witness_fixedMarginal_and_meetBounds_inhabited`, `witness_twoState_inhabited`:
  strictly decreasing non-uniform distributions on $\mathrm{Fin}\,3$ and $\mathrm{Fin}\,2$
  verifying joint satisfiability of all main theorem hypotheses (including two-state exact
  minimum, non-monotone fixed-marginal optimality, and two-sided Cicalese–Gargano–Vaccaro
  bounds) and strict entropy reduction on a strictly positive product coupling.
- `NonStrictOrderPreserving`, `not_exists_nonStrictOrderPreserving_of_ne_zero`,
  `not_exists_nonStrictOrderPreserving_uniform_two`, `not_forall_orderPreserving_nonStrict`:
  counterexample and refutation of the literal non-strict inequality $1 \le j \le i \le n$
  printed in Definition 1.2 (`main.tex` line 225).
- `err2P`, `err2Q`, `err2HatP`, `not_isOrderPreserving_err2HatP`,
  `not_forall_isMinOn_isoentropyCouplingSet_isOrderPreserving`,
  `err2P3`, `err2HatP3`, `not_isOrderPreserving_err2HatP3`:
  strictly decreasing $2 \times 2$ counterexample in $\mathcal{C}_e(\mathbf{p}, \mathbf{q})$,
  universal refutation, and fixed-marginal $3 \times 3$ counterexample in
  $\mathcal{C}(\mathbf{p}, \mathbf{q})$ to the literal claim in the first sentence of Theorem 1.4
  (`main.tex` line 237) that every minimizer in $\mathcal{C}_e(\mathbf{p},
  \mathbf{q})$ is itself order-preserving.
- `diagCoupling2`, `antiDiagCoupling2`, `not_injective_couplingToIsoentropyQuotient_uniform_two`,
  `not_forall_bijective_couplingToIsoentropyQuotient`:
  counterexample and refutation of the general quotient isomorphism claim
  $\mathcal{C}(\mathbf{p}, \mathbf{q}) \simeq \mathcal{C}_e(\bar{\mathbf{p}}, \bar{\mathbf{q}}) /
  {\sim}$ on `main.tex` line 219 when marginal masses have ties.

## Source correspondence

In `main.tex` (`arXiv:2206.03676v1`):
- Definition 1.2 (line 225): `NonStrictOrderPreserving`,
  `not_exists_nonStrictOrderPreserving_of_ne_zero`,
  `not_exists_nonStrictOrderPreserving_uniform_two`, `not_forall_orderPreserving_nonStrict`.
- Theorem 1.4 (line 237, first sentence): `err2HatP_isMinOn`,
  `not_isOrderPreserving_err2HatP`,
  `not_forall_isMinOn_isoentropyCouplingSet_isOrderPreserving`, `err2HatP3_isMinOn`,
  `not_isOrderPreserving_err2HatP3`.
- Line 219 quotient isomorphism claim: `not_injective_couplingToIsoentropyQuotient_uniform_two`,
  `not_forall_bijective_couplingToIsoentropyQuotient`.
- Theorems 1.4, 2.5, and 3.2 non-vacuity on
  $\bar{\mathcal{P}}_3$ and $\bar{\mathcal{P}}_2$:
  `witness_strict_entropy_drop`, `witnessQuotientEquiv`, `witness_mainTheorems_inhabited`,
  `witness_fixedMarginal_and_meetBounds_inhabited`, `witness_twoState_inhabited`.

## Formalization Notes

All three statement discrepancies documented in `Papers/arxiv_2206_03676/README.md`
(`## Formalization Notes`) are formally disproved here on valid `PMF` instances satisfying the
paper's standing assumptions.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2206_03676

section RealPMFHelpers

private lemma sum_ofReal_eq_one {α : Type*} [Fintype α] (f : α → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∑ x, f x = 1) :
    ∑ x, ENNReal.ofReal (f x) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hf0 x, hf1, ENNReal.ofReal_one]

private lemma ofReal_ne_zero_of_pos {x : ℝ} (hx : 0 < x) : ENNReal.ofReal x ≠ 0 := by
  rw [ne_eq, ENNReal.ofReal_eq_zero]
  exact not_le_of_gt hx

end RealPMFHelpers

section IntendedDomainWitness

private def witnessPFun (i : Fin 3) : ℝ :=
  match i with
  | 0 => 1 / 2
  | 1 => 1 / 3
  | 2 => 1 / 6

private lemma witnessPFun_nonneg (i : Fin 3) : 0 ≤ witnessPFun i := by
  fin_cases i <;> norm_num [witnessPFun]

private lemma witnessPFun_sum : ∑ i : Fin 3, witnessPFun i = 1 := by
  rw [Fin.sum_univ_three]
  norm_num [witnessPFun]

/-- Non-uniform strictly decreasing isoentropy distribution $(1/2, 1/3, 1/6)$ on
$\mathrm{Fin}\,3$. -/
@[nolint defsWithUnderscore]
def witnessP : PMF (Fin 3) :=
  PMF.ofFintype
    (fun i : Fin 3 ↦ ENNReal.ofReal (match i with | 0 => 1 / 2 | 1 => 1 / 3 | 2 => 1 / 6))
    (by exact sum_ofReal_eq_one witnessPFun witnessPFun_nonneg witnessPFun_sum)

/-- Pointwise evaluation of `witnessP`. -/
@[simp]
theorem witnessP_apply (i : Fin 3) :
    witnessP i = ENNReal.ofReal (match i with | 0 => 1 / 2 | 1 => 1 / 3 | 2 => 1 / 6) := by rfl

private def witnessQFun (i : Fin 3) : ℝ :=
  match i with
  | 0 => 7 / 12
  | 1 => 1 / 4
  | 2 => 1 / 6

private lemma witnessQFun_nonneg (i : Fin 3) : 0 ≤ witnessQFun i := by
  fin_cases i <;> norm_num [witnessQFun]

private lemma witnessQFun_sum : ∑ i : Fin 3, witnessQFun i = 1 := by
  rw [Fin.sum_univ_three]
  norm_num [witnessQFun]

/-- Non-uniform strictly decreasing isoentropy distribution $(7/12, 1/4, 1/6)$ on
$\mathrm{Fin}\,3$. -/
@[nolint defsWithUnderscore]
def witnessQ : PMF (Fin 3) :=
  PMF.ofFintype
    (fun i : Fin 3 ↦ ENNReal.ofReal (match i with | 0 => 7 / 12 | 1 => 1 / 4 | 2 => 1 / 6))
    (by exact sum_ofReal_eq_one witnessQFun witnessQFun_nonneg witnessQFun_sum)

/-- Pointwise evaluation of `witnessQ`. -/
@[simp]
theorem witnessQ_apply (i : Fin 3) :
    witnessQ i = ENNReal.ofReal (match i with | 0 => 7 / 12 | 1 => 1 / 4 | 2 => 1 / 6) := by rfl

/-- `witnessP` is strictly decreasing on $\mathrm{Fin}\,3$. -/
theorem strictAnti_witnessP : StrictAnti witnessP := fun i j hij ↦
  (ENNReal.toReal_lt_toReal (witnessP.apply_ne_top j) (witnessP.apply_ne_top i)).1
    (by fin_cases i <;> fin_cases j <;> simp_all <;> norm_num)

/-- `witnessQ` is strictly decreasing on $\mathrm{Fin}\,3$. -/
theorem strictAnti_witnessQ : StrictAnti witnessQ := fun i j hij ↦
  (ENNReal.toReal_lt_toReal (witnessQ.apply_ne_top j) (witnessQ.apply_ne_top i)).1
    (by fin_cases i <;> fin_cases j <;> simp_all <;> norm_num)

/-- `witnessP` is an isoentropy distribution in $\bar{\mathcal{P}}_3$. -/
theorem isIsoentropy_witnessP : IsIsoentropy witnessP :=
  (isIsoentropy_iff witnessP).2 strictAnti_witnessP.antitone

/-- `witnessQ` is an isoentropy distribution in $\bar{\mathcal{P}}_3$. -/
theorem isIsoentropy_witnessQ : IsIsoentropy witnessQ :=
  (isIsoentropy_iff witnessQ).2 strictAnti_witnessQ.antitone

/-- `witnessP` and `witnessQ` are distinct distributions. -/
theorem witnessP_ne_witnessQ : witnessP ≠ witnessQ := by
  intro h
  have h0 := congrArg (fun r : PMF (Fin 3) ↦ (r 0).toReal) h
  simp only [witnessP_apply, witnessQ_apply] at h0
  norm_num at h0

/-- `witnessP` is non-uniform on $\mathrm{Fin}\,3$. -/
theorem witnessP_ne_uniform : witnessP ≠ PMF.uniformFintype (Fin 3) := by
  intro h
  have h0 := congrArg (fun r : PMF (Fin 3) ↦ (r 0).toReal) h
  simp only [witnessP_apply, PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h0
  norm_num at h0

private lemma witnessP_ne_zero (i : Fin 3) : witnessP i ≠ 0 := by
  fin_cases i <;> simp

private lemma witnessQ_ne_zero (j : Fin 3) : witnessQ j ≠ 0 := by
  fin_cases j <;> simp

/-- The independent coupling of `witnessP` and `witnessQ` belongs to
$\mathcal{C}_e(\mathrm{witnessP}, \mathrm{witnessQ})$. -/
theorem witnessProd_mem_isoentropy :
    PMF.prod witnessP witnessQ ∈ IsoentropyCouplingSet witnessP witnessQ :=
  couplingSet_subset_isoentropyCouplingSet witnessP witnessQ
    (prod_mem_couplingSet witnessP witnessQ)

/-- The strictly positive product coupling `PMF.prod witnessP witnessQ` is not row/column
permutation-equivalent to any order-preserving coupling in
$\mathcal{O}(\mathrm{witnessP}, \mathrm{witnessQ})$. -/
theorem not_exists_matrixPermEquiv_witnessProd :
    ¬ ∃ Q ∈ OrderPreservingCouplingSet witnessP witnessQ,
      MatrixPermEquiv (PMF.prod witnessP witnessQ) Q := by
  rintro ⟨Q, hQ, hPQ⟩
  obtain ⟨σ, τ, hperm⟩ := (matrixPermEquiv_iff_exists_perm (PMF.prod witnessP witnessQ) Q).1 hPQ
  have hQ_zero : Q (1, 0) = 0 :=
    (isOrderPreserving_iff Q).1 ((mem_orderPreservingCouplingSet_iff _ _ Q).1 hQ).2 1 0
      (by decide)
  have h10 := hperm (σ.symm 1) (τ.symm 0)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hQ_zero, PMF.prod_apply] at h10
  exact mul_ne_zero (witnessP_ne_zero (σ.symm 1)) (witnessQ_ne_zero (τ.symm 0)) h10

/-- Strict entropy reduction holds for the non-degenerate product coupling on
$\mathrm{Fin}\,3$. -/
theorem witness_strict_entropy_drop :
    ∃ P' ∈ OrderPreservingCouplingSet witnessP witnessQ,
      InformationTheory.pmfShannonEntropyReal P' <
        InformationTheory.pmfShannonEntropyReal (PMF.prod witnessP witnessQ) :=
  orderPreserving_entropy_lt_of_not_matrixPermEquiv (by decide : 2 ≤ 3)
    witnessP witnessQ witnessProd_mem_isoentropy not_exists_matrixPermEquiv_witnessProd

/-- Bijection between $\mathcal{C}(\mathrm{witnessP}, \mathrm{witnessQ})$ and
$\mathcal{C}_e(\mathrm{witnessP}, \mathrm{witnessQ}) / {\sim}$ on the strictly decreasing
$\mathrm{Fin}\,3$ marginals. -/
@[nolint defsWithUnderscore]
def witnessQuotientEquiv :
    CouplingSet witnessP witnessQ ≃ Quotient (isoentropyCouplingSetoid witnessP witnessQ) :=
  couplingEquivIsoentropyQuotientOfInjective
    strictAnti_witnessP.injective strictAnti_witnessQ.injective

/-- Joint non-vacuity check: all main theorem hypotheses and variational identities are jointly
satisfied on `(witnessP, witnessQ)` in $\bar{\mathcal{P}}_3$. -/
theorem witness_mainTheorems_inhabited :
    (∃ Phat ∈ OrderPreservingCouplingSet witnessP witnessQ,
      ∀ P ∈ IsoentropyCouplingSet witnessP witnessQ,
        InformationTheory.pmfShannonEntropyReal Phat ≤
          InformationTheory.pmfShannonEntropyReal P) ∧
    (sInf (InformationTheory.pmfShannonEntropyReal '' IsoentropyCouplingSet witnessP witnessQ) =
      sInf (InformationTheory.pmfShannonEntropyReal ''
        OrderPreservingCouplingSet witnessP witnessQ)) ∧
    (InformationTheory.pmfShannonEntropyReal
        (meetDist witnessP witnessQ isIsoentropy_witnessP isIsoentropy_witnessQ) ≤
      sInf (InformationTheory.pmfShannonEntropyReal ''
        OrderPreservingCouplingSet witnessP witnessQ)) :=
  ⟨exists_isMinOn_orderPreservingCouplingSet (by decide : 2 ≤ 3) witnessP witnessQ,
    sInf_entropy_isoentropyCouplingSet_eq_orderPreserving (by decide : 2 ≤ 3) witnessP witnessQ,
    entropy_meetDist_le_sInf_orderPreserving (by decide : 2 ≤ 3)
      isIsoentropy_witnessP isIsoentropy_witnessQ⟩

/-- Additional non-vacuity check covering Proposition 1.3 (`orderPreservingCouplingSet_nonempty`),
Remark 1.2 two-sided bounds (`entropy_meetDist_bounds`), and Theorem 1.4 fixed-marginal optimality
(`exists_orderPreserving_matrixPermEquiv_of_isMinOn_couplingSet_rep`) on non-monotone
distributions $\mathbf{p}', \mathbf{q}' \in \mathcal{P}_3 \setminus \bar{\mathcal{P}}_3$. -/
theorem witness_fixedMarginal_and_meetBounds_inhabited :
    let p' := permDist (Equiv.swap 0 2) witnessP
    let q' := permDist (Equiv.swap 1 2) witnessQ
    ¬ IsIsoentropy p' ∧ ¬ IsIsoentropy q' ∧
    (OrderPreservingCouplingSet witnessP witnessQ).Nonempty ∧
    (InformationTheory.pmfShannonEntropyReal
        (meetDist witnessP witnessQ isIsoentropy_witnessP isIsoentropy_witnessQ) ≤
      sInf (InformationTheory.pmfShannonEntropyReal '' IsoentropyCouplingSet witnessP witnessQ) ∧
    sInf (InformationTheory.pmfShannonEntropyReal '' IsoentropyCouplingSet witnessP witnessQ) ≤
      InformationTheory.pmfShannonEntropyReal
        (meetDist witnessP witnessQ isIsoentropy_witnessP isIsoentropy_witnessQ) + 1) ∧
    (∃ Ptilde ∈ CouplingSet p' q',
      (∀ P ∈ CouplingSet p' q',
        InformationTheory.pmfShannonEntropyReal Ptilde ≤
          InformationTheory.pmfShannonEntropyReal P) ∧
      ∃ Phat ∈ OrderPreservingCouplingSet (isoentropyRep p') (isoentropyRep q'),
        MatrixPermEquiv Ptilde Phat) := by
  intro p' q'
  have hp' : ¬ IsIsoentropy p' := by
    intro h
    have h02 := (isIsoentropy_iff_toReal p').1 h (by decide : (0 : Fin 3) ≤ 2)
    simp only [p', permDist_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      witnessP_apply] at h02
    norm_num at h02
  have hq' : ¬ IsIsoentropy q' := by
    intro h
    have h12 := (isIsoentropy_iff_toReal q').1 h (by decide : (1 : Fin 3) ≤ 2)
    simp only [q', permDist_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      witnessQ_apply] at h12
    norm_num at h12
  obtain ⟨Ptilde, hPtilde, hmin⟩ := exists_isMinOn_couplingSet p' q'
  obtain ⟨Phat, hPhat, hequiv⟩ :=
    exists_orderPreserving_matrixPermEquiv_of_isMinOn_couplingSet_rep (by decide : 2 ≤ 3)
      hPtilde hmin
  exact ⟨hp', hq',
    orderPreservingCouplingSet_nonempty isIsoentropy_witnessP isIsoentropy_witnessQ,
    entropy_meetDist_bounds isIsoentropy_witnessP isIsoentropy_witnessQ,
    Ptilde, hPtilde, hmin, Phat, hPhat, hequiv⟩

end IntendedDomainWitness

section Def2DiagonalErratum

/-- Literal non-strict lower-triangular vanishing condition $p_{i,j} = 0$ for all $j \le i$
printed in Definition 1.2 of the source preprint (including diagonal entries $j = i$). -/
@[nolint defsWithUnderscore]
def NonStrictOrderPreserving {n : ℕ} (P : PMF (Fin n × Fin n)) : Prop :=
  ∀ i j : Fin n, j ≤ i → P (i, j) = 0

/-- No isoentropy coupling in $\mathcal{C}_e(\mathbf{p}, \mathbf{q})$ can vanish on all
entries with $j \le i$ whenever $\mathbf{p}$ has full support on $\mathrm{Fin}\,n$
($n \ne 0$). -/
theorem not_exists_nonStrictOrderPreserving_of_ne_zero {n : ℕ} [NeZero n]
    {p q : PMF (Fin n)} (hp : ∀ i, p i ≠ 0) :
    ¬ ∃ P ∈ IsoentropyCouplingSet p q, NonStrictOrderPreserving P := by
  rintro ⟨P, hP, hns⟩
  obtain ⟨σ, _, hfst, _⟩ := (mem_isoentropyCouplingSet_iff p q P).1 hP
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩
  have hzero : (P.map Prod.fst) last = 0 := by
    rw [PMF.map_fst_apply_fintype]
    exact Finset.sum_eq_zero fun j _ ↦
      hns last j (Fin.le_def.2 (Nat.le_sub_one_of_lt j.isLt))
  have hpos : (P.map Prod.fst) last ≠ 0 := by
    rw [hfst, permDist_apply]
    exact hp (σ last)
  exact hpos hzero

/-- On the uniform isoentropy distribution on $\mathrm{Fin}\,2$, no coupling in
$\mathcal{C}_e(\mathbf{u}, \mathbf{u})$ satisfies `NonStrictOrderPreserving`. -/
theorem not_exists_nonStrictOrderPreserving_uniform_two :
    let u := PMF.uniformFintype (Fin 2)
    IsIsoentropy u ∧ ¬ ∃ P ∈ IsoentropyCouplingSet u u, NonStrictOrderPreserving P := by
  intro u
  refine ⟨(isIsoentropy_iff u).2 fun i j _ ↦ by simp [u],
    not_exists_nonStrictOrderPreserving_of_ne_zero fun i ↦ ?_⟩
  simp [u]

/-- Explicit refutation of the literal non-strict lower-triangular condition (`j ≤ i` instead of
`j < i`) in Definition 1.2 (`main.tex:225`): it is false that for all `n ≥ 2` and
isoentropy distributions `p, q : PMF (Fin n)` there exists `P ∈ IsoentropyCouplingSet p q`
satisfying `NonStrictOrderPreserving P`. -/
theorem not_forall_orderPreserving_nonStrict :
    ¬ ∀ (n : ℕ), 2 ≤ n → ∀ (p q : PMF (Fin n)), IsIsoentropy p → IsIsoentropy q →
      ∃ P ∈ IsoentropyCouplingSet p q, NonStrictOrderPreserving P := by
  intro h
  obtain ⟨hu, hnot⟩ := not_exists_nonStrictOrderPreserving_uniform_two
  exact hnot (h 2 le_rfl (PMF.uniformFintype (Fin 2)) (PMF.uniformFintype (Fin 2)) hu hu)

end Def2DiagonalErratum

section Theorem1MinimizerErratum

private def err2PFun (i : Fin 2) : ℝ :=
  match i with
  | 0 => 3 / 4
  | 1 => 1 / 4

private lemma err2PFun_nonneg (i : Fin 2) : 0 ≤ err2PFun i := by
  fin_cases i <;> norm_num [err2PFun]

private lemma err2PFun_sum : ∑ i : Fin 2, err2PFun i = 1 := by
  rw [Fin.sum_univ_two]
  norm_num [err2PFun]

/-- Strictly decreasing distribution $(3/4, 1/4)$ on $\mathrm{Fin}\,2$. -/
@[nolint defsWithUnderscore]
def err2P : PMF (Fin 2) :=
  PMF.ofFintype (fun i : Fin 2 ↦ ENNReal.ofReal (match i with | 0 => 3 / 4 | 1 => 1 / 4))
    (by exact sum_ofReal_eq_one err2PFun err2PFun_nonneg err2PFun_sum)

/-- Pointwise evaluation of `err2P`. -/
@[simp]
theorem err2P_apply (i : Fin 2) :
    err2P i = ENNReal.ofReal (match i with | 0 => 3 / 4 | 1 => 1 / 4) := by rfl

private def err2QFun (i : Fin 2) : ℝ :=
  match i with
  | 0 => 2 / 3
  | 1 => 1 / 3

private lemma err2QFun_nonneg (i : Fin 2) : 0 ≤ err2QFun i := by
  fin_cases i <;> norm_num [err2QFun]

private lemma err2QFun_sum : ∑ i : Fin 2, err2QFun i = 1 := by
  rw [Fin.sum_univ_two]
  norm_num [err2QFun]

/-- Strictly decreasing distribution $(2/3, 1/3)$ on $\mathrm{Fin}\,2$. -/
@[nolint defsWithUnderscore]
def err2Q : PMF (Fin 2) :=
  PMF.ofFintype (fun i : Fin 2 ↦ ENNReal.ofReal (match i with | 0 => 2 / 3 | 1 => 1 / 3))
    (by exact sum_ofReal_eq_one err2QFun err2QFun_nonneg err2QFun_sum)

/-- Pointwise evaluation of `err2Q`. -/
@[simp]
theorem err2Q_apply (i : Fin 2) :
    err2Q i = ENNReal.ofReal (match i with | 0 => 2 / 3 | 1 => 1 / 3) := by rfl

/-- `err2P` is strictly decreasing on $\mathrm{Fin}\,2$. -/
theorem strictAnti_err2P : StrictAnti err2P := fun i j hij ↦ by
  have hi0 : i = 0 := Fin.ext (by omega)
  have hj1 : j = 1 := Fin.ext (by omega)
  subst hi0 hj1
  exact (ENNReal.toReal_lt_toReal (err2P.apply_ne_top 1) (err2P.apply_ne_top 0)).1
    (by simp; norm_num)

/-- `err2Q` is strictly decreasing on $\mathrm{Fin}\,2$. -/
theorem strictAnti_err2Q : StrictAnti err2Q := fun i j hij ↦ by
  have hi0 : i = 0 := Fin.ext (by omega)
  have hj1 : j = 1 := Fin.ext (by omega)
  subst hi0 hj1
  exact (ENNReal.toReal_lt_toReal (err2Q.apply_ne_top 1) (err2Q.apply_ne_top 0)).1
    (by simp; norm_num)

/-- `err2P` is an isoentropy distribution in $\bar{\mathcal{P}}_2$. -/
theorem isIsoentropy_err2P : IsIsoentropy err2P :=
  (isIsoentropy_iff err2P).2 strictAnti_err2P.antitone

/-- `err2Q` is an isoentropy distribution in $\bar{\mathcal{P}}_2$. -/
theorem isIsoentropy_err2Q : IsIsoentropy err2Q :=
  (isIsoentropy_iff err2Q).2 strictAnti_err2Q.antitone

/-- Ordering `err2Q 0 ≤ err2P 0` on the leading masses of `err2P` and `err2Q`. -/
theorem err2Q_zero_le_err2P_zero : err2Q 0 ≤ err2P 0 := by
  simp only [err2Q_apply, err2P_apply, ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  norm_num

/-- Non-vacuity check for Theorem 2.5: on `(err2P, err2Q)` in
$\bar{\mathcal{P}}_2$, `optimalCoupling2x2` belongs to $\mathcal{O}(\mathrm{err2P},
\mathrm{err2Q})$ and attains the closed-form minimum joint entropy. -/
theorem witness_twoState_inhabited :
    optimalCoupling2x2 err2P err2Q err2Q_zero_le_err2P_zero ∈
      OrderPreservingCouplingSet err2P err2Q ∧
    sInf (InformationTheory.pmfShannonEntropyReal '' IsoentropyCouplingSet err2P err2Q) =
      -((err2Q 0).toReal * Real.log (err2Q 0).toReal +
        (1 - (err2P 0).toReal) * Real.log (1 - (err2P 0).toReal) +
        ((err2P 0).toReal - (err2Q 0).toReal) *
          Real.log ((err2P 0).toReal - (err2Q 0).toReal)) :=
  ⟨optimalCoupling2x2_mem_orderPreserving err2P err2Q err2Q_zero_le_err2P_zero,
    sInf_entropy_isoentropyCouplingSet_two_eq err2P err2Q
      isIsoentropy_err2P isIsoentropy_err2Q err2Q_zero_le_err2P_zero⟩

private def err2HatPFun (z : Fin 2 × Fin 2) : ℝ :=
  match z.1, z.2 with
  | 0, 0 => 0
  | 0, 1 => 1 / 4
  | 1, 0 => 2 / 3
  | 1, 1 => 1 / 12

private lemma err2HatPFun_nonneg (z : Fin 2 × Fin 2) : 0 ≤ err2HatPFun z := by
  rcases z with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> norm_num [err2HatPFun]

private lemma err2HatPFun_sum : ∑ z : Fin 2 × Fin 2, err2HatPFun z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  norm_num [err2HatPFun]

/-- Row-swapped optimal coupling `[[0, 1/4], [2/3, 1/12]]` for `(err2P, err2Q)`. -/
@[nolint defsWithUnderscore]
def err2HatP : PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype
    (fun z : Fin 2 × Fin 2 ↦
      ENNReal.ofReal
        (match z.1, z.2 with | 0, 0 => 0 | 0, 1 => 1 / 4 | 1, 0 => 2 / 3 | 1, 1 => 1 / 12))
    (by exact sum_ofReal_eq_one err2HatPFun err2HatPFun_nonneg err2HatPFun_sum)

/-- Pointwise evaluation of `err2HatP`. -/
@[simp]
theorem err2HatP_apply (i j : Fin 2) :
    err2HatP (i, j) =
      ENNReal.ofReal
        (match i, j with | 0, 0 => 0 | 0, 1 => 1 / 4 | 1, 0 => 2 / 3 | 1, 1 => 1 / 12) := by rfl

/-- `err2HatP` is row/column permutation-equivalent to
`optimalCoupling2x2 err2P err2Q err2Q_zero_le_err2P_zero`. -/
theorem err2HatP_matrixPermEquiv_opt :
    MatrixPermEquiv err2HatP
      (optimalCoupling2x2 err2P err2Q err2Q_zero_le_err2P_zero) := by
  refine (matrixPermEquiv_iff_exists_perm err2HatP _).2 ⟨Equiv.swap 0 1, 1, fun i j ↦ ?_⟩
  let opt := optimalCoupling2x2 err2P err2Q err2Q_zero_le_err2P_zero
  refine (ENNReal.toReal_eq_toReal_iff' (err2HatP.apply_ne_top (i, j))
    (opt.apply_ne_top (Equiv.swap 0 1 i, j))).1 ?_
  fin_cases i <;> fin_cases j <;> simp [opt]
  norm_num

/-- `err2HatP` belongs to $\mathcal{C}_e(\mathrm{err2P}, \mathrm{err2Q})$. -/
theorem err2HatP_mem_isoentropy :
    err2HatP ∈ IsoentropyCouplingSet err2P err2Q :=
  mem_isoentropyCouplingSet_of_matrixPermEquiv
    (optimalCoupling2x2_mem_isoentropy err2P err2Q err2Q_zero_le_err2P_zero)
    err2HatP_matrixPermEquiv_opt

/-- `err2HatP` attains the exact minimum joint Shannon entropy over
$\mathcal{C}_e(\mathrm{err2P}, \mathrm{err2Q})$. -/
theorem err2HatP_isMinOn :
    ∀ P ∈ IsoentropyCouplingSet err2P err2Q,
      InformationTheory.pmfShannonEntropyReal err2HatP ≤
        InformationTheory.pmfShannonEntropyReal P := by
  intro P hP
  rw [entropy_eq_of_matrixPermEquiv err2HatP_matrixPermEquiv_opt]
  exact entropy_optimalCoupling2x2_le err2P err2Q isIsoentropy_err2P isIsoentropy_err2Q
    err2Q_zero_le_err2P_zero hP

/-- `err2HatP` is not order-preserving because `err2HatP (1, 0) = 2/3 ≠ 0`. -/
theorem not_isOrderPreserving_err2HatP : ¬ IsOrderPreserving err2HatP := by
  intro hord
  have h10 := (isOrderPreserving_iff err2HatP).1 hord 1 0 (by decide)
  rw [err2HatP_apply] at h10
  exact ofReal_ne_zero_of_pos (by norm_num) h10

/-- Explicit refutation of the literal first sentence of Theorem 1.4 (`main.tex:237`):
it is false that every entropy minimizer $\hat{P} \in \mathcal{C}_e(\mathbf{p}, \mathbf{q})$
for $n \ge 2$ and $\mathbf{p}, \mathbf{q} \in \bar{\mathcal{P}}_n$ is itself order-preserving. -/
theorem not_forall_isMinOn_isoentropyCouplingSet_isOrderPreserving :
    ¬ ∀ (n : ℕ), 2 ≤ n → ∀ (p q : PMF (Fin n)), IsIsoentropy p → IsIsoentropy q →
      ∀ Phat ∈ IsoentropyCouplingSet p q,
        (∀ P ∈ IsoentropyCouplingSet p q,
          InformationTheory.pmfShannonEntropyReal Phat ≤
            InformationTheory.pmfShannonEntropyReal P) →
        IsOrderPreserving Phat := by
  intro h
  exact not_isOrderPreserving_err2HatP
    (h 2 le_rfl err2P err2Q isIsoentropy_err2P isIsoentropy_err2Q
      err2HatP err2HatP_mem_isoentropy err2HatP_isMinOn)

/-- Consistent with the repaired theorem, `err2HatP` is permutation-equivalent to an
order-preserving coupling in $\mathcal{O}(\mathrm{err2P}, \mathrm{err2Q})$. -/
theorem err2HatP_exists_orderPreserving_equiv :
    ∃ Q ∈ OrderPreservingCouplingSet err2P err2Q, MatrixPermEquiv err2HatP Q :=
  exists_orderPreserving_matrixPermEquiv_of_isMinOn (le_refl 2) err2P err2Q
    err2HatP_mem_isoentropy err2HatP_isMinOn

private def err2P3Fun (i : Fin 3) : ℝ :=
  match i with
  | 0 => 1 / 2
  | 1 => 1 / 4
  | 2 => 1 / 4

private lemma err2P3Fun_nonneg (i : Fin 3) : 0 ≤ err2P3Fun i := by
  fin_cases i <;> norm_num [err2P3Fun]

private lemma err2P3Fun_sum : ∑ i : Fin 3, err2P3Fun i = 1 := by
  rw [Fin.sum_univ_three]
  norm_num [err2P3Fun]

/-- Non-uniform isoentropy distribution $(1/2, 1/4, 1/4)$ on $\mathrm{Fin}\,3$. -/
@[nolint defsWithUnderscore]
def err2P3 : PMF (Fin 3) :=
  PMF.ofFintype
    (fun i : Fin 3 ↦ ENNReal.ofReal (match i with | 0 => 1 / 2 | 1 => 1 / 4 | 2 => 1 / 4))
    (by exact sum_ofReal_eq_one err2P3Fun err2P3Fun_nonneg err2P3Fun_sum)

/-- Pointwise evaluation of `err2P3`. -/
@[simp]
theorem err2P3_apply (i : Fin 3) :
    err2P3 i = ENNReal.ofReal (match i with | 0 => 1 / 2 | 1 => 1 / 4 | 2 => 1 / 4) := by rfl

/-- `err2P3` is an isoentropy distribution in $\bar{\mathcal{P}}_3$. -/
theorem isIsoentropy_err2P3 : IsIsoentropy err2P3 :=
  (isIsoentropy_iff err2P3).2 fun i j hij ↦
    (ENNReal.toReal_le_toReal (err2P3.apply_ne_top j) (err2P3.apply_ne_top i)).1
      (by fin_cases i <;> fin_cases j <;> simp_all <;> norm_num)

/-- Deterministic coupling `i ↦ (i, Equiv.swap 1 2 i)` of `(err2P3, err2P3)` with
non-zero `(2, 1)` entry `1/4`. -/
@[nolint defsWithUnderscore]
def err2HatP3 : PMF (Fin 3 × Fin 3) :=
  err2P3.map (fun i : Fin 3 ↦ (i, Equiv.swap 1 2 i))

private lemma err2HatP3_apply (i j : Fin 3) :
    err2HatP3 (i, j) = if j = Equiv.swap 1 2 i then err2P3 i else 0 := by
  rw [err2HatP3, PMF.map_apply, tsum_eq_single i]
  · simp
  · intro a ha
    have hne : (i, j) ≠ (a, Equiv.swap 1 2 a) := fun h ↦ ha (Prod.ext_iff.1 h).1.symm
    simp [hne]

/-- `err2HatP3` lies in the fixed-marginal coupling set
$\mathcal{C}(\mathrm{err2P3}, \mathrm{err2P3})$. -/
theorem err2HatP3_mem_couplingSet :
    err2HatP3 ∈ CouplingSet err2P3 err2P3 := by
  rw [mem_couplingSet_iff]
  refine ⟨?_, ?_⟩
  · rw [err2HatP3, PMF.map_comp, show Prod.fst ∘ (fun i : Fin 3 ↦ (i, Equiv.swap 1 2 i)) = id
      from rfl, PMF.map_id]
  · rw [err2HatP3, PMF.map_comp]
    ext j
    rw [PMF.map_apply, tsum_eq_single (Equiv.swap 1 2 j)]
    · simp only [Function.comp_apply, Equiv.swap_apply_self, ↓reduceIte]
      fin_cases j <;> rfl
    · intro a ha
      have hne : j ≠ Equiv.swap 1 2 a := fun h ↦ ha (by rw [h, Equiv.swap_apply_self])
      simp [hne]

private lemma cumDist_eq_of_eq {n : ℕ} {r p : PMF (Fin n)}
    (h : ∀ i : Fin n, cumDist r i = cumDist p i) : r = p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have htoReal : ∀ i : Fin (m + 1), (r i).toReal = (p i).toReal := fun i ↦ by
      induction i using Fin.induction with
      | zero =>
        have hz := h 0
        have hf : (Finset.univ.filter fun k : Fin (m + 1) ↦ k ≤ 0) = {0} := by
          ext k; simp
        rw [cumDist_def, cumDist_def, hf, Finset.sum_singleton, Finset.sum_singleton] at hz
        exact hz
      | succ k _ =>
        have hs := h k.succ
        have hc := h k.castSucc
        have hf : (Finset.univ.filter fun j : Fin (m + 1) ↦ j ≤ k.succ) =
            insert k.succ (Finset.univ.filter fun j : Fin (m + 1) ↦ j ≤ k.castSucc) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
          omega
        have hnot : k.succ ∉ Finset.univ.filter fun j : Fin (m + 1) ↦ j ≤ k.castSucc := by
          simp [Fin.le_def]
        simp only [cumDist_def, hf, Finset.sum_insert hnot] at hs hc
        linarith
    ext i
    exact (ENNReal.toReal_eq_toReal_iff' (r.apply_ne_top i) (p.apply_ne_top i)).1 (htoReal i)

private lemma meetDist_self {n : ℕ} (p : PMF (Fin n)) (hp : IsIsoentropy p) :
    meetDist p p hp hp = p :=
  cumDist_eq_of_eq fun i ↦ by simp

/-- `err2HatP3` attains the exact minimum joint Shannon entropy over
$\mathcal{C}_e(\mathrm{err2P3}, \mathrm{err2P3})$ (and hence over
$\mathcal{C}(\mathrm{err2P3}, \mathrm{err2P3})$). -/
theorem err2HatP3_isMinOn :
    ∀ P ∈ IsoentropyCouplingSet err2P3 err2P3,
      InformationTheory.pmfShannonEntropyReal err2HatP3 ≤
        InformationTheory.pmfShannonEntropyReal P := by
  intro P hP
  have hinj : Function.Injective (fun i : Fin 3 ↦ (i, Equiv.swap 1 2 i)) := fun a b h ↦
    (Prod.ext_iff.1 h).1
  have hent_eq : InformationTheory.pmfShannonEntropyReal err2HatP3 =
      InformationTheory.pmfShannonEntropyReal err2P3 :=
    pmfShannonEntropyReal_map_of_injective err2P3 hinj
  have hle := entropy_meetDist_le_of_mem_isoentropyCouplingSet
    isIsoentropy_err2P3 isIsoentropy_err2P3 hP
  rwa [meetDist_self err2P3 isIsoentropy_err2P3, ← hent_eq] at hle

/-- `err2HatP3` is not order-preserving because `err2HatP3 (2, 1) = 1/4 ≠ 0`. -/
theorem not_isOrderPreserving_err2HatP3 : ¬ IsOrderPreserving err2HatP3 := by
  intro hord
  have h21 := (isOrderPreserving_iff err2HatP3).1 hord 2 1 (by decide)
  rw [err2HatP3_apply] at h21
  simp only [Equiv.swap_apply_right, ↓reduceIte, err2P3_apply] at h21
  exact ofReal_ne_zero_of_pos (by norm_num) h21

end Theorem1MinimizerErratum

section QuotientInjectivityErratum

/-- Diagonal coupling `diag(1/2, 1/2)` of the uniform distribution on $\mathrm{Fin}\,2$. -/
@[nolint defsWithUnderscore]
def diagCoupling2 : PMF (Fin 2 × Fin 2) :=
  (PMF.uniformFintype (Fin 2)).map (fun i : Fin 2 ↦ (i, i))

/-- Anti-diagonal coupling `antiDiag(1/2, 1/2)` of the uniform distribution on
$\mathrm{Fin}\,2$. -/
@[nolint defsWithUnderscore]
def antiDiagCoupling2 : PMF (Fin 2 × Fin 2) :=
  (PMF.uniformFintype (Fin 2)).map (fun i : Fin 2 ↦ (i, Equiv.swap 0 1 i))

private lemma diagCoupling2_apply (i j : Fin 2) :
    diagCoupling2 (i, j) = if j = i then (PMF.uniformFintype (Fin 2)) i else 0 := by
  rw [diagCoupling2, PMF.map_apply, tsum_eq_single i]
  · simp
  · intro a ha
    have hne : (i, j) ≠ (a, a) := fun h ↦ ha (Prod.ext_iff.1 h).1.symm
    simp [hne]

private lemma antiDiagCoupling2_apply (i j : Fin 2) :
    antiDiagCoupling2 (i, j) =
      if j = Equiv.swap 0 1 i then (PMF.uniformFintype (Fin 2)) i else 0 := by
  rw [antiDiagCoupling2, PMF.map_apply, tsum_eq_single i]
  · simp
  · intro a ha
    have hne : (i, j) ≠ (a, Equiv.swap 0 1 a) := fun h ↦ ha (Prod.ext_iff.1 h).1.symm
    simp [hne]

/-- `diagCoupling2` lies in $\mathcal{C}(\mathbf{u}, \mathbf{u})$ for the uniform distribution
$\mathbf{u}$ on $\mathrm{Fin}\,2$. -/
theorem diagCoupling2_mem_couplingSet :
    diagCoupling2 ∈ CouplingSet (PMF.uniformFintype (Fin 2)) (PMF.uniformFintype (Fin 2)) := by
  rw [mem_couplingSet_iff, diagCoupling2, PMF.map_comp, PMF.map_comp]
  exact ⟨PMF.map_id _, PMF.map_id _⟩

/-- `antiDiagCoupling2` lies in $\mathcal{C}(\mathbf{u}, \mathbf{u})$ for the uniform
distribution $\mathbf{u}$ on $\mathrm{Fin}\,2$. -/
theorem antiDiagCoupling2_mem_couplingSet :
    antiDiagCoupling2 ∈
      CouplingSet (PMF.uniformFintype (Fin 2)) (PMF.uniformFintype (Fin 2)) := by
  rw [mem_couplingSet_iff, antiDiagCoupling2, PMF.map_comp, PMF.map_comp]
  refine ⟨PMF.map_id _, ?_⟩
  ext j
  rw [PMF.map_apply, tsum_eq_single (Equiv.swap 0 1 j)]
  · simp
  · intro a ha
    have hne : j ≠ Equiv.swap 0 1 a := fun h ↦ ha (by rw [h, Equiv.swap_apply_self])
    simp [hne]

/-- `diagCoupling2` and `antiDiagCoupling2` are distinct couplings in
$\mathcal{C}(\mathbf{u}, \mathbf{u})$. -/
theorem diagCoupling2_ne_antiDiagCoupling2 : diagCoupling2 ≠ antiDiagCoupling2 := by
  intro h
  have h00 := congrArg (fun P : PMF (Fin 2 × Fin 2) ↦ P (0, 0)) h
  rw [diagCoupling2_apply, antiDiagCoupling2_apply] at h00
  simp at h00

/-- `diagCoupling2` and `antiDiagCoupling2` are column-permutation equivalent. -/
theorem diagCoupling2_matrixPermEquiv_antiDiagCoupling2 :
    MatrixPermEquiv diagCoupling2 antiDiagCoupling2 := by
  refine (matrixPermEquiv_iff_exists_perm diagCoupling2 antiDiagCoupling2).2
    ⟨1, Equiv.swap 0 1, fun i j ↦ ?_⟩
  rw [diagCoupling2_apply, antiDiagCoupling2_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- For the uniform distribution $\mathbf{u}$ on $\mathrm{Fin}\,2$, the canonical map
`couplingToIsoentropyQuotient u u` is not injective. -/
theorem not_injective_couplingToIsoentropyQuotient_uniform_two :
    let u := PMF.uniformFintype (Fin 2)
    ¬ Function.Injective (couplingToIsoentropyQuotient u u) := by
  intro u hinj
  have hquot :
      couplingToIsoentropyQuotient u u ⟨diagCoupling2, diagCoupling2_mem_couplingSet⟩ =
        couplingToIsoentropyQuotient u u
          ⟨antiDiagCoupling2, antiDiagCoupling2_mem_couplingSet⟩ := by
    rw [couplingToIsoentropyQuotient_apply, couplingToIsoentropyQuotient_apply]
    exact Quotient.sound diagCoupling2_matrixPermEquiv_antiDiagCoupling2
  have heq := congrArg Subtype.val (hinj hquot)
  exact diagCoupling2_ne_antiDiagCoupling2 heq

/-- Explicit refutation of the general quotient isomorphism claim (`main.tex:219`):
`couplingToIsoentropyQuotient p q` is not bijective for all `n ≥ 2` and
`p, q : PMF (Fin n)`. -/
theorem not_forall_bijective_couplingToIsoentropyQuotient :
    ¬ ∀ (n : ℕ), 2 ≤ n → ∀ (p q : PMF (Fin n)),
      Function.Bijective (couplingToIsoentropyQuotient p q) := by
  intro h
  exact not_injective_couplingToIsoentropyQuotient_uniform_two
    (h 2 le_rfl (PMF.uniformFintype (Fin 2)) (PMF.uniformFintype (Fin 2))).1

end QuotientInjectivityErratum

end Papers.arxiv_2206_03676

end
