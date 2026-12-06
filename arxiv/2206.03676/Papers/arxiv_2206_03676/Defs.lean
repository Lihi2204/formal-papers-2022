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

public import PaperLib.InformationTheory.Entropy.Conditional
public import TauCeti.MeasureTheory.OptimalTransport.Finite.TransportMatrix
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.GroupTheory.Perm.Sign

/-!
# Section 1: Isoentropy Distributions, Couplings, and Matrix Entropy

Formalization of Section 1 and the matrix entropy definitions of Section 2 from
Ya-Jing Ma, Feng Wang, Xian-Yuan Wu, and Kai-Yuan Cai,
*Minimal Joint Entropy and Order-Preserving Couplings* (`arXiv:2206.03676v1`).

## Main declarations

- `cumDist`: cumulative distribution function $F_{\mathbf{p}}$ of $\mathbf{p} \in \mathcal{P}_n$.
- `permDist`, `DistEquiv`, `IsIsoentropy`, `isoentropyRep`, `isoentropyQuotientEquiv`:
  permutation action $\sigma \mathbf{p}$, isoentropy equivalence $\mathbf{p} \sim \mathbf{q}$,
  nonincreasing distributions $\bar{\mathcal{P}}_n$, and
  $\bar{\mathcal{P}}_n \simeq \mathcal{P}_n / {\sim}$.
- `CouplingSet`, `couplingSetEquivTransportMatrix`, `IsoentropyCouplingSet`,
  `IsIsoentropyRV`, `HasIsoentropyMarginalsRV`: couplings $\mathcal{C}(\mathbf{p}, \mathbf{q})$
  and isoentropy couplings $\mathcal{C}_e(\mathbf{p}, \mathbf{q})$.
- `swapMatrix`, `toRealMatrix`, `MatrixPermEquiv`, `couplingToIsoentropyQuotient`,
  `couplingEquivIsoentropyQuotientOfInjective`, `sInf_entropy_couplingSet_eq_isoentropyCouplingSet`:
  row/column swap matrices $E(k, l)$, matrix equivalence $P \sim Q$, quotient correspondence,
  and infimum entropy invariance.
- `IsOrderPreserving`, `OrderPreservingCouplingSet`: order-preserving couplings
  $\mathcal{O}(\mathbf{p}, \mathbf{q})$.
- `matrixNegEntropy`, `matrixEntropy`, `matrixNegEntropy_smul`, `shannonEntropy_bounds`,
  `jointEntropy_eq_add_sub_mutualInfo`, `jointEntropy_eq_add_iff_independent`:
  matrix entropy, scaling identity, and Shannon/joint entropy identities.

## Source correspondence

In `main.tex` (`arXiv:2206.03676v1`):
- Eqs. `(1.1)`-`(1.4)`: `shannonEntropy_bounds`, `shannonEntropy_eq_zero_iff`,
  `shannonEntropy_eq_log_iff`, `jointEntropy_eq_add_sub_mutualInfo`,
  `jointEntropy_le_add_of_coupling`, `jointEntropy_eq_add_iff_independent`.
- Cumulative distribution $F_{\mathbf{p}}$, Eq. `(1.5)`, $\sim$, and $\bar{\mathcal{P}}_n$:
  `cumDist`, `permDist`, `entropy_permDist`, `DistEquiv`, `IsIsoentropy`, `isoentropyRep`,
  `isoentropyQuotientEquiv`.
- Definition 1.1, $\mathcal{C}(\mathbf{p}, \mathbf{q})$, and
  $\mathcal{C}_e(\mathbf{p}, \mathbf{q})$: `CouplingSet`, `IsoentropyCouplingSet`,
  `IsIsoentropyRV`, `HasIsoentropyMarginalsRV`.
- Swap matrices $E(k, l)$, $P \sim Q$, and Eqs. `(1.6)`-`(1.6')`:
  `swapMatrix`, `MatrixPermEquiv`, `couplingToIsoentropyQuotient`,
  `couplingEquivIsoentropyQuotientOfInjective`, `sInf_entropy_couplingSet_eq_isoentropyCouplingSet`.
- Definition 1.2 and Eq. `(1.8)`: `IsOrderPreserving`,
  `isOrderPreserving_iff_prob_fst_le_snd`, `OrderPreservingCouplingSet`.
- Section 2, Eqs. `(2.1)`-`(2.2)`: `matrixNegEntropy`, `matrixEntropy`,
  `matrixEntropy_toRealMatrix`, `matrixNegEntropy_smul`.

## Formalization Notes

- In Definition 1.2 (`main.tex:225`), the printed inequality $1 \le j \le i \le n$ includes the
  diagonal $j = i$, whereas upper triangularity and the accompanying Eq. `(1.8)`
  ($\mathbb{P}(X \le Y) = 1$) require strict inequality $j < i$ below the diagonal.
- In the quotient isomorphism claim (`main.tex:219`), `couplingToIsoentropyQuotient` is always
  surjective (`couplingToIsoentropyQuotient_surjective`) and yields a bijection when $\mathbf{p}$
  and $\mathbf{q}$ have distinct entries (`couplingEquivIsoentropyQuotientOfInjective`), while
  general injectivity fails when marginal masses have ties (see `ErrataAndWitnesses.lean`). The
  infimum entropy equality (`sInf_entropy_couplingSet_eq_isoentropyCouplingSet`) holds
  unconditionally.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2206_03676

section CumulativeDistribution

/-- Cumulative distribution function $F_{\mathbf{p}}(i) = \sum_{k \le i} p_k$ of a discrete
distribution $\mathbf{p}$ on $\mathrm{Fin}\,n$. -/
@[nolint defsWithUnderscore]
def cumDist {n : ℕ} (p : PMF (Fin n)) (i : Fin n) : ℝ :=
  ∑ k : Fin n with k ≤ i, (p k).toReal

/-- Definitional unfolding of `cumDist`. -/
lemma cumDist_def {n : ℕ} (p : PMF (Fin n)) (i : Fin n) :
    cumDist p i = ∑ k : Fin n with k ≤ i, (p k).toReal := by rfl

/-- Cumulative distribution values are nonnegative. -/
theorem cumDist_nonneg {n : ℕ} (p : PMF (Fin n)) (i : Fin n) : 0 ≤ cumDist p i :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Cumulative distribution values are at most `1`. -/
theorem cumDist_le_one {n : ℕ} (p : PMF (Fin n)) (i : Fin n) : cumDist p i ≤ 1 := by
  rw [cumDist_def, ← p.sum_toReal_eq_one]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg

/-- Cumulative distribution functions are monotone nondecreasing. -/
theorem cumDist_mono {n : ℕ} (p : PMF (Fin n)) : Monotone (cumDist p) := by
  intro i j hij
  rw [cumDist_def, cumDist_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun _ _ _ ↦ ENNReal.toReal_nonneg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact hk.trans hij

/-- At the top index of a nonempty finite alphabet, the cumulative distribution equals `1`. -/
@[simp]
theorem cumDist_last {n : ℕ} [NeZero n] (p : PMF (Fin n)) :
    cumDist p ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ = 1 := by
  rw [cumDist_def]
  have huniv : (Finset.univ.filter fun k : Fin n ↦
      k ≤ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩) = Finset.univ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
    omega
  rw [huniv, p.sum_toReal_eq_one]

/-- At `Fin.last n` on `Fin (n + 1)`, the cumulative distribution equals `1`. -/
@[simp]
theorem cumDist_fin_last {n : ℕ} (p : PMF (Fin (n + 1))) :
    cumDist p (Fin.last n) = 1 :=
  cumDist_last p

end CumulativeDistribution

section IsoentropyDistributions

/-- Permutation action $(\sigma \mathbf{p})_i = p_{\sigma(i)}$ on discrete distributions
$\mathbf{p}$ over $\mathrm{Fin}\,n$, realized as pushforward along $\sigma^{-1}$. -/
@[nolint defsWithUnderscore]
def permDist {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : PMF (Fin n)) : PMF (Fin n) :=
  p.map σ.symm

/-- Definitional unfolding of `permDist`. -/
lemma permDist_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : PMF (Fin n)) :
    permDist σ p = p.map σ.symm := by rfl

/-- Pointwise evaluation of `permDist σ p` at `i` is `p (σ i)`. -/
@[simp, grind =]
theorem permDist_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : PMF (Fin n)) (i : Fin n) :
    permDist σ p i = p (σ i) := by
  rw [permDist_def, PMF.map_apply, tsum_eq_single (σ i)]
  · simp
  · intro j hj
    have hne : i ≠ σ.symm j := fun h ↦ hj (by rw [h, Equiv.apply_symm_apply])
    simp [hne]

/-- The identity permutation acts trivially on discrete distributions. -/
@[simp]
theorem permDist_one {n : ℕ} (p : PMF (Fin n)) : permDist 1 p = p := by
  ext i
  simp

/-- Composition law for the right permutation action on discrete distributions:
`permDist (σ * τ) p = permDist τ (permDist σ p)`. -/
theorem permDist_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (p : PMF (Fin n)) :
    permDist (σ * τ) p = permDist τ (permDist σ p) := by
  ext i
  simp

/-- Left inverse cancellation for `permDist`. -/
@[simp]
theorem permDist_inv_permDist {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : PMF (Fin n)) :
    permDist σ⁻¹ (permDist σ p) = p := by
  ext i
  simp

/-- Right inverse cancellation for `permDist`. -/
@[simp]
theorem permDist_permDist_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : PMF (Fin n)) :
    permDist σ (permDist σ⁻¹ p) = p := by
  ext i
  simp

/-- Discrete Shannon entropy is invariant under permuting probabilities. -/
theorem entropy_permDist {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : PMF (Fin n)) :
    InformationTheory.pmfShannonEntropyReal (permDist σ p) =
      InformationTheory.pmfShannonEntropyReal p :=
  pmfShannonEntropyReal_map_of_injective p σ.symm.injective

/-- Two discrete distributions on $\mathrm{Fin}\,n$ are equivalent ($\mathbf{p} \sim \mathbf{q}$)
if one is obtained from the other by permuting coordinates. -/
@[nolint defsWithUnderscore]
def DistEquiv {n : ℕ} (p q : PMF (Fin n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), q = permDist σ p

/-- Definitional unfolding of `DistEquiv`. -/
lemma distEquiv_def {n : ℕ} (p q : PMF (Fin n)) :
    DistEquiv p q ↔ ∃ σ : Equiv.Perm (Fin n), q = permDist σ p := Iff.rfl

/-- Characterization of `DistEquiv` by existence of a permutation relating the two PMFs. -/
@[simp, grind =]
theorem distEquiv_iff {n : ℕ} (p q : PMF (Fin n)) :
    DistEquiv p q ↔ ∃ σ : Equiv.Perm (Fin n), q = permDist σ p := Iff.rfl

/-- `DistEquiv` is an equivalence relation on `PMF (Fin n)`. -/
theorem distEquiv_equivalence {n : ℕ} : Equivalence (DistEquiv (n := n)) where
  refl p := ⟨1, (permDist_one p).symm⟩
  symm := fun ⟨σ, hσ⟩ ↦ ⟨σ⁻¹, by rw [hσ, permDist_inv_permDist]⟩
  trans := fun ⟨σ, hσ⟩ ⟨τ, hτ⟩ ↦ ⟨σ * τ, by rw [hτ, hσ, permDist_mul]⟩

/-- Equivalent distributions have equal Shannon entropy. -/
theorem entropy_eq_of_distEquiv {n : ℕ} {p q : PMF (Fin n)} (hpq : DistEquiv p q) :
    InformationTheory.pmfShannonEntropyReal p = InformationTheory.pmfShannonEntropyReal q := by
  obtain ⟨σ, rfl⟩ := hpq
  exact (entropy_permDist σ p).symm

/-- A discrete distribution on $\mathrm{Fin}\,n$ is isoentropy
($\mathbf{p} \in \bar{\mathcal{P}}_n$) if its masses are nonincreasing:
$p_0 \ge p_1 \ge \cdots \ge p_{n-1}$. -/
@[nolint defsWithUnderscore]
def IsIsoentropy {n : ℕ} (p : PMF (Fin n)) : Prop :=
  Antitone p

/-- Definitional unfolding of `IsIsoentropy`. -/
lemma isIsoentropy_def {n : ℕ} (p : PMF (Fin n)) :
    IsIsoentropy p ↔ Antitone p := Iff.rfl

/-- Characterization of `IsIsoentropy` as antitonicity of the PMF. -/
@[simp, grind =]
theorem isIsoentropy_iff {n : ℕ} (p : PMF (Fin n)) :
    IsIsoentropy p ↔ Antitone p := Iff.rfl

/-- A distribution is isoentropy if and only if its real-valued masses are nonincreasing. -/
theorem isIsoentropy_iff_toReal {n : ℕ} (p : PMF (Fin n)) :
    IsIsoentropy p ↔ Antitone fun i ↦ (p i).toReal := by
  refine ⟨fun hp i j hij ↦ ENNReal.toReal_mono (p.apply_ne_top i) (hp hij), fun hp i j hij ↦ ?_⟩
  exact (ENNReal.toReal_le_toReal (p.apply_ne_top j) (p.apply_ne_top i)).1 (hp hij)

/-- Canonical isoentropy representative $\bar{\mathbf{p}} \in \bar{\mathcal{P}}_n$ obtained by
sorting the masses of $\mathbf{p}$ in nonincreasing order. -/
@[nolint defsWithUnderscore]
def isoentropyRep {n : ℕ} (p : PMF (Fin n)) : PMF (Fin n) :=
  permDist (Tuple.sortDesc (p : Fin n → ℝ≥0∞)) p

/-- Definitional unfolding of `isoentropyRep`. -/
lemma isoentropyRep_def {n : ℕ} (p : PMF (Fin n)) :
    isoentropyRep p = permDist (Tuple.sortDesc (p : Fin n → ℝ≥0∞)) p := by rfl

/-- The canonical representative `isoentropyRep p` is isoentropy. -/
theorem isIsoentropy_isoentropyRep {n : ℕ} (p : PMF (Fin n)) :
    IsIsoentropy (isoentropyRep p) := by
  rw [isIsoentropy_iff]
  intro i j hij
  simp only [isoentropyRep_def, permDist_apply]
  exact Tuple.antitone_sortDesc (p : Fin n → ℝ≥0∞) hij

/-- Every distribution is equivalent to its canonical isoentropy representative. -/
theorem distEquiv_isoentropyRep {n : ℕ} (p : PMF (Fin n)) :
    DistEquiv p (isoentropyRep p) :=
  ⟨Tuple.sortDesc (p : Fin n → ℝ≥0∞), rfl⟩

/-- Two isoentropy distributions that are permutation-equivalent must be equal. -/
theorem eq_of_isIsoentropy_of_distEquiv {n : ℕ} {p q : PMF (Fin n)}
    (hp : IsIsoentropy p) (hq : IsIsoentropy q) (hpq : DistEquiv p q) : p = q := by
  obtain ⟨σ, rfl⟩ := hpq
  have h1 : Antitone ((p : Fin n → ℝ≥0∞) ∘ (1 : Equiv.Perm (Fin n))) := hp
  have h2 : Antitone ((p : Fin n → ℝ≥0∞) ∘ σ) := fun i j hij ↦ by
    simpa [permDist_apply] using hq hij
  have hfun := Tuple.unique_antitone h1 h2
  ext i
  exact ((permDist_apply σ p i).trans (congrFun hfun i).symm).symm

/-- Equivalent distributions share the same canonical isoentropy representative. -/
theorem isoentropyRep_eq_of_distEquiv {n : ℕ} {p q : PMF (Fin n)} (hpq : DistEquiv p q) :
    isoentropyRep p = isoentropyRep q := by
  refine eq_of_isIsoentropy_of_distEquiv (isIsoentropy_isoentropyRep p)
    (isIsoentropy_isoentropyRep q) ?_
  exact distEquiv_equivalence.trans (distEquiv_equivalence.symm (distEquiv_isoentropyRep p))
    (distEquiv_equivalence.trans hpq (distEquiv_isoentropyRep q))

/-- `isoentropyRep p = p` if and only if `p` is already isoentropy. -/
@[simp]
theorem isoentropyRep_eq_self_iff {n : ℕ} {p : PMF (Fin n)} :
    isoentropyRep p = p ↔ IsIsoentropy p :=
  ⟨fun h ↦ h ▸ isIsoentropy_isoentropyRep p, fun hp ↦
    eq_of_isIsoentropy_of_distEquiv (isIsoentropy_isoentropyRep p) hp
      (distEquiv_equivalence.symm (distEquiv_isoentropyRep p))⟩

/-- Canonical bijection $\bar{\mathcal{P}}_n \simeq \mathcal{P}_n / {\sim}$ between isoentropy
distributions and permutation equivalence classes of distributions on $\mathrm{Fin}\,n$. -/
@[nolint defsWithUnderscore]
def isoentropyQuotientEquiv (n : ℕ) :
    {p : PMF (Fin n) // IsIsoentropy p} ≃ Quotient ⟨DistEquiv (n := n), distEquiv_equivalence⟩ where
  toFun p := Quotient.mk _ p.1
  invFun := Quotient.lift (fun p ↦ ⟨isoentropyRep p, isIsoentropy_isoentropyRep p⟩)
    fun _ _ hpq ↦ Subtype.ext (isoentropyRep_eq_of_distEquiv hpq)
  left_inv p := Subtype.ext (isoentropyRep_eq_self_iff.2 p.2)
  right_inv q := Quotient.inductionOn q fun p ↦
    Quotient.sound (distEquiv_equivalence.symm (distEquiv_isoentropyRep p))

/-- Forward evaluation of `isoentropyQuotientEquiv`. -/
@[simp]
theorem isoentropyQuotientEquiv_apply (n : ℕ) (p : {p : PMF (Fin n) // IsIsoentropy p}) :
    isoentropyQuotientEquiv n p = Quotient.mk _ p.1 := by rfl

/-- Inverse evaluation of `isoentropyQuotientEquiv` on a quotient class. -/
@[simp]
theorem isoentropyQuotientEquiv_symm_mk (n : ℕ) (p : PMF (Fin n)) :
    (isoentropyQuotientEquiv n).symm (Quotient.mk _ p) =
      ⟨isoentropyRep p, isIsoentropy_isoentropyRep p⟩ := by rfl

/-- Underlying distribution of the inverse of `isoentropyQuotientEquiv` on a quotient class. -/
theorem coe_isoentropyQuotientEquiv_symm_mk (n : ℕ) (p : PMF (Fin n)) :
    ((isoentropyQuotientEquiv n).symm (Quotient.mk _ p) : PMF (Fin n)) = isoentropyRep p := by rfl

end IsoentropyDistributions

section Couplings

/-- Set $\mathcal{C}(\mathbf{p}, \mathbf{q})$ of joint distributions on
$\mathrm{Fin}\,n \times \mathrm{Fin}\,n$ with first marginal $\mathbf{p}$ and second marginal
$\mathbf{q}$. -/
@[nolint defsWithUnderscore]
def CouplingSet {n : ℕ} (p q : PMF (Fin n)) : Set (PMF (Fin n × Fin n)) :=
  {P | P.map Prod.fst = p ∧ P.map Prod.snd = q}

/-- Membership characterization for `CouplingSet`. -/
@[simp, grind =]
theorem mem_couplingSet_iff {n : ℕ} (p q : PMF (Fin n)) (P : PMF (Fin n × Fin n)) :
    P ∈ CouplingSet p q ↔ P.map Prod.fst = p ∧ P.map Prod.snd = q := Iff.rfl

/-- Equivalence between `CouplingSet p q` and `TauCeti.TransportMatrix p q`. -/
@[nolint defsWithUnderscore]
def couplingSetEquivTransportMatrix {n : ℕ} (p q : PMF (Fin n)) :
    CouplingSet p q ≃ TauCeti.TransportMatrix p q :=
  TauCeti.transportMatrixEquiv p q

/-- Pointwise entry of `couplingSetEquivTransportMatrix`. -/
@[simp]
theorem couplingSetEquivTransportMatrix_apply {n : ℕ} (p q : PMF (Fin n))
    (P : CouplingSet p q) (i j : Fin n) :
    couplingSetEquivTransportMatrix p q P i j = P.1 (i, j) :=
  TauCeti.transportMatrixEquiv_apply p q P i j

/-- Pointwise entry of `(couplingSetEquivTransportMatrix p q).symm`. -/
@[simp]
theorem couplingSetEquivTransportMatrix_symm_apply {n : ℕ} (p q : PMF (Fin n))
    (A : TauCeti.TransportMatrix p q) (z : Fin n × Fin n) :
    ((couplingSetEquivTransportMatrix p q).symm A).1 z = A z.1 z.2 :=
  TauCeti.transportMatrixEquiv_symm_apply p q A z

/-- Set $\mathcal{C}_e(\mathbf{p}, \mathbf{q})$ of isoentropy couplings on
$\mathrm{Fin}\,n \times \mathrm{Fin}\,n$, whose marginals are permutations of $\mathbf{p}$ and
$\mathbf{q}$. -/
@[nolint defsWithUnderscore]
def IsoentropyCouplingSet {n : ℕ} (p q : PMF (Fin n)) : Set (PMF (Fin n × Fin n)) :=
  {P | ∃ σ σ' : Equiv.Perm (Fin n),
    P.map Prod.fst = permDist σ p ∧ P.map Prod.snd = permDist σ' q}

/-- Membership characterization for `IsoentropyCouplingSet`. -/
@[simp, grind =]
theorem mem_isoentropyCouplingSet_iff {n : ℕ} (p q : PMF (Fin n)) (P : PMF (Fin n × Fin n)) :
    P ∈ IsoentropyCouplingSet p q ↔ ∃ σ σ' : Equiv.Perm (Fin n),
      P.map Prod.fst = permDist σ p ∧ P.map Prod.snd = permDist σ' q := Iff.rfl

/-- Membership in `IsoentropyCouplingSet p q` in terms of `DistEquiv` of the marginals. -/
theorem mem_isoentropyCouplingSet_iff_distEquiv {n : ℕ} (p q : PMF (Fin n))
    (P : PMF (Fin n × Fin n)) :
    P ∈ IsoentropyCouplingSet p q ↔
      DistEquiv p (P.map Prod.fst) ∧ DistEquiv q (P.map Prod.snd) := by
  simp only [mem_isoentropyCouplingSet_iff, distEquiv_iff]
  aesop

/-- Every coupling in $\mathcal{C}(\mathbf{p}, \mathbf{q})$ belongs to
$\mathcal{C}_e(\mathbf{p}, \mathbf{q})$. -/
theorem couplingSet_subset_isoentropyCouplingSet {n : ℕ} (p q : PMF (Fin n)) :
    CouplingSet p q ⊆ IsoentropyCouplingSet p q := fun P ⟨h1, h2⟩ ↦
  ⟨1, 1, by simpa using h1, by simpa using h2⟩

/-- The independent product distribution `PMF.prod p q` lies in `CouplingSet p q`. -/
theorem prod_mem_couplingSet {n : ℕ} (p q : PMF (Fin n)) :
    PMF.prod p q ∈ CouplingSet p q := by
  rw [mem_couplingSet_iff, PMF.map_fst_eq_iff_fintype, PMF.map_snd_eq_iff_fintype]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [PMF.prod_apply, ← Finset.mul_sum]
    simpa only [tsum_fintype, mul_one] using congrArg (p i * ·) q.tsum_coe
  · simp only [PMF.prod_apply, ← Finset.sum_mul]
    simpa only [tsum_fintype, one_mul] using congrArg (· * q j) p.tsum_coe

/-- The isoentropy coupling set $\mathcal{C}_e(\mathbf{p}, \mathbf{q})$ is nonempty. -/
theorem isoentropyCouplingSet_nonempty {n : ℕ} (p q : PMF (Fin n)) :
    (IsoentropyCouplingSet p q).Nonempty :=
  ⟨PMF.prod p q, couplingSet_subset_isoentropyCouplingSet p q (prod_mem_couplingSet p q)⟩

/-- `IsoentropyCouplingSet` depends only on the equivalence classes of its marginals. -/
theorem isoentropyCouplingSet_eq_of_distEquiv {n : ℕ} {p q p' q' : PMF (Fin n)}
    (hp : DistEquiv p p') (hq : DistEquiv q q') :
    IsoentropyCouplingSet p q = IsoentropyCouplingSet p' q' := by
  ext P
  rw [mem_isoentropyCouplingSet_iff_distEquiv, mem_isoentropyCouplingSet_iff_distEquiv]
  exact and_congr
    ⟨fun h ↦ distEquiv_equivalence.trans (distEquiv_equivalence.symm hp) h,
      fun h ↦ distEquiv_equivalence.trans hp h⟩
    ⟨fun h ↦ distEquiv_equivalence.trans (distEquiv_equivalence.symm hq) h,
      fun h ↦ distEquiv_equivalence.trans hq h⟩

/-- `IsoentropyCouplingSet` is invariant under permuting the marginal distributions. -/
theorem mem_isoentropyCouplingSet_permDist {n : ℕ} (σ σ' : Equiv.Perm (Fin n))
    (p q : PMF (Fin n)) (P : PMF (Fin n × Fin n)) :
    P ∈ IsoentropyCouplingSet (permDist σ p) (permDist σ' q) ↔
      P ∈ IsoentropyCouplingSet p q := by
  have h := isoentropyCouplingSet_eq_of_distEquiv (p := permDist σ p) (q := permDist σ' q)
    (p' := p) (q' := q) ⟨σ⁻¹, by simp⟩ ⟨σ'⁻¹, by simp⟩
  rw [h]

/-- A random variable $X : \Omega \to \mathrm{Fin}\,n$ is distributed according to the
isoentropy distribution $\mathbf{p}$ if its pushforward law equals $(\sigma \mathbf{p})$ for
some permutation $\sigma$. -/
@[nolint defsWithUnderscore]
def IsIsoentropyRV {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Ω → Fin n) (μ : Measure Ω) (p : PMF (Fin n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), μ.map X = (permDist σ p).toMeasure

/-- Definitional unfolding of `IsIsoentropyRV`. -/
lemma isIsoentropyRV_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Ω → Fin n) (μ : Measure Ω) (p : PMF (Fin n)) :
    IsIsoentropyRV X μ p ↔ ∃ σ : Equiv.Perm (Fin n), μ.map X = (permDist σ p).toMeasure := Iff.rfl

/-- A pair of random variables $(X, Y)$ has isoentropy marginals $\mathbf{p}, \mathbf{q}$ if
there exist permutations $\sigma, \sigma'$ such that $X_\# \mu = \sigma \mathbf{p}$ and
$Y_\# \mu = \sigma' \mathbf{q}$. -/
@[nolint defsWithUnderscore]
def HasIsoentropyMarginalsRV {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X Y : Ω → Fin n) (μ : Measure Ω) (p q : PMF (Fin n)) : Prop :=
  ∃ σ σ' : Equiv.Perm (Fin n),
    μ.map X = (permDist σ p).toMeasure ∧ μ.map Y = (permDist σ' q).toMeasure

/-- Definitional unfolding of `HasIsoentropyMarginalsRV`. -/
lemma hasIsoentropyMarginalsRV_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X Y : Ω → Fin n) (μ : Measure Ω) (p q : PMF (Fin n)) :
    HasIsoentropyMarginalsRV X Y μ p q ↔ ∃ σ σ' : Equiv.Perm (Fin n),
      μ.map X = (permDist σ p).toMeasure ∧ μ.map Y = (permDist σ' q).toMeasure := Iff.rfl

/-- `HasIsoentropyMarginalsRV` splits into the conjunction of `IsIsoentropyRV` on each
component. -/
theorem hasIsoentropyMarginalsRV_iff_isIsoentropyRV {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X Y : Ω → Fin n) (μ : Measure Ω) (p q : PMF (Fin n)) :
    HasIsoentropyMarginalsRV X Y μ p q ↔ IsIsoentropyRV X μ p ∧ IsIsoentropyRV Y μ q := by
  simp only [hasIsoentropyMarginalsRV_def, isIsoentropyRV_def]
  aesop

/-- Bridge between membership in $\mathcal{C}_e(\mathbf{p}, \mathbf{q})$ and having isoentropy
marginals under the canonical coordinate projections on `P.toMeasure`. -/
theorem mem_isoentropyCouplingSet_iff_hasIsoentropyMarginalsRV {n : ℕ}
    (p q : PMF (Fin n)) (P : PMF (Fin n × Fin n)) :
    P ∈ IsoentropyCouplingSet p q ↔
      HasIsoentropyMarginalsRV Prod.fst Prod.snd P.toMeasure p q := by
  rw [mem_isoentropyCouplingSet_iff, hasIsoentropyMarginalsRV_def]
  refine exists₂_congr fun σ σ' ↦ ?_
  rw [PMF.toMeasure_map Prod.fst P measurable_fst, PMF.toMeasure_map Prod.snd P measurable_snd,
    PMF.toMeasure_inj, PMF.toMeasure_inj]

/-- Bridge between membership in $\mathcal{C}_e(\mathbf{p}, \mathbf{q})$ and having isoentropy
marginals for any random vector $(X, Y)$ distributed according to `P`. -/
theorem mem_isoentropyCouplingSet_iff_hasIsoentropyMarginalsRV_of_map {Ω : Type*}
    [MeasurableSpace Ω] {n : ℕ} {X Y : Ω → Fin n} {μ : Measure Ω}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    {p q : PMF (Fin n)} {P : PMF (Fin n × Fin n)}
    (hP : μ.map (fun ω ↦ (X ω, Y ω)) = P.toMeasure) :
    P ∈ IsoentropyCouplingSet p q ↔ HasIsoentropyMarginalsRV X Y μ p q := by
  have hfst : μ.map X = P.toMeasure.map Prod.fst := by
    rw [← Measure.fst_map_prodMk₀ hX hY, hP, Measure.fst]
  have hsnd : μ.map Y = P.toMeasure.map Prod.snd := by
    rw [← Measure.snd_map_prodMk₀ hX hY, hP, Measure.snd]
  rw [mem_isoentropyCouplingSet_iff_hasIsoentropyMarginalsRV, hasIsoentropyMarginalsRV_def,
    hasIsoentropyMarginalsRV_def, hfst, hsnd]

end Couplings

section SwapMatricesAndEquivalence

/-- Elementary transposition matrix $E(k, l)$ exchanging indices $k$ and $l$. -/
@[nolint defsWithUnderscore]
def swapMatrix {n : ℕ} (k l : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  (Equiv.swap k l).permMatrix ℝ

/-- Definitional unfolding of `swapMatrix`. -/
lemma swapMatrix_def {n : ℕ} (k l : Fin n) :
    swapMatrix k l = (Equiv.swap k l).permMatrix ℝ := by rfl

/-- Entrywise evaluation of `swapMatrix k l`. -/
@[simp]
theorem swapMatrix_apply {n : ℕ} (k l i j : Fin n) :
    swapMatrix k l i j = if j = Equiv.swap k l i then 1 else 0 := by
  rw [swapMatrix_def, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  simp [eq_comm]

/-- Explicit piecewise formula for the entries of $E(k, l)$: $e_{i,i} = 1$ for $i \ne k, l$,
$e_{k,l} = e_{l,k} = 1$, and $0$ otherwise. -/
theorem swapMatrix_eq_ite {n : ℕ} (k l i j : Fin n) :
    swapMatrix k l i j =
      if (i = k ∧ j = l) ∨ (i = l ∧ j = k) ∨ (i ≠ k ∧ i ≠ l ∧ i = j) then 1 else 0 := by
  rw [swapMatrix_apply]
  refine if_congr ?_ rfl rfl
  rcases eq_or_ne i k with rfl | hik
  · simp [Equiv.swap_apply_left]; aesop
  · rcases eq_or_ne i l with rfl | hil
    · simp [Equiv.swap_apply_right, hik]
    · simp [Equiv.swap_apply_of_ne_of_ne hik hil, hik, hil, eq_comm]

/-- Left multiplication by `swapMatrix k l` swaps rows `k` and `l`. -/
@[simp]
theorem swapMatrix_mul_apply {n : ℕ} (k l : Fin n) (M : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    (swapMatrix k l * M) i j = M (Equiv.swap k l i) j := by
  rw [swapMatrix_def, Equiv.Perm.permMatrix, PEquiv.toMatrix_mul_apply]
  simp

/-- Right multiplication by `swapMatrix k l` swaps columns `k` and `l`. -/
@[simp]
theorem mul_swapMatrix_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (k l : Fin n)
    (i j : Fin n) :
    (M * swapMatrix k l) i j = M i (Equiv.swap k l j) := by
  rw [swapMatrix_def, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_apply, ← Equiv.toPEquiv_symm]
  simp

/-- Real-valued probability matrix $P = (p_{i,j})_{n \times n}$ associated with a joint PMF on
$\mathrm{Fin}\,n \times \mathrm{Fin}\,n$. -/
@[expose, nolint defsWithUnderscore]
def toRealMatrix {n : ℕ} (P : PMF (Fin n × Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (P (i, j)).toReal

/-- Definitional unfolding of `toRealMatrix`. -/
lemma toRealMatrix_def {n : ℕ} (P : PMF (Fin n × Fin n)) :
    toRealMatrix P = Matrix.of fun i j ↦ (P (i, j)).toReal := by rfl

/-- Entrywise evaluation of `toRealMatrix`. -/
@[simp, grind =]
theorem toRealMatrix_apply {n : ℕ} (P : PMF (Fin n × Fin n)) (i j : Fin n) :
    toRealMatrix P i j = (P (i, j)).toReal := by rfl

/-- Every entry of `toRealMatrix P` is nonnegative. -/
theorem toRealMatrix_nonneg {n : ℕ} (P : PMF (Fin n × Fin n)) (i j : Fin n) :
    0 ≤ toRealMatrix P i j :=
  ENNReal.toReal_nonneg

/-- The entries of `toRealMatrix P` sum to `1`. -/
theorem toRealMatrix_sum {n : ℕ} (P : PMF (Fin n × Fin n)) :
    ∑ i : Fin n, ∑ j : Fin n, toRealMatrix P i j = 1 := by
  simp_rw [toRealMatrix_apply]
  rw [← Fintype.sum_prod_type (fun z : Fin n × Fin n ↦ (P z).toReal), P.sum_toReal_eq_one]

/-- Row/column swap equivalence $P \sim Q$ on joint distributions on
$\mathrm{Fin}\,n \times \mathrm{Fin}\,n$, defined via nonempty products of elementary swap
matrices. -/
@[nolint defsWithUnderscore]
def MatrixPermEquiv {n : ℕ} (P Q : PMF (Fin n × Fin n)) : Prop :=
  ∃ (L₁ L₂ : List (Fin n × Fin n)), L₁ ≠ [] ∧ L₂ ≠ [] ∧
    toRealMatrix P =
      (L₁.map fun x ↦ swapMatrix x.1 x.2).prod * toRealMatrix Q *
        (L₂.map fun x ↦ swapMatrix x.1 x.2).prod

/-- Definitional unfolding of `MatrixPermEquiv`. -/
lemma matrixPermEquiv_def {n : ℕ} (P Q : PMF (Fin n × Fin n)) :
    MatrixPermEquiv P Q ↔ ∃ (L₁ L₂ : List (Fin n × Fin n)), L₁ ≠ [] ∧ L₂ ≠ [] ∧
      toRealMatrix P =
        (L₁.map fun x ↦ swapMatrix x.1 x.2).prod * toRealMatrix Q *
          (L₂.map fun x ↦ swapMatrix x.1 x.2).prod := Iff.rfl

private def permOfSwapList {n : ℕ} : List (Fin n × Fin n) → Equiv.Perm (Fin n)
  | [] => 1
  | (k, l) :: t => permOfSwapList t * Equiv.swap k l

private lemma prod_swapMatrix_eq_permMatrix {n : ℕ} (L : List (Fin n × Fin n)) :
    (L.map fun x ↦ swapMatrix x.1 x.2).prod = (permOfSwapList L).permMatrix ℝ := by
  induction L with
  | nil => simp [permOfSwapList]
  | cons x t ih =>
    rcases x with ⟨k, l⟩
    rw [List.map_cons, List.prod_cons, ih, permOfSwapList, Matrix.permMatrix_mul, swapMatrix_def]

private lemma exists_nonempty_swapList_of_pos {n : ℕ} (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) :
    ∃ L : List (Fin n × Fin n), L ≠ [] ∧
      (L.map fun x ↦ swapMatrix x.1 x.2).prod = σ.permMatrix ℝ := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one =>
    let k₀ : Fin n := ⟨0, hn⟩
    refine ⟨[(k₀, k₀)], List.cons_ne_nil _ _, ?_⟩
    simp [swapMatrix_def]
  | mul_swap τ k l _ ih =>
    obtain ⟨L, hL, hprod⟩ := ih
    refine ⟨(k, l) :: L, List.cons_ne_nil _ _, ?_⟩
    rw [List.map_cons, List.prod_cons, hprod, Matrix.permMatrix_mul, swapMatrix_def]

private lemma permMatrix_mul_toRealMatrix_mul_permMatrix {n : ℕ}
    (σ τ : Equiv.Perm (Fin n)) (Q : PMF (Fin n × Fin n)) (i j : Fin n) :
    (σ.permMatrix ℝ * toRealMatrix Q * τ.permMatrix ℝ) i j =
      toRealMatrix Q (σ i) (τ.symm j) := by
  rw [PEquiv.mul_toMatrix_apply, ← Equiv.toPEquiv_symm, Equiv.toPEquiv_apply]
  dsimp only
  rw [PEquiv.toMatrix_mul_apply, Equiv.toPEquiv_apply]

/-- `MatrixPermEquiv P Q` holds if and only if `P` and `Q` are related by permuting rows and
columns via permutations $\sigma, \tau \in S_n$. -/
theorem matrixPermEquiv_iff_exists_perm {n : ℕ} (P Q : PMF (Fin n × Fin n)) :
    MatrixPermEquiv P Q ↔
      ∃ σ τ : Equiv.Perm (Fin n), ∀ i j, P (i, j) = Q (σ i, τ j) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨⟨i, _⟩, _⟩ := P.support_nonempty
    exact i.elim0
  · constructor
    · rintro ⟨L₁, L₂, _, _, hEq⟩
      refine ⟨permOfSwapList L₁, (permOfSwapList L₂).symm, fun i j ↦ ?_⟩
      have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hEq
      rw [prod_swapMatrix_eq_permMatrix L₁, prod_swapMatrix_eq_permMatrix L₂,
        permMatrix_mul_toRealMatrix_mul_permMatrix, toRealMatrix_apply, toRealMatrix_apply] at hij
      exact (ENNReal.toReal_eq_toReal_iff' (P.apply_ne_top (i, j))
        (Q.apply_ne_top (permOfSwapList L₁ i, (permOfSwapList L₂).symm j))).1 hij
    · rintro ⟨σ, τ, hPQ⟩
      obtain ⟨L₁, hL₁, hprod₁⟩ := exists_nonempty_swapList_of_pos hn σ
      obtain ⟨L₂, hL₂, hprod₂⟩ := exists_nonempty_swapList_of_pos hn τ.symm
      refine ⟨L₁, L₂, hL₁, hL₂, Matrix.ext fun i j ↦ ?_⟩
      rw [hprod₁, hprod₂, permMatrix_mul_toRealMatrix_mul_permMatrix,
        Equiv.symm_symm, toRealMatrix_apply, toRealMatrix_apply, hPQ i j]

/-- `MatrixPermEquiv` is an equivalence relation on `PMF (Fin n × Fin n)`. -/
theorem matrixPermEquiv_equivalence {n : ℕ} : Equivalence (MatrixPermEquiv (n := n)) where
  refl P := (matrixPermEquiv_iff_exists_perm P P).2 ⟨1, 1, fun _ _ ↦ rfl⟩
  symm := fun {P Q} hPQ ↦ by
    obtain ⟨σ, τ, h⟩ := (matrixPermEquiv_iff_exists_perm P Q).1 hPQ
    exact (matrixPermEquiv_iff_exists_perm Q P).2
      ⟨σ.symm, τ.symm, fun i j ↦ by simpa using (h (σ.symm i) (τ.symm j)).symm⟩
  trans := fun {P Q R} hPQ hQR ↦ by
    obtain ⟨σ₁, τ₁, h₁⟩ := (matrixPermEquiv_iff_exists_perm P Q).1 hPQ
    obtain ⟨σ₂, τ₂, h₂⟩ := (matrixPermEquiv_iff_exists_perm Q R).1 hQR
    exact (matrixPermEquiv_iff_exists_perm P R).2
      ⟨σ₂ * σ₁, τ₂ * τ₁, fun i j ↦ (h₁ i j).trans (h₂ (σ₁ i) (τ₁ j))⟩

private lemma pmf_eq_map_prodMap_of_perm {n : ℕ} {P Q : PMF (Fin n × Fin n)}
    {σ τ : Equiv.Perm (Fin n)} (h : ∀ i j, P (i, j) = Q (σ i, τ j)) :
    P = Q.map (Prod.map σ.symm τ.symm) := by
  ext ⟨i, j⟩
  rw [PMF.map_apply, tsum_eq_single (σ i, τ j)]
  · simp [h i j]
  · rintro ⟨a, b⟩ hab
    have hne : (i, j) ≠ (σ.symm a, τ.symm b) := fun hEq ↦ hab <| by
      rcases Prod.ext_iff.1 hEq with ⟨rfl, rfl⟩
      simp
    simp [hne]

/-- `IsoentropyCouplingSet p q` is closed under `MatrixPermEquiv`. -/
theorem mem_isoentropyCouplingSet_of_matrixPermEquiv {n : ℕ} {p q : PMF (Fin n)}
    {P Q : PMF (Fin n × Fin n)} (hQ : Q ∈ IsoentropyCouplingSet p q)
    (hPQ : MatrixPermEquiv P Q) :
    P ∈ IsoentropyCouplingSet p q := by
  obtain ⟨σ, τ, h⟩ := (matrixPermEquiv_iff_exists_perm P Q).1 hPQ
  obtain ⟨σ₀, τ₀, hfst, hsnd⟩ := (mem_isoentropyCouplingSet_iff p q Q).1 hQ
  have hmap := pmf_eq_map_prodMap_of_perm h
  refine (mem_isoentropyCouplingSet_iff p q P).2 ⟨σ₀ * σ, τ₀ * τ, ?_, ?_⟩
  · rw [hmap, PMF.map_comp, show Prod.fst ∘ Prod.map σ.symm τ.symm = σ.symm ∘ Prod.fst from rfl,
      ← PMF.map_comp, hfst, ← permDist_def, ← permDist_mul]
  · rw [hmap, PMF.map_comp, show Prod.snd ∘ Prod.map σ.symm τ.symm = τ.symm ∘ Prod.snd from rfl,
      ← PMF.map_comp, hsnd, ← permDist_def, ← permDist_mul]

/-- Joint Shannon entropy is invariant under row and column permutations (`MatrixPermEquiv`). -/
theorem entropy_eq_of_matrixPermEquiv {n : ℕ} {P Q : PMF (Fin n × Fin n)}
    (hPQ : MatrixPermEquiv P Q) :
    InformationTheory.pmfShannonEntropyReal P = InformationTheory.pmfShannonEntropyReal Q := by
  obtain ⟨σ, τ, h⟩ := (matrixPermEquiv_iff_exists_perm P Q).1 hPQ
  rw [pmf_eq_map_prodMap_of_perm h]
  exact pmfShannonEntropyReal_map_of_injective Q (σ.symm.injective.prodMap τ.symm.injective)

/-- Setoid on `IsoentropyCouplingSet p q` induced by `MatrixPermEquiv`. -/
@[expose, nolint defsWithUnderscore]
def isoentropyCouplingSetoid {n : ℕ} (p q : PMF (Fin n)) :
    Setoid (IsoentropyCouplingSet p q) :=
  Setoid.comap Subtype.val ⟨MatrixPermEquiv, matrixPermEquiv_equivalence⟩

/-- Canonical map from `CouplingSet p q` to the quotient of `IsoentropyCouplingSet p q` by
`MatrixPermEquiv`. -/
@[nolint defsWithUnderscore]
def couplingToIsoentropyQuotient {n : ℕ} (p q : PMF (Fin n)) :
    CouplingSet p q → Quotient (isoentropyCouplingSetoid p q) :=
  fun P ↦ Quotient.mk _ ⟨P.1, couplingSet_subset_isoentropyCouplingSet p q P.2⟩

/-- Evaluation of `couplingToIsoentropyQuotient`. -/
@[simp]
theorem couplingToIsoentropyQuotient_apply {n : ℕ} (p q : PMF (Fin n))
    (P : CouplingSet p q) :
    couplingToIsoentropyQuotient p q P =
      Quotient.mk _ ⟨P.1, couplingSet_subset_isoentropyCouplingSet p q P.2⟩ := by rfl

/-- The map `couplingToIsoentropyQuotient p q` is surjective. -/
theorem couplingToIsoentropyQuotient_surjective {n : ℕ} (p q : PMF (Fin n)) :
    Function.Surjective (couplingToIsoentropyQuotient p q) := by
  intro qElem
  refine Quotient.inductionOn qElem fun ⟨Q, hQ⟩ ↦ ?_
  obtain ⟨σ, τ, hfst, hsnd⟩ := (mem_isoentropyCouplingSet_iff p q Q).1 hQ
  let P : PMF (Fin n × Fin n) := Q.map (Prod.map σ τ)
  have hP_mem : P ∈ CouplingSet p q := by
    rw [mem_couplingSet_iff]
    refine ⟨?_, ?_⟩
    · rw [PMF.map_comp, show Prod.fst ∘ Prod.map σ τ = σ ∘ Prod.fst from rfl,
        ← PMF.map_comp, hfst, permDist_def, PMF.map_comp]
      simp [PMF.map_id]
    · rw [PMF.map_comp, show Prod.snd ∘ Prod.map σ τ = τ ∘ Prod.snd from rfl,
        ← PMF.map_comp, hsnd, permDist_def, PMF.map_comp]
      simp [PMF.map_id]
  have hPQ : MatrixPermEquiv P Q := by
    refine (matrixPermEquiv_iff_exists_perm P Q).2 ⟨σ.symm, τ.symm, fun i j ↦ ?_⟩
    rw [PMF.map_apply, tsum_eq_single (σ.symm i, τ.symm j)]
    · simp
    · rintro ⟨x, y⟩ hxy
      have hne : (i, j) ≠ (σ x, τ y) := fun hEq ↦ hxy <| by
        rcases Prod.ext_iff.1 hEq with ⟨rfl, rfl⟩
        simp
      simp [hne]
  exact ⟨⟨P, hP_mem⟩, Quotient.sound hPQ⟩

/-- When both marginals `p` and `q` are injective, `couplingToIsoentropyQuotient p q` is
injective. -/
theorem couplingToIsoentropyQuotient_injective_of_injective {n : ℕ} {p q : PMF (Fin n)}
    (hp : Function.Injective p) (hq : Function.Injective q) :
    Function.Injective (couplingToIsoentropyQuotient p q) := by
  rintro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ hEq
  have hPQ : MatrixPermEquiv P₁ P₂ := Quotient.exact hEq
  obtain ⟨σ, τ, h⟩ := (matrixPermEquiv_iff_exists_perm P₁ P₂).1 hPQ
  have hmap := pmf_eq_map_prodMap_of_perm h
  have hfst : permDist σ p = p := by
    have h1 : P₁.map Prod.fst = p := hP₁.1
    rw [hmap, PMF.map_comp, show Prod.fst ∘ Prod.map σ.symm τ.symm = σ.symm ∘ Prod.fst from rfl,
      ← PMF.map_comp, hP₂.1] at h1
    exact h1
  have hsnd : permDist τ q = q := by
    have h2 : P₁.map Prod.snd = q := hP₁.2
    rw [hmap, PMF.map_comp, show Prod.snd ∘ Prod.map σ.symm τ.symm = τ.symm ∘ Prod.snd from rfl,
      ← PMF.map_comp, hP₂.2] at h2
    exact h2
  have hσ : σ = 1 := Equiv.ext fun i ↦
    hp (by simpa [permDist_apply] using congrArg (fun r : PMF (Fin n) ↦ r i) hfst)
  have hτ : τ = 1 := Equiv.ext fun j ↦
    hq (by simpa [permDist_apply] using congrArg (fun r : PMF (Fin n) ↦ r j) hsnd)
  subst hσ hτ
  exact Subtype.ext (by ext ⟨i, j⟩; simpa using h i j)

/-- When both marginals `p` and `q` have distinct entries, `CouplingSet p q` is in bijection
with the quotient of `IsoentropyCouplingSet p q` by `MatrixPermEquiv`. -/
@[nolint defsWithUnderscore]
def couplingEquivIsoentropyQuotientOfInjective {n : ℕ} {p q : PMF (Fin n)}
    (hp : Function.Injective p) (hq : Function.Injective q) :
    CouplingSet p q ≃ Quotient (isoentropyCouplingSetoid p q) :=
  Equiv.ofBijective (couplingToIsoentropyQuotient p q)
    ⟨couplingToIsoentropyQuotient_injective_of_injective hp hq,
      couplingToIsoentropyQuotient_surjective p q⟩

/-- Forward evaluation of `couplingEquivIsoentropyQuotientOfInjective`. -/
@[simp]
theorem couplingEquivIsoentropyQuotientOfInjective_apply {n : ℕ} {p q : PMF (Fin n)}
    (hp : Function.Injective p) (hq : Function.Injective q) (P : CouplingSet p q) :
    couplingEquivIsoentropyQuotientOfInjective hp hq P =
      couplingToIsoentropyQuotient p q P := by rfl

/-- The set of joint entropies attained over $\mathcal{C}(\mathbf{p}, \mathbf{q})$ equals the
set of joint entropies attained over $\mathcal{C}_e(\mathbf{p}', \mathbf{q}')$ whenever
$\mathbf{p} \sim \mathbf{p}'$ and $\mathbf{q} \sim \mathbf{q}'$. -/
theorem image_entropy_couplingSet_eq_isoentropyCouplingSet {n : ℕ}
    {p q p' q' : PMF (Fin n)} (hp : DistEquiv p p') (hq : DistEquiv q q') :
    InformationTheory.pmfShannonEntropyReal '' CouplingSet p q =
      InformationTheory.pmfShannonEntropyReal '' IsoentropyCouplingSet p' q' := by
  rw [← isoentropyCouplingSet_eq_of_distEquiv hp hq]
  ext x
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P, couplingSet_subset_isoentropyCouplingSet p q hP, rfl⟩
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨⟨P, hP⟩, hQuot⟩ :=
      couplingToIsoentropyQuotient_surjective p q (Quotient.mk _ ⟨Q, hQ⟩)
    exact ⟨P, hP, entropy_eq_of_matrixPermEquiv (Quotient.exact hQuot)⟩

/-- Equivalence of the minimum joint entropy problems over $\mathcal{C}(\mathbf{p}, \mathbf{q})$
and $\mathcal{C}_e(\mathbf{p}', \mathbf{q}')$ for equivalent marginals. -/
theorem sInf_entropy_couplingSet_eq_isoentropyCouplingSet {n : ℕ}
    {p q p' q' : PMF (Fin n)} (hp : DistEquiv p p') (hq : DistEquiv q q') :
    sInf (InformationTheory.pmfShannonEntropyReal '' CouplingSet p q) =
      sInf (InformationTheory.pmfShannonEntropyReal '' IsoentropyCouplingSet p' q') :=
  congrArg sInf (image_entropy_couplingSet_eq_isoentropyCouplingSet hp hq)

end SwapMatricesAndEquivalence

section OrderPreservingCouplings

/-- A joint distribution $P$ on $\mathrm{Fin}\,n \times \mathrm{Fin}\,n$ is order-preserving
if it is upper triangular: $p_{i,j} = 0$ whenever $j < i$. -/
@[nolint defsWithUnderscore]
def IsOrderPreserving {n : ℕ} (P : PMF (Fin n × Fin n)) : Prop :=
  ∀ i j : Fin n, j < i → P (i, j) = 0

/-- Definitional unfolding of `IsOrderPreserving`. -/
lemma isOrderPreserving_def {n : ℕ} (P : PMF (Fin n × Fin n)) :
    IsOrderPreserving P ↔ ∀ i j : Fin n, j < i → P (i, j) = 0 := Iff.rfl

/-- Characterization of `IsOrderPreserving`. -/
@[simp, grind =]
theorem isOrderPreserving_iff {n : ℕ} (P : PMF (Fin n × Fin n)) :
    IsOrderPreserving P ↔ ∀ i j : Fin n, j < i → P (i, j) = 0 := Iff.rfl

/-- Order preservation is equivalent to $\mathbb{P}(X \le Y) = 1$. -/
theorem isOrderPreserving_iff_prob_fst_le_snd {n : ℕ} (P : PMF (Fin n × Fin n)) :
    IsOrderPreserving P ↔ (∑ z : Fin n × Fin n with z.1 ≤ z.2, (P z).toReal) = 1 := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n × Fin n))
    (fun z ↦ z.1 ≤ z.2) (fun z ↦ (P z).toReal)
  rw [P.sum_toReal_eq_one] at hsplit
  have hzero : (∑ z : Fin n × Fin n with ¬ z.1 ≤ z.2, (P z).toReal) = 0 ↔
      IsOrderPreserving P := by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Prod.forall]
    refine forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_
    exact (ENNReal.toReal_eq_zero_iff (P (i, j))).trans (or_iff_left (P.apply_ne_top (i, j)))
  rw [← hzero]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Set $\mathcal{O}(\mathbf{p}, \mathbf{q})$ of order-preserving couplings in
$\mathcal{C}_e(\mathbf{p}, \mathbf{q})$. -/
@[nolint defsWithUnderscore]
def OrderPreservingCouplingSet {n : ℕ} (p q : PMF (Fin n)) : Set (PMF (Fin n × Fin n)) :=
  {P ∈ IsoentropyCouplingSet p q | IsOrderPreserving P}

/-- Membership characterization for `OrderPreservingCouplingSet`. -/
@[simp, grind =]
theorem mem_orderPreservingCouplingSet_iff {n : ℕ} (p q : PMF (Fin n))
    (P : PMF (Fin n × Fin n)) :
    P ∈ OrderPreservingCouplingSet p q ↔
      P ∈ IsoentropyCouplingSet p q ∧ IsOrderPreserving P := Iff.rfl

/-- Every order-preserving coupling belongs to $\mathcal{C}_e(\mathbf{p}, \mathbf{q})$. -/
theorem orderPreservingCouplingSet_subset_isoentropyCouplingSet {n : ℕ}
    (p q : PMF (Fin n)) :
    OrderPreservingCouplingSet p q ⊆ IsoentropyCouplingSet p q :=
  fun _ h ↦ h.1

end OrderPreservingCouplings

section MatrixEntropyAndIdentities

/-- Negative matrix entropy $h(A) = \sum_{i,j} a_{i,j} \log a_{i,j}$. -/
@[nolint defsWithUnderscore]
def matrixNegEntropy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * Real.log (A i j)

/-- Definitional unfolding of `matrixNegEntropy`. -/
lemma matrixNegEntropy_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixNegEntropy A = ∑ i : Fin n, ∑ j : Fin n, A i j * Real.log (A i j) := by rfl

/-- Matrix entropy $H(A) = -h(A) = -\sum_{i,j} a_{i,j} \log a_{i,j}$. -/
@[nolint defsWithUnderscore]
def matrixEntropy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  - matrixNegEntropy A

/-- Definitional unfolding of `matrixEntropy`. -/
lemma matrixEntropy_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixEntropy A = - matrixNegEntropy A := by rfl

/-- Matrix entropy written as a sum of `Real.negMulLog`. -/
theorem matrixEntropy_eq_sum_negMulLog {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixEntropy A = ∑ i : Fin n, ∑ j : Fin n, Real.negMulLog (A i j) := by
  simp only [matrixEntropy_def, matrixNegEntropy_def, Real.negMulLog, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Matrix entropy of `toRealMatrix P` coincides with `pmfShannonEntropyReal P`. -/
theorem matrixEntropy_toRealMatrix {n : ℕ} (P : PMF (Fin n × Fin n)) :
    matrixEntropy (toRealMatrix P) = InformationTheory.pmfShannonEntropyReal P := by
  rw [matrixEntropy_eq_sum_negMulLog, pmfShannonEntropyReal_def, Fintype.sum_prod_type]
  rfl

/-- Scaling identity $h(A) = C\,h(C^{-1} A) + C \log C$ for $C = \sum_{i,j} a_{i,j} > 0$. -/
theorem matrixNegEntropy_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hC : 0 < ∑ i : Fin n, ∑ j : Fin n, A i j) :
    let C := ∑ i : Fin n, ∑ j : Fin n, A i j
    matrixNegEntropy A = C * matrixNegEntropy (C⁻¹ • A) + C * Real.log C := by
  intro C
  rw [matrixNegEntropy_def, matrixNegEntropy_def, Finset.mul_sum]
  simp_rw [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
  have hClog : C * Real.log C = ∑ i : Fin n, ∑ j : Fin n, A i j * Real.log C := by
    simp_rw [← Finset.sum_mul]
    rfl
  rw [hClog, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases eq_or_ne (A i j) 0 with hij | hij
  · simp [hij]
  · rw [Real.log_mul (inv_ne_zero hC.ne') hij, Real.log_inv]
    have hCne : C ≠ 0 := hC.ne'
    field_simp
    ring

/-- Scaling identity for matrix entropy:
$H(A) = C\,H(C^{-1} A) - C \log C$ for $C = \sum_{i,j} a_{i,j} > 0$. -/
theorem matrixEntropy_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hC : 0 < ∑ i : Fin n, ∑ j : Fin n, A i j) :
    let C := ∑ i : Fin n, ∑ j : Fin n, A i j
    matrixEntropy A = C * matrixEntropy (C⁻¹ • A) - C * Real.log C := by
  intro C
  have h := matrixNegEntropy_smul A hC
  dsimp only at h
  rw [matrixEntropy_def, matrixEntropy_def, h]
  ring

/-- Negative matrix entropy is invariant under permuting rows and columns. -/
theorem matrixNegEntropy_submatrix_perm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (σ τ : Equiv.Perm (Fin n)) :
    matrixNegEntropy (A.submatrix σ τ) = matrixNegEntropy A := by
  rw [matrixNegEntropy_def, matrixNegEntropy_def]
  refine (Finset.sum_congr rfl fun i _ ↦
    Fintype.sum_equiv τ (fun j ↦ A (σ i) (τ j) * Real.log (A (σ i) (τ j)))
      (fun j ↦ A (σ i) j * Real.log (A (σ i) j)) fun _ ↦ rfl).trans ?_
  exact Fintype.sum_equiv σ (fun i ↦ ∑ j : Fin n, A (σ i) j * Real.log (A (σ i) j))
    (fun i ↦ ∑ j : Fin n, A i j * Real.log (A i j)) fun _ ↦ rfl

/-- Matrix entropy is invariant under permuting rows and columns. -/
theorem matrixEntropy_submatrix_perm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (σ τ : Equiv.Perm (Fin n)) :
    matrixEntropy (A.submatrix σ τ) = matrixEntropy A := by
  rw [matrixEntropy_def, matrixEntropy_def, matrixNegEntropy_submatrix_perm]

/-- Shannon entropy of a distribution on $\mathrm{Fin}\,n$ lies in $[0, \log n]$. -/
theorem shannonEntropy_bounds {n : ℕ} (p : PMF (Fin n)) :
    0 ≤ InformationTheory.pmfShannonEntropyReal p ∧
      InformationTheory.pmfShannonEntropyReal p ≤ Real.log n := by
  have h := pmfShannonEntropyReal_le_log_card p
  rw [Fintype.card_fin] at h
  exact ⟨pmfShannonEntropyReal_nonneg p, h⟩

/-- Shannon entropy vanishes if and only if the distribution is a Dirac point mass. -/
theorem shannonEntropy_eq_zero_iff {n : ℕ} (p : PMF (Fin n)) :
    InformationTheory.pmfShannonEntropyReal p = 0 ↔ ∃ i : Fin n, p = PMF.pure i :=
  pmfShannonEntropyReal_eq_zero_iff p

/-- Shannon entropy attains $\log n$ if and only if the distribution is uniform on
$\mathrm{Fin}\,n$. -/
theorem shannonEntropy_eq_log_iff {n : ℕ} [NeZero n] (p : PMF (Fin n)) :
    InformationTheory.pmfShannonEntropyReal p = Real.log n ↔
      p = PMF.uniformFintype (Fin n) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  simpa [Fintype.card_fin] using pmfShannonEntropyReal_eq_log_card_iff p

/-- Joint entropy identity $H(P) = H(P_1) + H(P_2) - I(P)$ for any joint PMF $P$ on
$\mathrm{Fin}\,n \times \mathrm{Fin}\,n$. -/
theorem jointEntropy_eq_add_sub_mutualInfo {n : ℕ} (P : PMF (Fin n × Fin n)) :
    InformationTheory.pmfShannonEntropyReal P =
      InformationTheory.pmfShannonEntropyReal (P.map Prod.fst) +
        InformationTheory.pmfShannonEntropyReal (P.map Prod.snd) -
        (InformationTheory.mutualInfo P.toMeasure).toReal := by
  have hmi := toReal_mutualInfo_eq P.toMeasure
  rw [Measure.fst, Measure.snd, PMF.toMeasure_map Prod.fst P measurable_fst,
    PMF.toMeasure_map Prod.snd P measurable_snd, shannonEntropyReal_toMeasure,
    shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure] at hmi
  linarith

/-- Joint entropy identity $H(X, Y) = H(X) + H(Y) - I(X; Y)$ for random variables $X, Y$ into
$\mathrm{Fin}\,n$. -/
theorem jointEntropyRV_eq_add_sub_mutualInfo {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X Y : Ω → Fin n} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    InformationTheory.shannonEntropyRVReal (fun ω ↦ (X ω, Y ω)) μ =
      InformationTheory.shannonEntropyRVReal X μ + InformationTheory.shannonEntropyRVReal Y μ -
        (InformationTheory.mutualInfoRV X Y μ).toReal := by
  linarith [toReal_mutualInfoRV_eq_add_sub_joint hX hY]

/-- Subadditivity of joint entropy for couplings: $H(P) \le H(\mathbf{p}) + H(\mathbf{q})$ for
every $P \in \mathcal{C}(\mathbf{p}, \mathbf{q})$. -/
theorem jointEntropy_le_add_of_coupling {n : ℕ} {p q : PMF (Fin n)}
    {P : PMF (Fin n × Fin n)} (hP : P ∈ CouplingSet p q) :
    InformationTheory.pmfShannonEntropyReal P ≤
      InformationTheory.pmfShannonEntropyReal p + InformationTheory.pmfShannonEntropyReal q := by
  have h := jointEntropy_eq_add_sub_mutualInfo P
  rw [hP.1, hP.2] at h
  linarith [ENNReal.toReal_nonneg (a := InformationTheory.mutualInfo P.toMeasure)]

/-- Subadditivity of joint entropy for isoentropy couplings:
$H(P) \le H(\mathbf{p}) + H(\mathbf{q})$ for every
$P \in \mathcal{C}_e(\mathbf{p}, \mathbf{q})$. -/
theorem jointEntropy_le_add_of_isoentropyCoupling {n : ℕ} {p q : PMF (Fin n)}
    {P : PMF (Fin n × Fin n)} (hP : P ∈ IsoentropyCouplingSet p q) :
    InformationTheory.pmfShannonEntropyReal P ≤
      InformationTheory.pmfShannonEntropyReal p + InformationTheory.pmfShannonEntropyReal q := by
  obtain ⟨σ, τ, hfst, hsnd⟩ := (mem_isoentropyCouplingSet_iff p q P).1 hP
  have h := jointEntropy_eq_add_sub_mutualInfo P
  rw [hfst, hsnd, entropy_permDist, entropy_permDist] at h
  linarith [ENNReal.toReal_nonneg (a := InformationTheory.mutualInfo P.toMeasure)]

private lemma toMeasure_prod_pmf {n : ℕ} (p q : PMF (Fin n)) :
    (PMF.prod p q).toMeasure = p.toMeasure.prod q.toMeasure := by
  have hpmf : PMF.prod p q = (p.toMeasure.prod q.toMeasure).toPMF := by
    ext ⟨i, j⟩
    rw [PMF.prod_apply, Measure.toPMF_apply, ← Set.singleton_prod_singleton, Measure.prod_prod,
      p.toMeasure_apply_singleton i (measurableSet_singleton i),
      q.toMeasure_apply_singleton j (measurableSet_singleton j)]
  rw [hpmf, Measure.toPMF_toMeasure]

/-- Among couplings $P \in \mathcal{C}(\mathbf{p}, \mathbf{q})$, joint entropy attains its
maximum $H(\mathbf{p}) + H(\mathbf{q})$ if and only if $P$ is the independent coupling
$\mathbf{p} \otimes \mathbf{q}$. -/
theorem jointEntropy_eq_add_iff_independent {n : ℕ} {p q : PMF (Fin n)}
    {P : PMF (Fin n × Fin n)} (hP : P ∈ CouplingSet p q) :
    InformationTheory.pmfShannonEntropyReal P =
      InformationTheory.pmfShannonEntropyReal p + InformationTheory.pmfShannonEntropyReal q ↔
      P = PMF.prod p q := by
  have hmi : (InformationTheory.mutualInfo P.toMeasure).toReal = 0 ↔
      P.toMeasure = p.toMeasure.prod q.toMeasure := by
    rw [ENNReal.toReal_eq_zero_iff, or_iff_left (mutualInfo_ne_top_of_fintype P.toMeasure),
      mutualInfo_eq_zero_iff, Measure.fst, Measure.snd,
      PMF.toMeasure_map Prod.fst P measurable_fst, PMF.toMeasure_map Prod.snd P measurable_snd,
      hP.1, hP.2]
  have hid := jointEntropy_eq_add_sub_mutualInfo P
  rw [hP.1, hP.2] at hid
  rw [← PMF.toMeasure_inj, toMeasure_prod_pmf, ← hmi]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For random variables $X, Y$ into $\mathrm{Fin}\,n$, joint entropy equals $H(X) + H(Y)$ if
and only if $X$ and $Y$ are independent. -/
theorem jointEntropyRV_eq_add_iff_indepFun {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X Y : Ω → Fin n} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    InformationTheory.shannonEntropyRVReal (fun ω ↦ (X ω, Y ω)) μ =
      InformationTheory.shannonEntropyRVReal X μ + InformationTheory.shannonEntropyRVReal Y μ ↔
      ProbabilityTheory.IndepFun X Y μ :=
  shannonEntropyRVReal_prod_eq_add_iff hX hY

end MatrixEntropyAndIdentities

end Papers.arxiv_2206_03676

end
