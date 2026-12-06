module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kannan Soundararajan, "The work of James
   Maynard", arXiv:2207.03463 (v1), https://arxiv.org/abs/2207.03463. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.Metric.DuffinSchaeffer

import PaperLib.NumberTheory.DiophantineApproximation.Metric.KoukoulopoulosMaynard
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The Duffin–Schaeffer Conjecture and Metric Diophantine Approximation

This module formalizes the section on the Duffin–Schaeffer conjecture from Kannan Soundararajan's
ICM 2022 laudatio *The work of James Maynard* (`arXiv:2207.03463v1`).

Given an approximation function $\psi : \mathbb{N} \to \mathbb{R}$, we formalize the level sets
$\mathcal{A}_q(\psi) \subseteq [0, 1)$, the tail unions
$\widetilde{\mathcal{A}}(Q) = \bigcup_{q=Q}^\infty \mathcal{A}_q(\psi)$, and the Duffin–Schaeffer
$\limsup$ set $\mathcal{A}(\psi) = \bigcap_{Q=1}^\infty \widetilde{\mathcal{A}}(Q)$, prove their
equivalence with the existence of infinitely many reduced rational approximations
$|\alpha - a/q| \le \psi(q)$ with $(a, q) = 1$, establish Dirichlet's theorem and the convergent
Borel–Cantelli part of the Duffin–Schaeffer problem unconditionally under standard Lean axioms,
derive Koukoulopoulos and Maynard's resolution of the Duffin–Schaeffer conjecture and Gallagher's
zero–one measure law unconditionally under standard Lean axioms from
`PaperLib.DiophantineApproximation.koukoulopoulos_maynard_duffin_schaeffer`, and construct an
explicit prime-supported non-monotonic approximation function witnessing all hypotheses of the
divergent theorem under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_03463.duffinSchaefferLevelSet`,
  `Papers.arxiv_2207_03463.duffinSchaefferTailSet`,
  `Papers.arxiv_2207_03463.duffinSchaefferSet`: level sets $\mathcal{A}_q(\psi)$, tail unions
  $\widetilde{\mathcal{A}}(Q)$, and the Duffin–Schaeffer set $\mathcal{A}(\psi) \subseteq [0, 1)$.
- `Papers.arxiv_2207_03463.mem_duffinSchaefferSet_iff_infinite`,
  `Papers.arxiv_2207_03463.mem_duffinSchaefferSet_iff_infinite_pairs`,
  `Papers.arxiv_2207_03463.mem_duffinSchaefferSet_iff_infinite_rat`: unconditional equivalences
  between $\alpha \in \mathcal{A}(\psi)$, infinitely many denominators $q \ge 1$, infinitely many
  coprime pairs $(a, q) \in \mathbb{Z} \times \mathbb{N}$, and infinitely many reduced rationals
  $r \in \mathbb{Q}$.
- `Papers.arxiv_2207_03463.dirichlet_approx_irrational`,
  `Papers.arxiv_2207_03463.dirichlet_irrational_mem_duffinSchaefferSet_inv_sq`,
  `Papers.arxiv_2207_03463.volume_duffinSchaefferSet_inv_sq`: Dirichlet's rational approximation
  theorem for irrational numbers and full Lebesgue measure of $\mathcal{A}(q \mapsto 1/q^2)$ on
  $[0, 1)$, proved under standard Lean axioms.
- `Papers.arxiv_2207_03463.volume_duffinSchaefferLevelSet_le`,
  `Papers.arxiv_2207_03463.volume_duffinSchaefferLevelSet_eq_of_le_one_div_two_mul`,
  `Papers.arxiv_2207_03463.volume_duffinSchaefferTailSet_le_two_mul_tsum`,
  `Papers.arxiv_2207_03463.tendsto_volume_duffinSchaefferTailSet_zero`,
  `Papers.arxiv_2207_03463.volume_duffinSchaefferSet_eq_zero_of_summable`: level-set measure
  upper bound $2\,\varphi(q)\,\psi(q)$, exact disjoint-interval measure equality for
  $0 \le \psi(q) \le 1/(2q)$, tail measure bound, vanishing of tail measures, and the convergent
  Borel–Cantelli theorem $\mathrm{vol}(\mathcal{A}(\psi)) = 0$, proved under standard Lean axioms.
- `Papers.arxiv_2207_03463.koukoulopoulos_maynard_theorem`,
  `Papers.arxiv_2207_03463.koukoulopoulos_maynard_duffinSchaefferSet`,
  `Papers.arxiv_2207_03463.koukoulopoulos_maynard_nnreal`,
  `Papers.arxiv_2207_03463.gallagher_zero_one_law`,
  `Papers.arxiv_2207_03463.duffin_schaeffer_dichotomy`: Koukoulopoulos and Maynard's theorem on
  the Duffin–Schaeffer conjecture, Gallagher's zero–one Lebesgue measure law, and the complete
  convergence/divergence measure dichotomy (derived unconditionally under standard Lean axioms from
  `PaperLib.DiophantineApproximation.koukoulopoulos_maynard_duffin_schaeffer`).
- `Papers.arxiv_2207_03463.primeSupportedApprox`,
  `Papers.arxiv_2207_03463.not_antitoneOn_primeSupportedApprox`,
  `Papers.arxiv_2207_03463.not_summable_totient_mul_primeSupportedApprox`,
  `Papers.arxiv_2207_03463.volume_duffinSchaefferSet_primeSupportedApprox`: prime-supported
  non-monotonic approximation function $\psi(q) = \mathbf{1}_{q\text{ prime}} / q^2$ satisfying
  $0 \le \psi(q) \le 1/(2q)$ and $\sum_q \varphi(q)\,\psi(q) = \infty$ under standard Lean axioms,
  yielding $\mathrm{vol}(\mathcal{A}(\psi)) = 1$.

## Source correspondence

Corresponds to the subsection *The Duffin–Schaeffer conjecture* in `Laudatio.tex` (lines 262–285):
- Line 264 (Dirichlet's theorem for irrational $\alpha$): `dirichlet_approx_irrational`.
- Line 267 (integer-translation invariance $\alpha \mapsto \alpha + 1$ and Dirichlet's rate
  $\psi(q) = 1/q^2$ on $[0, 1)$): `infinite_coprime_approx_add_intCast_iff`,
  `infinite_coprime_approx_add_one_iff`, `dirichlet_irrational_mem_duffinSchaefferSet_inv_sq`,
  `volume_duffinSchaefferSet_inv_sq`.
- Lines 269–272 (definitions of $\mathcal{A}_q(\psi)$, $\widetilde{\mathcal{A}}(Q)$, and
  $\mathcal{A}(\psi)$, and equivalence with infinitely many reduced approximations):
  `duffinSchaefferLevelSet`, `duffinSchaefferTailSet`, `duffinSchaefferSet`,
  `duffinSchaefferLevelSet_eq_coprimeResonantSet_inter_Ico`,
  `duffinSchaefferSet_eq_coprimeApproximableSet_inter_Ico`,
  `mem_duffinSchaefferSet_iff_infinite_levelSets`, `mem_duffinSchaefferSet_iff_infinite`,
  `mem_duffinSchaefferSet_iff_infinite_pairs`, `duffinSchaefferSet_eq_setOf_infinite_pairs`,
  `mem_duffinSchaefferSet_iff_infinite_rat`.
- Lines 273–275 (level-set measure bound $\le 2\,\varphi(q)\,\psi(q)$, equality for
  $\psi(q) \le 1/(2q)$, tail measure bound, and Borel–Cantelli zero-measure consequence):
  `volume_duffinSchaefferLevelSet_le`, `volume_duffinSchaefferLevelSet_eq_of_le_one_div_two_mul`,
  `volume_duffinSchaefferTailSet_le_two_mul_tsum`, `tendsto_volume_duffinSchaefferTailSet_zero`,
  `volume_duffinSchaefferSet_eq_zero_of_summable`.
- Line 278 (Gallagher's zero–one law and the Duffin–Schaeffer dichotomy): `gallagher_zero_one_law`,
  `duffin_schaeffer_dichotomy`.
- Lines 280–282 (Theorem 4, Koukoulopoulos and Maynard): `koukoulopoulos_maynard_theorem`,
  `koukoulopoulos_maynard_duffinSchaefferSet`, `koukoulopoulos_maynard_nnreal`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2207_03463

/-! ### Level Sets, Tail Unions, and the Duffin–Schaeffer Set on $[0, 1)$ -/

/-- The level-$q$ Duffin–Schaeffer set $\mathcal{A}_q(\psi) \subseteq [0, 1)$, consisting of real
numbers $\alpha \in [0, 1)$ that admit a reduced fraction $a/q$ ($q \ge 1$, $\gcd(a, q) = 1$) with
$|\alpha - a/q| \le \psi(q)$. -/
def duffinSchaefferLevelSet (ψ : ℕ → ℝ) (q : ℕ) : Set ℝ :=
  {α ∈ Set.Ico (0 : ℝ) 1 |
    1 ≤ q ∧ ∃ a : ℤ, IsCoprime a (q : ℤ) ∧ |α - (a : ℝ) / (q : ℝ)| ≤ ψ q}

/-- Explicit set-builder formula for `duffinSchaefferLevelSet`. -/
theorem duffinSchaefferLevelSet_def (ψ : ℕ → ℝ) (q : ℕ) :
    duffinSchaefferLevelSet ψ q =
      {α ∈ Set.Ico (0 : ℝ) 1 |
        1 ≤ q ∧ ∃ a : ℤ, IsCoprime a (q : ℤ) ∧ |α - (a : ℝ) / (q : ℝ)| ≤ ψ q} := by
  rfl

/-- Membership characterization for the level-$q$ Duffin–Schaeffer set $\mathcal{A}_q(\psi)$. -/
@[simp, grind =]
theorem mem_duffinSchaefferLevelSet_iff {ψ : ℕ → ℝ} {q : ℕ} {α : ℝ} :
    α ∈ duffinSchaefferLevelSet ψ q ↔
      α ∈ Set.Ico (0 : ℝ) 1 ∧
        (1 ≤ q ∧ ∃ a : ℤ, IsCoprime a (q : ℤ) ∧ |α - (a : ℝ) / (q : ℝ)| ≤ ψ q) := by
  rfl

/-- At denominator $q = 0$, the level set $\mathcal{A}_0(\psi)$ is empty. -/
@[simp]
theorem duffinSchaefferLevelSet_zero (ψ : ℕ → ℝ) : duffinSchaefferLevelSet ψ 0 = ∅ := by
  ext α
  simp

/-- Every level set $\mathcal{A}_q(\psi)$ is contained in $[0, 1)$. -/
theorem duffinSchaefferLevelSet_subset_Ico (ψ : ℕ → ℝ) (q : ℕ) :
    duffinSchaefferLevelSet ψ q ⊆ Set.Ico 0 1 :=
  fun _ hα ↦ hα.1

/-- Identification of $\mathcal{A}_q(\psi)$ with the intersection of the coprime resonant set
`TauCeti.coprimeResonantSet (fun k ↦ (k : ℝ) * ψ k) q` and $[0, 1)$. -/
theorem duffinSchaefferLevelSet_eq_coprimeResonantSet_inter_Ico (ψ : ℕ → ℝ) (q : ℕ) :
    duffinSchaefferLevelSet ψ q =
      TauCeti.coprimeResonantSet (fun k ↦ (k : ℝ) * ψ k) q ∩ Set.Ico 0 1 := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp
  · ext α
    simp only [mem_duffinSchaefferLevelSet_iff, mem_inter_iff,
      TauCeti.mem_coprimeResonantSet_mul_iff hq, Nat.succ_le_of_lt hq, true_and, and_comm]

/-- Every level set $\mathcal{A}_q(\psi)$ is Borel measurable. -/
theorem measurableSet_duffinSchaefferLevelSet (ψ : ℕ → ℝ) (q : ℕ) :
    MeasurableSet (duffinSchaefferLevelSet ψ q) := by
  rw [duffinSchaefferLevelSet_eq_coprimeResonantSet_inter_Ico]
  exact (PaperLib.DiophantineApproximation.measurableSet_coprimeResonantSet _ q).inter
    measurableSet_Ico

/-- The tail union $\widetilde{\mathcal{A}}(Q) = \bigcup_{q=Q}^\infty \mathcal{A}_q(\psi)$ of
Duffin–Schaeffer level sets from denominator $Q$ onward. -/
def duffinSchaefferTailSet (ψ : ℕ → ℝ) (Q : ℕ) : Set ℝ :=
  ⋃ q ≥ Q, duffinSchaefferLevelSet ψ q

/-- Explicit union formula for `duffinSchaefferTailSet`. -/
theorem duffinSchaefferTailSet_def (ψ : ℕ → ℝ) (Q : ℕ) :
    duffinSchaefferTailSet ψ Q = ⋃ q ≥ Q, duffinSchaefferLevelSet ψ q := by
  rfl

/-- Membership characterization for the tail union $\widetilde{\mathcal{A}}(Q)$. -/
@[simp, grind =]
theorem mem_duffinSchaefferTailSet_iff {ψ : ℕ → ℝ} {Q : ℕ} {α : ℝ} :
    α ∈ duffinSchaefferTailSet ψ Q ↔ ∃ q ≥ Q, α ∈ duffinSchaefferLevelSet ψ q := by
  simp only [duffinSchaefferTailSet, mem_iUnion, exists_prop]

/-- Every tail union $\widetilde{\mathcal{A}}(Q)$ is contained in $[0, 1)$. -/
theorem duffinSchaefferTailSet_subset_Ico (ψ : ℕ → ℝ) (Q : ℕ) :
    duffinSchaefferTailSet ψ Q ⊆ Set.Ico 0 1 := by
  intro α hα
  obtain ⟨q, _, hq⟩ := mem_duffinSchaefferTailSet_iff.mp hα
  exact hq.1

/-- The tail sets $\widetilde{\mathcal{A}}(Q)$ form a decreasing sequence in the cutoff $Q$. -/
theorem antitone_duffinSchaefferTailSet (ψ : ℕ → ℝ) :
    Antitone (duffinSchaefferTailSet ψ) := by
  intro Q₁ Q₂ hQ α hα
  obtain ⟨q, hqQ₂, hq⟩ := mem_duffinSchaefferTailSet_iff.mp hα
  exact mem_duffinSchaefferTailSet_iff.mpr ⟨q, hQ.trans hqQ₂, hq⟩

/-- Every tail union $\widetilde{\mathcal{A}}(Q)$ is Borel measurable. -/
theorem measurableSet_duffinSchaefferTailSet (ψ : ℕ → ℝ) (Q : ℕ) :
    MeasurableSet (duffinSchaefferTailSet ψ Q) :=
  MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_duffinSchaefferLevelSet ψ q

/-- The Duffin–Schaeffer set $\mathcal{A}(\psi) = \bigcap_{Q=1}^\infty \widetilde{\mathcal{A}}(Q)$
of real numbers $\alpha \in [0, 1)$ lying in infinitely many level sets $\mathcal{A}_q(\psi)$. -/
def duffinSchaefferSet (ψ : ℕ → ℝ) : Set ℝ :=
  ⋂ Q ≥ 1, duffinSchaefferTailSet ψ Q

/-- Explicit intersection formula for `duffinSchaefferSet`. -/
theorem duffinSchaefferSet_def (ψ : ℕ → ℝ) :
    duffinSchaefferSet ψ = ⋂ Q ≥ 1, duffinSchaefferTailSet ψ Q := by
  rfl

/-- The Duffin–Schaeffer set $\mathcal{A}(\psi)$ is contained in $[0, 1)$. -/
theorem duffinSchaefferSet_subset_Ico (ψ : ℕ → ℝ) :
    duffinSchaefferSet ψ ⊆ Set.Ico 0 1 :=
  fun _ hα ↦ duffinSchaefferTailSet_subset_Ico ψ 1 (mem_iInter₂.mp hα 1 le_rfl)

/-- The Duffin–Schaeffer set $\mathcal{A}(\psi)$ is Borel measurable. -/
theorem measurableSet_duffinSchaefferSet (ψ : ℕ → ℝ) :
    MeasurableSet (duffinSchaefferSet ψ) :=
  MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_duffinSchaefferTailSet ψ _

/-- Identification of $\mathcal{A}(\psi)$ with the intersection of the coprime $\limsup$ set
`TauCeti.coprimeApproximableSet (fun q ↦ (q : ℝ) * ψ q)` and $[0, 1)$. -/
theorem duffinSchaefferSet_eq_coprimeApproximableSet_inter_Ico (ψ : ℕ → ℝ) :
    duffinSchaefferSet ψ =
      TauCeti.coprimeApproximableSet (fun q ↦ (q : ℝ) * ψ q) ∩ Set.Ico 0 1 := by
  ext α
  rw [mem_inter_iff, TauCeti.mem_coprimeApproximableSet_mul_iff_frequently, frequently_atTop]
  simp only [duffinSchaefferSet, mem_iInter, mem_duffinSchaefferTailSet_iff,
    mem_duffinSchaefferLevelSet_iff]
  constructor
  · intro h
    have hα : α ∈ Set.Ico (0 : ℝ) 1 := by
      obtain ⟨q, _, hα, _⟩ := h 1 le_rfl
      exact hα
    refine ⟨fun N ↦ ?_, hα⟩
    obtain ⟨q, hq, _, hq1, ha⟩ := h (max N 1) (le_max_right N 1)
    exact ⟨q, (le_max_left N 1).trans hq, hq1, ha⟩
  · rintro ⟨hfreq, hα⟩ Q _
    obtain ⟨q, hqQ, hq0, ha⟩ := hfreq Q
    exact ⟨q, hqQ, hα, hq0, ha⟩

/-! ### Characterizations by Infinitely Many Denominators, Coprime Pairs, and Rationals -/

/-- A real number $\alpha$ lies in $\mathcal{A}(\psi)$ if and only if $\alpha$ belongs to
infinitely many of the level sets $\mathcal{A}_q(\psi)$. -/
theorem mem_duffinSchaefferSet_iff_infinite_levelSets {ψ : ℕ → ℝ} {α : ℝ} :
    α ∈ duffinSchaefferSet ψ ↔ {q : ℕ | α ∈ duffinSchaefferLevelSet ψ q}.Infinite := by
  rw [← Nat.frequently_atTop_iff_infinite, frequently_atTop]
  simp only [duffinSchaefferSet, mem_iInter, mem_duffinSchaefferTailSet_iff]
  refine ⟨fun h N ↦ ?_, fun h Q _ ↦ h Q⟩
  obtain ⟨q, hq, hmem⟩ := h (max N 1) (le_max_right N 1)
  exact ⟨q, (le_max_left N 1).trans hq, hmem⟩

/-- Membership in $\mathcal{A}(\psi)$ holds if and only if $\alpha \in [0, 1)$ and infinitely many
denominators $q \ge 1$ admit a coprime numerator $a \in \mathbb{Z}$ with
$|\alpha - a/q| \le \psi(q)$. -/
theorem mem_duffinSchaefferSet_iff_infinite {ψ : ℕ → ℝ} {α : ℝ} :
    α ∈ duffinSchaefferSet ψ ↔
      α ∈ Set.Ico (0 : ℝ) 1 ∧
        {q : ℕ | 1 ≤ q ∧ ∃ a : ℤ,
          IsCoprime a (q : ℤ) ∧ |α - (a : ℝ) / (q : ℝ)| ≤ ψ q}.Infinite := by
  rw [duffinSchaefferSet_eq_coprimeApproximableSet_inter_Ico, mem_inter_iff, and_comm,
    TauCeti.mem_coprimeApproximableSet_mul_iff_frequently, Nat.frequently_atTop_iff_infinite]
  rfl

private lemma finite_numerators_of_pos_denom {α B : ℝ} {q : ℕ} (hq : 1 ≤ q) :
    {a : ℤ | |α - (a : ℝ) / (q : ℝ)| ≤ B}.Finite := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  refine (Set.finite_Icc ⌈(q : ℝ) * (α - B)⌉ ⌊(q : ℝ) * (α + B)⌋).subset fun a ha ↦ ?_
  rw [mem_ofPred_eq, abs_le] at ha
  have hlo : (q : ℝ) * (α - B) ≤ (a : ℝ) := by
    have h1 : α - B ≤ (a : ℝ) / (q : ℝ) := by linarith [ha.2]
    linarith [(le_div_iff₀ hqR).mp h1]
  have hhi : (a : ℝ) ≤ (q : ℝ) * (α + B) := by
    have h2 : (a : ℝ) / (q : ℝ) ≤ α + B := by linarith [ha.1]
    linarith [(div_le_iff₀ hqR).mp h2]
  exact ⟨Int.ceil_le.mpr hlo, Int.le_floor.mpr hhi⟩

private lemma infinite_denominators_iff_infinite_pairs {ψ : ℕ → ℝ} {α : ℝ} :
    {q : ℕ | 1 ≤ q ∧ ∃ a : ℤ,
        IsCoprime a (q : ℤ) ∧ |α - (a : ℝ) / (q : ℝ)| ≤ ψ q}.Infinite ↔
      {aq : ℤ × ℕ | 1 ≤ aq.2 ∧ IsCoprime aq.1 (aq.2 : ℤ) ∧
        |α - (aq.1 : ℝ) / (aq.2 : ℝ)| ≤ ψ aq.2}.Infinite := by
  let Qset : Set ℕ :=
    {q : ℕ | 1 ≤ q ∧ ∃ a : ℤ, IsCoprime a (q : ℤ) ∧ |α - (a : ℝ) / (q : ℝ)| ≤ ψ q}
  let Pset : Set (ℤ × ℕ) :=
    {aq : ℤ × ℕ | 1 ≤ aq.2 ∧ IsCoprime aq.1 (aq.2 : ℤ) ∧
      |α - (aq.1 : ℝ) / (aq.2 : ℝ)| ≤ ψ aq.2}
  change Qset.Infinite ↔ Pset.Infinite
  constructor
  · intro hQ hP_fin
    refine hQ ((hP_fin.image Prod.snd).subset fun q ⟨hq, a, ha_cop, ha⟩ ↦ ?_)
    exact ⟨(a, q), ⟨hq, ha_cop, ha⟩, rfl⟩
  · intro hP hQ_fin
    refine hP ((hQ_fin.biUnion fun q hq ↦
      (finite_numerators_of_pos_denom (α := α) (B := ψ q) hq.1).image
        (fun a : ℤ ↦ (a, q))).subset ?_)
    rintro ⟨a, q⟩ ⟨hq, ha_cop, ha⟩
    exact mem_iUnion₂.mpr ⟨q, ⟨hq, a, ha_cop, ha⟩, ⟨a, ha, rfl⟩⟩

private lemma isCoprime_int_nat_iff {a : ℤ} {q : ℕ} :
    IsCoprime a (q : ℤ) ↔ a.natAbs.Coprime q := by
  rcases Int.natAbs_eq a with ha | ha
  · conv_lhs => rw [ha]
    exact Nat.isCoprime_iff_coprime
  · conv_lhs => rw [ha]
    rw [IsCoprime.neg_left_iff]
    exact Nat.isCoprime_iff_coprime

private lemma infinite_pairs_iff_infinite_rat {ψ : ℕ → ℝ} {α : ℝ} :
    {aq : ℤ × ℕ | 1 ≤ aq.2 ∧ IsCoprime aq.1 (aq.2 : ℤ) ∧
        |α - (aq.1 : ℝ) / (aq.2 : ℝ)| ≤ ψ aq.2}.Infinite ↔
      {r : ℚ | |α - (r : ℝ)| ≤ ψ r.den}.Infinite := by
  let Pset : Set (ℤ × ℕ) :=
    {aq : ℤ × ℕ | 1 ≤ aq.2 ∧ IsCoprime aq.1 (aq.2 : ℤ) ∧
      |α - (aq.1 : ℝ) / (aq.2 : ℝ)| ≤ ψ aq.2}
  let Rset : Set ℚ := {r : ℚ | |α - (r : ℝ)| ≤ ψ r.den}
  change Pset.Infinite ↔ Rset.Infinite
  have hinj : Function.Injective (fun r : ℚ ↦ (r.num, r.den)) := fun r₁ r₂ h ↦
    Rat.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have himg : (fun r : ℚ ↦ (r.num, r.den)) '' Rset = Pset := by
    ext ⟨a, q⟩
    simp only [mem_image, Rset, Pset, mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨r, hr, rfl, rfl⟩
      refine ⟨r.pos, isCoprime_int_nat_iff.mpr r.reduced, ?_⟩
      simpa [Rat.cast_def] using hr
    · rintro ⟨hq, hcop, ha⟩
      let r : ℚ := ⟨a, q, Nat.pos_iff_ne_zero.mp hq, isCoprime_int_nat_iff.mp hcop⟩
      refine ⟨r, ?_, rfl, rfl⟩
      simpa [r, Rat.cast_def] using ha
  rw [← himg]
  exact ⟨fun h ↦ h.of_image _, fun h ↦ h.image hinj.injOn⟩

/-- Membership in $\mathcal{A}(\psi)$ holds if and only if $\alpha \in [0, 1)$ admits infinitely
many reduced numerator-denominator pairs $(a, q) \in \mathbb{Z} \times \mathbb{N}$ ($q \ge 1$,
$\gcd(a, q) = 1$) satisfying $|\alpha - a/q| \le \psi(q)$. -/
theorem mem_duffinSchaefferSet_iff_infinite_pairs {ψ : ℕ → ℝ} {α : ℝ} :
    α ∈ duffinSchaefferSet ψ ↔
      α ∈ Set.Ico (0 : ℝ) 1 ∧
        {aq : ℤ × ℕ | 1 ≤ aq.2 ∧ IsCoprime aq.1 (aq.2 : ℤ) ∧
          |α - (aq.1 : ℝ) / (aq.2 : ℝ)| ≤ ψ aq.2}.Infinite :=
  mem_duffinSchaefferSet_iff_infinite.trans
    (and_congr_right' infinite_denominators_iff_infinite_pairs)

/-- The Duffin–Schaeffer set $\mathcal{A}(\psi)$ equals the set of $\alpha \in [0, 1)$ having
infinitely many coprime rational approximations $|\alpha - a/q| \le \psi(q)$. -/
theorem duffinSchaefferSet_eq_setOf_infinite_pairs (ψ : ℕ → ℝ) :
    duffinSchaefferSet ψ =
      {α ∈ Set.Ico (0 : ℝ) 1 |
        {aq : ℤ × ℕ | 1 ≤ aq.2 ∧ IsCoprime aq.1 (aq.2 : ℤ) ∧
          |α - (aq.1 : ℝ) / (aq.2 : ℝ)| ≤ ψ aq.2}.Infinite} := by
  ext α
  exact mem_duffinSchaefferSet_iff_infinite_pairs

/-- Membership in $\mathcal{A}(\psi)$ holds if and only if $\alpha \in [0, 1)$ admits infinitely
many rational numbers $r \in \mathbb{Q}$ (in canonical reduced form $r = a/q$) satisfying
$|\alpha - r| \le \psi(q)$. -/
theorem mem_duffinSchaefferSet_iff_infinite_rat {ψ : ℕ → ℝ} {α : ℝ} :
    α ∈ duffinSchaefferSet ψ ↔
      α ∈ Set.Ico (0 : ℝ) 1 ∧ {r : ℚ | |α - (r : ℝ)| ≤ ψ r.den}.Infinite :=
  mem_duffinSchaefferSet_iff_infinite_pairs.trans (and_congr_right' infinite_pairs_iff_infinite_rat)

/-- Approximating $\alpha + z$ ($z \in \mathbb{Z}$) by infinitely many reduced fractions within
$\psi(q)$ is equivalent to approximating $\alpha$, justifying restriction to $\alpha \in [0, 1)$. -/
theorem infinite_coprime_approx_add_intCast_iff (ψ : ℕ → ℝ) (α : ℝ) (z : ℤ) :
    {aq : ℤ × ℕ | 1 ≤ aq.2 ∧ IsCoprime aq.1 (aq.2 : ℤ) ∧
        |(α + (z : ℝ)) - (aq.1 : ℝ) / (aq.2 : ℝ)| ≤ ψ aq.2}.Infinite ↔
      {aq : ℤ × ℕ | 1 ≤ aq.2 ∧ IsCoprime aq.1 (aq.2 : ℤ) ∧
        |α - (aq.1 : ℝ) / (aq.2 : ℝ)| ≤ ψ aq.2}.Infinite := by
  rw [← infinite_denominators_iff_infinite_pairs, ← infinite_denominators_iff_infinite_pairs]
  change {q : ℕ | 0 < q ∧ ∃ a : ℤ,
      IsCoprime a (q : ℤ) ∧ |(α + (z : ℝ)) - (a : ℝ) / (q : ℝ)| ≤ ψ q}.Infinite ↔
    {q : ℕ | 0 < q ∧ ∃ a : ℤ,
      IsCoprime a (q : ℤ) ∧ |α - (a : ℝ) / (q : ℝ)| ≤ ψ q}.Infinite
  rw [← Nat.frequently_atTop_iff_infinite, ← Nat.frequently_atTop_iff_infinite,
    ← TauCeti.mem_coprimeApproximableSet_mul_iff_frequently,
    ← TauCeti.mem_coprimeApproximableSet_mul_iff_frequently,
    TauCeti.add_intCast_mem_coprimeApproximableSet_iff]

/-- Approximating $\alpha + 1$ by infinitely many reduced fractions within $\psi(q)$ is equivalent
to approximating $\alpha$. -/
theorem infinite_coprime_approx_add_one_iff (ψ : ℕ → ℝ) (α : ℝ) :
    {aq : ℤ × ℕ | 1 ≤ aq.2 ∧ IsCoprime aq.1 (aq.2 : ℤ) ∧
        |(α + 1) - (aq.1 : ℝ) / (aq.2 : ℝ)| ≤ ψ aq.2}.Infinite ↔
      {aq : ℤ × ℕ | 1 ≤ aq.2 ∧ IsCoprime aq.1 (aq.2 : ℤ) ∧
        |α - (aq.1 : ℝ) / (aq.2 : ℝ)| ≤ ψ aq.2}.Infinite := by
  simpa using infinite_coprime_approx_add_intCast_iff ψ α 1

/-! ### Dirichlet's Theorem on $[0, 1)$ -/

/-- **Dirichlet's approximation theorem** (under standard Lean axioms): every irrational real
number $\alpha$ admits infinitely many reduced rational approximations $a/q$ ($q \ge 1$,
$\gcd(a, q) = 1$) satisfying $|\alpha - a/q| \le 1/q^2$. -/
theorem dirichlet_approx_irrational {α : ℝ} (hirr : Irrational α) :
    {aq : ℤ × ℕ | 1 ≤ aq.2 ∧ IsCoprime aq.1 (aq.2 : ℤ) ∧
      |α - (aq.1 : ℝ) / (aq.2 : ℝ)| ≤ 1 / (aq.2 : ℝ) ^ 2}.Infinite := by
  rw [infinite_pairs_iff_infinite_rat (ψ := fun q : ℕ ↦ 1 / (q : ℝ) ^ 2)]
  exact (Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hirr).mono
    fun _ hr ↦ le_of_lt (mem_ofPred_eq ▸ hr)

/-- Every irrational $\alpha \in [0, 1)$ belongs to the Duffin–Schaeffer set
$\mathcal{A}(q \mapsto 1/q^2)$. -/
theorem dirichlet_irrational_mem_duffinSchaefferSet_inv_sq {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (hirr : Irrational α) :
    α ∈ duffinSchaefferSet (fun q : ℕ ↦ 1 / (q : ℝ) ^ 2) :=
  mem_duffinSchaefferSet_iff_infinite_pairs.mpr ⟨hα, dirichlet_approx_irrational hirr⟩

/-- Unconditional full-measure base case under standard Lean axioms: at Dirichlet's rate
$\psi(q) = 1/q^2$, the Duffin–Schaeffer set $\mathcal{A}(q \mapsto 1/q^2)$ has Lebesgue measure
$1$. -/
theorem volume_duffinSchaefferSet_inv_sq :
    volume (duffinSchaefferSet (fun q : ℕ ↦ 1 / (q : ℝ) ^ 2)) = 1 := by
  have hae :
      (duffinSchaefferSet (fun q : ℕ ↦ 1 / (q : ℝ) ^ 2) : Set ℝ) =ᵐ[volume] Set.Ico 0 1 := by
    filter_upwards [(Set.countable_range ((↑) : ℚ → ℝ)).ae_notMem volume] with α hα_rat
    exact ⟨fun h ↦ duffinSchaefferSet_subset_Ico _ h, fun hα ↦
      dirichlet_irrational_mem_duffinSchaefferSet_inv_sq hα (by simpa [Irrational] using hα_rat)⟩
  rw [measure_congr hae, Real.volume_Ico]
  norm_num

/-! ### Level Measure Bounds, Disjoint-Interval Equality, and Convergent Borel–Cantelli -/

/-- For every denominator $q \ge 1$, the Lebesgue measure of $\mathcal{A}_q(\psi)$ is at most
$2\,\varphi(q)\,\psi(q)$. -/
theorem volume_duffinSchaefferLevelSet_le {ψ : ℕ → ℝ} {q : ℕ} (hq : 1 ≤ q) :
    volume (duffinSchaefferLevelSet ψ q) ≤
      ENNReal.ofReal (2 * (Nat.totient q : ℝ) * ψ q) := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq)
  rw [duffinSchaefferLevelSet_eq_coprimeResonantSet_inter_Ico]
  refine (PaperLib.DiophantineApproximation.volume_coprimeResonantSet_inter_Ico_le_of_one_le
    hq).trans_eq ?_
  congr 1
  field_simp [hqR]

/-- When $q \ge 1$ and $0 \le \psi(q) \le 1/(2q)$ so that the approximation intervals around
distinct reduced fractions $a/q$ do not overlap in $(0, 1)$, the Lebesgue measure of
$\mathcal{A}_q(\psi)$ equals $2\,\varphi(q)\,\psi(q)$. -/
theorem volume_duffinSchaefferLevelSet_eq_of_le_one_div_two_mul {ψ : ℕ → ℝ} {q : ℕ}
    (hq : 1 ≤ q) (hψ0 : 0 ≤ ψ q) (hψ : ψ q ≤ 1 / (2 * (q : ℝ))) :
    volume (duffinSchaefferLevelSet ψ q) =
      ENNReal.ofReal (2 * (Nat.totient q : ℝ) * ψ q) := by
  have hqR_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hmul_le : (q : ℝ) * ψ q ≤ 1 / 2 := by
    calc (q : ℝ) * ψ q
        ≤ (q : ℝ) * (1 / (2 * (q : ℝ))) := mul_le_mul_of_nonneg_left hψ hqR_pos.le
      _ = 1 / 2 := by field_simp [hqR_pos.ne']
  rw [duffinSchaefferLevelSet_eq_coprimeResonantSet_inter_Ico,
    PaperLib.DiophantineApproximation.volume_coprimeResonantSet_inter_Ico_eq hq
      (mul_nonneg hqR_pos.le hψ0) hmul_le]
  congr 1
  field_simp [hqR_pos.ne']

/-- If $\psi(q) \ge 0$ for all $q \ge 1$ and $\sum_q \varphi(q)\,\psi(q)$ converges, then for every
$Q \ge 1$ the measure of the tail set $\widetilde{\mathcal{A}}(Q)$ is bounded by the series tail
$2 \sum_{k=0}^\infty \varphi(Q + k)\,\psi(Q + k)$. -/
theorem volume_duffinSchaefferTailSet_le_two_mul_tsum {ψ : ℕ → ℝ}
    (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hsum : Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q))
    {Q : ℕ} (hQ : 1 ≤ Q) :
    volume (duffinSchaefferTailSet ψ Q) ≤
      ENNReal.ofReal (2 * ∑' k : ℕ, (Nat.totient (Q + k) : ℝ) * ψ (Q + k)) := by
  have htail_eq : duffinSchaefferTailSet ψ Q =
      ⋃ k : ℕ, duffinSchaefferLevelSet ψ (Q + k) := by
    ext α
    simp only [mem_duffinSchaefferTailSet_iff, mem_iUnion]
    refine ⟨fun ⟨q, hqQ, hq⟩ ↦ ⟨q - Q, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨Q + k, Nat.le_add_right Q k, hk⟩⟩
    rwa [Nat.add_sub_of_le hqQ]
  have hsum_shift : Summable (fun k : ℕ ↦ (Nat.totient (Q + k) : ℝ) * ψ (Q + k)) := by
    have h1 := (summable_nat_add_iff Q).mpr hsum
    exact h1.congr fun k ↦ by rw [add_comm]
  have hnn : ∀ k : ℕ, 0 ≤ 2 * ((Nat.totient (Q + k) : ℝ) * ψ (Q + k)) := fun k ↦
    mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) (hψ (Q + k) (by omega)))
  calc volume (duffinSchaefferTailSet ψ Q)
      = volume (⋃ k : ℕ, duffinSchaefferLevelSet ψ (Q + k)) := by rw [htail_eq]
    _ ≤ ∑' k : ℕ, volume (duffinSchaefferLevelSet ψ (Q + k)) := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * ((Nat.totient (Q + k) : ℝ) * ψ (Q + k))) := by
        refine tsum_le_tsum fun k ↦ ?_
        simpa [mul_assoc] using volume_duffinSchaefferLevelSet_le (ψ := ψ) (q := Q + k) (by omega)
    _ = ENNReal.ofReal (∑' k : ℕ, 2 * ((Nat.totient (Q + k) : ℝ) * ψ (Q + k))) :=
        (ENNReal.ofReal_tsum_of_nonneg hnn (hsum_shift.mul_left 2)).symm
    _ = ENNReal.ofReal (2 * ∑' k : ℕ, (Nat.totient (Q + k) : ℝ) * ψ (Q + k)) := by
        rw [tsum_mul_left]

/-- Under convergence of $\sum_q \varphi(q)\,\psi(q)$, the Lebesgue measure of the tail set
$\widetilde{\mathcal{A}}(Q)$ tends to $0$ as $Q \to \infty$. -/
theorem tendsto_volume_duffinSchaefferTailSet_zero {ψ : ℕ → ℝ}
    (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hsum : Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q)) :
    Tendsto (fun Q : ℕ ↦ volume (duffinSchaefferTailSet ψ Q)) atTop (𝓝 0) := by
  let f : ℕ → ℝ := fun q ↦ (Nat.totient q : ℝ) * ψ q
  have htail_zero : Tendsto (fun Q : ℕ ↦ ∑' k : ℕ, f (Q + k)) atTop (𝓝 0) := by
    refine (tendsto_sum_nat_add f).congr fun Q ↦ tsum_congr fun k ↦ ?_
    rw [add_comm]
  have hupper_zero :
      Tendsto (fun Q : ℕ ↦ ENNReal.ofReal (2 * ∑' k : ℕ, f (Q + k))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun Q : ℕ ↦ 2 * ∑' k : ℕ, f (Q + k)) atTop (𝓝 0) := by
      simpa using htail_zero.const_mul 2
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_zero
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop 1] with Q hQ
  exact volume_duffinSchaefferTailSet_le_two_mul_tsum hψ hsum hQ

/-- **Convergent Borel–Cantelli part of the Duffin–Schaeffer problem** (in Lean with standard
axioms): if $\psi(q) \ge 0$ for all $q \ge 1$ and $\sum_q \varphi(q)\,\psi(q)$ converges, then the
Duffin–Schaeffer set $\mathcal{A}(\psi)$ has Lebesgue measure $0$. -/
theorem volume_duffinSchaefferSet_eq_zero_of_summable {ψ : ℕ → ℝ}
    (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hsum : Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q)) :
    volume (duffinSchaefferSet ψ) = 0 := by
  have hle_tail : ∀ᶠ Q : ℕ in atTop,
      volume (duffinSchaefferSet ψ) ≤ volume (duffinSchaefferTailSet ψ Q) := by
    filter_upwards [eventually_ge_atTop 1] with Q hQ
    refine measure_mono fun α hα ↦ ?_
    exact mem_iInter₂.mp hα Q hQ
  exact nonpos_iff_eq_zero.mp
    (ge_of_tendsto (tendsto_volume_duffinSchaefferTailSet_zero hψ hsum) hle_tail)

/-! ### Koukoulopoulos–Maynard Resolution of the Duffin–Schaeffer Conjecture and Zero–One Law -/

/-- **Koukoulopoulos–Maynard Theorem on the Duffin–Schaeffer Set**: if $\psi : \mathbb{N} \to
\mathbb{R}$ satisfies $\psi(q) \ge 0$ for all $q \ge 1$ and $\sum_q \varphi(q)\,\psi(q)$ diverges,
then the Duffin–Schaeffer set $\mathcal{A}(\psi)$ has Lebesgue measure $1$. -/
theorem koukoulopoulos_maynard_duffinSchaefferSet {ψ : ℕ → ℝ}
    (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hdiv : ¬ Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q)) :
    volume (duffinSchaefferSet ψ) = 1 := by
  rw [duffinSchaefferSet_eq_coprimeApproximableSet_inter_Ico]
  exact PaperLib.DiophantineApproximation.koukoulopoulos_maynard_duffin_schaeffer_mul hψ hdiv

/-- **Koukoulopoulos–Maynard Theorem**: if $\psi : \mathbb{N} \to \mathbb{R}$ satisfies
$\psi(q) \ge 0$ for all $q \ge 1$ and $\sum_q \varphi(q)\,\psi(q)$ diverges, then the set of
$\alpha \in [0, 1)$ admitting infinitely many reduced rational approximations
$|\alpha - a/q| \le \psi(q)$ with $(a, q) = 1$ has Lebesgue measure $1$. -/
theorem koukoulopoulos_maynard_theorem {ψ : ℕ → ℝ}
    (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hdiv : ¬ Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q)) :
    volume
      {α ∈ Set.Ico (0 : ℝ) 1 |
        {aq : ℤ × ℕ | 1 ≤ aq.2 ∧ IsCoprime aq.1 (aq.2 : ℤ) ∧
          |α - (aq.1 : ℝ) / (aq.2 : ℝ)| ≤ ψ aq.2}.Infinite} = 1 := by
  rw [← duffinSchaefferSet_eq_setOf_infinite_pairs]
  exact koukoulopoulos_maynard_duffinSchaefferSet hψ hdiv

/-- Nonnegative-real (`NNReal`-valued) formulation of the Koukoulopoulos–Maynard theorem for
$\psi : \mathbb{N} \to \mathbb{R}_{\ge 0}$ with divergent series $\sum_q \varphi(q)\,\psi(q)$. -/
theorem koukoulopoulos_maynard_nnreal (ψ : ℕ → ℝ≥0)
    (hdiv : ¬ Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * (ψ q : ℝ))) :
    volume (duffinSchaefferSet (fun q ↦ (ψ q : ℝ))) = 1 :=
  koukoulopoulos_maynard_duffinSchaefferSet (fun q _ ↦ (ψ q).coe_nonneg) hdiv

/-- **Gallagher's Zero–One Law**: for every function $\psi : \mathbb{N} \to \mathbb{R}$ satisfying
$\psi(q) \ge 0$ for $q \ge 1$, the Lebesgue measure of $\mathcal{A}(\psi)$ is either $0$ or $1$. -/
theorem gallagher_zero_one_law {ψ : ℕ → ℝ} (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q) :
    volume (duffinSchaefferSet ψ) = 0 ∨ volume (duffinSchaefferSet ψ) = 1 := by
  by_cases hsum : Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q)
  · exact Or.inl (volume_duffinSchaefferSet_eq_zero_of_summable hψ hsum)
  · exact Or.inr (koukoulopoulos_maynard_duffinSchaefferSet hψ hsum)

/-- **Complete Duffin–Schaeffer Measure Dichotomy**: for $\psi(q) \ge 0$ ($q \ge 1$), the
Duffin–Schaeffer set $\mathcal{A}(\psi)$ has Lebesgue measure $1$ if and only if
$\sum_q \varphi(q)\,\psi(q)$ diverges, and Lebesgue measure $0$ if and only if
$\sum_q \varphi(q)\,\psi(q)$ converges. -/
theorem duffin_schaeffer_dichotomy {ψ : ℕ → ℝ} (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q) :
    (volume (duffinSchaefferSet ψ) = 1 ↔
      ¬ Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q)) ∧
    (volume (duffinSchaefferSet ψ) = 0 ↔
      Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * ψ q)) := by
  refine ⟨⟨fun h1 hsum ↦ one_ne_zero (h1.symm.trans
      (volume_duffinSchaefferSet_eq_zero_of_summable hψ hsum)),
    koukoulopoulos_maynard_duffinSchaefferSet hψ⟩,
    ⟨fun h0 ↦ by_contra fun hdiv ↦
      one_ne_zero ((koukoulopoulos_maynard_duffinSchaefferSet hψ hdiv).symm.trans h0),
    volume_duffinSchaefferSet_eq_zero_of_summable hψ⟩⟩

/-! ### Prime-Supported Non-Monotonic Witness -/

/-- Prime-supported non-monotonic approximation function defined by $\psi(p) = 1/p^2$ on prime
denominators $p$ and $\psi(q) = 0$ on composite denominators and $0, 1$. -/
noncomputable def primeSupportedApprox (q : ℕ) : ℝ :=
  if q.Prime then 1 / (q : ℝ) ^ 2 else 0

/-- Explicit piecewise formula for `primeSupportedApprox`. -/
theorem primeSupportedApprox_def (q : ℕ) :
    primeSupportedApprox q = if q.Prime then 1 / (q : ℝ) ^ 2 else 0 := by
  rfl

/-- Value of `primeSupportedApprox` at a prime denominator $p$. -/
@[simp]
theorem primeSupportedApprox_of_prime {p : ℕ} (hp : p.Prime) :
    primeSupportedApprox p = 1 / (p : ℝ) ^ 2 := by
  simp [primeSupportedApprox, hp]

/-- Value of `primeSupportedApprox` at a non-prime denominator $q$. -/
@[simp]
theorem primeSupportedApprox_of_not_prime {q : ℕ} (hq : ¬ q.Prime) :
    primeSupportedApprox q = 0 := by
  simp [primeSupportedApprox, hq]

/-- `primeSupportedApprox` is everywhere nonnegative. -/
theorem primeSupportedApprox_nonneg (q : ℕ) : 0 ≤ primeSupportedApprox q := by
  dsimp only [primeSupportedApprox]
  split_ifs
  · positivity
  · exact le_rfl

/-- For every positive denominator $q \ge 1$, `primeSupportedApprox q ≤ 1 / (2 * q)`, so the
level-$q$ intervals in $\mathcal{A}_q(\psi)$ are pairwise disjoint in $(0, 1)$. -/
theorem primeSupportedApprox_le_one_div_two_mul {q : ℕ} (hq : 1 ≤ q) :
    primeSupportedApprox q ≤ 1 / (2 * (q : ℝ)) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  dsimp only [primeSupportedApprox]
  split_ifs with hp
  · have hp2 : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr hp.two_le
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  · positivity

/-- Exact level-$q$ Lebesgue measure formula for `primeSupportedApprox` at every $q \ge 1$. -/
theorem volume_duffinSchaefferLevelSet_primeSupportedApprox {q : ℕ} (hq : 1 ≤ q) :
    volume (duffinSchaefferLevelSet primeSupportedApprox q) =
      ENNReal.ofReal (2 * (Nat.totient q : ℝ) * primeSupportedApprox q) :=
  volume_duffinSchaefferLevelSet_eq_of_le_one_div_two_mul hq
    (primeSupportedApprox_nonneg q) (primeSupportedApprox_le_one_div_two_mul hq)

/-- `primeSupportedApprox q` tends to $0$ as $q \to \infty$. -/
theorem tendsto_primeSupportedApprox_zero :
    Tendsto primeSupportedApprox atTop (𝓝 0) := by
  have hinv_zero : Tendsto (fun q : ℕ ↦ 1 / (2 * (q : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)).congr
      fun q ↦ by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_zero
    (Eventually.of_forall primeSupportedApprox_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  exact primeSupportedApprox_le_one_div_two_mul hq

/-- `primeSupportedApprox` is not antitone on $\{q \in \mathbb{N} : q \ge 1\}$, showing that the
Koukoulopoulos–Maynard theorem applies beyond monotone approximation functions. -/
theorem not_antitoneOn_primeSupportedApprox :
    ¬ AntitoneOn primeSupportedApprox (Set.Ici 1) := by
  intro hant
  have hle : primeSupportedApprox 5 ≤ primeSupportedApprox 4 :=
    hant (by simp : (4 : ℕ) ∈ Set.Ici 1) (by simp : (5 : ℕ) ∈ Set.Ici 1) (by omega)
  have h4 : ¬ (4 : ℕ).Prime := by decide
  have h5 : (5 : ℕ).Prime := by decide
  rw [primeSupportedApprox_of_prime h5, primeSupportedApprox_of_not_prime h4] at hle
  norm_num at hle

/-- The totient-weighted series $\sum_{q=0}^\infty \varphi(q)\,\mathrm{primeSupportedApprox}(q)$
diverges (proved under standard Lean axioms from the divergence of $\sum_{p\text{ prime}} 1/p$).
-/
theorem not_summable_totient_mul_primeSupportedApprox :
    ¬ Summable (fun q : ℕ ↦ (Nat.totient q : ℝ) * primeSupportedApprox q) := by
  intro hsum
  refine not_summable_one_div_on_primes
    (Summable.of_nonneg_of_le
      (fun q ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) q)
      (fun q ↦ ?_) (hsum.mul_left 2))
  by_cases hq : q.Prime
  · have hq1 : 1 ≤ q := hq.one_le
    have hq2 : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr hq.two_le
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
    rw [Set.indicator_of_mem hq, primeSupportedApprox_of_prime hq, Nat.totient_prime hq,
      Nat.cast_sub hq1, Nat.cast_one]
    have hnum : (q : ℝ) ≤ 2 * ((q : ℝ) - 1) := by linarith
    calc (1 : ℝ) / (q : ℝ)
        = (q : ℝ) / (q : ℝ) ^ 2 := by field_simp [hqR.ne']
      _ ≤ (2 * ((q : ℝ) - 1)) / (q : ℝ) ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 2 * (((q : ℝ) - 1) * (1 / (q : ℝ) ^ 2)) := by ring
  · rw [Set.indicator_of_notMem hq, primeSupportedApprox_of_not_prime hq, mul_zero, mul_zero]

/-- Applying the Koukoulopoulos–Maynard theorem to the non-monotonic prime-supported function
$\psi(q) = \mathbf{1}_{q\text{ prime}} / q^2$ yields $\mathrm{vol}(\mathcal{A}(\psi)) = 1$:
Lebesgue-almost every $\alpha \in [0, 1)$ admits infinitely many prime denominators $p$ and
numerators $a$ not divisible by $p$ with $|\alpha - a/p| \le 1/p^2$. -/
theorem volume_duffinSchaefferSet_primeSupportedApprox :
    volume (duffinSchaefferSet primeSupportedApprox) = 1 :=
  koukoulopoulos_maynard_duffinSchaefferSet
    (fun q _ ↦ primeSupportedApprox_nonneg q)
    not_summable_totient_mul_primeSupportedApprox

end Papers.arxiv_2207_03463
