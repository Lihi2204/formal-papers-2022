module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald G. Ferschweiler, Ryan Blair,
   Alexander R. Klotz, "Percolation and Dissolution of Borromean Networks", arXiv:2206.13571
   (v1), https://arxiv.org/abs/2206.13571, DOI: https://doi.org/10.1103/PhysRevE.107.024304.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13571.ZiffAndLocalization
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hopf Percolation Comparison, Ziff Monotonicity, and Dissolution Ratios

Formalizes the isolated Hopf singlet ($P_{1H}$) and triplet ($P_{3H}$) dissolution probabilities
on the square lattice, $\mathbb{Z}^2$-localization equivalences and infinite-lattice Bernoulli
probabilities for $3 \times 3$ and $5 \times 5$ Hopf clusters, strict monotonicity and unique
root bracketing for Ziff's bridge probability, singlet dominance ($P_{1H} < P_{1B}$), exact
triplet-to-singlet ratio dominance ($P_{3B}/P_{1B} < P_{3H}/P_{1H}$), component mass-fraction
crossing, and the $q = 2/5$ ratio evaluation under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2206.13571».hopfSingletProb`, `Papers.«arxiv-2206.13571».hopfTripletProb`,
  `Papers.«arxiv-2206.13571».IsIsolatedHopf3x3`, `Papers.«arxiv-2206.13571».IsHopfComponent`,
  `Papers.«arxiv-2206.13571».isIsolatedHopf3x3_iff_Z2`,
  `Papers.«arxiv-2206.13571».isHopfComponent_hopfTromino_iff_Z2`,
  `Papers.«arxiv-2206.13571».bernoulliHomMeasure_real_isolatedHopf3x3`,
  `Papers.«arxiv-2206.13571».bernoulliHomMeasure_real_Z2_hopfSinglet`,
  `Papers.«arxiv-2206.13571».bernoulliHomMeasure_real_hopfTrominoUnion`,
  `Papers.«arxiv-2206.13571».bernoulliHomMeasure_real_Z2_hopfTriplet`,
  `Papers.«arxiv-2206.13571».bernoulliHomMeasure_real_Z2_hopfTriplet_cluster`: Hopf isolated
  singlet and triplet probabilities and $\mathbb{Z}^2$ cluster localization.
- `Papers.«arxiv-2206.13571».ziffDoubletToTripletProb_strictMonoOn`,
  `Papers.«arxiv-2206.13571».ziffDoubletToTripletProb_bracket`,
  `Papers.«arxiv-2206.13571».ziffDoubletToTripletProb_unique_root`: strict monotonicity on
  $[0, 1]$, root bracket $(0.6004, 0.6005)$, and uniqueness for $q^2(1 - (1 - q)^4) = 0.5927^2$.
- `Papers.«arxiv-2206.13571».hopfSingletProb_lt_borromeanSingletProb`,
  `Papers.«arxiv-2206.13571».borromeanTripletToSingletRatio_lt_hopf`,
  `Papers.«arxiv-2206.13571».borromeanTripletToSingletRatio_lt_three_div_25`,
  `Papers.«arxiv-2206.13571».hopfTripletToSingletRatio_lt_one_fifth`,
  `Papers.«arxiv-2206.13571».tripletToSingletRatio_at_two_fifths`: global ratio bounds and exact
  $q = 2/5$ evaluation.
- `Papers.«arxiv-2206.13571».borromeanTripletMassFrac`,
  `Papers.«arxiv-2206.13571».hopfTripletMassFrac`,
  `Papers.«arxiv-2206.13571».borromeanTripletProb_sub_hopfTripletProb`,
  `Papers.«arxiv-2206.13571».exists_tripletMassFrac_crossing`: triplet mass-fraction comparison
  and intermediate-value crossing on $(1/10, 2/5)$.

## Source correspondence

- `main.tex` (`arXiv:2206.13571v1`), Section III.A (line 183),
  Section III.C (lines 217–219), and Figure 6 (`\label{fig:dissol}`).

## Formalization notes

- Section III.C (`main.tex:219`, `arXiv:2206.13571v1`): the prose description of the
  triplet-to-singlet ratio peaks near $q = 0.4$ states $20\%$ for Borromean networks and $10\%$
  for Hopf networks, interchanging the two curves shown in Figure 6 (right panel). In fact,
  $P_{3B}/P_{1B} < P_{3H}/P_{1H}$ and $P_{3B}/P_{1B} < 3/25$ on all of $(0, 1)$, and at
  $q = 2/5$ the ratios are $415152/4053125 < 11/100$ (Borromean) and $2808/15625 > 17/100$
  (Hopf). Formalized in `Papers.«arxiv-2206.13571».borromeanTripletToSingletRatio_lt_hopf`,
  `Papers.«arxiv-2206.13571».borromeanTripletToSingletRatio_lt_three_div_25`, and
  `Papers.«arxiv-2206.13571».tripletToSingletRatio_at_two_fifths`.
-/

public section

namespace Papers.arxiv_2206_13571

open Combinatorics.Grid ProbabilityTheory SimpleGraph

/-! ### Hopf singlet and triplet probabilities $P_{1H}, P_{3H}$ and $\mathbb{Z}^2$ localization -/

section HopfProbabilities

/-- Isolated Hopf singlet probability $P_{1H}(p, q) = q p^4$ on the square lattice. -/
def hopfSingletProb (p q : ℝ) : ℝ :=
  q * p ^ 4

/-- Definitional expansion of `hopfSingletProb`. -/
theorem hopfSingletProb_def (p q : ℝ) :
    hopfSingletProb p q = q * p ^ 4 := by
  unfold hopfSingletProb; rfl

/-- Isolated Hopf triplet probability $P_{3H}(p, q) = 2 q^3 p^7 (2 + p)$ on the square lattice. -/
def hopfTripletProb (p q : ℝ) : ℝ :=
  2 * q ^ 3 * p ^ 7 * (2 + p)

/-- Definitional expansion of `hopfTripletProb`. -/
theorem hopfTripletProb_def (p q : ℝ) :
    hopfTripletProb p q = 2 * q ^ 3 * p ^ 7 * (2 + p) := by
  unfold hopfTripletProb; rfl

/-- Predicate on $\mathrm{Fin}\,3 \times \mathrm{Fin}\,3 \to \mathrm{Bool}$ asserting that the
central site $(1, 1)$ is occupied and has no neighbors in `hopfRectGraph ω`. -/
def IsIsolatedHopf3x3 (ω : Fin 3 × Fin 3 → Bool) : Prop :=
  ∃ h : ω (1, 1) = true, ∀ v : RectOccupiedSite ω, ¬ (hopfRectGraph ω).Adj ⟨(1, 1), h⟩ v

/-- Definitional expansion of `IsIsolatedHopf3x3`. -/
theorem isIsolatedHopf3x3_def (ω : Fin 3 × Fin 3 → Bool) :
    IsIsolatedHopf3x3 ω ↔
      ∃ h : ω (1, 1) = true, ∀ v : RectOccupiedSite ω, ¬ (hopfRectGraph ω).Adj ⟨(1, 1), h⟩ v :=
  Iff.rfl

/-- Decidability of `IsIsolatedHopf3x3`. -/
instance instDecidablePredIsIsolatedHopf3x3 : DecidablePred IsIsolatedHopf3x3 :=
  fun ω ↦ inferInstanceAs
    (Decidable (∃ h : ω (1, 1) = true,
      ∀ v : RectOccupiedSite ω, ¬ (hopfRectGraph ω).Adj ⟨(1, 1), h⟩ v))

/-- Outer orthogonal grid boundary of $S \subseteq \mathrm{Fin}\,m \times \mathrm{Fin}\,n$:
all cells outside $S$ adjacent in `rectGridGraph m n` to at least one cell of $S$. -/
def rectGridBoundary {m n : ℕ} (S : Finset (Fin m × Fin n)) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun y ↦ y ∉ S ∧ ∃ x ∈ S, (rectGridGraph m n).Adj x y

/-- Definitional expansion of `rectGridBoundary`. -/
theorem rectGridBoundary_def {m n : ℕ} (S : Finset (Fin m × Fin n)) :
    rectGridBoundary S =
      Finset.univ.filter fun y ↦ y ∉ S ∧ ∃ x ∈ S, (rectGridGraph m n).Adj x y := by
  unfold rectGridBoundary; rfl

/-- Membership characterization for `rectGridBoundary`. -/
@[simp] theorem mem_rectGridBoundary_iff {m n : ℕ} {S : Finset (Fin m × Fin n)}
    {y : Fin m × Fin n} :
    y ∈ rectGridBoundary S ↔ y ∉ S ∧ ∃ x ∈ S, (rectGridGraph m n).Adj x y := by
  simp [rectGridBoundary_def]

/-- Predicate asserting that $S \subseteq \mathrm{Fin}\,m \times \mathrm{Fin}\,n$ is an isolated
connected cluster in `hopfRectGraph ω`: all sites of $S$ are occupied, mutually reachable in
`hopfRectGraph ω`, and have no occupied orthogonal neighbors outside $S$. -/
def IsHopfComponent {m n : ℕ} (S : Finset (Fin m × Fin n))
    (ω : Fin m × Fin n → Bool) : Prop :=
  (∀ x ∈ S, ω x = true) ∧
    (∀ x ∈ S, ∀ y ∈ S, ∀ (hx : ω x = true) (hy : ω y = true),
      (hopfRectGraph ω).Reachable ⟨x, hx⟩ ⟨y, hy⟩) ∧
    (∀ x ∈ S, ∀ y ∉ S, ω y = true → ¬ (rectGridGraph m n).Adj x y)

/-- Definitional expansion of `IsHopfComponent`. -/
theorem isHopfComponent_def {m n : ℕ} (S : Finset (Fin m × Fin n))
    (ω : Fin m × Fin n → Bool) :
    IsHopfComponent S ω ↔
      (∀ x ∈ S, ω x = true) ∧
        (∀ x ∈ S, ∀ y ∈ S, ∀ (hx : ω x = true) (hy : ω y = true),
          (hopfRectGraph ω).Reachable ⟨x, hx⟩ ⟨y, hy⟩) ∧
        (∀ x ∈ S, ∀ y ∉ S, ω y = true → ¬ (rectGridGraph m n).Adj x y) :=
  Iff.rfl

/-- Connected-component characterization of `IsHopfComponent`: if $x_0 \in S$, then
`IsHopfComponent S ω` holds if and only if all sites of $S$ are occupied and the connected
component of $x_0$ in `hopfRectGraph ω` has vertex set $S$. -/
theorem isHopfComponent_iff_reachable {m n : ℕ} {S : Finset (Fin m × Fin n)}
    {x₀ : Fin m × Fin n} (hx₀ : x₀ ∈ S) (ω : Fin m × Fin n → Bool) :
    IsHopfComponent S ω ↔
      ∃ hocc : ∀ x ∈ S, ω x = true, ∀ v : RectOccupiedSite ω,
        (hopfRectGraph ω).Reachable ⟨x₀, hocc x₀ hx₀⟩ v ↔ v.1 ∈ S := by
  constructor
  · rintro ⟨hocc, hreachS, hclosed⟩
    refine ⟨hocc, fun v ↦ ⟨fun hreach ↦ ?_, fun hvS ↦ hreachS x₀ hx₀ v.1 hvS _ v.2⟩⟩
    have walk_mem : ∀ {u w : RectOccupiedSite ω},
        (hopfRectGraph ω).Walk u w → u.1 ∈ S → w.1 ∈ S := by
      intro u w walk huS
      induction walk with
      | nil => exact huS
      | @cons p q r hpq _ ih =>
        refine ih ?_
        by_contra hqS
        exact hclosed p.1 huS q.1 hqS q.2 (hopfRectGraph_adj.mp hpq)
    rcases hreach with ⟨w⟩
    exact walk_mem w hx₀
  · rintro ⟨hocc, hreach⟩
    refine ⟨hocc, fun x hxS y hyS hx hy ↦ ?_, fun x hxS y hyS hy hadj ↦ ?_⟩
    · exact ((hreach ⟨x, hx⟩).mpr hxS).symm.trans ((hreach ⟨y, hy⟩).mpr hyS)
    · have hxr : (hopfRectGraph ω).Reachable ⟨x₀, hocc x₀ hx₀⟩ ⟨x, hocc x hxS⟩ :=
        (hreach ⟨x, hocc x hxS⟩).mpr hxS
      have hadj' : (hopfRectGraph ω).Adj ⟨x, hocc x hxS⟩ ⟨y, hy⟩ :=
        hopfRectGraph_adj.mpr hadj
      exact hyS ((hreach ⟨y, hy⟩).mp (hxr.trans hadj'.reachable))

/-- Localization equivalence on $\mathbb{Z} \times \mathbb{Z}$: a site $v$ is occupied and
isolated in `hopfGraphZ2 ω` if and only if the restriction of $\omega$ to the centered
$3 \times 3$ box $[v_1 - 1, v_1 + 1] \times [v_2 - 1, v_2 + 1]$ satisfies `IsIsolatedHopf3x3`. -/
theorem isIsolatedHopf3x3_iff_Z2 (ω : ℤ × ℤ → Bool) (v : ℤ × ℤ) :
    (∃ h : ω v = true, ∀ w : OccupiedSite ω, ¬ (hopfGraphZ2 ω).Adj ⟨v, h⟩ w) ↔
      IsIsolatedHopf3x3
        (fun u : Fin 3 × Fin 3 ↦ ω (v.1 + (u.1 : ℤ) - 1, v.2 + (u.2 : ℤ) - 1)) := by
  let shift : Fin 3 × Fin 3 → ℤ × ℤ := fun u ↦ (v.1 + (u.1 : ℤ) - 1, v.2 + (u.2 : ℤ) - 1)
  let ω₃ : Fin 3 × Fin 3 → Bool := fun u ↦ ω (shift u)
  have h11 : shift (1, 1) = v := by ext <;> simp [shift]
  have hadj_iff : ∀ a b : Fin 3 × Fin 3,
      (rectGridGraph 3 3).Adj a b ↔ gridGraphZ2.Adj (shift a) (shift b) := by
    intro a b
    rw [rectGridGraph_adj, rectGridDist_def, gridGraphZ2_adj]
    dsimp only [shift]
    omega
  rw [isIsolatedHopf3x3_def]
  constructor
  · rintro ⟨hv, hadj⟩
    refine ⟨by simpa [ω₃, h11] using hv, fun w hw ↦ ?_⟩
    have hgrid := (hadj_iff (1, 1) w.1).mp (hopfRectGraph_adj.mp hw)
    rw [h11] at hgrid
    exact hadj ⟨shift w.1, w.2⟩ (hopfGraphZ2_adj.mpr hgrid)
  · rintro ⟨hv', hadj⟩
    refine ⟨by simpa [ω₃, h11] using hv', fun w hw ↦ ?_⟩
    have hgrid := hopfGraphZ2_adj.mp hw
    rw [gridGraphZ2_adj] at hgrid
    dsimp only at hgrid
    let w' : Fin 3 × Fin 3 :=
      (⟨(w.1.1 - v.1 + 1).toNat, by omega⟩, ⟨(w.1.2 - v.2 + 1).toNat, by omega⟩)
    have hw_eq : shift w' = w.1 := by ext <;> dsimp [shift, w'] <;> omega
    have hradj : (rectGridGraph 3 3).Adj (1, 1) w' :=
      (hadj_iff (1, 1) w').mpr (by rw [h11, hw_eq, gridGraphZ2_adj]; exact hgrid)
    exact hadj ⟨w', by change ω (shift w') = true; rw [hw_eq]; exact w.2⟩
      (hopfRectGraph_adj.mpr hradj)

private lemma isHopfComponent_eq_cylinder_of_star {m n : ℕ} {S : Finset (Fin m × Fin n)}
    {c : Fin m × Fin n} (hc : c ∈ S)
    (hstar : ∀ x ∈ S, x ≠ c → (rectGridGraph m n).Adj c x) :
    {ω : Fin m × Fin n → Bool | IsHopfComponent S ω} =
      cylinderEvent S (rectGridBoundary S) := by
  ext ω
  simp only [Set.mem_ofPred_eq, isHopfComponent_def, mem_cylinderEvent_iff,
    mem_rectGridBoundary_iff]
  constructor
  · rintro ⟨hocc, _, hclosed⟩
    refine ⟨hocc, fun y ⟨hyS, x, hxS, hadj⟩ ↦ ?_⟩
    by_contra hy
    exact hclosed x hxS y hyS (Bool.eq_true_of_not_eq_false hy) hadj
  · rintro ⟨hocc, hbound⟩
    refine ⟨hocc, fun x hxS y hyS hx hy ↦ ?_, fun x hxS y hyS hy hadj ↦ ?_⟩
    · have hcx : (hopfRectGraph ω).Reachable ⟨c, hocc c hc⟩ ⟨x, hx⟩ := by
        by_cases hxc : x = c
        · subst hxc; exact SimpleGraph.Reachable.refl _
        · exact (hopfRectGraph_adj.mpr (hstar x hxS hxc)).reachable
      have hcy : (hopfRectGraph ω).Reachable ⟨c, hocc c hc⟩ ⟨y, hy⟩ := by
        by_cases hyc : y = c
        · subst hyc; exact SimpleGraph.Reachable.refl _
        · exact (hopfRectGraph_adj.mpr (hstar y hyS hyc)).reachable
      exact hcx.symm.trans hcy
    · have hyf := hbound y ⟨hyS, x, hxS, hadj⟩
      simp [hy] at hyf

/-- Under $\mathbb{P}_q$ on $\mathrm{Fin}\,3 \times \mathrm{Fin}\,3$, the probability that the
central site $(1, 1)$ is an isolated Hopf singlet equals $P_{1H}(1 - q, q) = q (1 - q)^4$. -/
theorem bernoulliHomMeasure_real_isolatedHopf3x3 (q : unitInterval) :
    (bernoulliHomMeasure (Fin 3 × Fin 3) q).real {ω | IsIsolatedHopf3x3 ω} =
      hopfSingletProb (1 - (q : ℝ)) (q : ℝ) := by
  let S : Finset (Fin 3 × Fin 3) := {(1, 1)}
  have hcomp : {ω : Fin 3 × Fin 3 → Bool | IsIsolatedHopf3x3 ω} =
      {ω : Fin 3 × Fin 3 → Bool | IsHopfComponent S ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, isIsolatedHopf3x3_def, isHopfComponent_def,
      hopfRectGraph_adj, S, Finset.mem_singleton, forall_eq]
    refine ⟨fun ⟨h11, hadj⟩ ↦ ⟨h11, fun _ _ ↦ SimpleGraph.Reachable.refl _,
      fun y _ hy hgrid ↦ hadj ⟨y, hy⟩ hgrid⟩,
      fun ⟨h11, _, hclosed⟩ ↦ ⟨h11, fun v hgrid ↦ hclosed v.1 (by
        intro h; rw [h] at hgrid; exact (rectGridGraph 3 3).loopless.irrefl _ hgrid) v.2 hgrid⟩⟩
  have hdisj : Disjoint S (rectGridBoundary S) :=
    Finset.disjoint_left.mpr fun _ hx hb ↦ (mem_rectGridBoundary_iff.mp hb).1 hx
  rw [hcomp, isHopfComponent_eq_cylinder_of_star (by decide : (1, 1) ∈ S) (by decide),
    bernoulliHomMeasure_real_cylinder q hdisj,
    (by decide : S.card = 1), (by decide : (rectGridBoundary S).card = 4), hopfSingletProb_def]
  ring

/-- Under the infinite-lattice product measure $\mathbb{P}_q$ on $\mathbb{Z} \times \mathbb{Z}$,
the probability that a site $v$ is an isolated vertex in `hopfGraphZ2` equals
$P_{1H}(1 - q, q) = q (1 - q)^4$. -/
theorem bernoulliHomMeasure_real_Z2_hopfSinglet (q : unitInterval) (v : ℤ × ℤ) :
    (bernoulliHomMeasure (ℤ × ℤ) q).real
        {ω | ∃ h : ω v = true, ∀ w : OccupiedSite ω, ¬ (hopfGraphZ2 ω).Adj ⟨v, h⟩ w} =
      hopfSingletProb (1 - (q : ℝ)) (q : ℝ) := by
  let f : Fin 3 × Fin 3 → ℤ × ℤ := fun u ↦ (v.1 + (u.1 : ℤ) - 1, v.2 + (u.2 : ℤ) - 1)
  have hf : Function.Injective f := fun a b hab ↦ by
    simp only [f, Prod.mk.injEq] at hab
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have heq : {ω : ℤ × ℤ → Bool |
      ∃ h : ω v = true, ∀ w : OccupiedSite ω, ¬ (hopfGraphZ2 ω).Adj ⟨v, h⟩ w} =
      {ω : ℤ × ℤ → Bool | (fun u ↦ ω (f u)) ∈ {ω₃ | IsIsolatedHopf3x3 ω₃}} := by
    ext ω; exact isIsolatedHopf3x3_iff_Z2 ω v
  rw [heq, bernoulliHomMeasure_real_preimage_comp_injective q hf,
    bernoulliHomMeasure_real_isolatedHopf3x3]

/-- Vertical straight tromino $\{(1, 2), (2, 2), (3, 2)\}$ centered at $(2, 2)$ on
$\mathrm{Fin}\,5 \times \mathrm{Fin}\,5$. -/
def hopfTrominoV : Finset (Fin 5 × Fin 5) := {(1, 2), (2, 2), (3, 2)}

/-- Horizontal straight tromino $\{(2, 1), (2, 2), (2, 3)\}$ centered at $(2, 2)$ on
$\mathrm{Fin}\,5 \times \mathrm{Fin}\,5$. -/
def hopfTrominoH : Finset (Fin 5 × Fin 5) := {(2, 1), (2, 2), (2, 3)}

/-- Up-right L-tromino $\{(2, 2), (1, 2), (2, 3)\}$ with corner at $(2, 2)$ on
$\mathrm{Fin}\,5 \times \mathrm{Fin}\,5$. -/
def hopfTrominoUR : Finset (Fin 5 × Fin 5) := {(2, 2), (1, 2), (2, 3)}

/-- Up-left L-tromino $\{(2, 2), (1, 2), (2, 1)\}$ with corner at $(2, 2)$ on
$\mathrm{Fin}\,5 \times \mathrm{Fin}\,5$. -/
def hopfTrominoUL : Finset (Fin 5 × Fin 5) := {(2, 2), (1, 2), (2, 1)}

/-- Down-right L-tromino $\{(2, 2), (3, 2), (2, 3)\}$ with corner at $(2, 2)$ on
$\mathrm{Fin}\,5 \times \mathrm{Fin}\,5$. -/
def hopfTrominoDR : Finset (Fin 5 × Fin 5) := {(2, 2), (3, 2), (2, 3)}

/-- Down-left L-tromino $\{(2, 2), (3, 2), (2, 1)\}$ with corner at $(2, 2)$ on
$\mathrm{Fin}\,5 \times \mathrm{Fin}\,5$. -/
def hopfTrominoDL : Finset (Fin 5 × Fin 5) := {(2, 2), (3, 2), (2, 1)}

/-- The $6$ canonical $3$-ominoes anchored at $(2, 2)$ on
$\mathrm{Fin}\,5 \times \mathrm{Fin}\,5$: $2$ straight trominoes centered at $(2, 2)$ and $4$
L-trominoes with right-angle corner at $(2, 2)$. -/
def anchoredHopfTrominoes : Finset (Finset (Fin 5 × Fin 5)) :=
  {hopfTrominoV, hopfTrominoH, hopfTrominoUR, hopfTrominoUL, hopfTrominoDR, hopfTrominoDL}

/-- Definitional expansion of `anchoredHopfTrominoes`. -/
theorem anchoredHopfTrominoes_def :
    anchoredHopfTrominoes =
      {hopfTrominoV, hopfTrominoH, hopfTrominoUR, hopfTrominoUL,
        hopfTrominoDR, hopfTrominoDL} := by
  unfold anchoredHopfTrominoes; rfl

/-- Every anchored tromino $T \in \mathrm{anchoredHopfTrominoes}$ together with its outer
orthogonal boundary lies inside the $13$-site Manhattan ball of radius $2$ around $(2, 2)$. -/
theorem hopfTromino_closed_subset_ball2 :
    ∀ T ∈ anchoredHopfTrominoes, ∀ y ∈ T ∪ rectGridBoundary T,
      rectGridDist ((2 : Fin 5), (2 : Fin 5)) y ≤ 2 := by
  intro T hT
  simp only [anchoredHopfTrominoes_def, Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma mem_center_anchoredHopfTrominoes {T : Finset (Fin 5 × Fin 5)}
    (hT : T ∈ anchoredHopfTrominoes) : ((2 : Fin 5), (2 : Fin 5)) ∈ T := by
  simp only [anchoredHopfTrominoes_def, Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma star_anchoredHopfTrominoes {T : Finset (Fin 5 × Fin 5)}
    (hT : T ∈ anchoredHopfTrominoes) :
    ∀ x ∈ T, x ≠ ((2 : Fin 5), (2 : Fin 5)) →
      (rectGridGraph 5 5).Adj ((2 : Fin 5), (2 : Fin 5)) x := by
  simp only [anchoredHopfTrominoes_def, Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Localization equivalence on $\mathbb{Z} \times \mathbb{Z}$ for anchored Hopf $3$-ominoes:
for any $T \in \mathrm{anchoredHopfTrominoes}$ and center $v \in \mathbb{Z} \times \mathbb{Z}$,
the connected component of $v$ in `hopfGraphZ2 ω` equals the shifted tromino $v + T - (2, 2)$
if and only if the restriction of $\omega$ to the centered $5 \times 5$ box satisfies
`IsHopfComponent T`. -/
theorem isHopfComponent_hopfTromino_iff_Z2 {T : Finset (Fin 5 × Fin 5)}
    (hT : T ∈ anchoredHopfTrominoes) (ω : ℤ × ℤ → Bool) (v : ℤ × ℤ) :
    ((∀ x ∈ T, ω (v.1 + (x.1 : ℤ) - 2, v.2 + (x.2 : ℤ) - 2) = true) ∧
      ∃ hv : ω v = true,
        ∀ w : OccupiedSite ω,
          (hopfGraphZ2 ω).Reachable ⟨v, hv⟩ w ↔
            ∃ x ∈ T, (v.1 + (x.1 : ℤ) - 2, v.2 + (x.2 : ℤ) - 2) = w.1) ↔
      IsHopfComponent T
        (fun u : Fin 5 × Fin 5 ↦ ω (v.1 + (u.1 : ℤ) - 2, v.2 + (u.2 : ℤ) - 2)) := by
  let shift : Fin 5 × Fin 5 → ℤ × ℤ := fun u ↦ (v.1 + (u.1 : ℤ) - 2, v.2 + (u.2 : ℤ) - 2)
  let ω₅ : Fin 5 × Fin 5 → Bool := fun u ↦ ω (shift u)
  have hc : ((2 : Fin 5), (2 : Fin 5)) ∈ T := mem_center_anchoredHopfTrominoes hT
  have hstar := star_anchoredHopfTrominoes hT
  have hshift_inj : Function.Injective shift := by
    intro a b hab
    simp only [shift, Prod.mk.injEq] at hab
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have h22 : shift (2, 2) = v := by ext <;> simp [shift]
  have hadj_iff : ∀ a b : Fin 5 × Fin 5,
      (rectGridGraph 5 5).Adj a b ↔ gridGraphZ2.Adj (shift a) (shift b) := by
    intro a b
    rw [rectGridGraph_adj, rectGridDist_def, gridGraphZ2_adj]
    dsimp only [shift]
    omega
  have hdist1 : ∀ x ∈ T, rectGridDist ((2 : Fin 5), (2 : Fin 5)) x ≤ 1 := by
    intro x hx
    by_cases hxc : x = (2, 2)
    · subst hxc; rw [rectGridDist_self]; omega
    · rw [← rectGridGraph_adj.mp (hstar x hx hxc)]
  have hreach_z2 : ∀ (hocc : ∀ x ∈ T, ω (shift x) = true) (hv : ω v = true)
      {x : Fin 5 × Fin 5} (hx : x ∈ T),
      (hopfGraphZ2 ω).Reachable ⟨v, hv⟩ ⟨shift x, hocc x hx⟩ := by
    intro hocc hv x hx
    by_cases hxc : x = (2, 2)
    · subst hxc
      exact (Subtype.ext h22.symm : (⟨v, hv⟩ : OccupiedSite ω) = ⟨shift (2, 2), hocc _ hx⟩) ▸
        SimpleGraph.Reachable.refl _
    · have hg : gridGraphZ2.Adj v (shift x) := by
        rw [← h22, ← hadj_iff]; exact hstar x hx hxc
      exact (hopfGraphZ2_adj.mpr hg).reachable
  rw [isHopfComponent_def]
  constructor
  · rintro ⟨hocc, hv, hreach⟩
    refine ⟨hocc, fun x hx y hy hx' hy' ↦ ?_, fun x hx y hyT hy' hadj ↦ ?_⟩
    · have hcx : (hopfRectGraph ω₅).Reachable ⟨(2, 2), hocc (2, 2) hc⟩ ⟨x, hx'⟩ := by
        by_cases hxc : x = (2, 2)
        · subst hxc; exact SimpleGraph.Reachable.refl _
        · exact (hopfRectGraph_adj.mpr (hstar x hx hxc)).reachable
      have hcy : (hopfRectGraph ω₅).Reachable ⟨(2, 2), hocc (2, 2) hc⟩ ⟨y, hy'⟩ := by
        by_cases hyc : y = (2, 2)
        · subst hyc; exact SimpleGraph.Reachable.refl _
        · exact (hopfRectGraph_adj.mpr (hstar y hy hyc)).reachable
      exact hcx.symm.trans hcy
    · have hadjZ : (hopfGraphZ2 ω).Adj ⟨shift x, hocc x hx⟩ ⟨shift y, hy'⟩ :=
        hopfGraphZ2_adj.mpr ((hadj_iff x y).mp hadj)
      obtain ⟨x', hx', heq⟩ := (hreach ⟨shift y, hy'⟩).mp ((hreach_z2 hocc hv hx).trans
        hadjZ.reachable)
      exact hyT (hshift_inj heq.symm ▸ hx')
  · rintro ⟨hocc, _, hclosed⟩
    have hv : ω v = true := by simpa [shift, h22] using hocc (2, 2) hc
    refine ⟨hocc, hv, fun w ↦ ⟨fun ⟨walk⟩ ↦ ?_, fun ⟨x, hx, hwx⟩ ↦ ?_⟩⟩
    · have walk_mem : ∀ {u q : OccupiedSite ω}, (hopfGraphZ2 ω).Walk u q →
          (∃ x ∈ T, shift x = u.1) → ∃ x' ∈ T, shift x' = q.1 := by
        intro u q walk hu
        induction walk with
        | nil => exact hu
        | @cons p a b hpa _ ih =>
          refine ih ?_
          rcases hu with ⟨x, hx, hpx⟩
          have hd1 := hdist1 x hx
          rw [rectGridDist_def] at hd1
          simp only [Fin.val_two, Nat.cast_ofNat] at hd1
          have hga := hopfGraphZ2_adj.mp hpa
          rw [← hpx, gridGraphZ2_adj] at hga
          dsimp only [shift] at hga
          let a' : Fin 5 × Fin 5 :=
            (⟨(a.1.1 - v.1 + 2).toNat, by omega⟩, ⟨(a.1.2 - v.2 + 2).toNat, by omega⟩)
          have ha_eq : shift a' = a.1 := by ext <;> dsimp [shift, a'] <;> omega
          have hradj : (rectGridGraph 5 5).Adj x a' :=
            (hadj_iff x a').mpr (by rw [hpx, ha_eq]; exact hopfGraphZ2_adj.mp hpa)
          by_cases haT : a' ∈ T
          · exact ⟨a', haT, ha_eq⟩
          · exact False.elim
              (hclosed x hx a' haT
                (by change ω (shift a') = true; rw [ha_eq]; exact a.2) hradj)
      exact walk_mem walk ⟨(2, 2), hc, h22⟩
    · exact (Subtype.ext hwx : (⟨shift x, hocc x hx⟩ : OccupiedSite ω) = w) ▸
        hreach_z2 hocc hv hx

private lemma bernoulliHomMeasure_real_hopfTromino (q : unitInterval)
    {T : Finset (Fin 5 × Fin 5)} (hc : ((2 : Fin 5), (2 : Fin 5)) ∈ T)
    (hstar : ∀ x ∈ T, x ≠ ((2 : Fin 5), (2 : Fin 5)) →
      (rectGridGraph 5 5).Adj ((2 : Fin 5), (2 : Fin 5)) x) :
    (bernoulliHomMeasure (Fin 5 × Fin 5) q).real {ω | IsHopfComponent T ω} =
      (q : ℝ) ^ T.card * (1 - (q : ℝ)) ^ (rectGridBoundary T).card := by
  have hdisj : Disjoint T (rectGridBoundary T) :=
    Finset.disjoint_left.mpr fun _ hx hy ↦ (mem_rectGridBoundary_iff.mp hy).1 hx
  rw [isHopfComponent_eq_cylinder_of_star hc hstar, bernoulliHomMeasure_real_cylinder q hdisj]

/-- Under $\mathbb{P}_q$ on $\mathrm{Fin}\,5 \times \mathrm{Fin}\,5$, the probability that
$(2, 2)$ is occupied and its connected component in `hopfRectGraph ω` is one of the $6$ canonical
$3$-ominoes anchored at $(2, 2)$ equals $P_{3H}(1 - q, q) = 2 q^3 (1 - q)^7 (3 - q)$. -/
theorem bernoulliHomMeasure_real_hopfTrominoUnion (q : unitInterval) :
    (bernoulliHomMeasure (Fin 5 × Fin 5) q).real
        (⋃ T ∈ anchoredHopfTrominoes, {ω | IsHopfComponent T ω}) =
      hopfTripletProb (1 - (q : ℝ)) (q : ℝ) := by
  have hdisj : Set.PairwiseDisjoint (anchoredHopfTrominoes : Set (Finset (Fin 5 × Fin 5)))
      (fun T ↦ {ω : Fin 5 × Fin 5 → Bool | IsHopfComponent T ω}) := by
    intro T₁ hT₁ T₂ hT₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    have hc1 := mem_center_anchoredHopfTrominoes hT₁
    have hc2 := mem_center_anchoredHopfTrominoes hT₂
    obtain ⟨hocc1, hr1⟩ := (isHopfComponent_iff_reachable hc1 ω).mp h1
    obtain ⟨_, hr2⟩ := (isHopfComponent_iff_reachable hc2 ω).mp h2
    apply hne
    ext u
    exact ⟨fun hu ↦ (hr2 ⟨u, hocc1 u hu⟩).mp ((hr1 ⟨u, hocc1 u hu⟩).mpr hu),
      fun hu ↦ (hr1 ⟨u, h2.1 u hu⟩).mp ((hr2 ⟨u, h2.1 u hu⟩).mpr hu)⟩
  have hmeas : ∀ T ∈ anchoredHopfTrominoes,
      MeasurableSet {ω : Fin 5 × Fin 5 → Bool | IsHopfComponent T ω} :=
    fun _ _ ↦ Set.Countable.measurableSet (Set.to_countable _)
  rw [MeasureTheory.measureReal_biUnion_finset hdisj hmeas]
  have hprob : ∀ T ∈ anchoredHopfTrominoes,
      (bernoulliHomMeasure (Fin 5 × Fin 5) q).real {ω | IsHopfComponent T ω} =
        (q : ℝ) ^ T.card * (1 - (q : ℝ)) ^ (rectGridBoundary T).card := by
    intro T hT
    fin_cases hT <;> exact bernoulliHomMeasure_real_hopfTromino q (by decide) (by decide)
  rw [anchoredHopfTrominoes_def,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    hprob _ (by decide), hprob _ (by decide), hprob _ (by decide),
    hprob _ (by decide), hprob _ (by decide), hprob _ (by decide),
    (by decide : hopfTrominoV.card = 3), (by decide : (rectGridBoundary hopfTrominoV).card = 8),
    (by decide : hopfTrominoH.card = 3), (by decide : (rectGridBoundary hopfTrominoH).card = 8),
    (by decide : hopfTrominoUR.card = 3), (by decide : (rectGridBoundary hopfTrominoUR).card = 7),
    (by decide : hopfTrominoUL.card = 3), (by decide : (rectGridBoundary hopfTrominoUL).card = 7),
    (by decide : hopfTrominoDR.card = 3), (by decide : (rectGridBoundary hopfTrominoDR).card = 7),
    (by decide : hopfTrominoDL.card = 3), (by decide : (rectGridBoundary hopfTrominoDL).card = 7),
    hopfTripletProb_def]
  ring

/-- Under the infinite-lattice product measure $\mathbb{P}_q$ on $\mathbb{Z} \times \mathbb{Z}$,
the probability that the $5 \times 5$ window centered at $v \in \mathbb{Z} \times \mathbb{Z}$
hosts an anchored isolated Hopf $3$-omino equals $P_{3H}(1 - q, q) = 2 q^3 (1 - q)^7 (3 - q)$. -/
theorem bernoulliHomMeasure_real_Z2_hopfTriplet (q : unitInterval) (v : ℤ × ℤ) :
    (bernoulliHomMeasure (ℤ × ℤ) q).real
        (⋃ T ∈ anchoredHopfTrominoes,
          {ω : ℤ × ℤ → Bool |
            IsHopfComponent T
              (fun u : Fin 5 × Fin 5 ↦ ω (v.1 + (u.1 : ℤ) - 2, v.2 + (u.2 : ℤ) - 2))}) =
      hopfTripletProb (1 - (q : ℝ)) (q : ℝ) := by
  let f : Fin 5 × Fin 5 → ℤ × ℤ := fun u ↦ (v.1 + (u.1 : ℤ) - 2, v.2 + (u.2 : ℤ) - 2)
  have hf : Function.Injective f := fun a b hab ↦ by
    simp only [f, Prod.mk.injEq] at hab
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  let E5 : Set (Fin 5 × Fin 5 → Bool) :=
    ⋃ T ∈ anchoredHopfTrominoes, {ω₅ | IsHopfComponent T ω₅}
  have heq : (⋃ T ∈ anchoredHopfTrominoes,
        {ω : ℤ × ℤ → Bool | IsHopfComponent T (fun u ↦ ω (f u))}) =
      {ω : ℤ × ℤ → Bool | (fun u ↦ ω (f u)) ∈ E5} := by
    ext ω
    simp only [E5, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  rw [heq, bernoulliHomMeasure_real_preimage_comp_injective q hf E5,
    bernoulliHomMeasure_real_hopfTrominoUnion]

/-- Cluster-component formulation on $\mathbb{Z} \times \mathbb{Z}$ for the isolated Hopf
triplet event: the probability that $v \in \mathbb{Z} \times \mathbb{Z}$ is occupied and its
connected component in `hopfGraphZ2 ω` equals $v + T - (2, 2)$ for one of the $6$ anchored
$3$-ominoes $T \in \mathrm{anchoredHopfTrominoes}$ equals $P_{3H}(1 - q, q)$. -/
theorem bernoulliHomMeasure_real_Z2_hopfTriplet_cluster (q : unitInterval) (v : ℤ × ℤ) :
    (bernoulliHomMeasure (ℤ × ℤ) q).real
        (⋃ T ∈ anchoredHopfTrominoes,
          {ω : ℤ × ℤ → Bool |
            (∀ x ∈ T, ω (v.1 + (x.1 : ℤ) - 2, v.2 + (x.2 : ℤ) - 2) = true) ∧
              ∃ hv : ω v = true,
                ∀ w : OccupiedSite ω,
                  (hopfGraphZ2 ω).Reachable ⟨v, hv⟩ w ↔
                    ∃ x ∈ T, (v.1 + (x.1 : ℤ) - 2, v.2 + (x.2 : ℤ) - 2) = w.1}) =
      hopfTripletProb (1 - (q : ℝ)) (q : ℝ) := by
  have hunion : (⋃ T ∈ anchoredHopfTrominoes,
        {ω : ℤ × ℤ → Bool |
          (∀ x ∈ T, ω (v.1 + (x.1 : ℤ) - 2, v.2 + (x.2 : ℤ) - 2) = true) ∧
            ∃ hv : ω v = true,
              ∀ w : OccupiedSite ω,
                (hopfGraphZ2 ω).Reachable ⟨v, hv⟩ w ↔
                  ∃ x ∈ T, (v.1 + (x.1 : ℤ) - 2, v.2 + (x.2 : ℤ) - 2) = w.1}) =
      ⋃ T ∈ anchoredHopfTrominoes,
        {ω : ℤ × ℤ → Bool |
          IsHopfComponent T
            (fun u : Fin 5 × Fin 5 ↦ ω (v.1 + (u.1 : ℤ) - 2, v.2 + (u.2 : ℤ) - 2))} := by
    refine Set.iUnion₂_congr fun T hT ↦ ?_
    ext ω
    exact isHopfComponent_hopfTromino_iff_Z2 hT ω v
  rw [hunion, bernoulliHomMeasure_real_Z2_hopfTriplet]

end HopfProbabilities

/-! ### Ziff bridge monotonicity and threshold bracket -/

section ZiffThreshold

/-- Ziff's doublet-to-triplet probability $q \mapsto q^2 (1 - (1 - q)^4)$ is strictly increasing
on $[0, 1]$. -/
theorem ziffDoubletToTripletProb_strictMonoOn :
    StrictMonoOn ziffDoubletToTripletProb (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have hp_lt : (1 - b) ^ 4 < (1 - a) ^ 4 :=
    pow_lt_pow_left₀ (by linarith) (by linarith [hb.2]) (by norm_num)
  have hpa_le : (1 - a) ^ 4 ≤ 1 :=
    pow_le_one₀ (by linarith [ha.2]) (by linarith [ha.1])
  calc
    ziffDoubletToTripletProb a = a ^ 2 * (1 - (1 - a) ^ 4) := ziffDoubletToTripletProb_def a
    _ ≤ a ^ 2 * (1 - (1 - b) ^ 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg a)
    _ < b ^ 2 * (1 - (1 - b) ^ 4) :=
      mul_lt_mul_of_pos_right (by nlinarith [ha.1, hab]) (by linarith)
    _ = ziffDoubletToTripletProb b := (ziffDoubletToTripletProb_def b).symm

/-- Ziff's threshold argument (`main.tex`, line 183): at $q_c = 0.5927$,
$q_c^2 (1 - (1 - q_c)^4) < q_c^2$, and the unique root of $q^2 (1 - (1 - q)^4) = 0.5927^2$ in
$[0, 1]$ lies strictly inside $(0.6004, 0.6005)$. -/
theorem ziffDoubletToTripletProb_bracket :
    ziffDoubletToTripletProb (5927 / 10000) < (5927 / 10000 : ℝ) ^ 2 ∧
      ziffDoubletToTripletProb (6004 / 10000) < (5927 / 10000 : ℝ) ^ 2 ∧
      (5927 / 10000 : ℝ) ^ 2 < ziffDoubletToTripletProb (6005 / 10000) ∧
      ∃ q ∈ Set.Ioo (6004 / 10000 : ℝ) (6005 / 10000),
        ziffDoubletToTripletProb q = (5927 / 10000 : ℝ) ^ 2 := by
  have h1 : ziffDoubletToTripletProb (5927 / 10000) < (5927 / 10000 : ℝ) ^ 2 :=
    ziffDoubletToTripletProb_lt_sq (by norm_num) (by norm_num)
  have h2 : ziffDoubletToTripletProb (6004 / 10000) < (5927 / 10000 : ℝ) ^ 2 := by
    rw [ziffDoubletToTripletProb_def]; norm_num
  have h3 : (5927 / 10000 : ℝ) ^ 2 < ziffDoubletToTripletProb (6005 / 10000) := by
    rw [ziffDoubletToTripletProb_def]; norm_num
  have hcont : Continuous ziffDoubletToTripletProb := by
    have heq : ziffDoubletToTripletProb = fun q : ℝ ↦ q ^ 2 * (1 - (1 - q) ^ 4) :=
      funext ziffDoubletToTripletProb_def
    rw [heq]
    exact (continuous_pow 2).mul
      (continuous_const.sub ((continuous_const.sub continuous_id).pow 4))
  refine ⟨h1, h2, h3, intermediate_value_Ioo (by norm_num) hcont.continuousOn ⟨h2, h3⟩⟩

/-- Uniqueness of Ziff's threshold root: there is a unique $q \in [0, 1]$ satisfying
$q^2 (1 - (1 - q)^4) = 0.5927^2$, and it lies in $(0.6004, 0.6005)$. -/
theorem ziffDoubletToTripletProb_unique_root :
    ∃! q : ℝ, q ∈ Set.Icc (0 : ℝ) 1 ∧
      ziffDoubletToTripletProb q = (5927 / 10000 : ℝ) ^ 2 := by
  obtain ⟨_, _, _, q₀, hq₀_mem, hq₀_eq⟩ := ziffDoubletToTripletProb_bracket
  have hq₀_icc : q₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hq₀_mem.1], by linarith [hq₀_mem.2]⟩
  refine ⟨q₀, ⟨hq₀_icc, hq₀_eq⟩, ?_⟩
  rintro q ⟨hq_icc, hq_eq⟩
  exact ziffDoubletToTripletProb_strictMonoOn.injOn hq_icc hq₀_icc (hq_eq.trans hq₀_eq.symm)

end ZiffThreshold

/-! ### Singlet dominance, triplet-to-singlet ratio dominance, and Section III.C comparison -/

section RatioAndComparison

private lemma borromeanSingletProb_sub_hopfSingletProb (q : ℝ) :
    borromeanSingletProb (1 - q) q - hopfSingletProb (1 - q) q =
      4 * (1 - q) ^ 7 * q ^ 2 + 10 * (1 - q) ^ 6 * q ^ 3 + 4 * (1 - q) ^ 5 * q ^ 4 := by
  rw [borromeanSingletProb_def, hopfSingletProb_def]
  ring

/-- Singlet dominance: for every occupation probability $0 \le q \le 1$, the isolated Borromean
singlet probability $P_{1B}(1 - q, q)$ dominates the isolated Hopf singlet probability
$P_{1H}(1 - q, q)$. -/
theorem hopfSingletProb_le_borromeanSingletProb {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    hopfSingletProb (1 - q) q ≤ borromeanSingletProb (1 - q) q := by
  have hdiff := borromeanSingletProb_sub_hopfSingletProb q
  have hp : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hnonneg : 0 ≤ 4 * (1 - q) ^ 7 * q ^ 2 + 10 * (1 - q) ^ 6 * q ^ 3 +
      4 * (1 - q) ^ 5 * q ^ 4 := by positivity
  linarith

/-- Strict singlet dominance: for every non-degenerate occupation probability $0 < q < 1$,
$P_{1H}(1 - q, q) < P_{1B}(1 - q, q)$. -/
theorem hopfSingletProb_lt_borromeanSingletProb {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    hopfSingletProb (1 - q) q < borromeanSingletProb (1 - q) q := by
  have hdiff := borromeanSingletProb_sub_hopfSingletProb q
  have hp : 0 < 1 - q := sub_pos.mpr hq1
  have hpos : 0 < 4 * (1 - q) ^ 7 * q ^ 2 + 10 * (1 - q) ^ 6 * q ^ 3 +
      4 * (1 - q) ^ 5 * q ^ 4 := by positivity
  linarith

/-- Positivity of `hopfSingletProb (1 - q) q` on $(0, 1)$. -/
theorem hopfSingletProb_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < hopfSingletProb (1 - q) q := by
  rw [hopfSingletProb_def]
  have hp : 0 < 1 - q := sub_pos.mpr hq1
  positivity

/-- Positivity of `borromeanSingletProb (1 - q) q` on $(0, 1)$. -/
theorem borromeanSingletProb_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < borromeanSingletProb (1 - q) q :=
  (hopfSingletProb_pos hq0 hq1).trans (hopfSingletProb_lt_borromeanSingletProb hq0 hq1)

/-- Ratio of isolated Borromean triplets to isolated Borromean singlets $P_{3B}/P_{1B}$. -/
noncomputable def borromeanTripletToSingletRatio (p q : ℝ) : ℝ :=
  borromeanTripletProb p q / borromeanSingletProb p q

/-- Definitional expansion of `borromeanTripletToSingletRatio`. -/
theorem borromeanTripletToSingletRatio_def (p q : ℝ) :
    borromeanTripletToSingletRatio p q =
      borromeanTripletProb p q / borromeanSingletProb p q := by
  unfold borromeanTripletToSingletRatio; rfl

/-- Ratio of isolated Hopf triplets to isolated Hopf singlets $P_{3H}/P_{1H}$. -/
noncomputable def hopfTripletToSingletRatio (p q : ℝ) : ℝ :=
  hopfTripletProb p q / hopfSingletProb p q

/-- Definitional expansion of `hopfTripletToSingletRatio`. -/
theorem hopfTripletToSingletRatio_def (p q : ℝ) :
    hopfTripletToSingletRatio p q =
      hopfTripletProb p q / hopfSingletProb p q := by
  unfold hopfTripletToSingletRatio; rfl

/-- Simplified polynomial form $P_{3H}(1 - q, q) / P_{1H}(1 - q, q) = 2 q^2 (1 - q)^3 (3 - q)$
for $0 < q < 1$. -/
theorem hopfTripletToSingletRatio_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    hopfTripletToSingletRatio (1 - q) q = 2 * q ^ 2 * (1 - q) ^ 3 * (3 - q) := by
  rw [hopfTripletToSingletRatio_def, hopfTripletProb_def, hopfSingletProb_def]
  have hne : q * (1 - q) ^ 4 ≠ 0 := by positivity [sub_pos.mpr hq1]
  field_simp [hne]
  ring

/-- Exact triplet-to-singlet ratio dominance: for every $0 < q < 1$, the Borromean
triplet-to-singlet ratio $P_{3B}/P_{1B}$ is strictly smaller than the Hopf ratio
$P_{3H}/P_{1H}$. -/
theorem borromeanTripletToSingletRatio_lt_hopf {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    borromeanTripletToSingletRatio (1 - q) q < hopfTripletToSingletRatio (1 - q) q := by
  rw [borromeanTripletToSingletRatio_def, hopfTripletToSingletRatio_def,
    div_lt_div_iff₀ (borromeanSingletProb_pos hq0 hq1) (hopfSingletProb_pos hq0 hq1)]
  have hp : 0 < 1 - q := sub_pos.mpr hq1
  have hid : hopfTripletProb (1 - q) q * borromeanSingletProb (1 - q) q -
      borromeanTripletProb (1 - q) q * hopfSingletProb (1 - q) q =
      2 * q ^ 4 * (1 - q) ^ 12 *
        ((1 - q) ^ 4 + 12 * (1 - q) ^ 3 * q + 30 * (1 - q) ^ 2 * q ^ 2 +
          22 * (1 - q) * q ^ 3 + 5 * q ^ 4) := by
    rw [hopfTripletProb_def, borromeanSingletProb_def, borromeanTripletProb_def,
      borromeanTripletSingleProb_def, hopfSingletProb_def]
    ring
  have hpos : 0 < 2 * q ^ 4 * (1 - q) ^ 12 *
      ((1 - q) ^ 4 + 12 * (1 - q) ^ 3 * q + 30 * (1 - q) ^ 2 * q ^ 2 +
        22 * (1 - q) * q ^ 3 + 5 * q ^ 4) := by positivity
  linarith

/-- Global upper bound on the Borromean triplet-to-singlet ratio: for every $0 < q < 1$,
$P_{3B}(1 - q, q) / P_{1B}(1 - q, q) < 3 / 25 = 12\%$. -/
theorem borromeanTripletToSingletRatio_lt_three_div_25 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    borromeanTripletToSingletRatio (1 - q) q < 3 / 25 := by
  rw [borromeanTripletToSingletRatio_def, div_lt_iff₀ (borromeanSingletProb_pos hq0 hq1)]
  set p : ℝ := 1 - q
  have hp : 0 < p := sub_pos.mpr hq1
  have hid : 3 * borromeanSingletProb p q - 25 * borromeanTripletProb p q =
      p ^ 4 * q *
        (3 * p ^ 11 + 45 * p ^ 10 * q +
          p ^ 4 * q ^ 2 *
            (p * (13 * p ^ 2 - 14 * q ^ 2) ^ 2 + q * (12 * p ^ 2 - 22 * q ^ 2) ^ 2 +
              10 * p ^ 5 + 25 * p ^ 4 * q + 88 * p ^ 3 * q ^ 2 + 236 * p ^ 2 * q ^ 3 +
              512 * p * q ^ 4 + 840 * q ^ 5) +
          869 * p ^ 3 * q ^ 8 + 279 * p ^ 2 * q ^ 9 + 45 * p * q ^ 10 + 3 * q ^ 11) := by
    rw [borromeanSingletProb_def, borromeanTripletProb_def, borromeanTripletSingleProb_def]
    dsimp only [p]
    ring
  have hpos : 0 < p ^ 4 * q *
      (3 * p ^ 11 + 45 * p ^ 10 * q +
        p ^ 4 * q ^ 2 *
          (p * (13 * p ^ 2 - 14 * q ^ 2) ^ 2 + q * (12 * p ^ 2 - 22 * q ^ 2) ^ 2 +
            10 * p ^ 5 + 25 * p ^ 4 * q + 88 * p ^ 3 * q ^ 2 + 236 * p ^ 2 * q ^ 3 +
            512 * p * q ^ 4 + 840 * q ^ 5) +
        869 * p ^ 3 * q ^ 8 + 279 * p ^ 2 * q ^ 9 + 45 * p * q ^ 10 + 3 * q ^ 11) := by
    positivity
  linarith

/-- Global upper bound on the Hopf triplet-to-singlet ratio: for every $0 < q < 1$,
$P_{3H}(1 - q, q) / P_{1H}(1 - q, q) < 1 / 5 = 20\%$. -/
theorem hopfTripletToSingletRatio_lt_one_fifth {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    hopfTripletToSingletRatio (1 - q) q < 1 / 5 := by
  rw [hopfTripletToSingletRatio_eq hq0 hq1]
  set p : ℝ := 1 - q
  have hp : 0 < p := sub_pos.mpr hq1
  have hid : 1 - 5 * (2 * q ^ 2 * p ^ 3 * (3 - q)) =
      (p ^ 3 - 3 * p * q ^ 2) ^ 2 + 3 * p ^ 2 * q * (p - q) ^ 2 * (2 * p + q) +
        3 * p ^ 2 * q ^ 4 + 6 * p * q ^ 5 + q ^ 6 := by
    dsimp only [p]
    ring
  have hpos : 0 < (p ^ 3 - 3 * p * q ^ 2) ^ 2 + 3 * p ^ 2 * q * (p - q) ^ 2 * (2 * p + q) +
      3 * p ^ 2 * q ^ 4 + 6 * p * q ^ 5 + q ^ 6 := by
    positivity
  linarith

/-- Exact triplet-to-singlet ratio evaluation (`main.tex`, line 219, Figure 6 right panel) at
$q = 2/5$: the Borromean ratio equals $415152 / 4053125 < 11/100$ (near $10\%$, rather than
$20\%$), whereas the Hopf ratio equals $2808 / 15625 > 17/100$ (near $18\%$, rather than $10\%$). -/
theorem tripletToSingletRatio_at_two_fifths :
    borromeanTripletToSingletRatio (3 / 5) (2 / 5) = 415152 / 4053125 ∧
      hopfTripletToSingletRatio (3 / 5) (2 / 5) = 2808 / 15625 ∧
      borromeanTripletToSingletRatio (3 / 5) (2 / 5) < (11 / 100 : ℝ) ∧
      (17 / 100 : ℝ) < hopfTripletToSingletRatio (3 / 5) (2 / 5) ∧
      borromeanTripletToSingletRatio (3 / 5) (2 / 5) <
        hopfTripletToSingletRatio (3 / 5) (2 / 5) := by
  have hB : borromeanTripletToSingletRatio (3 / 5) (2 / 5) = 415152 / 4053125 := by
    rw [borromeanTripletToSingletRatio_def, borromeanTripletProb_def,
      borromeanTripletSingleProb_def, borromeanSingletProb_def]
    norm_num
  have hH : hopfTripletToSingletRatio (3 / 5) (2 / 5) = 2808 / 15625 := by
    rw [hopfTripletToSingletRatio_def, hopfTripletProb_def, hopfSingletProb_def]
    norm_num
  refine ⟨hB, hH, ?_, ?_, ?_⟩ <;> linarith

end RatioAndComparison

/-! ### Triplet component mass fractions and crossing comparison -/

section MassFractionComparison

/-- Expected mass fraction $3 P_{3B}(p, q)$ of sites belonging to isolated Borromean triplets. -/
def borromeanTripletMassFrac (p q : ℝ) : ℝ :=
  3 * borromeanTripletProb p q

/-- Definitional expansion of `borromeanTripletMassFrac`. -/
theorem borromeanTripletMassFrac_def (p q : ℝ) :
    borromeanTripletMassFrac p q = 3 * borromeanTripletProb p q := by
  unfold borromeanTripletMassFrac; rfl

/-- Expected mass fraction $3 P_{3H}(p, q)$ of sites belonging to isolated Hopf triplets. -/
def hopfTripletMassFrac (p q : ℝ) : ℝ :=
  3 * hopfTripletProb p q

/-- Definitional expansion of `hopfTripletMassFrac`. -/
theorem hopfTripletMassFrac_def (p q : ℝ) :
    hopfTripletMassFrac p q = 3 * hopfTripletProb p q := by
  unfold hopfTripletMassFrac; rfl

/-- Exact polynomial factorization of $P_{3B}(1 - q, q) - P_{3H}(1 - q, q)$ explaining the
triplet mass-fraction crossing visible in Figure 6 (left panel). -/
theorem borromeanTripletProb_sub_hopfTripletProb (q : ℝ) :
    borromeanTripletProb (1 - q) q - hopfTripletProb (1 - q) q =
      -2 * q ^ 3 * (1 - q) ^ 8 * (2 * q ^ 3 - 2 * q ^ 2 - 4 * q + 1) := by
  rw [borromeanTripletProb_def, borromeanTripletSingleProb_def, hopfTripletProb_def]
  ring

/-- At $q = 1/10$, isolated Hopf triplets carry a strictly larger mass fraction than isolated
Borromean triplets. -/
theorem borromeanTripletMassFrac_lt_hopfTripletMassFrac_at_one_tenth :
    borromeanTripletMassFrac (9 / 10) (1 / 10) < hopfTripletMassFrac (9 / 10) (1 / 10) := by
  rw [borromeanTripletMassFrac_def, hopfTripletMassFrac_def, borromeanTripletProb_def,
    borromeanTripletSingleProb_def, hopfTripletProb_def]
  norm_num

/-- At $q = 2/5$, isolated Borromean triplets carry a strictly larger mass fraction than isolated
Hopf triplets, reversing the $q = 1/10$ ordering (Figure 6, left panel). -/
theorem hopfTripletMassFrac_lt_borromeanTripletMassFrac_at_two_fifths :
    hopfTripletMassFrac (3 / 5) (2 / 5) < borromeanTripletMassFrac (3 / 5) (2 / 5) := by
  rw [borromeanTripletMassFrac_def, hopfTripletMassFrac_def, borromeanTripletProb_def,
    borromeanTripletSingleProb_def, hopfTripletProb_def]
  norm_num

/-- By the Intermediate Value Theorem, there exists $q \in (1/10, 2/5)$ where the Borromean
and Hopf isolated triplet mass fractions cross:
$3 P_{3B}(1 - q, q) = 3 P_{3H}(1 - q, q)$ (Figure 6, left panel). -/
theorem exists_tripletMassFrac_crossing :
    ∃ q ∈ Set.Ioo (1 / 10 : ℝ) (2 / 5),
      borromeanTripletMassFrac (1 - q) q = hopfTripletMassFrac (1 - q) q := by
  let f : ℝ → ℝ := fun q ↦
    borromeanTripletMassFrac (1 - q) q - hopfTripletMassFrac (1 - q) q
  have hf_eq : f = fun q : ℝ ↦
      3 * (-2 * q ^ 3 * (1 - q) ^ 8 * (2 * q ^ 3 - 2 * q ^ 2 - 4 * q + 1)) := by
    ext q
    dsimp only [f]
    rw [borromeanTripletMassFrac_def, hopfTripletMassFrac_def, ← mul_sub,
      borromeanTripletProb_sub_hopfTripletProb]
  have hf_cont : Continuous f := by
    rw [hf_eq]
    fun_prop
  have h1 : f (1 / 10) < 0 := by
    dsimp only [f]
    rw [show (1 - (1 / 10 : ℝ)) = 9 / 10 by norm_num]
    exact sub_neg.mpr borromeanTripletMassFrac_lt_hopfTripletMassFrac_at_one_tenth
  have h2 : 0 < f (2 / 5) := by
    dsimp only [f]
    rw [show (1 - (2 / 5 : ℝ)) = 3 / 5 by norm_num]
    exact sub_pos.mpr hopfTripletMassFrac_lt_borromeanTripletMassFrac_at_two_fifths
  obtain ⟨q, hq, hfq⟩ := intermediate_value_Ioo (by norm_num) hf_cont.continuousOn ⟨h1, h2⟩
  exact ⟨q, hq, sub_eq_zero.mp hfq⟩

end MassFractionComparison

end Papers.arxiv_2206_13571
