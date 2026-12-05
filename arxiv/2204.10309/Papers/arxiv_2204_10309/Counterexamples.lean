module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyoung Park, Huy Tuan Pham, "On a
   conjecture of Talagrand on selector processes and a consequence on positive empirical
   processes", arXiv:2204.10309, https://arxiv.org/abs/2204.10309. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.GenericChaining.HalfSpaceCover
public import Papers.arxiv_2204_10309.Defs

/-!
# Gaussian Half-Space Covering Recalls and Hypothesis-Sharpness Counterexamples

This module recalls Talagrand's Gaussian half-space covering theorem from
`PaperLib.Probability.GenericChaining.HalfSpaceCover` and establishes counterexamples (under
standard Lean axioms) for the five literal statement omissions in Jinyoung Park and Huy Tuan Pham,
*On a conjecture of Talagrand on selector processes and a consequence on positive empirical
processes* (`main.tex`), inside
`namespace Papers.arxiv_2204_10309`: Gaussian half-space covering without pointwise nonnegativity,
without positive expectation, or on unbounded sets; positive selector-process $p$-smallness without
$0 < E < \infty$; the uniform $\lfloor K |X| p \rfloor$-subset selector lower bound across all
$0 < p < 1$ (real and $\mathbb{N}$-valued constants); weighted multiset covering with boundary-zero
multinomial cell weights or unbounded families; and the literal `∀ k ≥ 1` symmetric subtuple
quantifier in the empirical-process remark when $k > N$.

## Main declarations

- `Papers.arxiv_2204_10309.gaussian_halfSpace_cover`,
  `Papers.arxiv_2204_10309.gaussian_halfSpace_cover_of_hasLaw`,
  `Papers.arxiv_2204_10309.gaussian_halfSpace_cover_of_zero_mem`,
  `Papers.arxiv_2204_10309.gaussian_halfSpace_cover_of_symm`.
- `Papers.arxiv_2204_10309.not_exists_const_unguarded_gaussian_halfSpace_cover`,
  `Papers.arxiv_2204_10309.not_exists_const_zero_expectation_gaussian_halfSpace_cover`,
  `Papers.arxiv_2204_10309.not_exists_const_unbounded_gaussian_halfSpace_cover`.
- `Papers.arxiv_2204_10309.not_isPSmall_selector_zero_singleton`,
  `Papers.arxiv_2204_10309.not_isPSmall_selector_unbounded_ennreal`,
  `Papers.arxiv_2204_10309.not_isPSmall_selector_unbounded_real_sSup`.
- `Papers.arxiv_2204_10309.not_exists_const_unguarded_selector_uniformSubset_lower_bound`,
  `Papers.arxiv_2204_10309.not_exists_const_unguarded_selector_uniformSubset_nat_lower_bound`.
- `Papers.arxiv_2204_10309.not_hasMultisetCoverOfCostLe_multinomial_zero_expectation_nonzero_vec`,
  `Papers.arxiv_2204_10309.not_hasMultisetCoverOfCostLe_multinomial_unbounded_ennreal`,
  `Papers.arxiv_2204_10309.not_hasMultisetCoverOfCostLe_multinomial_unbounded_real_sSup`.
- `Papers.arxiv_2204_10309.not_exists_const_forall_k_symmetric_subtuple_witness`.

## Source correspondence

Corresponds to Theorem 1.1 and the hypothesis-sharpness analysis of
`main.tex`:
- Section 1 (`lines 237–246`):
  `Papers.arxiv_2204_10309.gaussian_halfSpace_cover`,
  `Papers.arxiv_2204_10309.gaussian_halfSpace_cover_of_hasLaw`,
  `Papers.arxiv_2204_10309.gaussian_halfSpace_cover_of_zero_mem`,
  `Papers.arxiv_2204_10309.gaussian_halfSpace_cover_of_symm`,
  `Papers.arxiv_2204_10309.not_exists_const_unguarded_gaussian_halfSpace_cover`,
  `Papers.arxiv_2204_10309.not_exists_const_zero_expectation_gaussian_halfSpace_cover`,
  `Papers.arxiv_2204_10309.not_exists_const_unbounded_gaussian_halfSpace_cover`.
- Section 1 (`lines 260–266`):
  `Papers.arxiv_2204_10309.not_isPSmall_selector_zero_singleton`,
  `Papers.arxiv_2204_10309.not_isPSmall_selector_unbounded_ennreal`,
  `Papers.arxiv_2204_10309.not_isPSmall_selector_unbounded_real_sSup`.
- Section 1 (`lines 326–332`):
  `Papers.arxiv_2204_10309.not_exists_const_unguarded_selector_uniformSubset_lower_bound`,
  `Papers.arxiv_2204_10309.not_exists_const_unguarded_selector_uniformSubset_nat_lower_bound`.
- Section 3.1 (`lines 611–624`):
  `Papers.arxiv_2204_10309.not_hasMultisetCoverOfCostLe_multinomial_zero_expectation_nonzero_vec`,
  `Papers.arxiv_2204_10309.not_hasMultisetCoverOfCostLe_multinomial_unbounded_ennreal`,
  `Papers.arxiv_2204_10309.not_hasMultisetCoverOfCostLe_multinomial_unbounded_real_sSup`.
- Section 3.2 (`lines 723–729`):
  `Papers.arxiv_2204_10309.not_exists_const_forall_k_symmetric_subtuple_witness`.

## Formalization notes

1. **Note 1 (`main.tex:237–246`)**: Omits boundedness of $\mathcal{T}$,
   pointwise nonnegativity $\sup_{t \in \mathcal{T}} \langle t, g \rangle \ge 0$, and
   $0 < \mathbb{E} \sup_{t \in \mathcal{T}} \langle t, g \rangle < \infty$. Finite $2$-element
   sets in $\mathbb{R}^2$ with $0 < E < \infty$ defeat every $L > 0$
   (`Papers.arxiv_2204_10309.not_exists_const_unguarded_gaussian_halfSpace_cover`);
   $\{0\} \subset \mathbb{R}^1$ satisfies $0 \in \mathcal{T}$ and nonnegativity yet $E = 0$
   makes the upper level set $\mathbb{R}^1$
   (`Papers.arxiv_2204_10309.not_exists_const_zero_expectation_gaussian_halfSpace_cover`); and
   the unbounded three-ray union $\{(n, 0)\} \cup \{(0, n)\} \cup \{(-n, -n)\} \subset \mathbb{R}^2$
   contains $0$ yet has $\mathbb{R}_{\ge 0}^\infty$ expectation $\top$ and totalized `Real.sSup`
   expectation $0$
   (`Papers.arxiv_2204_10309.not_exists_const_unbounded_gaussian_halfSpace_cover`).
2. **Note 2 (`main.tex:260–266`)**: Omits $0 < \mathbb{E}
   \sup_{\boldsymbol{\lambda} \in \Lambda} \sum_{i \in X_p} \lambda_i < \infty$. At $\Lambda =
   \{0\}$ on `Fin 2` ($p = 1/2$), $E = 0$ puts $\emptyset$ in the level set
   (`Papers.arxiv_2204_10309.not_isPSmall_selector_zero_singleton`); at
   $\Lambda = \{(n, 0) \mid n \in \mathbb{N}\}$ on `Fin 2` ($p = 3/4$), the `ℝ≥0∞` expectation is
   $\top$ while $\{0\}$ forces cover cost $\ge 3/4$
   (`Papers.arxiv_2204_10309.not_isPSmall_selector_unbounded_ennreal`), and real `sSup` collapses
   to $0$ (`Papers.arxiv_2204_10309.not_isPSmall_selector_unbounded_real_sSup`).
3. **Note 3 (`main.tex:326–332`)**: Quantifying a single $K > 0$ over all
   $0 < p < 1$ with uniform sampling from $\binom{X}{\lfloor K |X| p \rfloor}$ fails on singletons
   $\mathcal{F} = \{\{j\} \mid j \in \mathrm{Fin}\;m\}$: for $K \le 4/3$, $(m, p) = (4, 5/32)$
   gives $m p > 1/2$ while $\lfloor K m p \rfloor = 0$; for $K > 4/3$, large $m \ge 3$ and
   $p = 1 - 1/m$ give $\lfloor K m p \rfloor > m$
   (`Papers.arxiv_2204_10309.not_exists_const_unguarded_selector_uniformSubset_lower_bound`, and
   for $K \in \mathbb{N}_{>0}$ in
   `Papers.arxiv_2204_10309.not_exists_const_unguarded_selector_uniformSubset_nat_lower_bound`).
4. **Note 4 (`main.tex:611–624`)**: Omits $0 < \mathbb{E}
   \sup_{\boldsymbol{\lambda} \in \Lambda} \sum_{x \in X} \mathbf{W}(x) \lambda_x < \infty$. Even
   when $\Lambda$ is finite and $0 \notin \Lambda$, boundary zeros in $\mu = (1, 0)$ at $N = 1$ and
   $\Lambda = \{(0, 1)\}$ give $E = 0$, placing the zero multiset in the level set (
   `Papers.arxiv_2204_10309.not_hasMultisetCoverOfCostLe_multinomial_zero_expectation_nonzero_vec`
   ); for interior weights $\mu = (1/2, 1/2)$ and unbounded
   $\Lambda = \{(n, 0) \mid n \in \mathbb{N}\}$, the `ℝ≥0∞` expectation is $\top$ while
   `Pi.single 0 1` forces cover cost $\ge \min(1, e/2) = 1$
   (`Papers.arxiv_2204_10309.not_hasMultisetCoverOfCostLe_multinomial_unbounded_ennreal`), and
   real `sSup` collapses to $0$
   (`Papers.arxiv_2204_10309.not_hasMultisetCoverOfCostLe_multinomial_unbounded_real_sSup`).
5. **Note 5 (`main.tex:723–729`)**: Writes "For each $k \ge 1$, there exists a
   symmetric set $V_k \subseteq \mathbb{T}^k$ such that, if $(Y_1 \dots Y_N) \in \{\sup Z_f \ge L
   \mathbb{E} \sup Z_f\}$, then there exists $i_1 < \dots < i_k$ such that $(Y_{i_1}, \dots,
   Y_{i_k}) \in V_k$." Under literal universal quantification over $k \ge 1$, at $N = 1$ and
   $k = 2$ no strictly increasing index tuple $i_1 < i_2$ in $\{1, \dots, N\}$ exists while the
   excursion event has positive probability for every $L > 0$
   (`Papers.arxiv_2204_10309.not_exists_const_forall_k_symmetric_subtuple_witness`), and the
   remark also inherits $0 < E < \infty$ from the positive empirical process theorem. The proof in
   `main.tex:726` ($V_k = \bigcup_{G \in \mathcal{G}, |G| = k} V_k(G)$) chooses the sequence
   $(V_k)_{k \ge 1}$ first and produces an existential witness $1 \le k \le N$ on the excursion
   event.
-/

public section
noncomputable section

namespace Papers.arxiv_2204_10309

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset NNReal

/-! ### 1. Gaussian Half-Space Covering Recalls and Counterexamples -/

section GaussianHalfSpaceRecalls

/-- Talagrand's Gaussian half-space covering theorem: there exists a
universal constant $L > 0$ such that for every bounded set $T \subseteq \mathbb{R}^d$ satisfying
$\sup_{t \in T} \langle t, g \rangle \ge 0$ everywhere and
$E := \mathbb{E}\sup_{t \in T} \langle t, g \rangle > 0$, the excursion set
$\{g \mid L E \le \sup_{t \in T} \langle t, g \rangle\}$ is covered by a countable sequence of
closed half-spaces of total standard Gaussian measure at most $1 / 2$. -/
theorem gaussian_halfSpace_cover :
    ∃ L > (0 : ℝ), ∀ (d : ℕ) (T : Set (Fin d → ℝ)),
      Bornology.IsBounded T →
      (∀ g : Fin d → ℝ, 0 ≤ sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T)) →
      0 < (∫ g : Fin d → ℝ, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) →
      ∃ H : ℕ → Set (Fin d → ℝ),
        (∀ k : ℕ, IsClosedHalfSpace (H k)) ∧
        {g : Fin d → ℝ |
          L * (∫ x : Fin d → ℝ, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * x i) '' T)
            ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) ≤
            sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T)} ⊆ ⋃ k : ℕ, H k ∧
        Summable (fun k : ℕ ↦ (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).real (H k)) ∧
        (∑' k : ℕ, (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).real (H k)) ≤ 1 / 2 ∧
        (∑' k : ℕ, (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) (H k)) ≤ 1 / 2 :=
  exists_isClosedHalfSpace_cover_sSup_gaussian

/-- Random-vector formulation of Talagrand's Gaussian half-space covering theorem for any `g : Ω
→ (Fin d → ℝ)` with standard Gaussian product law. -/
theorem gaussian_halfSpace_cover_of_hasLaw :
    ∃ L > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
      {g : Ω → Fin d → ℝ},
      HasLaw g (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) P →
      ∀ T : Set (Fin d → ℝ),
        Bornology.IsBounded T →
        (∀ x : Fin d → ℝ, 0 ≤ sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * x i) '' T)) →
        0 < (∫ ω : Ω, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g ω i) '' T) ∂P) →
        ∃ H : ℕ → Set (Fin d → ℝ),
          (∀ k : ℕ, IsClosedHalfSpace (H k)) ∧
          {ω : Ω |
            L * (∫ ω' : Ω, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g ω' i) '' T) ∂P) ≤
              sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g ω i) '' T)} ⊆
            ⋃ k : ℕ, g ⁻¹' H k ∧
          Summable (fun k : ℕ ↦ P.real (g ⁻¹' H k)) ∧
          (∑' k : ℕ, P.real (g ⁻¹' H k)) ≤ 1 / 2 ∧
          (∑' k : ℕ, P (g ⁻¹' H k)) ≤ 1 / 2 :=
  exists_isClosedHalfSpace_cover_sSup_of_hasLaw_gaussian

/-- Origin-containing corollary of Talagrand's Gaussian half-space covering theorem: `(0 : Fin d
→ ℝ) ∈ T` implies pointwise nonnegativity of the
supremum. -/
theorem gaussian_halfSpace_cover_of_zero_mem :
    ∃ L > (0 : ℝ), ∀ (d : ℕ) (T : Set (Fin d → ℝ)),
      (0 : Fin d → ℝ) ∈ T →
      Bornology.IsBounded T →
      0 < (∫ g : Fin d → ℝ, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) →
      ∃ H : ℕ → Set (Fin d → ℝ),
        (∀ k : ℕ, IsClosedHalfSpace (H k)) ∧
        {g : Fin d → ℝ |
          L * (∫ x : Fin d → ℝ, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * x i) '' T)
            ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) ≤
            sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T)} ⊆ ⋃ k : ℕ, H k ∧
        Summable (fun k : ℕ ↦ (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).real (H k)) ∧
        (∑' k : ℕ, (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).real (H k)) ≤ 1 / 2 ∧
        (∑' k : ℕ, (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) (H k)) ≤ 1 / 2 :=
  exists_isClosedHalfSpace_cover_sSup_gaussian_of_zero_mem

/-- Origin-symmetric corollary of Talagrand's Gaussian half-space covering theorem: `∀ t ∈ T, -t
∈ T` implies pointwise nonnegativity of the
supremum. -/
theorem gaussian_halfSpace_cover_of_symm :
    ∃ L > (0 : ℝ), ∀ (d : ℕ) (T : Set (Fin d → ℝ)),
      Bornology.IsBounded T →
      (∀ t ∈ T, -t ∈ T) →
      0 < (∫ g : Fin d → ℝ, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) →
      ∃ H : ℕ → Set (Fin d → ℝ),
        (∀ k : ℕ, IsClosedHalfSpace (H k)) ∧
        {g : Fin d → ℝ |
          L * (∫ x : Fin d → ℝ, sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * x i) '' T)
            ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) ≤
            sSup ((fun t : Fin d → ℝ ↦ ∑ i : Fin d, t i * g i) '' T)} ⊆ ⋃ k : ℕ, H k ∧
        Summable (fun k : ℕ ↦ (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).real (H k)) ∧
        (∑' k : ℕ, (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).real (H k)) ≤ 1 / 2 ∧
        (∑' k : ℕ, (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) (H k)) ≤ 1 / 2 :=
  exists_isClosedHalfSpace_cover_sSup_gaussian_of_symm

end GaussianHalfSpaceRecalls

section GaussianCounterexamples

/-- No dimension-free constant $L > 0$ can cover the Gaussian upper excursion set
$\{g \in \mathbb{R}^M \mid L E \le \sup_{t \in T} \langle t, g \rangle\}$ by closed half-spaces of
total standard Gaussian measure at most $1 / 2$ for all finite nonempty $T \subset \mathbb{R}^M$
with strictly positive expected supremum $E > 0$, when pointwise nonnegativity
$\sup_{t \in T} \langle t, g \rangle \ge 0$ is omitted. -/
theorem not_exists_const_unguarded_gaussian_halfSpace_cover :
    ¬ ∃ L : ℝ, 0 < L ∧ ∀ (M : ℕ) (T : Finset (Fin M → ℝ)), T.Nonempty →
      0 < (∫ g : Fin M → ℝ,
        sSup ((fun t : Fin M → ℝ ↦ ∑ i : Fin M, t i * g i) '' (T : Set (Fin M → ℝ)))
        ∂(Measure.pi fun _ : Fin M ↦ gaussianReal 0 1)) →
      ∃ H : ℕ → Set (Fin M → ℝ), (∀ k : ℕ, IsClosedHalfSpace (H k)) ∧
        {g : Fin M → ℝ |
          L * (∫ x : Fin M → ℝ,
            sSup ((fun t : Fin M → ℝ ↦ ∑ i : Fin M, t i * x i) '' (T : Set (Fin M → ℝ)))
            ∂(Measure.pi fun _ : Fin M ↦ gaussianReal 0 1)) ≤
            sSup ((fun t : Fin M → ℝ ↦ ∑ i : Fin M, t i * g i) '' (T : Set (Fin M → ℝ)))} ⊆
          ⋃ k : ℕ, H k ∧
        (∑' k : ℕ, (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) (H k)) ≤ 1 / 2 := by
  rintro ⟨L, hL, hall⟩
  obtain ⟨T, hcard, -, -, hE_pos, hnot⟩ := exists_two_point_not_exists_halfSpace_cover hL
  exact hnot (hall 2 T (Finset.card_pos.mp (by omega)) hE_pos)

/-- Even when $0 \in T$ and $\sup_{t \in T} \langle t, g \rangle \ge 0$ holds everywhere, omitting
strict positivity $0 < E$ of the expected supremum breaks Gaussian half-space covering for every
$L > 0$, witnessed on $T = \{0\} \subset \mathbb{R}^1$. -/
theorem not_exists_const_zero_expectation_gaussian_halfSpace_cover :
    ¬ ∃ L : ℝ, 0 < L ∧ ∀ (M : ℕ) (T : Finset (Fin M → ℝ)), (0 : Fin M → ℝ) ∈ T →
      (∀ g : Fin M → ℝ,
        0 ≤ sSup ((fun t : Fin M → ℝ ↦ ∑ i : Fin M, t i * g i) '' (T : Set (Fin M → ℝ)))) →
      ∃ H : ℕ → Set (Fin M → ℝ), (∀ k : ℕ, IsClosedHalfSpace (H k)) ∧
        {g : Fin M → ℝ |
          L * (∫ x : Fin M → ℝ,
            sSup ((fun t : Fin M → ℝ ↦ ∑ i : Fin M, t i * x i) '' (T : Set (Fin M → ℝ)))
            ∂(Measure.pi fun _ : Fin M ↦ gaussianReal 0 1)) ≤
            sSup ((fun t : Fin M → ℝ ↦ ∑ i : Fin M, t i * g i) '' (T : Set (Fin M → ℝ)))} ⊆
          ⋃ k : ℕ, H k ∧
        (∑' k : ℕ, (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1) (H k)) ≤ 1 / 2 := by
  rintro ⟨L, hL, hall⟩
  obtain ⟨-, -, h0g, -, hnot⟩ := not_exists_halfSpace_cover_singleton_zero
  have hcoe : (({0} : Finset (Fin 1 → ℝ)) : Set (Fin 1 → ℝ)) = {0} := Finset.coe_singleton 0
  obtain ⟨H, -, hcov, hsum⟩ := hall 1 {0} (Finset.mem_singleton_self 0) (by simp [hcoe])
  exact hnot L hL ⟨H, by simpa [hcoe] using hcov, hsum⟩

private lemma iSup_ennreal_natCast_eq_top : (⨆ n : ℕ, (n : ℝ≥0∞)) = ⊤ := by
  rw [eq_top_iff]; by_contra hlt
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (fun hEq ↦ hlt hEq.ge)
  exact hm.not_ge (le_iSup (fun n : ℕ ↦ (n : ℝ≥0∞)) m)

/-- Necessity of boundedness and finite expected supremum for Gaussian half-space covering: on
$\mathbb{R}^2$, the unbounded three-ray union
$\mathcal{T} = \{(n, 0) \mid n \in \mathbb{N}\} \cup \{(0, n) \mid n \in \mathbb{N}\} \cup
\{(-n, -n) \mid n \in \mathbb{N}\}$ contains $0$, satisfies
$\sup_{t \in \mathcal{T}} \langle t, g \rangle \ge 0$ everywhere (collapsing to $0$ everywhere
under totalized `Real.sSup` since the supremum is $+\infty$ for every $g \ne 0$), and has
extended expected supremum $\top$; for every $L > 0$, no countable sequence of closed half-spaces
of total standard Gaussian measure at most $1 / 2$ covers either the `ℝ≥0∞` excursion set or the
real `sSup` excursion set. -/
theorem not_exists_const_unbounded_gaussian_halfSpace_cover :
    let γ₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
    let T : Set (Fin 2 → ℝ) :=
      Set.range (fun n : ℕ ↦ ![(n : ℝ), 0]) ∪ Set.range (fun n : ℕ ↦ ![0, (n : ℝ)]) ∪
        Set.range (fun n : ℕ ↦ ![-(n : ℝ), -(n : ℝ)])
    (0 : Fin 2 → ℝ) ∈ T ∧
      ¬ Bornology.IsBounded T ∧
      (∀ g : Fin 2 → ℝ,
        0 ≤ sSup ((fun t : Fin 2 → ℝ ↦ ∑ i : Fin 2, t i * g i) '' T)) ∧
      (∫ g : Fin 2 → ℝ,
        sSup ((fun t : Fin 2 → ℝ ↦ ∑ i : Fin 2, t i * g i) '' T) ∂γ₂) = 0 ∧
      (∫⁻ g : Fin 2 → ℝ,
        (⨆ t ∈ T, ENNReal.ofReal (∑ i : Fin 2, t i * g i)) ∂γ₂) = ⊤ ∧
      (∀ L > (0 : ℝ), ¬ ∃ H : ℕ → Set (Fin 2 → ℝ),
        (∀ k : ℕ, IsClosedHalfSpace (H k)) ∧
        {g : Fin 2 → ℝ |
          ENNReal.ofReal L *
            (∫⁻ x : Fin 2 → ℝ, (⨆ t ∈ T, ENNReal.ofReal (∑ i : Fin 2, t i * x i)) ∂γ₂) ≤
            ⨆ t ∈ T, ENNReal.ofReal (∑ i : Fin 2, t i * g i)} ⊆ ⋃ k : ℕ, H k ∧
        (∑' k : ℕ, γ₂ (H k)) ≤ 1 / 2) ∧
      (∀ L > (0 : ℝ), ¬ ∃ H : ℕ → Set (Fin 2 → ℝ),
        (∀ k : ℕ, IsClosedHalfSpace (H k)) ∧
        {g : Fin 2 → ℝ |
          L * (∫ x : Fin 2 → ℝ,
            sSup ((fun t : Fin 2 → ℝ ↦ ∑ i : Fin 2, t i * x i) '' T) ∂γ₂) ≤
            sSup ((fun t : Fin 2 → ℝ ↦ ∑ i : Fin 2, t i * g i) '' T)} ⊆ ⋃ k : ℕ, H k ∧
        (∑' k : ℕ, γ₂ (H k)) ≤ 1 / 2) := by
  intro γ₂ T
  have h0_mem : (0 : Fin 2 → ℝ) ∈ T := by
    refine Or.inl (Or.inl ⟨0, ?_⟩)
    ext i; fin_cases i <;> simp
  have hnot_bdd : ¬ Bornology.IsBounded T := by
    rw [Metric.isBounded_iff]
    rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have hmem : ![(n : ℝ), 0] ∈ T := Or.inl (Or.inl ⟨n, rfl⟩)
    have hdist := hC hmem h0_mem
    have h0_dist : (n : ℝ) ≤ dist (![(n : ℝ), 0] : Fin 2 → ℝ) 0 := by
      calc (n : ℝ) = |![(n : ℝ), 0] 0 - (0 : Fin 2 → ℝ) 0| := by simp
        _ ≤ dist (![(n : ℝ), 0] : Fin 2 → ℝ) 0 := dist_le_pi_dist ![(n : ℝ), 0] 0 0
    linarith
  have hex_pos_ray : ∀ g : Fin 2 → ℝ, g ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ t ∈ T, ∑ i : Fin 2, t i * g i = (n : ℝ) * c := by
    intro g hg
    by_cases hg0 : 0 < g 0
    · refine ⟨g 0, hg0, fun n ↦ ⟨![(n : ℝ), 0], Or.inl (Or.inl ⟨n, rfl⟩), ?_⟩⟩
      rw [Fin.sum_univ_two]; simp
    · by_cases hg1 : 0 < g 1
      · refine ⟨g 1, hg1, fun n ↦ ⟨![0, (n : ℝ)], Or.inl (Or.inr ⟨n, rfl⟩), ?_⟩⟩
        rw [Fin.sum_univ_two]; simp
      · have hg_sum_neg : 0 < -(g 0 + g 1) := by
          by_contra hle
          have h0 : g 0 = 0 := by linarith
          have h1 : g 1 = 0 := by linarith
          exact hg (funext fun i ↦ by fin_cases i <;> assumption)
        refine ⟨-(g 0 + g 1), hg_sum_neg,
          fun n ↦ ⟨![-(n : ℝ), -(n : ℝ)], Or.inr ⟨n, rfl⟩, ?_⟩⟩
        rw [Fin.sum_univ_two]; simp; ring
  have hsSup_zero : ∀ g : Fin 2 → ℝ,
      sSup ((fun t : Fin 2 → ℝ ↦ ∑ i : Fin 2, t i * g i) '' T) = 0 := fun g ↦ by
    by_cases hg : g = 0
    · subst hg
      have himg : ((fun t : Fin 2 → ℝ ↦ ∑ i : Fin 2, t i * (0 : Fin 2 → ℝ) i) '' T) = {0} := by
        ext y
        simp only [Set.mem_image, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
          Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, h0_mem, hy.symm⟩⟩
      rw [himg, csSup_singleton]
    · refine Real.sSup_of_not_bddAbove ?_
      rintro ⟨M, hM⟩
      obtain ⟨c, hc_pos, hray⟩ := hex_pos_ray g hg
      obtain ⟨n, hn⟩ := exists_nat_gt (M / c)
      have hMn : M < (n : ℝ) * c := (div_lt_iff₀ hc_pos).mp hn
      obtain ⟨t, ht, hsum⟩ := hray n
      linarith [hM ⟨t, ht, hsum⟩]
  have hE_real :
      (∫ g : Fin 2 → ℝ, sSup ((fun t : Fin 2 → ℝ ↦ ∑ i : Fin 2, t i * g i) '' T) ∂γ₂) = 0 := by
    simp_rw [hsSup_zero]; simp
  have hiSup_top : ∀ g : Fin 2 → ℝ, g ≠ 0 →
      (⨆ t ∈ T, ENNReal.ofReal (∑ i : Fin 2, t i * g i)) = ⊤ := fun g hg ↦ by
    obtain ⟨c, hc_pos, hray⟩ := hex_pos_ray g hg
    refine top_unique ?_
    rw [← iSup_ennreal_natCast_eq_top]
    refine iSup_le fun M ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ((M : ℝ) / c)
    have hMn : (M : ℝ) ≤ (n : ℝ) * c := ((div_lt_iff₀ hc_pos).mp hn).le
    obtain ⟨t, ht, hsum⟩ := hray n
    calc (M : ℝ≥0∞)
        = ENNReal.ofReal (M : ℝ) := (ENNReal.ofReal_natCast M).symm
      _ ≤ ENNReal.ofReal ((n : ℝ) * c) := ENNReal.ofReal_le_ofReal hMn
      _ = ENNReal.ofReal (∑ i : Fin 2, t i * g i) := by rw [hsum]
      _ ≤ ⨆ t' ∈ T, ENNReal.ofReal (∑ i : Fin 2, t' i * g i) :=
          le_biSup (fun t' : Fin 2 → ℝ ↦ ENNReal.ofReal (∑ i : Fin 2, t' i * g i)) ht
  have hgauss0 : gaussianReal 0 1 {0} = 0 := by
    rw [gaussianReal_apply 0 one_ne_zero {0}, lintegral_singleton, Real.volume_singleton, mul_zero]
  have hγ0 : γ₂ {(0 : Fin 2 → ℝ)} = 0 := by
    have hsub : ({(0 : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) ⊆ (Function.eval (0 : Fin 2)) ⁻¹' {0} := by
      intro g hg; rw [Set.mem_singleton_iff.mp hg]; simp
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 0
    have hle : γ₂ {(0 : Fin 2 → ℝ)} ≤ (gaussianReal 0 1) {0} := by
      calc γ₂ {(0 : Fin 2 → ℝ)}
          ≤ γ₂ ((Function.eval (0 : Fin 2)) ⁻¹' {0}) := measure_mono hsub
        _ = (gaussianReal 0 1) {0} :=
            hmp.measure_preimage (measurableSet_singleton 0).nullMeasurableSet
    rw [hgauss0] at hle
    exact le_antisymm hle bot_le
  have hγ_compl : γ₂ ({(0 : Fin 2 → ℝ)}ᶜ) = 1 := by
    rw [measure_compl (measurableSet_singleton 0) (measure_ne_top γ₂ _), hγ0, measure_univ,
      tsub_zero]
  have hE_enn :
      (∫⁻ g : Fin 2 → ℝ, (⨆ t ∈ T, ENNReal.ofReal (∑ i : Fin 2, t i * g i)) ∂γ₂) = ⊤ := by
    have hmeas_compl : MeasurableSet ({(0 : Fin 2 → ℝ)}ᶜ) := (measurableSet_singleton 0).compl
    have hne0 : γ₂ ({(0 : Fin 2 → ℝ)}ᶜ) ≠ 0 := by rw [hγ_compl]; exact one_ne_zero
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞)
        = ⊤ * γ₂ ({(0 : Fin 2 → ℝ)}ᶜ) := (ENNReal.top_mul hne0).symm
      _ = ∫⁻ _ in ({(0 : Fin 2 → ℝ)}ᶜ), (⊤ : ℝ≥0∞) ∂γ₂ :=
          (setLIntegral_const ({(0 : Fin 2 → ℝ)}ᶜ) ⊤).symm
      _ ≤ ∫⁻ g in ({(0 : Fin 2 → ℝ)}ᶜ),
            (⨆ t ∈ T, ENNReal.ofReal (∑ i : Fin 2, t i * g i)) ∂γ₂ :=
          setLIntegral_mono' hmeas_compl fun g hg ↦ by rw [hiSup_top g hg]
      _ ≤ ∫⁻ g : Fin 2 → ℝ, (⨆ t ∈ T, ENNReal.ofReal (∑ i : Fin 2, t i * g i)) ∂γ₂ :=
          setLIntegral_le_lintegral _ _
  refine ⟨h0_mem, hnot_bdd, fun g ↦ by rw [hsSup_zero g], hE_real, hE_enn, ?_, ?_⟩
  · intro L _ ⟨H, _, hcov, hsum⟩
    have hsub : ({(0 : Fin 2 → ℝ)}ᶜ : Set (Fin 2 → ℝ)) ⊆ ⋃ k : ℕ, H k := by
      intro g hg
      refine hcov ?_
      rw [Set.mem_ofPred_eq, hiSup_top g hg]
      exact le_top
    have h1 : (1 : ℝ≥0∞) ≤ 1 / 2 := by
      calc (1 : ℝ≥0∞) = γ₂ ({(0 : Fin 2 → ℝ)}ᶜ) := hγ_compl.symm
        _ ≤ γ₂ (⋃ k : ℕ, H k) := measure_mono hsub
        _ ≤ ∑' k : ℕ, γ₂ (H k) := measure_iUnion_le H
        _ ≤ 1 / 2 := hsum
    norm_num at h1
  · intro L _ ⟨H, _, hcov, hsum⟩
    have huniv : (Set.univ : Set (Fin 2 → ℝ)) ⊆ ⋃ k : ℕ, H k :=
      fun g _ ↦ hcov (by rw [Set.mem_ofPred_eq, hE_real, hsSup_zero g, mul_zero])
    have h1 : (1 : ℝ≥0∞) ≤ 1 / 2 := by
      calc (1 : ℝ≥0∞) = γ₂ Set.univ := measure_univ.symm
        _ ≤ γ₂ (⋃ k : ℕ, H k) := measure_mono huniv
        _ ≤ ∑' k : ℕ, γ₂ (H k) := measure_iUnion_le H
        _ ≤ 1 / 2 := hsum
    norm_num at h1

end GaussianCounterexamples

/-! ### 2. Positive Selector-Process Counterexamples (`0 < E` and `E < ∞`) -/

section SelectorCounterexamples

/-- Necessity of $0 < E$ for positive selector processes: on $X = \mathrm{Fin}\;2$ at $p = 1/2$, the
nonempty finite nonnegative family $\Lambda = \{0\}$ has bounded selector sums everywhere and
expected supremum $0$, so $\emptyset$ belongs to the upper excursion set for every
$L \in \mathbb{R}$ and the excursion set is never $p$-small. -/
theorem not_isPSmall_selector_zero_singleton :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let Λ : Set (Fin 2 → ℝ) := {0}
    0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ Λ.Nonempty ∧ Λ.Finite ∧
      (∀ lam ∈ Λ, ∀ i : Fin 2, 0 ≤ lam i) ∧
      (∀ S : Set (Fin 2), BddAbove ((fun lam : Fin 2 → ℝ ↦ ∑ i : Fin 2, S.indicator lam i) '' Λ)) ∧
      (∫ A : Set (Fin 2), sSup ((fun lam : Fin 2 → ℝ ↦ ∑ i : Fin 2, A.indicator lam i) '' Λ)
        ∂setBer(Set.univ, p)) = 0 ∧
      ∀ L : ℝ, ¬ IsPSmall (p : ℝ) {S : Set (Fin 2) |
        L * (∫ A : Set (Fin 2), sSup ((fun lam : Fin 2 → ℝ ↦ ∑ i : Fin 2, A.indicator lam i) '' Λ)
          ∂setBer(Set.univ, p)) ≤
          sSup ((fun lam : Fin 2 → ℝ ↦ ∑ i : Fin 2, S.indicator lam i) '' Λ)} := by
  intro p Λ
  have himg (S : Set (Fin 2)) :
      ((fun lam : Fin 2 → ℝ ↦ ∑ i : Fin 2, S.indicator lam i) '' Λ) = {0} := by ext y; simp [Λ]
  have hsSup (S : Set (Fin 2)) :
      sSup ((fun lam : Fin 2 → ℝ ↦ ∑ i : Fin 2, S.indicator lam i) '' Λ) = 0 := by
    rw [himg S, csSup_singleton]
  have hE0 :
      (∫ A : Set (Fin 2), sSup ((fun lam : Fin 2 → ℝ ↦ ∑ i : Fin 2, A.indicator lam i) '' Λ)
        ∂setBer(Set.univ, p)) = 0 := by simp_rw [hsSup]; simp
  refine ⟨by norm_num [p], by norm_num [p], Set.singleton_nonempty 0, Set.finite_singleton 0,
    fun _ hlam _ ↦ by rw [Set.mem_singleton_iff.mp hlam]; exact le_rfl,
    fun S ↦ by rw [himg S]; exact bddAbove_singleton, hE0, fun L ↦ ?_⟩
  exact not_isPSmall_of_empty_mem p.2.1 (by rw [Set.mem_ofPred_eq, hE0, hsSup ∅, mul_zero])

private lemma unbounded_coord_sum_eq_of_mem {A : Set (Fin 2)} (h0 : (0 : Fin 2) ∈ A) (n : ℕ) :
    (∑ i : Fin 2, A.indicator ![(n : ℝ), 0] i) = (n : ℝ) := by
  classical rw [Fin.sum_univ_two]; simp [Set.indicator_apply, h0]

private lemma unbounded_coord_sum_eq_of_notMem {A : Set (Fin 2)} (h0 : (0 : Fin 2) ∉ A) (n : ℕ) :
    (∑ i : Fin 2, A.indicator ![(n : ℝ), 0] i) = 0 := by
  classical rw [Fin.sum_univ_two]; simp [Set.indicator_apply, h0]

private lemma unbounded_ennreal_biSup_eq_top {A : Set (Fin 2)} (h0 : (0 : Fin 2) ∈ A) :
    (⨆ lam ∈ Set.range (fun n : ℕ ↦ ![(n : ℝ), 0]),
      ENNReal.ofReal (∑ i : Fin 2, A.indicator lam i)) = ⊤ := by
  rw [iSup_range]; simp_rw [unbounded_coord_sum_eq_of_mem h0, ENNReal.ofReal_natCast]
  exact iSup_ennreal_natCast_eq_top

private lemma unbounded_ennreal_biSup_eq_zero {A : Set (Fin 2)} (h0 : (0 : Fin 2) ∉ A) :
    (⨆ lam ∈ Set.range (fun n : ℕ ↦ ![(n : ℝ), 0]),
      ENNReal.ofReal (∑ i : Fin 2, A.indicator lam i)) = 0 := by
  rw [iSup_range]; simp_rw [unbounded_coord_sum_eq_of_notMem h0]; simp

/-- Necessity of $E < \infty$ in `ℝ≥0∞` for positive selector processes: on $X = \mathrm{Fin}\;2$ at
$p = 3/4$, the countable nonnegative family $\Lambda = \{(n, 0) \mid n \in \mathbb{N}\}$ has
extended expected supremum $\top$; for $L > 0$ the empty set does not belong to the upper excursion
set, yet for every $L \in \mathbb{R}$ the singleton $\{0\}$ belongs to the excursion set and forces
every covering family to have $p$-cost at least $3/4 > 1/2$. -/
theorem not_isPSmall_selector_unbounded_ennreal :
    let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    let Λ : Set (Fin 2 → ℝ) := Set.range (fun n : ℕ ↦ ![(n : ℝ), 0])
    0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ Λ.Nonempty ∧
      (∀ lam ∈ Λ, ∀ i : Fin 2, 0 ≤ lam i) ∧
      (∫⁻ A : Set (Fin 2), (⨆ lam ∈ Λ, ENNReal.ofReal (∑ i : Fin 2, A.indicator lam i))
        ∂setBer(Set.univ, p)) = ⊤ ∧
      (∀ L : ℝ, 0 < L →
        (∅ : Set (Fin 2)) ∉ {S : Set (Fin 2) |
          ENNReal.ofReal L *
            (∫⁻ A : Set (Fin 2), (⨆ lam ∈ Λ, ENNReal.ofReal (∑ i : Fin 2, A.indicator lam i))
              ∂setBer(Set.univ, p)) ≤
            ⨆ lam ∈ Λ, ENNReal.ofReal (∑ i : Fin 2, S.indicator lam i)}) ∧
      ∀ L : ℝ, ¬ IsPSmall (p : ℝ) {S : Set (Fin 2) |
        ENNReal.ofReal L *
          (∫⁻ A : Set (Fin 2), (⨆ lam ∈ Λ, ENNReal.ofReal (∑ i : Fin 2, A.indicator lam i))
            ∂setBer(Set.univ, p)) ≤
          ⨆ lam ∈ Λ, ENNReal.ofReal (∑ i : Fin 2, S.indicator lam i)} := by
  intro p Λ
  have hnonneg : ∀ lam ∈ Λ, ∀ i : Fin 2, 0 ≤ lam i := by
    rintro _ ⟨n, rfl⟩ i; fin_cases i <;> simp
  have hE_top :
      (∫⁻ A : Set (Fin 2), (⨆ lam ∈ Λ, ENNReal.ofReal (∑ i : Fin 2, A.indicator lam i))
        ∂setBer(Set.univ, p)) = ⊤ := by
    let B : Finset (Fin 2) := {0}
    let E₀ : Set (Set (Fin 2)) := {A : Set (Fin 2) | (B : Set (Fin 2)) ⊆ A}
    have hprob_ne : setBer((Set.univ : Set (Fin 2)), p) E₀ ≠ 0 := by
      rw [setBernoulli_subset_finset p (Set.subset_univ (B : Set (Fin 2)))]
      have hp_ne : unitInterval.toNNReal p ≠ 0 := fun h0 ↦ by
        have hval : ((unitInterval.toNNReal p : ℝ≥0) : ℝ) = 0 := by rw [h0]; rfl
        rw [unitInterval.coe_toNNReal] at hval; norm_num [p] at hval
      exact pow_ne_zero #B (ENNReal.coe_ne_zero.mpr hp_ne)
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞)
        = ⊤ * setBer((Set.univ : Set (Fin 2)), p) E₀ := (ENNReal.top_mul hprob_ne).symm
      _ = ∫⁻ _ in E₀, (⊤ : ℝ≥0∞) ∂setBer(Set.univ, p) := by simp
      _ ≤ ∫⁻ A in E₀, (⨆ lam ∈ Λ, ENNReal.ofReal (∑ i : Fin 2, A.indicator lam i))
            ∂setBer(Set.univ, p) :=
          setLIntegral_mono' (measurableSet_subset_finset B) fun A hA ↦ by
            rw [unbounded_ennreal_biSup_eq_top (hA (by simp [B]))]
      _ ≤ ∫⁻ A : Set (Fin 2), (⨆ lam ∈ Λ, ENNReal.ofReal (∑ i : Fin 2, A.indicator lam i))
            ∂setBer(Set.univ, p) := setLIntegral_le_lintegral E₀ _
  refine ⟨by norm_num [p], by norm_num [p], Set.range_nonempty _, hnonneg, hE_top, ?_, ?_⟩
  · intro L hL hempty
    rw [Set.mem_ofPred_eq, hE_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hL).ne',
      unbounded_ennreal_biSup_eq_zero (Set.notMem_empty 0)] at hempty
    exact ENNReal.top_ne_zero (top_unique hempty).symm
  · intro L hsmall
    rcases isPSmall_def _ _ |>.mp hsmall with ⟨𝒢, hcov, hcost⟩
    have hmem0 : ({(0 : Fin 2)} : Set (Fin 2)) ∈ {S : Set (Fin 2) |
        ENNReal.ofReal L *
          (∫⁻ A : Set (Fin 2), (⨆ lam ∈ Λ, ENNReal.ofReal (∑ i : Fin 2, A.indicator lam i))
            ∂setBer(Set.univ, p)) ≤
          ⨆ lam ∈ Λ, ENNReal.ofReal (∑ i : Fin 2, S.indicator lam i)} := by
      rw [Set.mem_ofPred_eq, unbounded_ennreal_biSup_eq_top (Set.mem_singleton 0)]; exact le_top
    obtain ⟨G, hG, hsub⟩ := (isSetCover_def _ _).mp hcov {(0 : Fin 2)} hmem0
    have hsingle := Finset.single_le_sum (fun H _ ↦ pow_nonneg p.2.1 H.ncard) hG
    rcases Set.subset_singleton_iff_eq.mp hsub with rfl | rfl <;>
      [simp only [Set.ncard_empty, pow_zero] at hsingle;
       simp only [Set.ncard_singleton, pow_one, p] at hsingle] <;> linarith

/-- Failure under totalized real `sSup` for unbounded positive selector processes: on
$X = \mathrm{Fin}\;2$ at $p = 3/4$, the unbounded family
$\Lambda = \{(n, 0) \mid n \in \mathbb{N}\}$ is not bounded above on $\{0\}$, causing `Real.sSup` to
default to $0$ on every $A \subseteq \mathrm{Fin}\;2$, which makes $E = 0$ and defeats
$p$-smallness for every $L \in \mathbb{R}$. -/
theorem not_isPSmall_selector_unbounded_real_sSup :
    let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    let Λ : Set (Fin 2 → ℝ) := Set.range (fun n : ℕ ↦ ![(n : ℝ), 0])
    0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ Λ.Nonempty ∧
      (∀ lam ∈ Λ, ∀ i : Fin 2, 0 ≤ lam i) ∧
      ¬ BddAbove ((fun lam : Fin 2 → ℝ ↦
        ∑ i : Fin 2, ({(0 : Fin 2)} : Set (Fin 2)).indicator lam i) '' Λ) ∧
      (∫ A : Set (Fin 2), sSup ((fun lam : Fin 2 → ℝ ↦ ∑ i : Fin 2, A.indicator lam i) '' Λ)
        ∂setBer(Set.univ, p)) = 0 ∧
      ∀ L : ℝ, ¬ IsPSmall (p : ℝ) {S : Set (Fin 2) |
        L * (∫ A : Set (Fin 2), sSup ((fun lam : Fin 2 → ℝ ↦ ∑ i : Fin 2, A.indicator lam i) '' Λ)
          ∂setBer(Set.univ, p)) ≤
          sSup ((fun lam : Fin 2 → ℝ ↦ ∑ i : Fin 2, S.indicator lam i) '' Λ)} := by
  intro p Λ
  have hnonneg : ∀ lam ∈ Λ, ∀ i : Fin 2, 0 ≤ lam i := by rintro _ ⟨n, rfl⟩ i; fin_cases i <;> simp
  have hnot_bdd : ∀ A : Set (Fin 2), (0 : Fin 2) ∈ A →
      ¬ BddAbove ((fun lam : Fin 2 → ℝ ↦ ∑ i : Fin 2, A.indicator lam i) '' Λ) := by
    rintro A h0A ⟨M, hM⟩; obtain ⟨n, hn⟩ := exists_nat_gt M
    exact hn.not_ge (hM ⟨![(n : ℝ), 0], ⟨n, rfl⟩, unbounded_coord_sum_eq_of_mem h0A n⟩)
  have hsSup_zero : ∀ A : Set (Fin 2),
      sSup ((fun lam : Fin 2 → ℝ ↦ ∑ i : Fin 2, A.indicator lam i) '' Λ) = 0 := fun A ↦ by
    by_cases h0A : (0 : Fin 2) ∈ A
    · exact Real.sSup_of_not_bddAbove (hnot_bdd A h0A)
    · have himg : ((fun lam : Fin 2 → ℝ ↦ ∑ i : Fin 2, A.indicator lam i) '' Λ) = {0} := by
        ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, ⟨n, rfl⟩, hy⟩ ↦ hy ▸ unbounded_coord_sum_eq_of_notMem h0A n,
          fun hy ↦ ⟨![((0 : ℕ) : ℝ), 0], ⟨0, rfl⟩, hy ▸ unbounded_coord_sum_eq_of_notMem h0A 0⟩⟩
      rw [himg, csSup_singleton]
  have hE0 : (∫ A : Set (Fin 2), sSup ((fun lam : Fin 2 → ℝ ↦ ∑ i : Fin 2, A.indicator lam i) '' Λ)
      ∂setBer(Set.univ, p)) = 0 := by simp_rw [hsSup_zero]; simp
  refine ⟨by norm_num [p], by norm_num [p], Set.range_nonempty _, hnonneg,
    hnot_bdd {(0 : Fin 2)} (Set.mem_singleton 0), hE0, fun L ↦
      not_isPSmall_of_empty_mem p.2.1 (by rw [Set.mem_ofPred_eq, hE0, hsSup_zero ∅, mul_zero])⟩

end SelectorCounterexamples

/-! ### 3. Uniform $\lfloor K |X| p \rfloor$-Subset Selector Reformulation Counterexamples -/

section UniformSubsetCounterexamples

private def singletonFamily (m : ℕ) : Set (Set (Fin m)) :=
  Set.range fun j : Fin m ↦ ({j} : Set (Fin m))

private lemma empty_notMem_singletonFamily (m : ℕ) : ∅ ∉ singletonFamily m :=
  fun ⟨j, hj⟩ ↦ Set.singleton_ne_empty j hj

private lemma sum_indicator_const_one_singletonFamily {m : ℕ} {S : Set (Fin m)}
    (hS : S ∈ singletonFamily m) : ∑ i : Fin m, S.indicator (fun _ : Fin m ↦ (1 : ℝ)) i = 1 := by
  classical obtain ⟨j, rfl⟩ := hS; simp [Set.indicator_apply]

private lemma not_isPSmall_singletonFamily {m : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hmp : 1 / 2 < (m : ℝ) * p) : ¬ IsPSmall p (singletonFamily m) := by
  classical
  rw [isPSmall_def]
  rintro ⟨𝒢, hcov, hcost⟩
  have hnn : ∀ G ∈ 𝒢, 0 ≤ p ^ G.ncard := fun G _ ↦ pow_nonneg hp G.ncard
  by_cases hempty : (∅ : Set (Fin m)) ∈ 𝒢
  · linarith [show (1 : ℝ) ≤ ∑ G ∈ 𝒢, p ^ G.ncard by simpa using Finset.single_le_sum hnn hempty]
  · let 𝒢₀ : Finset (Set (Fin m)) := Finset.univ.image fun j : Fin m ↦ ({j} : Set (Fin m))
    have hsub : 𝒢₀ ⊆ 𝒢 := fun H hH ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hH
      obtain ⟨G, hG, hGj⟩ := (isSetCover_def _ _).mp hcov {j} ⟨j, rfl⟩
      exact (Set.subset_singleton_iff_eq.mp hGj).elim (fun h0 ↦ False.elim (hempty (h0 ▸ hG)))
        fun hEq ↦ hEq ▸ hG
    have hsum₀ : ∑ G ∈ 𝒢₀, p ^ G.ncard = (m : ℝ) * p := by
      rw [Finset.sum_image fun _ _ _ _ hxy ↦ Set.singleton_injective hxy]
      simp [Set.ncard_singleton]
    linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub fun G _ _ ↦ pow_nonneg hp G.ncard]

/-- No single constant $K > 0$ makes the uniform $\lfloor K m p \rfloor$-subset expected selector
supremum at least $10^{-11}$ across all $m \ge 1$, $0 < p < 1$, and non-$p$-small families
$\mathcal{F} \subseteq \mathcal{P}(\mathrm{Fin}\;m)$ avoiding $\emptyset$ with normalized
nonnegative selector weights: for $K \le 4/3$, taking $(m, p) = (4, 5/32)$ forces
$\lfloor K m p \rfloor = 0$ and zero expectation, while for $K > 4/3$, taking large $m \ge 3$ and
$p = 1 - 1/m$ forces $\lfloor K m p \rfloor > m$ so `uniformSubsetMeasure` vanishes. -/
theorem not_exists_const_unguarded_selector_uniformSubset_lower_bound :
    ¬ ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ) [NeZero m] (p : unitInterval) (ℱ : Set (Set (Fin m)))
      (lam : Set (Fin m) → Fin m → ℝ), 0 < (p : ℝ) → (p : ℝ) < 1 → ∅ ∉ ℱ →
      (∀ S ∈ ℱ, (∀ i, 0 ≤ lam S i) ∧ ∑ i : Fin m, S.indicator (lam S) i = 1) →
      ¬ IsPSmall (p : ℝ) ℱ →
      (1 / 10 ^ 11 : ℝ) ≤
        ∫ W, sSup ((fun S ↦ ∑ i : Fin m, (S ∩ W).indicator (lam S) i) '' ℱ)
          ∂uniformSubsetMeasure (Fin m) ⌊K * (m : ℝ) * (p : ℝ)⌋₊ := by
  rintro ⟨K, hK_pos, hall⟩
  rcases le_or_gt K (4 / 3) with hK_le | hK_gt
  · let p : unitInterval := ⟨5 / 32, by norm_num, by norm_num⟩
    let ℱ : Set (Set (Fin 4)) := singletonFamily 4
    let lam : Set (Fin 4) → Fin 4 → ℝ := fun _ _ ↦ 1
    have hnot : ¬ IsPSmall (p : ℝ) ℱ := not_isPSmall_singletonFamily p.2.1 (by norm_num [p])
    have hfloor : ⌊K * ((4 : ℕ) : ℝ) * (p : ℝ)⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr (by change K * ((4 : ℕ) : ℝ) * (5 / 32 : ℝ) < 1; linarith)
    have hlb := hall 4 p ℱ lam (by norm_num [p]) (by norm_num [p]) (empty_notMem_singletonFamily 4)
      (fun S hS ↦ ⟨fun _ ↦ zero_le_one, sum_indicator_const_one_singletonFamily hS⟩) hnot
    rw [hfloor, integral_uniformSubsetMeasure] at hlb
    have hsum_zero :
        ∑ W ∈ {W : Set (Fin 4) | W.ncard = 0}.toFinset,
          sSup ((fun S ↦ ∑ i : Fin 4, (S ∩ W).indicator (lam S) i) '' ℱ) = 0 := by
      refine Finset.sum_eq_zero fun W hW ↦ ?_
      have hW0 : W = ∅ := (Set.ncard_eq_zero (s := W)).mp (by simpa using hW)
      subst hW0
      have himg : ((fun S ↦ ∑ i : Fin 4, (S ∩ ∅).indicator (lam S) i) '' ℱ) = {0} := by
        ext y
        simp only [Set.inter_empty, Set.indicator_empty, Finset.sum_const_zero, Set.mem_image,
          Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨{0}, ⟨0, rfl⟩, hy.symm⟩⟩
      rw [himg, csSup_singleton]
    rw [hsum_zero, mul_zero] at hlb; norm_num at hlb
  · have hKm1 : 0 < K - 1 := by linarith
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((K + 1) / (K - 1))
    let m : ℕ := max 3 m₀
    have hm3 : 3 ≤ m := le_max_left 3 m₀
    have : NeZero m := ⟨by omega⟩
    have hm_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    have hm_pos : 0 < (m : ℝ) := by linarith
    have hm_gt : (K + 1) / (K - 1) < (m : ℝ) := hm₀.trans_le (by exact_mod_cast le_max_right 3 m₀)
    have hK_ineq : (m : ℝ) + 1 < K * ((m : ℝ) - 1) := by linarith [(div_lt_iff₀ hKm1).mp hm_gt]
    have hp0 : 0 ≤ 1 - 1 / (m : ℝ) :=
      sub_nonneg.mpr (div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ m) hm_pos.le)
    have hp1 : 1 - 1 / (m : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
    let p : unitInterval := ⟨1 - 1 / (m : ℝ), hp0, hp1⟩
    have hp_pos : 0 < (p : ℝ) :=
      sub_pos.mpr ((div_lt_one hm_pos).mpr (by linarith : (1 : ℝ) < m))
    have hp_lt_one : (p : ℝ) < 1 := sub_lt_self 1 (div_pos one_pos hm_pos)
    have hmp_eq : (m : ℝ) * (p : ℝ) = (m : ℝ) - 1 := by
      change (m : ℝ) * (1 - 1 / (m : ℝ)) = (m : ℝ) - 1; field_simp [hm_pos.ne']
    let ℱ : Set (Set (Fin m)) := singletonFamily m
    let lam : Set (Fin m) → Fin m → ℝ := fun _ _ ↦ 1
    have hnot : ¬ IsPSmall (p : ℝ) ℱ :=
      not_isPSmall_singletonFamily p.2.1 (by linarith [hmp_eq, hm_real])
    have hcard_lt : Fintype.card (Fin m) < ⌊K * (m : ℝ) * (p : ℝ)⌋₊ := by
      rw [Fintype.card_fin]
      have hle_floor : m + 1 ≤ ⌊K * (m : ℝ) * (p : ℝ)⌋₊ :=
        Nat.le_floor (by rw [mul_assoc, hmp_eq, Nat.cast_add, Nat.cast_one]; exact hK_ineq.le)
      omega
    have hlb := hall m p ℱ lam hp_pos hp_lt_one (empty_notMem_singletonFamily m)
      (fun S hS ↦ ⟨fun _ ↦ zero_le_one, sum_indicator_const_one_singletonFamily hS⟩) hnot
    rw [uniformSubsetMeasure_eq_zero_of_lt hcard_lt, integral_zero_measure] at hlb
    norm_num at hlb

/-- In particular, no positive integer constant $K \in \mathbb{N}_{>0}$ makes the uniform
$\lfloor K m p \rfloor$-subset expected selector supremum at least $10^{-11}$ across all $m \ge 1$,
$0 < p < 1$, and non-$p$-small families $\mathcal{F} \subseteq \mathcal{P}(\mathrm{Fin}\;m)$
avoiding $\emptyset$ with normalized nonnegative selector weights. -/
theorem not_exists_const_unguarded_selector_uniformSubset_nat_lower_bound :
    ¬ ∃ K : ℕ, 0 < K ∧ ∀ (m : ℕ) [NeZero m] (p : unitInterval) (ℱ : Set (Set (Fin m)))
      (lam : Set (Fin m) → Fin m → ℝ), 0 < (p : ℝ) → (p : ℝ) < 1 → ∅ ∉ ℱ →
      (∀ S ∈ ℱ, (∀ i, 0 ≤ lam S i) ∧ ∑ i : Fin m, S.indicator (lam S) i = 1) →
      ¬ IsPSmall (p : ℝ) ℱ →
      (1 / 10 ^ 11 : ℝ) ≤
        ∫ W, sSup ((fun S ↦ ∑ i : Fin m, (S ∩ W).indicator (lam S) i) '' ℱ)
          ∂uniformSubsetMeasure (Fin m) ⌊(K : ℝ) * (m : ℝ) * (p : ℝ)⌋₊ := by
  rintro ⟨K, hK, hall⟩
  exact not_exists_const_unguarded_selector_uniformSubset_lower_bound
    ⟨(K : ℝ), Nat.cast_pos.mpr hK, hall⟩

end UniformSubsetCounterexamples

/-! ### 4. Weighted Multiset Process Counterexamples (`0 < E` and `E < ∞`) -/

section MultisetCounterexamples

/-- Necessity of $0 < E$ even when $0 \notin \Lambda$ and $\Lambda$ is finite for weighted multiset
processes: on $X = \mathrm{Fin}\;2$ with probability simplex element $\mu = (1, 0)$, sample size
$N = 1$, and singleton nonzero family $\Lambda = \{(0, 1)\}$, the multinomial distribution
concentrates on $(1, 0)$ so the expected supremum vanishes, placing the zero multiset $0$ in the
upper excursion set and preventing any multiset cover of cost at most $1 / 2$ for every
$L \in \mathbb{R}$. -/
theorem not_hasMultisetCoverOfCostLe_multinomial_zero_expectation_nonzero_vec :
    let μ : Convexity.StdSimplex ℝ≥0 (Fin 2) := ⟨Finsupp.single 0 1, by simp, by simp⟩
    let Λ : Set (Fin 2 → ℝ) := {![0, 1]}
    (μ.weights : Fin 2 → ℝ≥0) = ![1, 0] ∧ (∑ x : Fin 2, (μ.weights x : ℝ)) = 1 ∧
      (0 : Fin 2 → ℝ) ∉ Λ ∧ Λ.Nonempty ∧ Λ.Finite ∧
      (∀ lam ∈ Λ, ∀ x : Fin 2, 0 ≤ lam x) ∧
      (∀ S : Fin 2 → ℕ, BddAbove ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (S x : ℝ) * lam x) '' Λ)) ∧
      (∫ W : Fin 2 → ℕ,
        sSup ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (W x : ℝ) * lam x) '' Λ)
        ∂TauCeti.Probability.multinomialMeasure 1 μ) = 0 ∧
      ∀ L : ℝ, ¬ HasMultisetCoverOfCostLe
        (fun x : Fin 2 ↦ Real.exp 1 * (1 : ℝ) * (μ.weights x : ℝ)) (1 / 2)
        {S : Fin 2 → ℕ |
          L * (∫ W : Fin 2 → ℕ,
            sSup ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (W x : ℝ) * lam x) '' Λ)
            ∂TauCeti.Probability.multinomialMeasure 1 μ) ≤
            sSup ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (S x : ℝ) * lam x) '' Λ)} := by
  intro μ Λ
  have hμ_vec : (μ.weights : Fin 2 → ℝ≥0) = ![1, 0] := by ext i; fin_cases i <;> simp [μ]
  have hμ_sum : (∑ x : Fin 2, (μ.weights x : ℝ)) = 1 := by rw [hμ_vec, Fin.sum_univ_two]; norm_num
  have h0_notMem : (0 : Fin 2 → ℝ) ∉ Λ := fun h0 ↦ by
    have h1 := congr_fun (Set.mem_singleton_iff.mp h0) 1; norm_num at h1
  have himg (S : Fin 2 → ℕ) :
      ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (S x : ℝ) * lam x) '' Λ) = {(S 1 : ℝ)} := by
    ext y; simp [Λ, Fin.sum_univ_two]
  have hsSup (S : Fin 2 → ℕ) :
      sSup ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (S x : ℝ) * lam x) '' Λ) = (S 1 : ℝ) := by
    rw [himg S, csSup_singleton]
  have hE0 : (∫ W : Fin 2 → ℕ, sSup ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (W x : ℝ) * lam x) '' Λ)
      ∂TauCeti.Probability.multinomialMeasure 1 μ) = 0 := by
    rw [TauCeti.Probability.integral_multinomialMeasure]
    refine Finset.sum_eq_zero fun W _ ↦ ?_
    rw [hsSup W, smul_eq_mul]
    by_cases hW1 : W 1 = 0
    · simp [hW1]
    · rw [TauCeti.Probability.multinomialWeightReal_def, hμ_vec, Fin.prod_univ_two]
      simp [zero_pow hW1]
  refine ⟨hμ_vec, hμ_sum, h0_notMem, Set.singleton_nonempty _, Set.finite_singleton _,
    fun _ hlam x ↦ by rw [Set.mem_singleton_iff.mp hlam]; fin_cases x <;> norm_num,
    fun S ↦ by rw [himg S]; exact bddAbove_singleton, hE0, fun L ↦
      not_hasMultisetCoverOfCostLe_of_zero_mem (by norm_num)
        (by rw [Set.mem_ofPred_eq, hE0, hsSup 0, mul_zero]; simp)⟩

private lemma multiset_unbounded_coord_sum_eq (W : Fin 2 → ℕ) (n : ℕ) :
    (∑ x : Fin 2, (W x : ℝ) * ![(n : ℝ), 0] x) = (W 0 : ℝ) * (n : ℝ) := by
  rw [Fin.sum_univ_two]; simp

private lemma multiset_unbounded_ennreal_biSup_eq_top {W : Fin 2 → ℕ} (hW0 : W 0 ≠ 0) :
    (⨆ lam ∈ Set.range (fun n : ℕ ↦ ![(n : ℝ), 0]),
      ENNReal.ofReal (∑ x : Fin 2, (W x : ℝ) * lam x)) = ⊤ := by
  rw [iSup_range]
  simp_rw [multiset_unbounded_coord_sum_eq]
  refine top_unique ?_
  rw [← iSup_ennreal_natCast_eq_top]
  refine iSup_le fun n ↦ ?_
  have h1 : (1 : ℝ) ≤ (W 0 : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hW0)
  have hle : (n : ℝ) ≤ (W 0 : ℝ) * (n : ℝ) :=
    le_mul_of_one_le_left (Nat.cast_nonneg n) h1
  calc (n : ℝ≥0∞)
      = ENNReal.ofReal (n : ℝ) := (ENNReal.ofReal_natCast n).symm
    _ ≤ ENNReal.ofReal ((W 0 : ℝ) * (n : ℝ)) := ENNReal.ofReal_le_ofReal hle
    _ ≤ ⨆ k : ℕ, ENNReal.ofReal ((W 0 : ℝ) * (k : ℝ)) :=
        le_iSup (fun k : ℕ ↦ ENNReal.ofReal ((W 0 : ℝ) * (k : ℝ))) n

private lemma multiset_unbounded_ennreal_biSup_eq_zero {W : Fin 2 → ℕ} (hW0 : W 0 = 0) :
    (⨆ lam ∈ Set.range (fun n : ℕ ↦ ![(n : ℝ), 0]),
      ENNReal.ofReal (∑ x : Fin 2, (W x : ℝ) * lam x)) = 0 := by
  rw [iSup_range]
  simp_rw [multiset_unbounded_coord_sum_eq, hW0]
  simp

/-- Necessity of $E < \infty$ in `ℝ≥0∞` for weighted multiset processes even with strictly
positive interior simplex weights: on $X = \mathrm{Fin}\;2$ with $\mu = (1/2, 1/2)$ and $N = 1$,
the countable nonnegative family $\Lambda = \{(n, 0) \mid n \in \mathbb{N}\}$ has extended expected
supremum $\top$; for $L > 0$ the zero multiset does not belong to the upper excursion set, yet for
every $L \in \mathbb{R}$ the singleton multiset `Pi.single 0 1` belongs to the excursion set and
forces every multiset cover to have cost at least $\min(1, e / 2) = 1 > 1 / 2$. -/
theorem not_hasMultisetCoverOfCostLe_multinomial_unbounded_ennreal :
    let μ : Convexity.StdSimplex ℝ≥0 (Fin 2) :=
      { weights := Finsupp.equivFunOnFinite.symm fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0)
        nonneg := fun _ ↦ bot_le
        total := by rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]; norm_num }
    let Λ : Set (Fin 2 → ℝ) := Set.range (fun n : ℕ ↦ ![(n : ℝ), 0])
    (μ.weights : Fin 2 → ℝ≥0) = ![1 / 2, 1 / 2] ∧
      (∀ x : Fin 2, 0 < (μ.weights x : ℝ)) ∧
      (∑ x : Fin 2, (μ.weights x : ℝ)) = 1 ∧
      Λ.Nonempty ∧ (∀ lam ∈ Λ, ∀ x : Fin 2, 0 ≤ lam x) ∧
      (∫⁻ W : Fin 2 → ℕ,
        (⨆ lam ∈ Λ, ENNReal.ofReal (∑ x : Fin 2, (W x : ℝ) * lam x))
        ∂TauCeti.Probability.multinomialMeasure 1 μ) = ⊤ ∧
      (∀ L : ℝ, 0 < L →
        (0 : Fin 2 → ℕ) ∉ {S : Fin 2 → ℕ |
          ENNReal.ofReal L *
            (∫⁻ W : Fin 2 → ℕ,
              (⨆ lam ∈ Λ, ENNReal.ofReal (∑ x : Fin 2, (W x : ℝ) * lam x))
              ∂TauCeti.Probability.multinomialMeasure 1 μ) ≤
            ⨆ lam ∈ Λ, ENNReal.ofReal (∑ x : Fin 2, (S x : ℝ) * lam x)}) ∧
      ∀ L : ℝ, ¬ HasMultisetCoverOfCostLe
        (fun x : Fin 2 ↦ Real.exp 1 * (1 : ℝ) * (μ.weights x : ℝ)) (1 / 2)
        {S : Fin 2 → ℕ |
          ENNReal.ofReal L *
            (∫⁻ W : Fin 2 → ℕ,
              (⨆ lam ∈ Λ, ENNReal.ofReal (∑ x : Fin 2, (W x : ℝ) * lam x))
              ∂TauCeti.Probability.multinomialMeasure 1 μ) ≤
            ⨆ lam ∈ Λ, ENNReal.ofReal (∑ x : Fin 2, (S x : ℝ) * lam x)} := by
  intro μ Λ
  have hμ_vec : (μ.weights : Fin 2 → ℝ≥0) = ![1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> rfl
  have hμ_pos : ∀ x : Fin 2, 0 < (μ.weights x : ℝ) := fun x ↦ by
    fin_cases x <;> simp [μ]
  have hμ_sum : (∑ x : Fin 2, (μ.weights x : ℝ)) = 1 := by
    rw [Fin.sum_univ_two]; simp [μ]; norm_num
  have hΛ_nn : ∀ lam ∈ Λ, ∀ x : Fin 2, 0 ≤ lam x := by
    rintro _ ⟨n, rfl⟩ x; fin_cases x <;> simp
  let W₀ : Fin 2 → ℕ := Pi.single 0 1
  have hW₀0 : W₀ 0 ≠ 0 := by simp [W₀]
  have hprob_ne : TauCeti.Probability.multinomialMeasure 1 μ {W₀} ≠ 0 := by
    rw [TauCeti.Probability.multinomialMeasure_singleton_ne_zero_iff]
    refine ⟨by rw [Fin.sum_univ_two]; simp [W₀], fun i _ ↦ ?_⟩
    fin_cases i <;> simp [μ]
  have hE_top :
      (∫⁻ W : Fin 2 → ℕ,
        (⨆ lam ∈ Λ, ENNReal.ofReal (∑ x : Fin 2, (W x : ℝ) * lam x))
        ∂TauCeti.Probability.multinomialMeasure 1 μ) = ⊤ := by
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞)
        = ⊤ * TauCeti.Probability.multinomialMeasure 1 μ {W₀} := (ENNReal.top_mul hprob_ne).symm
      _ = ∫⁻ _ in {W₀}, (⊤ : ℝ≥0∞) ∂TauCeti.Probability.multinomialMeasure 1 μ :=
          (setLIntegral_const {W₀} ⊤).symm
      _ ≤ ∫⁻ W in {W₀},
            (⨆ lam ∈ Λ, ENNReal.ofReal (∑ x : Fin 2, (W x : ℝ) * lam x))
            ∂TauCeti.Probability.multinomialMeasure 1 μ :=
          setLIntegral_mono' (measurableSet_singleton W₀) fun W hW ↦ by
            rw [Set.mem_singleton_iff.mp hW, multiset_unbounded_ennreal_biSup_eq_top hW₀0]
      _ ≤ ∫⁻ W : Fin 2 → ℕ,
            (⨆ lam ∈ Λ, ENNReal.ofReal (∑ x : Fin 2, (W x : ℝ) * lam x))
            ∂TauCeti.Probability.multinomialMeasure 1 μ :=
          setLIntegral_le_lintegral {W₀} _
  refine ⟨hμ_vec, hμ_pos, hμ_sum, Set.range_nonempty _, hΛ_nn, hE_top, ?_, ?_⟩
  · intro L hL hmem
    rw [Set.mem_ofPred_eq, hE_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hL).ne',
      multiset_unbounded_ennreal_biSup_eq_zero rfl] at hmem
    exact ENNReal.top_ne_zero (top_unique hmem).symm
  · intro L h
    obtain ⟨𝒢, hcov, hcost⟩ := (hasMultisetCoverOfCostLe_def _ _ _).mp h
    have hmem_W₀ : W₀ ∈ {S : Fin 2 → ℕ |
        ENNReal.ofReal L *
          (∫⁻ W : Fin 2 → ℕ,
            (⨆ lam ∈ Λ, ENNReal.ofReal (∑ x : Fin 2, (W x : ℝ) * lam x))
            ∂TauCeti.Probability.multinomialMeasure 1 μ) ≤
          ⨆ lam ∈ Λ, ENNReal.ofReal (∑ x : Fin 2, (S x : ℝ) * lam x)} := by
      rw [Set.mem_ofPred_eq, multiset_unbounded_ennreal_biSup_eq_top hW₀0]; exact le_top
    obtain ⟨G, hG, hGW₀⟩ := (isMultisetCover_def _ _).mp hcov W₀ hmem_W₀
    have hG_cases : G = 0 ∨ G = W₀ := by
      by_cases hG0 : G 0 = 0
      · exact Or.inl <| funext fun i ↦ by
          have hi := hGW₀ i; fin_cases i <;> simp_all [W₀]
      · have hG01 : G 0 = 1 := by have hi := hGW₀ 0; simp only [W₀, Pi.single_eq_same] at hi; omega
        exact Or.inr <| funext fun i ↦ by
          have hi := hGW₀ i; fin_cases i <;> simp_all [W₀]
    let ν : Fin 2 → ℝ := fun x : Fin 2 ↦ Real.exp 1 * (1 : ℝ) * (μ.weights x : ℝ)
    have h1_le_wt : (1 : ℝ) ≤ multisetTermWeight ν G := by
      rcases hG_cases with rfl | rfl
      · rw [multisetTermWeight_zero]
      · rw [multisetTermWeight_def, Fin.prod_univ_two]
        have hν0 : ν 0 = Real.exp 1 / 2 := by simp [ν, μ]; ring
        have hgt : (2 : ℝ) < Real.exp 1 := by
          linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        simp only [W₀, Pi.single_eq_same, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
          Fin.isValue, ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, pow_zero,
          Nat.factorial_zero, mul_one, hν0]
        linarith
    have h1_le_cost : (1 : ℝ≥0∞) ≤ ∑' H : 𝒢, ENNReal.ofReal (multisetTermWeight ν H) := by
      calc (1 : ℝ≥0∞)
          = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (multisetTermWeight ν (⟨G, hG⟩ : 𝒢)) :=
            ENNReal.ofReal_le_ofReal h1_le_wt
        _ ≤ ∑' H : 𝒢, ENNReal.ofReal (multisetTermWeight ν H) :=
            le_tsum (fun H : 𝒢 ↦ ENNReal.ofReal (multisetTermWeight ν H)) (⟨G, hG⟩ : 𝒢)
    have hle_half : ENNReal.ofReal 1 ≤ ENNReal.ofReal (1 / 2) :=
      ENNReal.ofReal_one.symm ▸ h1_le_cost.trans hcost
    have hreal_half : (1 : ℝ) ≤ 1 / 2 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hle_half
    norm_num at hreal_half

/-- Failure under totalized real `sSup` for unbounded weighted multiset processes with strictly
positive interior simplex weights: on $X = \mathrm{Fin}\;2$ with $\mu = (1/2, 1/2)$ and $N = 1$,
the unbounded family $\Lambda = \{(n, 0) \mid n \in \mathbb{N}\}$ is not bounded above on
`Pi.single 0 1`, causing `Real.sSup` to default to $0$ on every multiset $W : \mathrm{Fin}\;2 \to
\mathbb{N}$, which makes $E = 0$ and defeats multiset covering of cost at most $1 / 2$ for every
$L \in \mathbb{R}$. -/
theorem not_hasMultisetCoverOfCostLe_multinomial_unbounded_real_sSup :
    let μ : Convexity.StdSimplex ℝ≥0 (Fin 2) :=
      { weights := Finsupp.equivFunOnFinite.symm fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0)
        nonneg := fun _ ↦ bot_le
        total := by rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]; norm_num }
    let Λ : Set (Fin 2 → ℝ) := Set.range (fun n : ℕ ↦ ![(n : ℝ), 0])
    (μ.weights : Fin 2 → ℝ≥0) = ![1 / 2, 1 / 2] ∧
      (∀ x : Fin 2, 0 < (μ.weights x : ℝ)) ∧
      (∑ x : Fin 2, (μ.weights x : ℝ)) = 1 ∧
      Λ.Nonempty ∧ (∀ lam ∈ Λ, ∀ x : Fin 2, 0 ≤ lam x) ∧
      ¬ BddAbove ((fun lam : Fin 2 → ℝ ↦
        ∑ x : Fin 2, ((Pi.single (0 : Fin 2) 1 : Fin 2 → ℕ) x : ℝ) * lam x) '' Λ) ∧
      (∫ W : Fin 2 → ℕ,
        sSup ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (W x : ℝ) * lam x) '' Λ)
        ∂TauCeti.Probability.multinomialMeasure 1 μ) = 0 ∧
      ∀ L : ℝ, ¬ HasMultisetCoverOfCostLe
        (fun x : Fin 2 ↦ Real.exp 1 * (1 : ℝ) * (μ.weights x : ℝ)) (1 / 2)
        {S : Fin 2 → ℕ |
          L * (∫ W : Fin 2 → ℕ,
            sSup ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (W x : ℝ) * lam x) '' Λ)
            ∂TauCeti.Probability.multinomialMeasure 1 μ) ≤
            sSup ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (S x : ℝ) * lam x) '' Λ)} := by
  intro μ Λ
  have hμ_vec : (μ.weights : Fin 2 → ℝ≥0) = ![1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> rfl
  have hμ_pos : ∀ x : Fin 2, 0 < (μ.weights x : ℝ) := fun x ↦ by
    fin_cases x <;> simp [μ]
  have hμ_sum : (∑ x : Fin 2, (μ.weights x : ℝ)) = 1 := by
    rw [Fin.sum_univ_two]; simp [μ]; norm_num
  have hΛ_nn : ∀ lam ∈ Λ, ∀ x : Fin 2, 0 ≤ lam x := by
    rintro _ ⟨n, rfl⟩ x; fin_cases x <;> simp
  have hnot_bdd : ∀ W : Fin 2 → ℕ, W 0 ≠ 0 →
      ¬ BddAbove ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (W x : ℝ) * lam x) '' Λ) := by
    rintro W hW0 ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have h1 : (1 : ℝ) ≤ (W 0 : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hW0)
    have hle : (n : ℝ) ≤ ∑ x : Fin 2, (W x : ℝ) * ![(n : ℝ), 0] x := by
      rw [multiset_unbounded_coord_sum_eq]
      exact le_mul_of_one_le_left (Nat.cast_nonneg n) h1
    have hmem : (∑ x : Fin 2, (W x : ℝ) * ![(n : ℝ), 0] x) ∈
        ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (W x : ℝ) * lam x) '' Λ) :=
      ⟨![(n : ℝ), 0], ⟨n, rfl⟩, rfl⟩
    linarith [hM hmem]
  have hsSup_zero : ∀ W : Fin 2 → ℕ,
      sSup ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (W x : ℝ) * lam x) '' Λ) = 0 := fun W ↦ by
    by_cases hW0 : W 0 = 0
    · have himg : ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (W x : ℝ) * lam x) '' Λ) = {0} := by
        ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
        refine ⟨fun ⟨_, ⟨n, rfl⟩, hy⟩ ↦ ?_, fun hy ↦ ⟨![((0 : ℕ) : ℝ), 0], ⟨0, rfl⟩, ?_⟩⟩
        · rw [← hy, multiset_unbounded_coord_sum_eq, hW0]; simp
        · rw [hy, multiset_unbounded_coord_sum_eq, hW0]; simp
      rw [himg, csSup_singleton]
    · exact Real.sSup_of_not_bddAbove (hnot_bdd W hW0)
  have hE0 :
      (∫ W : Fin 2 → ℕ, sSup ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (W x : ℝ) * lam x) '' Λ)
        ∂TauCeti.Probability.multinomialMeasure 1 μ) = 0 := by
    simp_rw [hsSup_zero]; simp
  refine ⟨hμ_vec, hμ_pos, hμ_sum, Set.range_nonempty _, hΛ_nn,
    hnot_bdd (Pi.single 0 1) (by simp), hE0, fun L ↦
      not_hasMultisetCoverOfCostLe_of_zero_mem (by norm_num)
        (by rw [Set.mem_ofPred_eq, hE0, hsSup_zero 0, mul_zero])⟩

end MultisetCounterexamples

/-! ### 5. Symmetric Subtuple Quantifier Counterexample When $k > N$ -/

section SymmetricSubtupleCounterexamples

/-- For every $L > 0$, at sample size $N = 1$ on the finite Polish Borel space $\mathrm{Fin}\;2$,
there exists a Borel probability measure $\nu$, an independent identically distributed sample
$Y : \mathrm{Fin}\;1 \to \mathrm{Fin}\;2 \to \mathrm{Fin}\;2$ with law $\nu$, and a finite family
$\mathcal{F}$ of bounded measurable nonnegative functions with strictly positive expected empirical
supremum $E > 0$ such that the upper excursion set $\{L E \le \sup_{f \in \mathcal{F}} Z_f\}$ is
nonempty, yet no family of symmetric tuple sets $(V_k)_{k \ge 1}$ can provide a strictly monotone
subtuple witness $i_1 < \dots < i_k$ inside $\mathrm{Fin}\;1$ for every $k \ge 1$ (already failing
at $k = 2$). -/
theorem not_exists_const_forall_k_symmetric_subtuple_witness (L : ℝ) (hL : 0 < L) :
    ∃ (ν : Measure (Fin 2)) (_ : IsProbabilityMeasure ν) (Y : Fin 1 → Fin 2 → Fin 2)
      (ℱ : Set (Fin 2 → ℝ)),
      PolishSpace (Fin 2) ∧ BorelSpace (Fin 2) ∧
      iIndepFun Y ν ∧ (∀ i : Fin 1, HasLaw (Y i) ν ν) ∧
      ℱ.Finite ∧ (∀ f ∈ ℱ, Measurable f ∧ (∀ y, 0 ≤ f y) ∧ MemLp f ⊤ ν) ∧
      0 < (∫ ω, sSup ((fun f : Fin 2 → ℝ ↦ (1 : ℝ)⁻¹ * ∑ i : Fin 1, f (Y i ω)) '' ℱ) ∂ν) ∧
      ¬ ∀ k ≥ 1, ∃ V : Set (Fin k → Fin 2), IsSymmetricTupleSet V ∧
        ∀ ω : Fin 2,
          L * (∫ ω', sSup ((fun f : Fin 2 → ℝ ↦ (1 : ℝ)⁻¹ * ∑ i : Fin 1, f (Y i ω')) '' ℱ) ∂ν) ≤
            sSup ((fun f : Fin 2 → ℝ ↦ (1 : ℝ)⁻¹ * ∑ i : Fin 1, f (Y i ω)) '' ℱ) →
          ∃ ι : Fin k → Fin 1, StrictMono ι ∧ (fun j ↦ Y (ι j) ω) ∈ V := by
  let p : ℝ := min (1 / 2) (1 / (2 * L))
  have hp_pos : 0 < p := lt_min (by norm_num) (by positivity)
  have hp_le : p ≤ 1 / 2 := min_le_left _ _
  have hp_le_inv : p ≤ 1 / (2 * L) := min_le_right _ _
  have h1mp_nn : 0 ≤ 1 - p := by linarith
  let ν : Measure (Fin 2) :=
    ENNReal.ofReal p • Measure.dirac 0 + ENNReal.ofReal (1 - p) • Measure.dirac 1
  have hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add hp_pos.le h1mp_nn]
    norm_num
  let Y : Fin 1 → Fin 2 → Fin 2 := fun _ ω ↦ ω
  let f₀ : Fin 2 → ℝ := Set.indicator {(0 : Fin 2)} 1
  let ℱ : Set (Fin 2 → ℝ) := {f₀}
  have hsSup : ∀ ω : Fin 2,
      sSup ((fun f : Fin 2 → ℝ ↦ (1 : ℝ)⁻¹ * ∑ i : Fin 1, f (Y i ω)) '' ℱ) = f₀ ω := fun ω ↦ by
    simp [ℱ, Y]
  have hint :
      (∫ ω, sSup ((fun f : Fin 2 → ℝ ↦ (1 : ℝ)⁻¹ * ∑ i : Fin 1, f (Y i ω)) '' ℱ) ∂ν) = p := by
    simp_rw [hsSup]
    rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
    have h0 : ν.real {(0 : Fin 2)} = p := by
      simp [Measure.real, ν, ENNReal.toReal_ofReal hp_pos.le]
    simp [f₀, h0]
  refine ⟨ν, hprob, Y, ℱ, inferInstance, inferInstance, iIndepFun.of_subsingleton,
    fun _ ↦ ⟨measurable_id.aemeasurable, Measure.map_id⟩, Set.finite_singleton f₀, ?_, ?_, ?_⟩
  · rintro f hf
    rw [Set.mem_singleton_iff.mp hf]
    refine ⟨measurable_of_finite f₀, fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y,
      memLp_top_of_bound (measurable_of_finite f₀).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun y ↦ ?_)⟩
    by_cases hy : y = 0 <;> simp [f₀, hy]
  · linarith [hint]
  · intro hall
    obtain ⟨V, -, hV⟩ := hall 2 (by norm_num)
    have hLp : L * p ≤ 1 := by
      calc L * p ≤ L * (1 / (2 * L)) := mul_le_mul_of_nonneg_left hp_le_inv hL.le
        _ = 1 / 2 := by field_simp [hL.ne']
        _ ≤ 1 := by norm_num
    obtain ⟨ι, hι, -⟩ := hV 0 (by rw [hint, hsSup]; simpa [f₀] using hLp)
    have hlt : ι 0 < ι 1 := hι (by decide : (0 : Fin 2) < 1)
    exact (lt_irrefl (ι 0)) (Subsingleton.elim (ι 1) (ι 0) ▸ hlt)

end SymmetricSubtupleCounterexamples

end Papers.arxiv_2204_10309
