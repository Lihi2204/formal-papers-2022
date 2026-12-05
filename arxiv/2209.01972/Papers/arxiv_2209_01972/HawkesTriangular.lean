module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Hillairet, Anthony Reveillac, "On
   the chaotic expansion for counting processes", arXiv:2209.01972,
   https://arxiv.org/abs/2209.01972, DOI: https://doi.org/10.1214/24-ejp1193. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01972.HawkesSDE

/-!
# Deterministic Hawkes Intensity on Finite Point Configurations

Formalizes Proposition 4.4 (`\label{prop:systemHawkesdeterministe}`, `\label{eq:systemHawkes1}`,
`\label{eq:systemHawkes2}`, `\label{eq:lambdaspecial}`) of Hillairet and Réveillac, *On the
chaotic expansion for counting processes* (`arXiv:2209.01972v1`) under standard Lean axioms:

- Finite atomic point configuration `finiteConfig y` ($\varpi_{\{y_1,\dots,y_n\}}$) on `ConfigX`.
- Repaired lower-triangular deterministic recursion `hawkesTriangular μ Φ y` solving for the
  intensity values at the jump times $(y_1, \dots, y_n)$ via strict-past acceptance conditions.
- Exact evaluations `hawkesLambda_finiteConfig_at_jump`, `hawkesLambda_finiteConfig_eq`, and
  `hawkesH_finiteConfig_eq` for every time $t \ge 0$.

## Main declarations

- `Papers.«arxiv-2209.01972».finiteConfig`, `Papers.«arxiv-2209.01972».hawkesTriangular`,
  `Papers.«arxiv-2209.01972».hawkesTriangular_eq`,
  `Papers.«arxiv-2209.01972».hawkesTriangular_of_strictMono`.
- `Papers.«arxiv-2209.01972».hawkesLambda_finiteConfig_at_jump`,
  `Papers.«arxiv-2209.01972».hawkesLambda_finiteConfig_eq`,
  `Papers.«arxiv-2209.01972».hawkesH_finiteConfig_eq`.

## Source correspondence

- `main.tex`:
  - `\label{prop:systemHawkesdeterministe}`, `\label{eq:systemHawkes1}`,
    `\label{eq:systemHawkes2}`, `\label{eq:lambdaspecial}` (`main.tex:753-819`):
    `finiteConfig`, `hawkesTriangular`, `hawkesLambda_finiteConfig_at_jump`,
    `hawkesLambda_finiteConfig_eq`.

## Formalization notes

- In `\label{prop:systemHawkesdeterministe}` (`\label{eq:systemHawkes1}`,
  `\label{eq:systemHawkes2}`, `main.tex:770, 780-781`), the printed initial value writes
  $a_1 = \mu + \mathbf{1}_{\{\theta_1 \le \mu\}}$ (and $\mathbf{1}_{\{\theta_2 \le a_1\}}$ in
  $a_2$), whereas the proof (`main.tex:813, 815`) shows $a_1 = \lambda_{s_1}(\varpi) = \mu$ and
  $a_2 = \mu + \Phi(s_2 - s_1)\mathbf{1}_{\{\theta_1 \le a_1\}}$ since the integral is over the
  strict past $(0, s_j)$. Moreover, `\label{eq:lambdaspecial}` (`main.tex:793`) sums to $n - 1$
  for $t \ge s_n$, omitting the $i = n$ jump when $t > s_n$. Both are formalized in their
  repaired forms (`hawkesTriangular`, `hawkesLambda_finiteConfig_eq`), with counterexamples in
  `ErrataExamples.lean`.
-/

public section
noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2209_01972

/-! ### 1. Finite Point Configurations $\varpi_{\{y_1,\dots,y_n\}}$ -/

/-- Finite atomic configuration $\varpi_{\{y_1, \dots, y_n\}} := \sum_{i=1}^n \delta_{y_i}$ in
`ConfigX`, supported on `Set.range y`. -/
def finiteConfig {n : ℕ} (y : Fin n → SpaceX) : ConfigX :=
  ⟨Set.range y, IsLocallyFiniteSet.of_finite (Set.finite_range y)⟩

lemma finiteConfig_def {n : ℕ} (y : Fin n → SpaceX) :
    finiteConfig y = ⟨Set.range y, IsLocallyFiniteSet.of_finite (Set.finite_range y)⟩ := (rfl)

@[simp, grind =] theorem pts_finiteConfig {n : ℕ} (y : Fin n → SpaceX) :
    (finiteConfig y).pts = Set.range y := (rfl)

@[simp, grind =] theorem finiteConfig_zero (y : Fin 0 → SpaceX) :
    finiteConfig y = PointConfig.empty := by
  ext z; simp [PointConfig.pts_empty]

theorem finite_pts_finiteConfig_filter {n : ℕ} (y : Fin n → SpaceX) (P : SpaceX → Prop) :
    {x ∈ (finiteConfig y).pts | P x}.Finite :=
  (Set.finite_range y).subset fun _ hx ↦ hx.1

/-! ### 2. Lower-Triangular Deterministic Hawkes Recursion -/

/-- Repaired lower-triangular deterministic recursion `a_j = hawkesTriangular μ Φ y j` for the
Hawkes intensity at jump time $s_j = (y\,j).1$, integrating over strict past jumps with
$0 < (y\,i).1 < (y\,j).1$. -/
def hawkesTriangular (μ : ℝ) (Φ : ℝ → ℝ) {n : ℕ} (y : Fin n → SpaceX) : Fin n → ℝ :=
  (InvImage.wf Fin.val Nat.lt_wfRel.wf).fix
    (fun j rec ↦ μ + ∑ i : Fin n,
      if h : i < j then
        if (0 : ℝ≥0) < (y i).1 ∧ (y i).1 < (y j).1 ∧ ((y i).2 : ℝ) ≤ rec i h then
          Φ (((y j).1 : ℝ) - ((y i).1 : ℝ))
        else 0
      else 0)

/-- Unfolding identity for `hawkesTriangular μ Φ y j`. -/
theorem hawkesTriangular_eq (μ : ℝ) (Φ : ℝ → ℝ) {n : ℕ} (y : Fin n → SpaceX) (j : Fin n) :
    hawkesTriangular μ Φ y j = μ + ∑ i : Fin n,
      if i < j ∧ (0 : ℝ≥0) < (y i).1 ∧ (y i).1 < (y j).1 ∧
          ((y i).2 : ℝ) ≤ hawkesTriangular μ Φ y i
        then Φ (((y j).1 : ℝ) - ((y i).1 : ℝ)) else 0 := by
  conv_lhs => rw [hawkesTriangular, WellFounded.fix_eq]
  dsimp only; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hij : i < j
  · simp [hij, hawkesTriangular]
  · simp [hij]

/-- Under monotone event times, the initial value $a_0$ of `hawkesTriangular` equals $\mu$
(correcting the printed $a_1 = \mu + \mathbf{1}_{\{\theta_1 \le \mu\}}$ in
`\label{eq:systemHawkes1}`). -/
@[simp, grind =] theorem hawkesTriangular_zero (μ : ℝ) (Φ : ℝ → ℝ) {n : ℕ} (hn : 0 < n)
    {y : Fin n → SpaceX} :
    hawkesTriangular μ Φ y ⟨0, hn⟩ = μ := by
  rw [hawkesTriangular_eq]
  have hsum : (∑ i : Fin n,
      if i < ⟨0, hn⟩ ∧ (0 : ℝ≥0) < (y i).1 ∧ (y i).1 < (y ⟨0, hn⟩).1 ∧
          ((y i).2 : ℝ) ≤ hawkesTriangular μ Φ y i
        then Φ (((y ⟨0, hn⟩).1 : ℝ) - ((y i).1 : ℝ)) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnot : ¬ (i < (⟨0, hn⟩ : Fin n)) := not_lt_of_ge (Nat.zero_le i.1)
    simp [hnot]
  rw [hsum, add_zero]

@[simp, grind =] theorem hawkesTriangular_zero_succ (μ : ℝ) (Φ : ℝ → ℝ) {n : ℕ}
    (y : Fin (n + 1) → SpaceX) : hawkesTriangular μ Φ y 0 = μ :=
  hawkesTriangular_zero μ Φ (Nat.succ_pos n)

/-- Explicit lower-triangular form when all jump times are positive and strictly increasing
($0 < s_0 < s_1 < \dots < s_{n-1}$). -/
theorem hawkesTriangular_of_strictMono (μ : ℝ) (Φ : ℝ → ℝ) {n : ℕ} {y : Fin n → SpaceX}
    (hpos : ∀ i : Fin n, 0 < (y i).1) (hmono : StrictMono (fun i ↦ (y i).1)) (j : Fin n) :
    hawkesTriangular μ Φ y j = μ + ∑ i ∈ Finset.univ.filter (· < j),
      if ((y i).2 : ℝ) ≤ hawkesTriangular μ Φ y i
        then Φ (((y j).1 : ℝ) - ((y i).1 : ℝ)) else 0 := by
  rw [hawkesTriangular_eq, Finset.sum_filter]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hij : i < j
  · simp [hij, hpos i, hmono hij]
  · simp [hij]

/-- Positivity-of-times helper: `0 < (y ⟨0, hn⟩).1` and `StrictMono` imply `0 < (y i).1` for
all `i : Fin n`. -/
theorem pos_fst_of_strictMono {n : ℕ} {y : Fin n → SpaceX} (hn : 0 < n)
    (h0 : 0 < (y ⟨0, hn⟩).1) (hmono : StrictMono (fun i ↦ (y i).1)) (i : Fin n) :
    0 < (y i).1 := by
  by_cases hi : i.1 = 0
  · have heq : i = ⟨0, hn⟩ := Fin.ext hi
    exact heq ▸ h0
  · exact h0.trans (hmono (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hi)))

/-- Explicit lower-triangular form on `Fin (n + 1)` when `0 < (y 0).1` and event times are
strictly increasing. -/
theorem hawkesTriangular_succ_of_strictMono (μ : ℝ) (Φ : ℝ → ℝ) {n : ℕ}
    {y : Fin (n + 1) → SpaceX} (h0 : 0 < (y 0).1) (hmono : StrictMono (fun i ↦ (y i).1))
    (j : Fin (n + 1)) :
    hawkesTriangular μ Φ y j = μ + ∑ i ∈ Finset.univ.filter (· < j),
      if ((y i).2 : ℝ) ≤ hawkesTriangular μ Φ y i
        then Φ (((y j).1 : ℝ) - ((y i).1 : ℝ)) else 0 :=
  hawkesTriangular_of_strictMono μ Φ
    (pos_fst_of_strictMono (Nat.succ_pos n) h0 hmono) hmono j

/-- On `finiteConfig y` with `y` injective and nondecreasing jump times, the canonical intensity
at every jump time `(y j).1` equals `hawkesTriangular μ Φ y j`. -/
theorem hawkesLambda_finiteConfig_at_jump {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : ∀ u ≥ 0, 0 ≤ Φ u) {n : ℕ} {y : Fin n → SpaceX}
    (hy : Function.Injective y) (hmono : Monotone (fun i ↦ (y i).1)) :
    ∀ j : Fin n, hawkesLambda μ Φ (y j).1 (finiteConfig y) = hawkesTriangular μ Φ y j := by
  have hind : ∀ (m : ℕ) (hm : m < n),
      hawkesLambda μ Φ (y ⟨m, hm⟩).1 (finiteConfig y) = hawkesTriangular μ Φ y ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have hfin := finite_pts_finiteConfig_filter y
        (fun x ↦ (0 : ℝ≥0) < x.1 ∧ x.1 < (y ⟨m, hm⟩).1 ∧
          (x.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1 (finiteConfig y))
      rw [hawkesLambda_eq_sde_of_finite hμ hΦ hfin, hawkesTriangular_eq]
      congr 1
      let e : Fin n ≃ (finiteConfig y).pts := Equiv.ofInjective y hy
      rw [← e.tsum_eq (fun x ↦ if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 < (y ⟨m, hm⟩).1 ∧
            (x.1.2 : ℝ) ≤ hawkesLambda μ Φ x.1.1 (finiteConfig y)
          then Φ (((y ⟨m, hm⟩).1 : ℝ) - (x.1.1 : ℝ)) else 0), tsum_fintype]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (if (0 : ℝ≥0) < (y i).1 ∧ (y i).1 < (y ⟨m, hm⟩).1 ∧
            ((y i).2 : ℝ) ≤ hawkesLambda μ Φ (y i).1 (finiteConfig y)
          then Φ (((y ⟨m, hm⟩).1 : ℝ) - ((y i).1 : ℝ)) else 0) = _
      by_cases hlt_t : (y i).1 < (y ⟨m, hm⟩).1
      · have hij : i < ⟨m, hm⟩ := by
          by_contra hji
          exact absurd hlt_t (not_lt_of_ge (hmono (le_of_not_gt hji)))
        have hi_eq : hawkesLambda μ Φ (y i).1 (finiteConfig y) = hawkesTriangular μ Φ y i :=
          ih i.1 hij i.2
        rw [hi_eq]; simp only [hij, hlt_t, true_and]
      · simp only [hlt_t, false_and, and_false, ↓reduceIte]
  intro j
  exact hind j.1 j.2

/-- Exact repaired `\label{eq:lambdaspecial}` evaluating `hawkesLambda μ Φ t (finiteConfig y)`
for every $t \ge 0$ (summing over all indices $i \in \mathrm{Fin}\,n$ with $0 < s_i < t$,
including $i = n - 1$ when $t > s_{n-1}$). -/
theorem hawkesLambda_finiteConfig_eq {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : ∀ u ≥ 0, 0 ≤ Φ u) {n : ℕ} {y : Fin n → SpaceX}
    (hy : Function.Injective y) (hmono : Monotone (fun i ↦ (y i).1)) (t : ℝ≥0) :
    hawkesLambda μ Φ t (finiteConfig y) = μ + ∑ i : Fin n,
      if (0 : ℝ≥0) < (y i).1 ∧ (y i).1 < t ∧ ((y i).2 : ℝ) ≤ hawkesTriangular μ Φ y i
        then Φ ((t : ℝ) - ((y i).1 : ℝ)) else 0 := by
  have hfin := finite_pts_finiteConfig_filter y
    (fun x ↦ (0 : ℝ≥0) < x.1 ∧ x.1 < t ∧
      (x.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1 (finiteConfig y))
  rw [hawkesLambda_eq_sde_of_finite hμ hΦ hfin]
  congr 1
  let e : Fin n ≃ (finiteConfig y).pts := Equiv.ofInjective y hy
  rw [← e.tsum_eq (fun x ↦ if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 < t ∧
        (x.1.2 : ℝ) ≤ hawkesLambda μ Φ x.1.1 (finiteConfig y)
      then Φ ((t : ℝ) - (x.1.1 : ℝ)) else 0), tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (if (0 : ℝ≥0) < (y i).1 ∧ (y i).1 < t ∧
        ((y i).2 : ℝ) ≤ hawkesLambda μ Φ (y i).1 (finiteConfig y)
      then Φ ((t : ℝ) - ((y i).1 : ℝ)) else 0) = _
  rw [hawkesLambda_finiteConfig_at_jump hμ hΦ hy hmono i]

/-- Specialization of `hawkesLambda_finiteConfig_eq` for $t > \max_i s_i$ and positive jump
times, explicitly showing all $n$ terms contribute (repaired `\label{eq:lambdaspecial}`). -/
theorem hawkesLambda_finiteConfig_eq_of_gt {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : ∀ u ≥ 0, 0 ≤ Φ u) {n : ℕ} {y : Fin n → SpaceX}
    (hy : Function.Injective y) (hmono : Monotone (fun i ↦ (y i).1))
    (hpos : ∀ i : Fin n, 0 < (y i).1) {t : ℝ≥0} (ht : ∀ i : Fin n, (y i).1 < t) :
    hawkesLambda μ Φ t (finiteConfig y) = μ + ∑ i : Fin n,
      if ((y i).2 : ℝ) ≤ hawkesTriangular μ Φ y i
        then Φ ((t : ℝ) - ((y i).1 : ℝ)) else 0 := by
  rw [hawkesLambda_finiteConfig_eq hμ hΦ hy hmono t]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ by simp [hpos i, ht i]

/-- Exact deterministic evaluation of the counting process `hawkesH μ Φ t (finiteConfig y)` for
every $t \ge 0$. -/
theorem hawkesH_finiteConfig_eq {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : ∀ u ≥ 0, 0 ≤ Φ u) {n : ℕ} {y : Fin n → SpaceX}
    (hy : Function.Injective y) (hmono : Monotone (fun i ↦ (y i).1)) (t : ℝ≥0) :
    hawkesH μ Φ t (finiteConfig y) = ∑ i : Fin n,
      if (0 : ℝ≥0) < (y i).1 ∧ (y i).1 ≤ t ∧ ((y i).2 : ℝ) ≤ hawkesTriangular μ Φ y i
        then (1 : ℝ) else 0 := by
  have hfin := finite_pts_finiteConfig_filter y
    (fun x ↦ (0 : ℝ≥0) < x.1 ∧ x.1 ≤ t ∧
      (x.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1 (finiteConfig y))
  rw [(hawkesH_eq_sde_and_ncard_of_finite μ Φ hfin).2]
  let e : Fin n ≃ (finiteConfig y).pts := Equiv.ofInjective y hy
  rw [← e.tsum_eq (fun x ↦ if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 ≤ t ∧
        (x.1.2 : ℝ) ≤ hawkesLambda μ Φ x.1.1 (finiteConfig y)
      then (1 : ℝ) else 0), tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (if (0 : ℝ≥0) < (y i).1 ∧ (y i).1 ≤ t ∧
        ((y i).2 : ℝ) ≤ hawkesLambda μ Φ (y i).1 (finiteConfig y)
      then (1 : ℝ) else 0) = _
  rw [hawkesLambda_finiteConfig_at_jump hμ hΦ hy hmono i]

end Papers.arxiv_2209_01972
