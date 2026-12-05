module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven Neth, "A Dilemma for Solomonoff
   Prediction", arXiv:2206.06473, https://arxiv.org/abs/2206.06473, DOI:
   https://doi.org/10.1017/psa.2022.72. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.AlgorithmicRandomness.TreeMartingale
public import Papers.arxiv_2206_06473.MonotoneMachines
public import Papers.arxiv_2206_06473.PreMeasures


/-!
# Solomonoff Semimeasure $\lambda_U$, Predictor, and Normalized Prior $\Lambda_U$

This module formalizes minimal programs $D_{U, b}$, the Solomonoff universal semimeasure
$\lambda_U$, the Solomonoff next-bit predictor $\lambda_U(xb \mid x)$, the normalized Solomonoff
prior $\Lambda_U$ and its Carathéodory extension, the Dominance/Invariance theorems, short-run UTM
relativity, and the left-c.e. (semi-computable) characterization of $\lambda_U$ from Sections 2–4
of Sven Neth, *"A Dilemma for Solomonoff Prediction"* (`arXiv:2206.06473v1`):

- **Minimal programs and Solomonoff semimeasure $\lambda_U$**: defines `monoOutputSet`,
  `minimalPrograms` ($D_{U, b}$), and `solomonoffSemimeasure` ($\lambda_U(b) = \sum_{\rho \in
  D_{U, b}} 2^{-|\rho|}$), proving $0 \le \lambda_U(b) \le 1$, prefix antitonicity, and the
  semimeasure superadditivity inequality $\lambda_U(x0) + \lambda_U(x1) \le \lambda_U(x)$.
- **Strict semimeasure defect and Solomonoff predictor**: proves strict positivity
  $0 < \lambda_U(b)$, strict defect $\lambda_U(x0) + \lambda_U(x1) < \lambda_U(x)$ and
  $\lambda_U(\varepsilon) < 1$ (`not_isPreMeasure_solomonoffSemimeasure`), and defines
  `solomonoffPredictor` ($\lambda_U(xb \mid x)$).
- **Normalized Solomonoff prior $\Lambda_U$ and Eq. `\eqref{normsolprior}` discrepancy**: defines
  `normalizedSolomonoffPrior` ($\Lambda_U$), proves `isPreMeasure_normalizedSolomonoffPrior`,
  `isOpenMinded_normalizedSolomonoffPrior`, $\lambda_U(x) \le \Lambda_U(x)$, and constructs the
  extending measure `normalizedSolomonoffMeasure`. Also formalizes
  `unscaledNormalizedSolomonoffPrior` for the literal printed formula
  $\Lambda_U(x0) = 1 - \Lambda_U(x1)$ in Eq. `\eqref{normsolprior}` and proves
  `not_isPreMeasure_unscaledNormalizedSolomonoffPrior`.
- **Invariance, positive mass on computable sequences, and short-run UTM relativity**: proves
  `solomonoffSemimeasure_domination`, `solomonoffSemimeasure_invariance`,
  `solomonoffSemimeasure_pos_of_computable`,
  `normalizedSolomonoffMeasure_singleton_pos_of_computable`, and
  `exists_universalMonotoneMachine_predictor_gt_half`.
- **Semi-computability (left-c.e.) of $\lambda_U$**: constructs the stage-bounded minimal-program
  approximant `solomonoffApproxRat` and proves `isLeftCE_solomonoffSemimeasure`.

## Main declarations

- `Papers.arxiv_2206_06473.monoOutputSet`, `Papers.arxiv_2206_06473.minimalPrograms`,
  `Papers.arxiv_2206_06473.solomonoffSemimeasure`,
  `Papers.arxiv_2206_06473.solomonoffSemimeasure_add_children_le`:
  minimal programs and Solomonoff semimeasure.
- `Papers.arxiv_2206_06473.solomonoffSemimeasure_pos`,
  `Papers.arxiv_2206_06473.solomonoffSemimeasure_strict_defect`,
  `Papers.arxiv_2206_06473.solomonoffSemimeasure_nil_lt_one`,
  `Papers.arxiv_2206_06473.not_isPreMeasure_solomonoffSemimeasure`,
  `Papers.arxiv_2206_06473.solomonoffPredictor`:
  strict semimeasure defect and Solomonoff next-bit predictor.
- `Papers.arxiv_2206_06473.normalizedSolomonoffPrior`,
  `Papers.arxiv_2206_06473.isPreMeasure_normalizedSolomonoffPrior`,
  `Papers.arxiv_2206_06473.isOpenMinded_normalizedSolomonoffPrior`,
  `Papers.arxiv_2206_06473.normalizedSolomonoffMeasure`,
  `Papers.arxiv_2206_06473.unscaledNormalizedSolomonoffPrior`,
  `Papers.arxiv_2206_06473.not_isPreMeasure_unscaledNormalizedSolomonoffPrior`:
  normalized Solomonoff prior and Equation `\eqref{normsolprior}` counterexample witness.
- `Papers.arxiv_2206_06473.solomonoffSemimeasure_domination`,
  `Papers.arxiv_2206_06473.solomonoffSemimeasure_invariance`,
  `Papers.arxiv_2206_06473.solomonoffSemimeasure_pos_of_computable`,
  `Papers.arxiv_2206_06473.normalizedSolomonoffMeasure_singleton_pos_of_computable`,
  `Papers.arxiv_2206_06473.exists_universalMonotoneMachine_predictor_gt_half`:
  dominance, invariance, positive mass on computable sequences, and short-run UTM dependence.
- `Papers.arxiv_2206_06473.isLeftCE_solomonoffSemimeasure`:
  left-c.e. (lower semi-computable) regularity of $\lambda_U$.

## Source correspondence

- `solomonoff-dilemma-final.tex` (`arXiv:2206.06473v1`):
  - Section 2, Eq. `\eqref{solprior}` (`solomonoff-dilemma-final.tex:93-96`):
    `monoOutputSet`, `minimalPrograms`, `solomonoffSemimeasure`.
  - Section 2, Eq. `\eqref{solpredictor}` (`solomonoff-dilemma-final.tex:110-113`):
    `solomonoffPredictor`, `solomonoffSemimeasure_div_lt_solomonoffPredictor_false`.
  - Section 2, semimeasure defect (`solomonoff-dilemma-final.tex:117-122`):
    `solomonoffSemimeasure_le_one`, `solomonoffSemimeasure_add_children_le`,
    `solomonoffSemimeasure_strict_defect`, `solomonoffSemimeasure_nil_lt_one`,
    `not_isPreMeasure_solomonoffSemimeasure`.
  - Section 2, Eq. (3) `\eqref{normsolprior}` (`solomonoff-dilemma-final.tex:124-127`):
    `normalizedSolomonoffPrior`, `isPreMeasure_normalizedSolomonoffPrior`,
    `normalizedSolomonoffMeasure`, and `not_isPreMeasure_unscaledNormalizedSolomonoffPrior`.
  - Section 3, UTM relativity (`solomonoff-dilemma-final.tex:135-166`):
    `exists_universalMonotoneMachine_predictor_gt_half`.
  - Section 3, Invariance & positive mass (`solomonoff-dilemma-final.tex:204-207`):
    `solomonoffSemimeasure_invariance`, `solomonoffSemimeasure_pos_of_computable`,
    `normalizedSolomonoffMeasure_singleton_pos_of_computable`.
  - Section 4, semi-computability (`solomonoff-dilemma-final.tex:237-244`):
    `isLeftCE_solomonoffSemimeasure`.

## Formalization notes

- Section 2, Eq. (3) `\eqref{normsolprior}` (`solomonoff-dilemma-final.tex:124-126`): the printed
  recurrence gives $\Lambda_U(x0) = 1 - \Lambda_U(x1)$ rather than
  $\Lambda_U(x0) = \Lambda_U(x) - \Lambda_U(x1)$. Formalized and refuted for every universal
  monotone machine in `not_isPreMeasure_unscaledNormalizedSolomonoffPrior` (see
  `Papers/arxiv_2206_06473/README.md`).
-/

public section
namespace Papers.arxiv_2206_06473
open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### 1. Minimal Programs $D_{U, b}$ and Solomonoff Semimeasure $\lambda_U$ -/
section SolomonoffSemimeasure

/-- The set of input programs `ρ` on which monotone machine `U` eventually outputs a string
extending `b`. -/
@[expose] def monoOutputSet (U : List Bool → ℕ → Option (List Bool)) (b : List Bool) :
    Set (List Bool) :=
  {ρ : List Bool | ∃ t y, U ρ t = some y ∧ b <+: y}

theorem monoOutputSet_def (U : List Bool → ℕ → Option (List Bool)) (b : List Bool) :
    monoOutputSet U b = {ρ : List Bool | ∃ t y, U ρ t = some y ∧ b <+: y} := rfl

@[simp, grind =]
theorem mem_monoOutputSet_iff {U : List Bool → ℕ → Option (List Bool)} {b ρ : List Bool} :
    ρ ∈ monoOutputSet U b ↔ ∃ t y, U ρ t = some y ∧ b <+: y := Iff.rfl

theorem monoOutputSet_upward {U : List Bool → ℕ → Option (List Bool)} (hU : IsMonotoneMachine U)
    {b ρ₁ ρ₂ : List Bool} (h₁ : ρ₁ ∈ monoOutputSet U b) (hpref : ρ₁ <+: ρ₂) :
    ρ₂ ∈ monoOutputSet U b := by
  rcases h₁ with ⟨t, y, hy, hby⟩
  rcases (optPrefix_some_iff y (U ρ₂ t)).mp (by rw [← hy]; exact hU.prefix_mono t hpref) with
    ⟨z, hz, hyz⟩
  exact ⟨t, z, hz, hby.trans hyz⟩

theorem monoOutputSet_antitone (U : List Bool → ℕ → Option (List Bool)) {b₁ b₂ : List Bool}
    (hb : b₁ <+: b₂) : monoOutputSet U b₂ ⊆ monoOutputSet U b₁ :=
  fun _ ⟨t, y, hy, hb₂y⟩ ↦ ⟨t, y, hy, hb.trans hb₂y⟩

theorem disjoint_monoOutputSet_of_incomparable {U : List Bool → ℕ → Option (List Bool)}
    (hU : IsMonotoneMachine U) {b₁ b₂ : List Bool} (h12 : ¬ b₁ <+: b₂) (h21 : ¬ b₂ <+: b₁) :
    Disjoint (monoOutputSet U b₁) (monoOutputSet U b₂) := by
  rw [Set.disjoint_left]
  rintro ρ ⟨t₁, y₁, hy₁, hb₁⟩ ⟨t₂, y₂, hy₂, hb₂⟩
  have h₁ : OptPrefix (some y₁) (U ρ (max t₁ t₂)) := by
    rw [← hy₁]; exact hU.time_mono_le ρ (le_max_left t₁ t₂)
  have h₂ : OptPrefix (some y₂) (U ρ (max t₁ t₂)) := by
    rw [← hy₂]; exact hU.time_mono_le ρ (le_max_right t₁ t₂)
  rcases optPrefix_or_of_le h₁ h₂ with h | h
  · rcases List.prefix_or_prefix_of_prefix (hb₁.trans h) hb₂ with h' | h'
    · exact h12 h'
    · exact h21 h'
  · rcases List.prefix_or_prefix_of_prefix hb₁ (hb₂.trans h) with h' | h'
    · exact h12 h'
    · exact h21 h'

/-- The set $D_{U, b}$ of prefix-minimal programs leading `U` to output a string starting with
`b`. -/
@[expose] def minimalPrograms (U : List Bool → ℕ → Option (List Bool)) (b : List Bool) :
    Set (List Bool) :=
  Computability.minimalPrefixes (monoOutputSet U b)

theorem minimalPrograms_def (U : List Bool → ℕ → Option (List Bool)) (b : List Bool) :
    minimalPrograms U b = Computability.minimalPrefixes (monoOutputSet U b) := rfl

theorem mem_minimalPrograms_iff {U : List Bool → ℕ → Option (List Bool)} {b ρ : List Bool} :
    ρ ∈ minimalPrograms U b ↔
      ρ ∈ monoOutputSet U b ∧ ∀ τ ∈ monoOutputSet U b, τ <+: ρ → τ = ρ :=
  Computability.mem_minimalPrefixes_iff

theorem minimalPrograms_subset_monoOutputSet (U : List Bool → ℕ → Option (List Bool))
    (b : List Bool) : minimalPrograms U b ⊆ monoOutputSet U b :=
  Computability.minimalPrefixes_subset _

theorem exists_mem_minimalPrograms_isPrefix {U : List Bool → ℕ → Option (List Bool)}
    {b ρ : List Bool} (hρ : ρ ∈ monoOutputSet U b) :
    ∃ τ ∈ minimalPrograms U b, τ <+: ρ := Computability.exists_mem_minimalPrefixes_isPrefix hρ

theorem isPrefixFree_minimalPrograms (U : List Bool → ℕ → Option (List Bool)) (b : List Bool) :
    IsPrefixFree (minimalPrograms U b) := Computability.isPrefixFree_minimalPrefixes _

theorem disjoint_minimalPrograms_of_incomparable {U : List Bool → ℕ → Option (List Bool)}
    (hU : IsMonotoneMachine U) {b₁ b₂ : List Bool} (h12 : ¬ b₁ <+: b₂) (h21 : ¬ b₂ <+: b₁) :
    Disjoint (minimalPrograms U b₁) (minimalPrograms U b₂) :=
  (disjoint_monoOutputSet_of_incomparable hU h12 h21).mono
    (minimalPrograms_subset_monoOutputSet U b₁) (minimalPrograms_subset_monoOutputSet U b₂)

theorem isPrefixFree_union_minimalPrograms_of_incomparable
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsMonotoneMachine U) {b₁ b₂ : List Bool}
    (h12 : ¬ b₁ <+: b₂) (h21 : ¬ b₂ <+: b₁) :
    IsPrefixFree (minimalPrograms U b₁ ∪ minimalPrograms U b₂) := by
  have hdisj := disjoint_monoOutputSet_of_incomparable hU h12 h21
  rintro p (hp | hp) q (hq | hq) hpq
  · exact isPrefixFree_minimalPrograms U b₁ p hp q hq hpq
  · exact False.elim (Set.disjoint_left.mp hdisj
      (monoOutputSet_upward hU (minimalPrograms_subset_monoOutputSet U b₁ hp) hpq)
      (minimalPrograms_subset_monoOutputSet U b₂ hq))
  · exact False.elim (Set.disjoint_left.mp hdisj
      (minimalPrograms_subset_monoOutputSet U b₁ hq)
      (monoOutputSet_upward hU (minimalPrograms_subset_monoOutputSet U b₂ hp) hpq))
  · exact isPrefixFree_minimalPrograms U b₂ p hp q hq hpq

private noncomputable def kraftENN (S : Set (List Bool)) : ℝ≥0∞ :=
  ∑' σ : S, (2 : ℝ≥0∞)⁻¹ ^ σ.1.length

private lemma kraftENN_eq_ofReal {S : Set (List Bool)} (hS : IsPrefixFree S) :
    kraftENN S = ENNReal.ofReal (∑' σ : S, (2 : ℝ)⁻¹ ^ σ.1.length) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hS.summable_two_inv_pow_length]
  exact tsum_congr fun σ ↦ by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat]

private lemma kraftENN_le_of_forall_prefix {A B : Set (List Bool)}
    (hA : IsPrefixFree A) (hB : IsPrefixFree B) (hex : ∀ u ∈ A, ∃ v ∈ B, v <+: u) :
    kraftENN A ≤ kraftENN B := by
  classical
  let e : (Σ v : B, {u : A // v.1 <+: u.1}) ≃ A :=
    { toFun := fun p ↦ p.2.1
      invFun := fun u ↦ ⟨⟨Classical.choose (hex u.1 u.2), (Classical.choose_spec (hex u.1 u.2)).1⟩,
        u, (Classical.choose_spec (hex u.1 u.2)).2⟩
      left_inv := fun ⟨v, u, hvu⟩ ↦ by
        have hv' : (⟨Classical.choose (hex u.1 u.2),
            (Classical.choose_spec (hex u.1 u.2)).1⟩ : B) = v := by
          ext1
          rcases List.prefix_or_prefix_of_prefix (Classical.choose_spec (hex u.1 u.2)).2 hvu with
            h | h
          · exact hB _ (Classical.choose_spec (hex u.1 u.2)).1 _ v.2 h
          · exact (hB _ v.2 _ (Classical.choose_spec (hex u.1 u.2)).1 h).symm
        cases hv'; rfl
      right_inv := fun _ ↦ rfl }
  rw [kraftENN, ← Equiv.tsum_eq e, tsum_sigma', kraftENN]
  refine tsum_le_tsum fun v ↦ ?_
  let Rv : Set (List Bool) := {r : List Bool | v.1 ++ r ∈ A}
  have hRv : IsPrefixFree Rv := fun r₁ hr₁ r₂ hr₂ hr ↦
    List.append_cancel_left (hA _ hr₁ _ hr₂ (by
      obtain ⟨s, hs⟩ := hr; exact ⟨s, by rw [List.append_assoc, hs]⟩))
  let ev : Rv ≃ {u : A // v.1 <+: u.1} :=
    { toFun := fun r ↦ ⟨⟨v.1 ++ r.1, r.2⟩, List.prefix_append v.1 r.1⟩
      invFun := fun u ↦ ⟨u.1.1.drop v.1.length, by
        obtain ⟨r, hr⟩ := u.2
        have hdrop : u.1.1.drop v.1.length = r := by rw [← hr, List.drop_left]
        change v.1 ++ u.1.1.drop v.1.length ∈ A; rw [hdrop, hr]; exact u.1.2⟩
      left_inv := fun r ↦ by ext; simp
      right_inv := fun u ↦ by
        ext1; ext1; obtain ⟨r, hr⟩ := u.2; dsimp only; rw [← hr, List.drop_left] }
  rw [← Equiv.tsum_eq ev]
  change (∑' r : Rv, (2 : ℝ≥0∞)⁻¹ ^ (v.1 ++ r.1).length) ≤ (2 : ℝ≥0∞)⁻¹ ^ v.1.length
  rw [show (∑' r : Rv, (2 : ℝ≥0∞)⁻¹ ^ (v.1 ++ r.1).length) =
      (2 : ℝ≥0∞)⁻¹ ^ v.1.length * kraftENN Rv by
    rw [kraftENN, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun r ↦ by rw [List.length_append, pow_add]]
  exact mul_le_of_le_one_right' hRv.tsum_ennreal_two_inv_pow_length_le_one

private lemma kraftENN_union_of_disjoint {A B : Set (List Bool)} (hdisj : Disjoint A B) :
    kraftENN (A ∪ B : Set (List Bool)) = kraftENN A + kraftENN B :=
  tsum_union_of_disjoint (f := fun σ : List Bool ↦ (2 : ℝ≥0∞)⁻¹ ^ σ.length) hdisj

/-- The **Solomonoff universal semimeasure** $\lambda_U(b) = \sum_{\rho \in D_{U, b}} 2^{-|\rho|}$
associated with a monotone machine `U`. -/
@[expose] noncomputable def solomonoffSemimeasure
    (U : List Bool → ℕ → Option (List Bool)) (b : List Bool) : ℝ :=
  ∑' ρ : minimalPrograms U b, (2 : ℝ)⁻¹ ^ ρ.1.length

theorem solomonoffSemimeasure_def (U : List Bool → ℕ → Option (List Bool)) (b : List Bool) :
    solomonoffSemimeasure U b = ∑' ρ : minimalPrograms U b, (2 : ℝ)⁻¹ ^ ρ.1.length := rfl

theorem summable_solomonoffSemimeasure (U : List Bool → ℕ → Option (List Bool)) (b : List Bool) :
    Summable (fun ρ : minimalPrograms U b ↦ (2 : ℝ)⁻¹ ^ ρ.1.length) :=
  (isPrefixFree_minimalPrograms U b).summable_two_inv_pow_length

theorem solomonoffSemimeasure_nonneg (U : List Bool → ℕ → Option (List Bool)) (b : List Bool) :
    0 ≤ solomonoffSemimeasure U b := tsum_nonneg fun _ ↦ by positivity

theorem solomonoffSemimeasure_le_one (U : List Bool → ℕ → Option (List Bool)) (b : List Bool) :
    solomonoffSemimeasure U b ≤ 1 :=
  (isPrefixFree_minimalPrograms U b).tsum_two_inv_pow_length_le_one

private lemma kraftENN_minimalPrograms (U : List Bool → ℕ → Option (List Bool)) (b : List Bool) :
    kraftENN (minimalPrograms U b) = ENNReal.ofReal (solomonoffSemimeasure U b) :=
  kraftENN_eq_ofReal (isPrefixFree_minimalPrograms U b)

theorem solomonoffSemimeasure_antitone_of_prefix (U : List Bool → ℕ → Option (List Bool))
    {b₁ b₂ : List Bool} (hb : b₁ <+: b₂) :
    solomonoffSemimeasure U b₂ ≤ solomonoffSemimeasure U b₁ := by
  have hle := kraftENN_le_of_forall_prefix
    (isPrefixFree_minimalPrograms U b₂) (isPrefixFree_minimalPrograms U b₁) fun u hu ↦
      exists_mem_minimalPrograms_isPrefix
        (monoOutputSet_antitone U hb (minimalPrograms_subset_monoOutputSet U b₂ hu))
  rw [kraftENN_minimalPrograms, kraftENN_minimalPrograms] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (solomonoffSemimeasure_nonneg U b₁)).mp hle

theorem solomonoffSemimeasure_add_children_le {U : List Bool → ℕ → Option (List Bool)}
    (hU : IsMonotoneMachine U) (x : List Bool) :
    solomonoffSemimeasure U (x ++ [false]) + solomonoffSemimeasure U (x ++ [true]) ≤
      solomonoffSemimeasure U x := by
  have h12 : ¬ (x ++ [false]) <+: (x ++ [true]) := by simp
  have h21 : ¬ (x ++ [true]) <+: (x ++ [false]) := by simp
  have hle := kraftENN_le_of_forall_prefix
    (isPrefixFree_union_minimalPrograms_of_incomparable hU h12 h21)
    (isPrefixFree_minimalPrograms U x) (by
      rintro u (hu | hu)
      · exact exists_mem_minimalPrograms_isPrefix (monoOutputSet_antitone U
          (List.prefix_append x [false]) (minimalPrograms_subset_monoOutputSet U (x ++ [false]) hu))
      · exact exists_mem_minimalPrograms_isPrefix (monoOutputSet_antitone U
          (List.prefix_append x [true]) (minimalPrograms_subset_monoOutputSet U (x ++ [true]) hu)))
  rw [kraftENN_union_of_disjoint (disjoint_minimalPrograms_of_incomparable hU h12 h21),
    kraftENN_minimalPrograms, kraftENN_minimalPrograms, kraftENN_minimalPrograms,
    ← ENNReal.ofReal_add (solomonoffSemimeasure_nonneg U _) (solomonoffSemimeasure_nonneg U _)]
    at hle
  exact (ENNReal.ofReal_le_ofReal_iff (solomonoffSemimeasure_nonneg U x)).mp hle

end SolomonoffSemimeasure

/-! ### 2. Strict Semimeasure Defect, Open-Mindedness, and Solomonoff Predictor -/

section StrictDefectAndPredictor

private lemma append_mem_minimalPrograms_of_sim_of_not_prefix
    {U M : List Bool → ℕ → Option (List Bool)} {π b ρ : List Bool}
    (hsim : ∀ ρ' b', π ++ ρ' ∈ monoOutputSet U b' ↔ ρ' ∈ monoOutputSet M b')
    (hno : ¬ ∃ u ∈ minimalPrograms U b, u <+: π)
    (hρ : ρ ∈ minimalPrograms M b) : π ++ ρ ∈ minimalPrograms U b := by
  have hπρ_out : π ++ ρ ∈ monoOutputSet U b := (hsim ρ b).mpr hρ.1
  obtain ⟨u, hu_min, hu_pref⟩ := exists_mem_minimalPrograms_isPrefix hπρ_out
  have hπ_u : π <+: u :=
    (List.prefix_or_prefix_of_prefix hu_pref (List.prefix_append π ρ)).resolve_left
      fun huπ ↦ hno ⟨u, hu_min, huπ⟩
  obtain ⟨ρ', rfl⟩ := hπ_u
  have hρ'_eq : ρ' = ρ := hρ.2 ρ' ((hsim ρ' b).mp hu_min.1)
    ((List.prefix_append_right_inj π).mp hu_pref)
  subst hρ'_eq; exact hu_min

/-- Every universal monotone machine assigns strictly positive Solomonoff semimeasure
`0 < solomonoffSemimeasure U b` to every finite binary word `b`. -/
theorem solomonoffSemimeasure_pos {U : List Bool → ℕ → Option (List Bool)}
    (hU : IsUniversalMonotoneMachine U) (b : List Bool) :
    0 < solomonoffSemimeasure U b := by
  obtain ⟨π, hπ⟩ := hU.2 (constMonoMachine b) (isMonotoneMachine_constMonoMachine b)
  have hπ_out : π ∈ monoOutputSet U b := by
    simpa using (hπ [] b).mpr ⟨0, b, rfl, List.prefix_refl b⟩
  obtain ⟨u, hu_mem, _⟩ := exists_mem_minimalPrograms_isPrefix hπ_out
  exact (show (0 : ℝ) < (2 : ℝ)⁻¹ ^ u.length by positivity).trans_le
    ((summable_solomonoffSemimeasure U b).le_tsum ⟨u, hu_mem⟩ fun _ _ ↦ by positivity)

/-- **Strict semimeasure defect**: for every universal monotone machine `U` and every binary word
`x`, $\lambda_U(x0) + \lambda_U(x1) < \lambda_U(x)$. -/
theorem solomonoffSemimeasure_strict_defect {U : List Bool → ℕ → Option (List Bool)}
    (hU : IsUniversalMonotoneMachine U) (x : List Bool) :
    solomonoffSemimeasure U (x ++ [false]) + solomonoffSemimeasure U (x ++ [true]) <
      solomonoffSemimeasure U x := by
  obtain ⟨π, hπ⟩ := hU.2 (constMonoMachine x) (isMonotoneMachine_constMonoMachine x)
  have hπ_out : π ∈ monoOutputSet U x := by
    simpa using (hπ [] x).mpr ⟨0, x, rfl, List.prefix_refl x⟩
  have hnot_xb : ∀ (b : Bool) (ρ : List Bool), π ++ ρ ∉ monoOutputSet U (x ++ [b]) := by
    intro b ρ hmem
    rcases (hπ ρ (x ++ [b])).mp hmem with ⟨_, y, hy, hxy⟩
    rw [constMonoMachine_apply, Option.some.injEq] at hy; subst hy
    have hlen := hxy.length_le; simp at hlen
  have h12 : ¬ (x ++ [false]) <+: (x ++ [true]) := by simp
  have h21 : ¬ (x ++ [true]) <+: (x ++ [false]) := by simp
  let D01 := minimalPrograms U (x ++ [false]) ∪ minimalPrograms U (x ++ [true])
  have hD01_pf : IsPrefixFree D01 := isPrefixFree_union_minimalPrograms_of_incomparable hU.1 h12 h21
  have hnot_D01 : ∀ u ∈ D01, ¬ u <+: π ∧ ¬ π <+: u := by
    rintro u (hu | hu)
    · refine ⟨fun huπ ↦ ?_, fun hπu ↦ ?_⟩
      · have hup := monoOutputSet_upward hU.1
          (minimalPrograms_subset_monoOutputSet U (x ++ [false]) hu) huπ
        exact hnot_xb false [] (by simpa using hup)
      · obtain ⟨ρ, hρ⟩ := hπu; subst hρ
        exact hnot_xb false ρ (minimalPrograms_subset_monoOutputSet U (x ++ [false]) hu)
    · refine ⟨fun huπ ↦ ?_, fun hπu ↦ ?_⟩
      · have hup := monoOutputSet_upward hU.1
          (minimalPrograms_subset_monoOutputSet U (x ++ [true]) hu) huπ
        exact hnot_xb true [] (by simpa using hup)
      · obtain ⟨ρ, hρ⟩ := hπu; subst hρ
        exact hnot_xb true ρ (minimalPrograms_subset_monoOutputSet U (x ++ [true]) hu)
  have hA_pf : IsPrefixFree (D01 ∪ {π}) := by
    rintro u (hu | rfl) v (hv | rfl) huv
    · exact hD01_pf u hu v hv huv
    · exact False.elim ((hnot_D01 u hu).1 huv)
    · exact False.elim ((hnot_D01 v hv).2 huv)
    · rfl
  have hdisj : Disjoint D01 {π} :=
    Set.disjoint_singleton_right.mpr fun h ↦ (hnot_D01 π h).1 (List.prefix_refl π)
  have hle_enn := kraftENN_le_of_forall_prefix hA_pf (isPrefixFree_minimalPrograms U x) (by
    rintro u ((hu | hu) | rfl)
    · exact exists_mem_minimalPrograms_isPrefix (monoOutputSet_antitone U
        (List.prefix_append x [false]) (minimalPrograms_subset_monoOutputSet U (x ++ [false]) hu))
    · exact exists_mem_minimalPrograms_isPrefix (monoOutputSet_antitone U
        (List.prefix_append x [true]) (minimalPrograms_subset_monoOutputSet U (x ++ [true]) hu))
    · exact exists_mem_minimalPrograms_isPrefix hπ_out)
  have hsing : kraftENN ({π} : Set (List Bool)) = (2 : ℝ≥0∞)⁻¹ ^ π.length := by
    rw [kraftENN]; exact tsum_singleton (f := fun σ : List Bool ↦ (2 : ℝ≥0∞)⁻¹ ^ σ.length) π
  rw [kraftENN_union_of_disjoint hdisj,
    kraftENN_union_of_disjoint (disjoint_minimalPrograms_of_incomparable hU.1 h12 h21),
    hsing, kraftENN_minimalPrograms, kraftENN_minimalPrograms, kraftENN_minimalPrograms,
    show (2 : ℝ≥0∞)⁻¹ ^ π.length = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ π.length) by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_add (solomonoffSemimeasure_nonneg U _) (solomonoffSemimeasure_nonneg U _),
    ← ENNReal.ofReal_add
      (add_nonneg (solomonoffSemimeasure_nonneg U _) (solomonoffSemimeasure_nonneg U _))
      (by positivity)] at hle_enn
  have hle := (ENNReal.ofReal_le_ofReal_iff (solomonoffSemimeasure_nonneg U x)).mp hle_enn
  linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ π.length by positivity]

/-- For every universal monotone machine `U`, $\lambda_U(\varepsilon) < 1$. -/
theorem solomonoffSemimeasure_nil_lt_one {U : List Bool → ℕ → Option (List Bool)}
    (hU : IsUniversalMonotoneMachine U) :
    solomonoffSemimeasure U [] < 1 := by
  obtain ⟨π₀, hπ₀⟩ := hU.2 emptyMonoMachine isMonotoneMachine_emptyMonoMachine
  have hnot_out : ∀ ρ : List Bool, π₀ ++ ρ ∉ monoOutputSet U [] := by
    intro ρ hmem; rcases (hπ₀ ρ []).mp hmem with ⟨_, _, hnone, _⟩
    rw [emptyMonoMachine_apply] at hnone; cases hnone
  have hpf : IsPrefixFree (minimalPrograms U [] ∪ {π₀}) := by
    rintro u (hu | rfl) v (hv | rfl) huv
    · exact isPrefixFree_minimalPrograms U [] u hu v hv huv
    · exact False.elim (hnot_out [] (by
        simpa using monoOutputSet_upward hU.1 (minimalPrograms_subset_monoOutputSet U [] hu) huv))
    · obtain ⟨ρ, rfl⟩ := huv
      exact False.elim (hnot_out ρ (minimalPrograms_subset_monoOutputSet U [] hv))
    · rfl
  have hdisj : Disjoint (minimalPrograms U []) {π₀} :=
    Set.disjoint_singleton_right.mpr fun h ↦
      hnot_out [] (by simpa using minimalPrograms_subset_monoOutputSet U [] h)
  have hkraft : kraftENN (minimalPrograms U [] ∪ {π₀}) ≤ 1 :=
    hpf.tsum_ennreal_two_inv_pow_length_le_one
  have hsing : kraftENN ({π₀} : Set (List Bool)) = (2 : ℝ≥0∞)⁻¹ ^ π₀.length := by
    rw [kraftENN]; exact tsum_singleton (f := fun σ : List Bool ↦ (2 : ℝ≥0∞)⁻¹ ^ σ.length) π₀
  rw [kraftENN_union_of_disjoint hdisj, kraftENN_minimalPrograms, hsing,
    show (2 : ℝ≥0∞)⁻¹ ^ π₀.length = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ π₀.length) by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_add (solomonoffSemimeasure_nonneg U []) (by positivity),
    ← ENNReal.ofReal_one] at hkraft
  have hle := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hkraft
  linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ π₀.length by positivity]

theorem solomonoffSemimeasure_nil_lt_one_univMonoStep :
    solomonoffSemimeasure univMonoStep [] < 1 :=
  solomonoffSemimeasure_nil_lt_one isUniversalMonotoneMachine_univMonoStep

theorem not_isPreMeasure_solomonoffSemimeasure {U : List Bool → ℕ → Option (List Bool)}
    (hU : IsUniversalMonotoneMachine U) :
    ¬ IsPreMeasure (solomonoffSemimeasure U) := fun hp ↦ by
  linarith [hp.nil, solomonoffSemimeasure_nil_lt_one hU]

/-- The **Solomonoff predictor** $\lambda_U(xb \mid x)$ giving the conditional probability that the
next bit is `b` after observing prefix `x`. -/
@[expose] noncomputable def solomonoffPredictor
    (U : List Bool → ℕ → Option (List Bool)) (x : List Bool) (b : Bool) : ℝ :=
  if b then
    solomonoffSemimeasure U (x ++ [true]) / solomonoffSemimeasure U x
  else
    1 - solomonoffSemimeasure U (x ++ [true]) / solomonoffSemimeasure U x

theorem solomonoffPredictor_def (U : List Bool → ℕ → Option (List Bool)) (x : List Bool)
    (b : Bool) :
    solomonoffPredictor U x b = if b then
      solomonoffSemimeasure U (x ++ [true]) / solomonoffSemimeasure U x
    else 1 - solomonoffSemimeasure U (x ++ [true]) / solomonoffSemimeasure U x := rfl

@[simp, grind =]
theorem solomonoffPredictor_true (U : List Bool → ℕ → Option (List Bool)) (x : List Bool) :
    solomonoffPredictor U x true =
      solomonoffSemimeasure U (x ++ [true]) / solomonoffSemimeasure U x := rfl

@[simp, grind =]
theorem solomonoffPredictor_false (U : List Bool → ℕ → Option (List Bool)) (x : List Bool) :
    solomonoffPredictor U x false =
      1 - solomonoffSemimeasure U (x ++ [true]) / solomonoffSemimeasure U x := rfl

theorem solomonoffPredictor_add_children (U : List Bool → ℕ → Option (List Bool))
    (x : List Bool) : solomonoffPredictor U x false + solomonoffPredictor U x true = 1 := by
  simp [sub_add_cancel]

theorem solomonoffPredictor_nonneg (U : List Bool → ℕ → Option (List Bool)) (x : List Bool)
    (b : Bool) : 0 ≤ solomonoffPredictor U x b := by
  cases b
  · rw [solomonoffPredictor_false, sub_nonneg]
    rcases eq_or_lt_of_le (solomonoffSemimeasure_nonneg U x) with hx0 | hxpos
    · rw [← hx0, div_zero]; exact zero_le_one
    · exact (div_le_one hxpos).mpr
        (solomonoffSemimeasure_antitone_of_prefix U (List.prefix_append x [true]))
  · exact div_nonneg (solomonoffSemimeasure_nonneg U _) (solomonoffSemimeasure_nonneg U _)

theorem solomonoffPredictor_le_one (U : List Bool → ℕ → Option (List Bool)) (x : List Bool)
    (b : Bool) : solomonoffPredictor U x b ≤ 1 := by
  have hsum := solomonoffPredictor_add_children U x
  cases b <;> linarith [solomonoffPredictor_nonneg U x false, solomonoffPredictor_nonneg U x true]

/-- Because $\lambda_U(x0) + \lambda_U(x1) < \lambda_U(x)$, the unnormalized ratio
$\lambda_U(x0) / \lambda_U(x)$ is strictly smaller than $\lambda_U(x0 \mid x)$. -/
theorem solomonoffSemimeasure_div_lt_solomonoffPredictor_false
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U)
    (x : List Bool) :
    solomonoffSemimeasure U (x ++ [false]) / solomonoffSemimeasure U x <
      solomonoffPredictor U x false := by
  have hx_pos : 0 < solomonoffSemimeasure U x := solomonoffSemimeasure_pos hU x
  have hdef := solomonoffSemimeasure_strict_defect hU x
  rw [solomonoffPredictor_false, lt_sub_iff_add_lt, ← add_div, div_lt_one hx_pos]
  exact hdef

end StrictDefectAndPredictor

/-! ### 3. Normalized Solomonoff Prior $\Lambda_U$ and Eq. `\eqref{normsolprior}` -/

section NormalizedSolomonoffPrior

/-- One recursive fold step computing `(x ++ [b], Λ_U(x ++ [b]))` from `(x, Λ_U(x))` according
to the normalized Solomonoff prior recurrence. -/
@[expose] noncomputable def normalizedSolomonoffStep
    (U : List Bool → ℕ → Option (List Bool)) (acc : List Bool × ℝ) (b : Bool) : List Bool × ℝ :=
  let nextTrue := acc.2 * (solomonoffSemimeasure U (acc.1 ++ [true]) /
    (solomonoffSemimeasure U (acc.1 ++ [false]) + solomonoffSemimeasure U (acc.1 ++ [true])))
  (acc.1 ++ [b], bif b then nextTrue else acc.2 - nextTrue)

private lemma normalizedSolomonoffStep_fst (U : List Bool → ℕ → Option (List Bool))
    (x : List Bool) : (x.foldl (normalizedSolomonoffStep U) ([], 1)).1 = x := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [normalizedSolomonoffStep]; rw [ih]

/-- The **normalized Solomonoff prior** $\Lambda_U : \mathcal{B}^* \to [0, 1]$ defined
recursively by $\Lambda_U(\varepsilon) = 1$,
$\Lambda_U(x1) = \Lambda_U(x) \frac{\lambda_U(x1)}{\lambda_U(x0) + \lambda_U(x1)}$, and
$\Lambda_U(x0) = \Lambda_U(x) - \Lambda_U(x1)$. -/
@[expose] noncomputable def normalizedSolomonoffPrior (U : List Bool → ℕ → Option (List Bool))
    (x : List Bool) : ℝ :=
  (x.foldl (normalizedSolomonoffStep U) ([], 1)).2

@[simp, grind =]
theorem normalizedSolomonoffPrior_nil (U : List Bool → ℕ → Option (List Bool)) :
    normalizedSolomonoffPrior U [] = 1 := rfl

@[simp, grind =]
theorem normalizedSolomonoffPrior_append_true (U : List Bool → ℕ → Option (List Bool))
    (x : List Bool) :
    normalizedSolomonoffPrior U (x ++ [true]) =
      normalizedSolomonoffPrior U x *
        (solomonoffSemimeasure U (x ++ [true]) /
          (solomonoffSemimeasure U (x ++ [false]) + solomonoffSemimeasure U (x ++ [true]))) := by
  dsimp only [normalizedSolomonoffPrior]
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [normalizedSolomonoffStep]; rw [normalizedSolomonoffStep_fst]; rfl

@[simp, grind =]
theorem normalizedSolomonoffPrior_append_false (U : List Bool → ℕ → Option (List Bool))
    (x : List Bool) :
    normalizedSolomonoffPrior U (x ++ [false]) =
      normalizedSolomonoffPrior U x - normalizedSolomonoffPrior U (x ++ [true]) := by
  rw [normalizedSolomonoffPrior_append_true]
  dsimp only [normalizedSolomonoffPrior]
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [normalizedSolomonoffStep]; rw [normalizedSolomonoffStep_fst]; rfl

theorem normalizedSolomonoffPrior_append_false_eq {U : List Bool → ℕ → Option (List Bool)}
    (hU : IsUniversalMonotoneMachine U) (x : List Bool) :
    normalizedSolomonoffPrior U (x ++ [false]) =
      normalizedSolomonoffPrior U x *
        (solomonoffSemimeasure U (x ++ [false]) /
          (solomonoffSemimeasure U (x ++ [false]) + solomonoffSemimeasure U (x ++ [true]))) := by
  have hsum_pos : 0 < solomonoffSemimeasure U (x ++ [false]) +
      solomonoffSemimeasure U (x ++ [true]) :=
    add_pos (solomonoffSemimeasure_pos hU _) (solomonoffSemimeasure_pos hU _)
  rw [normalizedSolomonoffPrior_append_false, normalizedSolomonoffPrior_append_true]
  field_simp [hsum_pos.ne']; ring

theorem isPreMeasure_normalizedSolomonoffPrior {U : List Bool → ℕ → Option (List Bool)}
    (hU : IsUniversalMonotoneMachine U) :
    IsPreMeasure (normalizedSolomonoffPrior U) := by
  refine ⟨fun x ↦ ?_, normalizedSolomonoffPrior_nil U, fun x ↦ ?_⟩
  · induction x using List.reverseRecOn with
    | nil => rw [normalizedSolomonoffPrior_nil]; exact zero_le_one
    | append_singleton xs b ih =>
      have hsum_pos : 0 < solomonoffSemimeasure U (xs ++ [false]) +
          solomonoffSemimeasure U (xs ++ [true]) :=
        add_pos (solomonoffSemimeasure_pos hU _) (solomonoffSemimeasure_pos hU _)
      cases b
      · rw [normalizedSolomonoffPrior_append_false_eq hU]
        exact mul_nonneg ih (div_nonneg (solomonoffSemimeasure_nonneg U _) hsum_pos.le)
      · rw [normalizedSolomonoffPrior_append_true]
        exact mul_nonneg ih (div_nonneg (solomonoffSemimeasure_nonneg U _) hsum_pos.le)
  · rw [normalizedSolomonoffPrior_append_false, sub_add_cancel]

theorem isOpenMinded_normalizedSolomonoffPrior {U : List Bool → ℕ → Option (List Bool)}
    (hU : IsUniversalMonotoneMachine U) :
    IsOpenMinded (normalizedSolomonoffPrior U) := by
  intro x
  induction x using List.reverseRecOn with
  | nil => rw [normalizedSolomonoffPrior_nil]; exact zero_lt_one
  | append_singleton xs b ih =>
    have hsum_pos : 0 < solomonoffSemimeasure U (xs ++ [false]) +
        solomonoffSemimeasure U (xs ++ [true]) :=
      add_pos (solomonoffSemimeasure_pos hU _) (solomonoffSemimeasure_pos hU _)
    cases b
    · rw [normalizedSolomonoffPrior_append_false_eq hU]
      exact mul_pos ih (div_pos (solomonoffSemimeasure_pos hU _) hsum_pos)
    · rw [normalizedSolomonoffPrior_append_true]
      exact mul_pos ih (div_pos (solomonoffSemimeasure_pos hU _) hsum_pos)

theorem solomonoffSemimeasure_le_normalizedSolomonoffPrior
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U)
    (x : List Bool) :
    solomonoffSemimeasure U x ≤ normalizedSolomonoffPrior U x := by
  induction x using List.reverseRecOn with
  | nil => rw [normalizedSolomonoffPrior_nil]; exact solomonoffSemimeasure_le_one U []
  | append_singleton xs b ih =>
    let S := solomonoffSemimeasure U (xs ++ [false]) + solomonoffSemimeasure U (xs ++ [true])
    have hS_pos : 0 < S :=
      add_pos (solomonoffSemimeasure_pos hU _) (solomonoffSemimeasure_pos hU _)
    have hS_le : S ≤ normalizedSolomonoffPrior U xs :=
      (solomonoffSemimeasure_add_children_le hU.1 xs).trans ih
    cases b
    · rw [normalizedSolomonoffPrior_append_false_eq hU]
      exact (mul_div_cancel₀ _ hS_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_right hS_le (div_nonneg (solomonoffSemimeasure_nonneg U _) hS_pos.le))
    · rw [normalizedSolomonoffPrior_append_true]
      exact (mul_div_cancel₀ _ hS_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_right hS_le (div_nonneg (solomonoffSemimeasure_nonneg U _) hS_pos.le))

/-- The unique probability measure on `ℕ → Bool` extending $\Lambda_U$ via Carathéodory's
extension theorem. -/
@[expose] noncomputable def normalizedSolomonoffMeasure
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U) :
    Measure (ℕ → Bool) :=
  (isPreMeasure_normalizedSolomonoffPrior hU).toMeasure

/-- Definitional unfolding of `normalizedSolomonoffMeasure`. -/
theorem normalizedSolomonoffMeasure_def {U : List Bool → ℕ → Option (List Bool)}
    (hU : IsUniversalMonotoneMachine U) :
    normalizedSolomonoffMeasure hU = (isPreMeasure_normalizedSolomonoffPrior hU).toMeasure := rfl

instance instIsProbabilityMeasure_normalizedSolomonoffMeasure
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U) :
    IsProbabilityMeasure (normalizedSolomonoffMeasure hU) := by
  rw [normalizedSolomonoffMeasure_def]; infer_instance

@[simp]
theorem normalizedSolomonoffMeasure_wordCylinder {U : List Bool → ℕ → Option (List Bool)}
    (hU : IsUniversalMonotoneMachine U) (x : List Bool) :
    normalizedSolomonoffMeasure hU (ProbabilityTheory.wordCylinder x) =
      ENNReal.ofReal (normalizedSolomonoffPrior U x) :=
  (isPreMeasure_normalizedSolomonoffPrior hU).toMeasure_wordCylinder x

@[simp]
theorem normalizedSolomonoffMeasure_real_wordCylinder {U : List Bool → ℕ → Option (List Bool)}
    (hU : IsUniversalMonotoneMachine U) (x : List Bool) :
    (normalizedSolomonoffMeasure hU).real (ProbabilityTheory.wordCylinder x) =
      normalizedSolomonoffPrior U x :=
  (isPreMeasure_normalizedSolomonoffPrior hU).toMeasure_real_wordCylinder x

/-- Literal step of Equation (3) `\eqref{normsolprior}` in `arXiv:2206.06473v1`
(`solomonoff-dilemma-final.tex:124-126`), where the false-branch clause writes
$1 - \Lambda_U(x1)$ rather than $\Lambda_U(x) - \Lambda_U(x1)$. -/
@[expose] noncomputable def unscaledNormalizedSolomonoffStep
    (U : List Bool → ℕ → Option (List Bool)) (acc : List Bool × ℝ) (b : Bool) :
    List Bool × ℝ :=
  let nextTrue := acc.2 * (solomonoffSemimeasure U (acc.1 ++ [true]) /
    (solomonoffSemimeasure U (acc.1 ++ [false]) + solomonoffSemimeasure U (acc.1 ++ [true])))
  (acc.1 ++ [b], bif b then nextTrue else 1 - nextTrue)

private lemma unscaledNormalizedSolomonoffStep_fst
    (U : List Bool → ℕ → Option (List Bool)) (x : List Bool) :
    (x.foldl (unscaledNormalizedSolomonoffStep U) ([], 1)).1 = x := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [unscaledNormalizedSolomonoffStep]; rw [ih]

/-- Literal function defined by the unscaled false-branch recurrence in Equation (3)
`\eqref{normsolprior}` of `arXiv:2206.06473v1`. -/
@[expose] noncomputable def unscaledNormalizedSolomonoffPrior
    (U : List Bool → ℕ → Option (List Bool)) (x : List Bool) : ℝ :=
  (x.foldl (unscaledNormalizedSolomonoffStep U) ([], 1)).2

@[simp, grind =]
theorem unscaledNormalizedSolomonoffPrior_nil (U : List Bool → ℕ → Option (List Bool)) :
    unscaledNormalizedSolomonoffPrior U [] = 1 := rfl

@[simp, grind =]
theorem unscaledNormalizedSolomonoffPrior_append_true
    (U : List Bool → ℕ → Option (List Bool)) (x : List Bool) :
    unscaledNormalizedSolomonoffPrior U (x ++ [true]) =
      unscaledNormalizedSolomonoffPrior U x *
        (solomonoffSemimeasure U (x ++ [true]) /
          (solomonoffSemimeasure U (x ++ [false]) +
            solomonoffSemimeasure U (x ++ [true]))) := by
  dsimp only [unscaledNormalizedSolomonoffPrior]
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [unscaledNormalizedSolomonoffStep]
  rw [unscaledNormalizedSolomonoffStep_fst]; rfl

@[simp, grind =]
theorem unscaledNormalizedSolomonoffPrior_append_false
    (U : List Bool → ℕ → Option (List Bool)) (x : List Bool) :
    unscaledNormalizedSolomonoffPrior U (x ++ [false]) =
      1 - unscaledNormalizedSolomonoffPrior U (x ++ [true]) := by
  rw [unscaledNormalizedSolomonoffPrior_append_true]
  dsimp only [unscaledNormalizedSolomonoffPrior]
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [unscaledNormalizedSolomonoffStep]
  rw [unscaledNormalizedSolomonoffStep_fst]; rfl

/-- **Counterexample witness for Equation (3) `\eqref{normsolprior}` (`arXiv:2206.06473v1`, lines
124–126)**: for every universal monotone machine `U`, the literal recurrence with `1 - f(x1)` fails
cylinder additivity at `x = [true]` and therefore is not a pre-measure. -/
theorem not_isPreMeasure_unscaledNormalizedSolomonoffPrior
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U) :
    ¬ IsPreMeasure (unscaledNormalizedSolomonoffPrior U) := by
  intro hp
  have h0 : 0 < solomonoffSemimeasure U [false] := solomonoffSemimeasure_pos hU [false]
  have h1 : 0 < solomonoffSemimeasure U [true] := solomonoffSemimeasure_pos hU [true]
  have hlt : unscaledNormalizedSolomonoffPrior U [true] < 1 := by
    have heq : [true] = ([] : List Bool) ++ [true] := rfl
    rw [heq, unscaledNormalizedSolomonoffPrior_append_true,
      unscaledNormalizedSolomonoffPrior_nil, one_mul]
    simp only [List.nil_append]
    rw [div_lt_one (add_pos h0 h1)]
    linarith
  have hadd := hp.add_children [true]
  rw [unscaledNormalizedSolomonoffPrior_append_false, sub_add_cancel] at hadd
  linarith

/-- Concrete instantiation of `not_isPreMeasure_unscaledNormalizedSolomonoffPrior` on the
canonical universal monotone machine `univMonoStep`. -/
theorem not_isPreMeasure_unscaledNormalizedSolomonoffPrior_univMonoStep :
    ¬ IsPreMeasure (unscaledNormalizedSolomonoffPrior univMonoStep) :=
  not_isPreMeasure_unscaledNormalizedSolomonoffPrior isUniversalMonotoneMachine_univMonoStep

end NormalizedSolomonoffPrior

/-! ### 4. Invariance, Domination, Positive Mass, and Short-Run UTM Relativity -/

section DominationAndRelativity

/-- **Solomonoff Dominance Theorem**: for any universal monotone machine `U` and any monotone
machine `M`, there is a constant `c > 0` such that `c * λ_M(b) ≤ λ_U(b)` for all `b`. -/
theorem solomonoffSemimeasure_domination {U M : List Bool → ℕ → Option (List Bool)}
    (hU : IsUniversalMonotoneMachine U) (hM : IsMonotoneMachine M) :
    ∃ c : ℝ, 0 < c ∧
      ∀ b : List Bool, c * solomonoffSemimeasure M b ≤ solomonoffSemimeasure U b := by
  obtain ⟨π, hπ⟩ := hU.2 M hM
  refine ⟨(2 : ℝ)⁻¹ ^ π.length, by positivity, fun b ↦ ?_⟩
  by_cases hex : ∃ u ∈ minimalPrograms U b, u <+: π
  · obtain ⟨u, hu_mem, hu_pref⟩ := hex
    have hpow : (2 : ℝ)⁻¹ ^ π.length ≤ (2 : ℝ)⁻¹ ^ u.length :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hu_pref.length_le
    calc (2 : ℝ)⁻¹ ^ π.length * solomonoffSemimeasure M b
        ≤ (2 : ℝ)⁻¹ ^ π.length * 1 :=
          mul_le_mul_of_nonneg_left (solomonoffSemimeasure_le_one M b) (by positivity)
      _ = (2 : ℝ)⁻¹ ^ π.length := mul_one _
      _ ≤ (2 : ℝ)⁻¹ ^ u.length := hpow
      _ ≤ solomonoffSemimeasure U b :=
          (summable_solomonoffSemimeasure U b).le_tsum ⟨u, hu_mem⟩ fun _ _ ↦ by positivity
  · let f : minimalPrograms M b → minimalPrograms U b := fun ρ ↦
      ⟨π ++ ρ.1, append_mem_minimalPrograms_of_sim_of_not_prefix
        (fun ρ' b' ↦ hπ ρ' b') hex ρ.2⟩
    have hinj : Function.Injective f := fun ρ₁ ρ₂ heq ↦
      Subtype.ext (List.append_cancel_left (congrArg Subtype.val heq))
    rw [solomonoffSemimeasure, solomonoffSemimeasure, ← tsum_mul_left]
    refine ((summable_solomonoffSemimeasure M b).mul_left
      ((2 : ℝ)⁻¹ ^ π.length)).tsum_le_tsum_of_inj
      f hinj (fun _ _ ↦ by positivity) (fun ρ ↦ ?_) (summable_solomonoffSemimeasure U b)
    rw [List.length_append, pow_add]

/-- **Invariance Theorem**: any two universal monotone machines `U` and `U'` dominate each other's
Solomonoff semimeasures up to a positive multiplicative constant. -/
theorem solomonoffSemimeasure_invariance {U U' : List Bool → ℕ → Option (List Bool)}
    (hU : IsUniversalMonotoneMachine U) (hU' : IsUniversalMonotoneMachine U') :
    ∃ c : ℝ, 0 < c ∧
      ∀ b : List Bool, c * solomonoffSemimeasure U' b ≤ solomonoffSemimeasure U b :=
  solomonoffSemimeasure_domination hU hU'.1

/-- Every computable infinite binary sequence `ω : ℕ → Bool` has prefixes whose Solomonoff
semimeasure is bounded below by a uniform positive constant `c > 0`. -/
theorem solomonoffSemimeasure_pos_of_computable {U : List Bool → ℕ → Option (List Bool)}
    (hU : IsUniversalMonotoneMachine U) {ω : ℕ → Bool} (hω : Computable ω) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ solomonoffSemimeasure U (ProbabilityTheory.prefixList n ω) := by
  let M : List Bool → ℕ → Option (List Bool) := fun _ t ↦ some (Computability.prefixWord ω t)
  have hM : IsMonotoneMachine M :=
    ⟨(Computable.option_some.comp
        ((Computability.computable_prefixWord hω).comp Computable.snd)).to₂,
      fun _ t ↦ Computability.prefixWord_isPrefix_iff.mpr (Nat.le_succ t),
      fun _ _ _ _ ↦ optPrefix_refl _⟩
  obtain ⟨c, hc_pos, hdom⟩ := solomonoffSemimeasure_domination hU hM
  refine ⟨c, hc_pos, fun n ↦ ?_⟩
  let b := ProbabilityTheory.prefixList n ω
  have hmin_nil : ([] : List Bool) ∈ minimalPrograms M b :=
    mem_minimalPrograms_iff.mpr
      ⟨⟨n, b, by dsimp only [M, b]; rw [prefixList_eq_prefixWord], List.prefix_refl b⟩,
        fun _ _ hτ ↦ List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hτ.length_le)⟩
  have hmin_eq : minimalPrograms M b = {[]} := by
    ext τ; refine ⟨fun hτ ↦ Set.mem_singleton_iff.mpr (hτ.2 [] hmin_nil.1 List.nil_prefix).symm,
      fun hτ ↦ Set.mem_singleton_iff.mp hτ ▸ hmin_nil⟩
  have hle := hdom b; rw [solomonoffSemimeasure, hmin_eq] at hle; simpa using hle

/-- The normalized Solomonoff measure assigns strictly positive real mass to `{ω}` for every
computable infinite binary sequence `ω : ℕ → Bool`. -/
theorem normalizedSolomonoffMeasure_real_singleton_pos_of_computable
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U)
    {ω : ℕ → Bool} (hω : Computable ω) :
    0 < (normalizedSolomonoffMeasure hU).real {ω} := by
  obtain ⟨c, hc_pos, hc_le⟩ := solomonoffSemimeasure_pos_of_computable hU hω
  refine hc_pos.trans_le (ge_of_tendsto
    (tendsto_measureReal_wordCylinder_prefixList (normalizedSolomonoffMeasure hU) ω)
    (Eventually.of_forall fun n ↦ ?_))
  rw [normalizedSolomonoffMeasure_real_wordCylinder]
  exact (hc_le n).trans (solomonoffSemimeasure_le_normalizedSolomonoffPrior hU _)

/-- The normalized Solomonoff measure assigns strictly positive `ℝ≥0∞`-mass to `{ω}` for every
computable infinite binary sequence `ω : ℕ → Bool`. -/
theorem normalizedSolomonoffMeasure_singleton_pos_of_computable
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U)
    {ω : ℕ → Bool} (hω : Computable ω) :
    0 < normalizedSolomonoffMeasure hU {ω} := by
  have hreal := normalizedSolomonoffMeasure_real_singleton_pos_of_computable hU hω
  rw [Measure.real_def, ENNReal.toReal_pos_iff] at hreal
  exact hreal.1

/-- Modified monotone machine assigning the 1-bit program `[false]` to output `x ++ [b]` and
delegating `true :: ρ` to `U ρ`. -/
@[expose] def biasMonoMachine (U : List Bool → ℕ → Option (List Bool))
    (x : List Bool) (b : Bool) : List Bool → ℕ → Option (List Bool)
  | [], _ => none
  | false :: _, _ => some (x ++ [b])
  | true :: ρ, t => U ρ t

theorem isMonotoneMachine_biasMonoMachine {U : List Bool → ℕ → Option (List Bool)}
    (hU : IsMonotoneMachine U) (x : List Bool) (b : Bool) :
    IsMonotoneMachine (biasMonoMachine U x b) := by
  refine ⟨?_, ?_, ?_⟩
  · have hsome : Computable₂ (fun (a : List Bool × ℕ) (c : Bool) ↦
        bif c then U a.1.tail a.2 else some (x ++ [b])) :=
      Computable₂.mk <| Computable.cond Computable.snd
        (hU.computable₂.comp
          (Primrec.list_tail.to_comp.comp (Computable.fst.comp Computable.fst))
          (Computable.snd.comp Computable.fst))
        (Computable.const (some (x ++ [b])))
    exact Computable₂.mk <| (Computable.option_casesOn
      (Primrec.list_head?.to_comp.comp Computable.fst) (Computable.const none) hsome).of_eq
      fun ⟨u, t⟩ ↦ by cases u with | nil => rfl | cons c ρ => cases c <;> rfl
  · rintro (_ | ⟨_ | _, ρ⟩) t
    · trivial
    · exact optPrefix_refl _
    · exact hU.time_mono ρ t
  · rintro (_ | ⟨_ | _, ρ₁⟩) u₂ t ⟨r, rfl⟩
    · trivial
    · exact optPrefix_refl _
    · exact hU.prefix_mono t (List.prefix_append ρ₁ r)

theorem isUniversalMonotoneMachine_biasMonoMachine
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U)
    (x : List Bool) (b : Bool) :
    IsUniversalMonotoneMachine (biasMonoMachine U x b) := by
  refine ⟨isMonotoneMachine_biasMonoMachine hU.1 x b, fun M hM ↦ ?_⟩
  obtain ⟨π, hπ⟩ := hU.2 M hM
  refine ⟨true :: π, fun ρ y ↦ ?_⟩
  simpa [List.cons_append, biasMonoMachine] using hπ ρ y

private lemma mem_minimalPrograms_biasMonoMachine_false {U : List Bool → ℕ → Option (List Bool)}
    {x y : List Bool} {b : Bool} (hy : y <+: x ++ [b]) :
    [false] ∈ minimalPrograms (biasMonoMachine U x b) y := by
  refine mem_minimalPrograms_iff.mpr ⟨⟨0, x ++ [b], rfl, hy⟩, fun τ hτ hτf ↦ ?_⟩
  rcases hτ with ⟨t, z, hz, _⟩
  cases τ with
  | nil => simp [biasMonoMachine] at hz
  | cons c r =>
    have hlen := hτf.length_le
    simp only [List.length_cons, List.length_nil, Nat.add_le_add_iff_right] at hlen
    have hr : r = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hr
    have hc : c = false := by
      have h0 := List.prefix_iff_getElem?.mp hτf 0 (by simp)
      simpa using h0
    subst hc; rfl

theorem true_cons_mem_minimalPrograms_biasMonoMachine
    {U : List Bool → ℕ → Option (List Bool)} (x y ρ : List Bool) (b : Bool) :
    true :: ρ ∈ minimalPrograms (biasMonoMachine U x b) y ↔ ρ ∈ minimalPrograms U y := by
  simp only [mem_minimalPrograms_iff, mem_monoOutputSet_iff]
  constructor
  · rintro ⟨⟨t, z, hz, hyz⟩, hmin⟩
    refine ⟨⟨t, z, hz, hyz⟩, fun τ ⟨t', z', hz', hyz'⟩ hτρ ↦ ?_⟩
    have heq := hmin (true :: τ) ⟨t', z', hz', hyz'⟩ (List.cons_prefix_cons.mpr ⟨rfl, hτρ⟩)
    exact List.cons.inj heq |>.2
  · rintro ⟨⟨t, z, hz, hyz⟩, hmin⟩
    refine ⟨⟨t, z, hz, hyz⟩, fun u ⟨t', z', hz', hyz'⟩ hu ↦ ?_⟩
    cases u with
    | nil => simp [biasMonoMachine] at hz'
    | cons c τ =>
      have hc : c = true := by
        have h0 := List.prefix_iff_getElem?.mp hu 0 (by simp)
        simpa using h0
      subst hc
      have hτρ : τ <+: ρ := (List.cons_prefix_cons.mp hu).2
      exact congrArg (List.cons true) (hmin τ ⟨t', z', hz', hyz'⟩ hτρ)

theorem solomonoffSemimeasure_biasMonoMachine_of_prefix
    {U : List Bool → ℕ → Option (List Bool)} {x y : List Bool} {b : Bool}
    (hy : y <+: x ++ [b]) :
    solomonoffSemimeasure (biasMonoMachine U x b) y =
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * solomonoffSemimeasure U y := by
  let M := biasMonoMachine U x b
  let e : Option (minimalPrograms U y) ≃ minimalPrograms M y :=
    { toFun := fun o ↦ match o with
        | none => ⟨[false], mem_minimalPrograms_biasMonoMachine_false hy⟩
        | some ρ => ⟨true :: ρ.1, (true_cons_mem_minimalPrograms_biasMonoMachine x y ρ.1 b).mpr ρ.2⟩
      invFun := fun u ↦
        match hu : u.1 with
        | [] => False.elim <| by
            rcases u.2.1 with ⟨t, z, hz, _⟩; rw [hu] at hz; simp [M, biasMonoMachine] at hz
        | false :: _ => none
        | true :: ρ => some ⟨ρ, (true_cons_mem_minimalPrograms_biasMonoMachine x y ρ b).mp
            (hu ▸ u.2)⟩
      left_inv := fun o ↦ by cases o <;> rfl
      right_inv := fun ⟨u, hu⟩ ↦ by
        rcases u with _ | ⟨_ | _, ρ⟩
        · rcases hu.1 with ⟨t, z, hz, _⟩; simp [M, biasMonoMachine] at hz
        · have heq := hu.2 [false] ⟨0, x ++ [b], rfl, hy⟩
            (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩)
          exact Subtype.ext heq
        · rfl }
  have he_none : (e none).1 = [false] := rfl
  have he_some : ∀ ρ : minimalPrograms U y, (e (some ρ)).1 = true :: ρ.1 := fun _ ↦ rfl
  have hsum : Summable (fun o : Option (minimalPrograms U y) ↦
      (2 : ℝ)⁻¹ ^ (e o).1.length) :=
    (e.summable_iff).mpr (summable_solomonoffSemimeasure M y)
  have htsum_opt : (∑' o : Option (minimalPrograms U y), (2 : ℝ)⁻¹ ^ (e o).1.length) =
      (2 : ℝ)⁻¹ ^ ([false] : List Bool).length +
        ∑' ρ : minimalPrograms U y, (2 : ℝ)⁻¹ ^ (true :: ρ.1).length := by
    rw [hsum.tsum_eq_add_tsum_ite none, he_none]
    congr 1
    refine tsum_eq_tsum_of_ne_zero_bij (fun x ↦ some x.1)
      (fun _ _ h ↦ Subtype.ext (Option.some.inj h)) ?_ (fun _ ↦ by simp [he_some])
    rintro (_ | ρ) ho
    · simp at ho
    · exact ⟨⟨ρ, ne_of_gt (by positivity)⟩, rfl⟩
  rw [solomonoffSemimeasure, ← Equiv.tsum_eq e, htsum_opt, solomonoffSemimeasure, ← tsum_mul_left]
  simp only [List.length_cons]
  congr 1
  refine tsum_congr fun ρ ↦ ?_
  ring

theorem solomonoffSemimeasure_biasMonoMachine_not_bit
    {U : List Bool → ℕ → Option (List Bool)} (x : List Bool) (b : Bool) :
    solomonoffSemimeasure (biasMonoMachine U x b) (x ++ [!b]) =
      (1 / 2 : ℝ) * solomonoffSemimeasure U (x ++ [!b]) := by
  let M := biasMonoMachine U x b
  let e : minimalPrograms U (x ++ [!b]) ≃ minimalPrograms M (x ++ [!b]) :=
    { toFun := fun ρ ↦ ⟨true :: ρ.1,
        (true_cons_mem_minimalPrograms_biasMonoMachine x (x ++ [!b]) ρ.1 b).mpr ρ.2⟩
      invFun := fun u ↦
        match hu : u.1 with
        | [] => False.elim <| by
            rcases u.2.1 with ⟨t, z, hz, _⟩; rw [hu] at hz; simp [M, biasMonoMachine] at hz
        | false :: r => False.elim <| by
            rcases u.2.1 with ⟨t, z, hz, hpref⟩; rw [hu] at hz
            simp only [M, biasMonoMachine, Option.some.injEq] at hz; subst hz
            have hget := List.prefix_iff_getElem?.mp hpref x.length (by simp)
            simp at hget
        | true :: ρ => ⟨ρ, (true_cons_mem_minimalPrograms_biasMonoMachine x (x ++ [!b]) ρ b).mp
            (hu ▸ u.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨u, hu⟩ ↦ by
        rcases u with _ | ⟨_ | _, ρ⟩
        · rcases hu.1 with ⟨t, z, hz, _⟩; simp [M, biasMonoMachine] at hz
        · rcases hu.1 with ⟨t, z, hz, hpref⟩
          simp only [M, biasMonoMachine, Option.some.injEq] at hz; subst hz
          have hget := List.prefix_iff_getElem?.mp hpref x.length (by simp)
          simp at hget
        · rfl }
  have he_apply : ∀ ρ : minimalPrograms U (x ++ [!b]), (e ρ).1 = true :: ρ.1 :=
    fun _ ↦ rfl
  rw [solomonoffSemimeasure, ← Equiv.tsum_eq e, solomonoffSemimeasure, ← tsum_mul_left]
  refine tsum_congr fun ρ ↦ ?_
  rw [he_apply ρ, List.length_cons]
  ring

/-- **Short-run UTM relativity** (Section 3): for every universal monotone machine `U`, every
finite prefix `x` (such as $0^{10}$), and either target next bit `b ∈ {false, true}`, there exists
a universal monotone machine `U'` that assigns conditional probability strictly greater than `1/2`
to next bit `b` after `x` under both the Solomonoff predictor $\lambda_{U'}(xb \mid x)$ and the
normalized Solomonoff prior $\Lambda_{U'}(xb) / \Lambda_{U'}(x)$. -/
theorem exists_universalMonotoneMachine_predictor_gt_half
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U)
    (x : List Bool) (b : Bool) :
    ∃ U' : List Bool → ℕ → Option (List Bool),
      IsUniversalMonotoneMachine U' ∧
      (1 / 2 : ℝ) < solomonoffPredictor U' x b ∧
      (1 / 2 : ℝ) < normalizedSolomonoffPrior U' (x ++ [b]) / normalizedSolomonoffPrior U' x := by
  let U' := biasMonoMachine U x b
  have hU' : IsUniversalMonotoneMachine U' := isUniversalMonotoneMachine_biasMonoMachine hU x b
  have hx_lt1 : solomonoffSemimeasure U x < 1 :=
    (solomonoffSemimeasure_antitone_of_prefix U List.nil_prefix).trans_lt
      (solomonoffSemimeasure_nil_lt_one hU)
  have hxb_eq : solomonoffSemimeasure U' (x ++ [b]) =
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * solomonoffSemimeasure U (x ++ [b]) :=
    solomonoffSemimeasure_biasMonoMachine_of_prefix (List.prefix_refl (x ++ [b]))
  have hx_eq : solomonoffSemimeasure U' x =
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * solomonoffSemimeasure U x :=
    solomonoffSemimeasure_biasMonoMachine_of_prefix (List.prefix_append x [b])
  have hnb_eq : solomonoffSemimeasure U' (x ++ [!b]) =
      (1 / 2 : ℝ) * solomonoffSemimeasure U (x ++ [!b]) :=
    solomonoffSemimeasure_biasMonoMachine_not_bit x b
  have hnb_le : solomonoffSemimeasure U (x ++ [!b]) ≤ solomonoffSemimeasure U x :=
    solomonoffSemimeasure_antitone_of_prefix U (List.prefix_append x [!b])
  have hU'x_pos : 0 < solomonoffSemimeasure U' x := solomonoffSemimeasure_pos hU' x
  have hU'x_lt1 : solomonoffSemimeasure U' x < 1 := by linarith
  have hpred : (1 / 2 : ℝ) < solomonoffPredictor U' x b := by
    cases b
    · rw [solomonoffPredictor_false, lt_sub_iff_add_lt]
      simp only [Bool.not_false] at hnb_eq hnb_le
      have h1_lt :
          solomonoffSemimeasure U' (x ++ [true]) < (1 / 2 : ℝ) * solomonoffSemimeasure U' x := by
        linarith
      have hdiv :
          solomonoffSemimeasure U' (x ++ [true]) / solomonoffSemimeasure U' x < (1 / 2 : ℝ) :=
        (div_lt_iff₀ hU'x_pos).mpr h1_lt
      linarith
    · rw [solomonoffPredictor_true, lt_div_iff₀ hU'x_pos]
      linarith [solomonoffSemimeasure_nonneg U (x ++ [true])]
  have hnorm : (1 / 2 : ℝ) <
      normalizedSolomonoffPrior U' (x ++ [b]) / normalizedSolomonoffPrior U' x := by
    have hΛ_pos : 0 < normalizedSolomonoffPrior U' x := isOpenMinded_normalizedSolomonoffPrior hU' x
    have hsum_pos : 0 < solomonoffSemimeasure U' (x ++ [false]) +
        solomonoffSemimeasure U' (x ++ [true]) :=
      add_pos (solomonoffSemimeasure_pos hU' _) (solomonoffSemimeasure_pos hU' _)
    cases b
    · rw [normalizedSolomonoffPrior_append_false_eq hU', mul_div_cancel_left₀ _ hΛ_pos.ne',
        lt_div_iff₀ hsum_pos]
      simp only [Bool.not_false] at hnb_eq hnb_le
      linarith [solomonoffSemimeasure_nonneg U (x ++ [false])]
    · rw [normalizedSolomonoffPrior_append_true, mul_div_cancel_left₀ _ hΛ_pos.ne',
        lt_div_iff₀ hsum_pos]
      simp only [Bool.not_true] at hnb_eq hnb_le
      linarith [solomonoffSemimeasure_nonneg U (x ++ [true])]
  exact ⟨U', hU', hpred, hnorm⟩

end DominationAndRelativity

/-! ### 5. Semi-Computability (Left-C.E.) of $\lambda_U$ -/

section SemiComputability

private lemma list_foldl_eq_nat_rec {α β : Type*} [Inhabited α] (f : β → α → β) (init : β)
    (l : List α) :
    l.foldl f init =
      Nat.rec (motive := fun _ ↦ β) init (fun i acc ↦ f acc (l.getD i default)) l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs a ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, ih]
    dsimp only
    have hrec : ∀ k ≤ xs.length,
        Nat.rec (motive := fun _ ↦ β) init (fun i acc ↦ f acc ((xs ++ [a]).getD i default)) k =
          Nat.rec (motive := fun _ ↦ β) init (fun i acc ↦ f acc (xs.getD i default)) k := by
      intro k hk; induction k with
      | zero => rfl
      | succ k ihk =>
        dsimp only; rw [ihk (Nat.le_of_succ_le hk)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (Nat.lt_of_succ_le hk)]
    rw [hrec xs.length le_rfl]; simp [List.getD_eq_getElem?_getD]

private lemma computable_list_foldl {α β : Type*} [Primcodable α] [Primcodable β] [Inhabited α]
    {f : β → α → β} (hf : Computable₂ f) (init : β) :
    Computable (fun l : List α ↦ l.foldl f init) :=
  (Computable.nat_rec Primrec.list_length.to_comp (Computable.const init)
    (hf.comp (Computable.snd.comp Computable.snd)
      ((Primrec.list_getD default).to_comp.comp Computable.fst
        (Computable.fst.comp Computable.snd))).to₂).of_eq fun l ↦
    (list_foldl_eq_nat_rec f init l).symm
private lemma list_foldl_rat_sum_eq (l : List ℚ) (acc : ℚ) :
    l.foldl (· + ·) acc = acc + l.sum := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih => simp [ih, add_assoc]
private lemma computable_list_rat_sum {α : Type*} [Primcodable α] {f : α → List ℚ}
    (hf : Computable f) : Computable (fun a ↦ (f a).sum) := by
  have hfold := computable_list_foldl Computability.computable_rat_add 0
  refine (hfold.comp hf).of_eq fun a ↦ ?_
  rw [list_foldl_rat_sum_eq, zero_add]
private def checkMonoStep (b : List Bool) : Option (List Bool) → Bool
  | none => false
  | some y => decide (b <+: y)
private lemma primrec₂_checkMonoStep : Primrec₂ checkMonoStep :=
  Primrec₂.mk <| (Primrec.option_casesOn Primrec.snd (Primrec.const false)
    (List.primrecRel_isPrefix.decide.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq
    fun ⟨b, o⟩ ↦ by cases o <;> rfl
private def hasMonoOutputAux (b : List Bool) (outs : List (Option (List Bool))) : Bool :=
  outs.foldl (fun acc o ↦ acc || checkMonoStep b o) false
private lemma primrec₂_hasMonoOutputAux : Primrec₂ hasMonoOutputAux :=
  Primrec₂.mk <| Primrec.list_foldl Primrec.snd (Primrec.const false)
    (Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      (primrec₂_checkMonoStep.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd))).to₂

private lemma hasMonoOutputAux_map (b : List Bool) (f : ℕ → Option (List Bool)) (l : List ℕ) :
    hasMonoOutputAux b (l.map f) = l.any (fun t ↦ checkMonoStep b (f t)) := by
  have hgen : ∀ (l : List ℕ) (init : Bool),
      (l.map f).foldl (fun acc o ↦ acc || checkMonoStep b o) init =
        (init || l.any (fun t ↦ checkMonoStep b (f t))) := by
    intro l; induction l with
    | nil => intro init; simp
    | cons t l ih => intro init; simp [ih, Bool.or_assoc]
  simpa [hasMonoOutputAux] using hgen l false

private def hasMonoOutputUpTo (U : List Bool → ℕ → Option (List Bool)) (b ρ : List Bool)
    (s : ℕ) : Bool :=
  (List.range s).any fun t ↦
    match U ρ t with
    | none => false
    | some y => decide (b <+: y)

private lemma hasMonoOutputUpTo_eq_true_iff (U : List Bool → ℕ → Option (List Bool))
    (b ρ : List Bool) (s : ℕ) :
    hasMonoOutputUpTo U b ρ s = true ↔ ∃ t < s, ∃ y : List Bool, U ρ t = some y ∧ b <+: y := by
  simp only [hasMonoOutputUpTo, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨t, hts, ht⟩
    rcases hu : U ρ t with _ | y
    · rw [hu] at ht; contradiction
    · rw [hu] at ht; simp only [decide_eq_true_eq] at ht; exact ⟨t, hts, y, hu, ht⟩
  · rintro ⟨t, hts, y, hu, hby⟩
    exact ⟨t, hts, by rw [hu]; simp [hby]⟩

private def allWordsUpTo : ℕ → List (List Bool)
  | 0 => Computability.allBinaryWords 0
  | s + 1 => allWordsUpTo s ++ Computability.allBinaryWords (s + 1)

private lemma primrec_allWordsUpTo : Primrec allWordsUpTo :=
  (Primrec.nat_rec₁ (Computability.allBinaryWords 0)
    (Primrec.list_append.comp Primrec.snd
      (Computability.primrec_allBinaryWords.comp (Primrec.succ.comp Primrec.fst))).to₂).of_eq
    fun s ↦ by
      induction s with
      | zero => rfl
      | succ s ih =>
        change (Nat.rec (Computability.allBinaryWords 0)
          (fun a b ↦ b ++ Computability.allBinaryWords (a + 1)) s) ++
          Computability.allBinaryWords (s + 1) = allWordsUpTo (s + 1)
        rw [ih]; rfl

private lemma mem_allWordsUpTo_iff {w : List Bool} {s : ℕ} :
    w ∈ allWordsUpTo s ↔ w.length ≤ s := by
  induction s with
  | zero => simp [allWordsUpTo]
  | succ s ih =>
    rw [allWordsUpTo, List.mem_append, ih, Computability.mem_allBinaryWords_iff]
    omega

private lemma nodup_allBinaryWords (d : ℕ) : (Computability.allBinaryWords d).Nodup := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Computability.allBinaryWords_succ, List.nodup_append]
    refine ⟨ih.map List.cons_injective, ih.map List.cons_injective, fun w₁ h1 w₂ h2 heq ↦ ?_⟩
    rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩
    cases heq

private lemma nodup_allWordsUpTo (s : ℕ) : (allWordsUpTo s).Nodup := by
  induction s with
  | zero => simp [allWordsUpTo]
  | succ s ih =>
    rw [allWordsUpTo, List.nodup_append]
    refine ⟨ih, nodup_allBinaryWords (s + 1), fun w₁ h1 w₂ h2 heq ↦ ?_⟩
    have hl1 := mem_allWordsUpTo_iff.mp h1
    have hl2 := Computability.mem_allBinaryWords_iff.mp (heq ▸ h2)
    omega

private def boundedCandList (U : List Bool → ℕ → Option (List Bool)) (b : List Bool) (s : ℕ) :
    List (List Bool) :=
  (allWordsUpTo s).filter (fun ρ ↦ hasMonoOutputUpTo U b ρ s)

private def boundedMinimalList (U : List Bool → ℕ → Option (List Bool)) (b : List Bool)
    (s : ℕ) : List (List Bool) :=
  let cand := boundedCandList U b s
  cand.filter (fun ρ ↦ cand.all (fun τ ↦ decide (¬ (τ <+: ρ) ∨ τ = ρ)))

/-- Stage-`s` lower rational approximation $\sum_{\rho \in D_{U,b}^{(s)}} 2^{-|\rho|}$ to
$\lambda_U(b)$. -/
noncomputable def solomonoffApproxRat (U : List Bool → ℕ → Option (List Bool))
    (s : ℕ) (b : List Bool) : ℚ :=
  ((boundedMinimalList U b s).map (fun ρ ↦ (2 : ℚ)⁻¹ ^ ρ.length)).sum

private lemma computable_hasMonoOutputUpTo {U : List Bool → ℕ → Option (List Bool)}
    (hU : Computable₂ U) :
    Computable₂ (fun (p : ℕ × List Bool) (ρ : List Bool) ↦ hasMonoOutputUpTo U p.2 ρ p.1) := by
  let P := (ℕ × List Bool) × List Bool
  have hrange : Computable (fun r : P ↦ List.range r.1.1) :=
    Primrec.list_range.to_comp.comp (Computable.fst.comp Computable.fst)
  have hu : Computable₂ (fun (r : P) (t : ℕ) ↦ U r.2 t) :=
    (hU.comp (Computable.snd.comp Computable.fst) Computable.snd).to₂
  have hmap : Computable (fun r : P ↦ (List.range r.1.1).map (U r.2)) :=
    Computable.list_map hrange hu
  refine Computable₂.mk <| (primrec₂_hasMonoOutputAux.to_comp.comp
    (Computable.snd.comp Computable.fst) hmap).of_eq fun ⟨⟨s, b⟩, ρ⟩ ↦ ?_
  rw [hasMonoOutputAux_map]
  dsimp only [hasMonoOutputUpTo]
  refine congr_arg (List.any (List.range s)) (funext fun t ↦ ?_)
  cases U ρ t <;> rfl

private def boundedCandAux (words : List (List Bool)) (flags : List Bool) : List (List Bool) :=
  (List.range words.length).filterMap fun i ↦
    if flags.getD i false then words[i]? else none

private lemma primrec₂_boundedCandAux : Primrec₂ boundedCandAux := by
  have hlen : Primrec (fun q : List (List Bool) × List Bool ↦ List.range q.1.length) :=
    Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)
  have hflag : Primrec₂ (fun (q : List (List Bool) × List Bool) (i : ℕ) ↦ q.2.getD i false) :=
    (Primrec.list_getD false).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hget : Primrec₂ (fun (q : List (List Bool) × List Bool) (i : ℕ) ↦ q.1[i]?) :=
    Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hbody : Primrec₂ (fun (q : List (List Bool) × List Bool) (i : ℕ) ↦
      if q.2.getD i false then q.1[i]? else none) :=
    Primrec.ite (Primrec.eq.comp hflag (Primrec.const true)) hget (Primrec.const none)
  exact Primrec₂.mk (Primrec.listFilterMap hlen hbody)

private lemma boundedCandAux_map (l : List (List Bool)) (p : List Bool → Bool) :
    boundedCandAux l (l.map p) = l.filter p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    dsimp only [boundedCandAux] at ih ⊢
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons]
    simp only [List.map_cons, List.getD_cons_zero, List.getElem?_cons_zero]
    rw [List.filterMap_map]
    have htail : (List.range l.length).filterMap
        ((fun i ↦ if (p a :: l.map p).getD i false then (a :: l)[i]? else none) ∘ (· + 1)) =
        (List.range l.length).filterMap
          (fun i ↦ if (l.map p).getD i false then l[i]? else none) :=
      List.filterMap_congr fun i _ ↦ rfl
    rw [htail, ih, List.filter_cons]
    cases p a <;> rfl

private lemma computable_boundedCandList {U : List Bool → ℕ → Option (List Bool)}
    (hU : Computable₂ U) :
    Computable (fun p : ℕ × List Bool ↦ boundedCandList U p.2 p.1) := by
  have hwords : Computable (fun p : ℕ × List Bool ↦ allWordsUpTo p.1) :=
    primrec_allWordsUpTo.to_comp.comp Computable.fst
  have hflags : Computable (fun p : ℕ × List Bool ↦
      (allWordsUpTo p.1).map (fun ρ ↦ hasMonoOutputUpTo U p.2 ρ p.1)) :=
    Computable.list_map hwords (computable_hasMonoOutputUpTo hU)
  refine (primrec₂_boundedCandAux.to_comp.comp hwords hflags).of_eq fun p ↦ ?_
  exact boundedCandAux_map (allWordsUpTo p.1) (fun ρ ↦ hasMonoOutputUpTo U p.2 ρ p.1)

private def boundedMinimalAux (cand : List (List Bool)) : List (List Bool) :=
  cand.filterMap fun ρ ↦
    if (cand.filterMap fun τ ↦
        if τ <+: ρ ∧ τ ≠ ρ then some τ else none).length = 0
    then some ρ else none

private lemma primrec_boundedMinimalAux : Primrec boundedMinimalAux := by
  have hp : PrimrecPred (fun q : (List (List Bool) × List Bool) × List Bool ↦
      q.2 <+: q.1.2 ∧ q.2 ≠ q.1.2) :=
    (List.primrecRel_isPrefix.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).and
      (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).not
  have hinnerBody : Primrec₂ (fun (q : List (List Bool) × List Bool) (τ : List Bool) ↦
      if τ <+: q.2 ∧ τ ≠ q.2 then some τ else none) :=
    Primrec.ite hp (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  have hinner : Primrec (fun q : List (List Bool) × List Bool ↦
      q.1.filterMap (fun τ ↦ if τ <+: q.2 ∧ τ ≠ q.2 then some τ else none)) :=
    Primrec.listFilterMap Primrec.fst hinnerBody
  have hcheck : PrimrecPred (fun q : List (List Bool) × List Bool ↦
      (q.1.filterMap (fun τ ↦ if τ <+: q.2 ∧ τ ≠ q.2 then some τ else none)).length = 0) :=
    Primrec.eq.comp (Primrec.list_length.comp hinner) (Primrec.const 0)
  have houterBody : Primrec₂ (fun (cand : List (List Bool)) (ρ : List Bool) ↦
      if (cand.filterMap fun τ ↦
          if τ <+: ρ ∧ τ ≠ ρ then some τ else none).length = 0
      then some ρ else none) :=
    Primrec.ite hcheck (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  exact Primrec.listFilterMap Primrec.id houterBody

private lemma boundedMinimalAux_eq (cand : List (List Bool)) :
    boundedMinimalAux cand =
      cand.filter (fun ρ ↦ cand.all (fun τ ↦ decide (¬ (τ <+: ρ) ∨ τ = ρ))) := by
  rw [← List.filterMap_eq_filter]
  dsimp only [boundedMinimalAux]
  refine List.filterMap_congr fun ρ _ ↦ ?_
  have hiff : (cand.filterMap fun τ ↦
        if τ <+: ρ ∧ τ ≠ ρ then some τ else none).length = 0 ↔
      cand.all (fun τ ↦ decide (¬ (τ <+: ρ) ∨ τ = ρ)) = true := by
    rw [List.length_eq_zero_iff, List.filterMap_eq_nil_iff, List.all_eq_true]
    refine ⟨fun h τ hτ ↦ ?_, fun h τ hτ ↦ ?_⟩
    · specialize h τ hτ
      by_cases hpref : τ <+: ρ
      · by_cases heq : τ = ρ
        · simp [heq]
        · simp [hpref, heq] at h
      · simp [hpref]
    · specialize h τ hτ
      simp only [decide_eq_true_eq] at h
      rcases h with hnot | rfl <;> simp [hnot]
  dsimp only [Option.guard]
  by_cases h1 : (cand.filterMap fun τ ↦ if τ <+: ρ ∧ τ ≠ ρ then some τ else none).length = 0
  · have h2 := hiff.mp h1
    simp only [h1, h2, ↓reduceIte]
  · have h2 : ¬ (cand.all fun τ ↦ decide (¬ τ <+: ρ ∨ τ = ρ)) = true := mt hiff.mpr h1
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]

private lemma computable_boundedMinimalList {U : List Bool → ℕ → Option (List Bool)}
    (hU : Computable₂ U) :
    Computable (fun p : ℕ × List Bool ↦ boundedMinimalList U p.2 p.1) :=
  (primrec_boundedMinimalAux.to_comp.comp (computable_boundedCandList hU)).of_eq fun p ↦
    boundedMinimalAux_eq (boundedCandList U p.2 p.1)

private lemma computable_solomonoffApproxRat {U : List Bool → ℕ → Option (List Bool)}
    (hU : Computable₂ U) : Computable₂ (solomonoffApproxRat U) := by
  have hpow : Computable (fun ρ : List Bool ↦ (2 : ℚ)⁻¹ ^ ρ.length) :=
    Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) Primrec.list_length.to_comp
  exact Computable₂.mk <| computable_list_rat_sum
    (Computable.list_map (computable_boundedMinimalList hU) (hpow.comp Computable.snd))

private lemma nodup_boundedMinimalList (U : List Bool → ℕ → Option (List Bool))
    (b : List Bool) (s : ℕ) : (boundedMinimalList U b s).Nodup :=
  ((nodup_allWordsUpTo s).filter _).filter _

private lemma mem_boundedMinimalList_iff {U : List Bool → ℕ → Option (List Bool)}
    {b ρ : List Bool} {s : ℕ} :
    ρ ∈ boundedMinimalList U b s ↔
      ρ.length ≤ s ∧ hasMonoOutputUpTo U b ρ s = true ∧
        ∀ τ : List Bool, τ.length ≤ s → hasMonoOutputUpTo U b τ s = true → τ <+: ρ → τ = ρ := by
  simp only [boundedMinimalList, boundedCandList, List.mem_filter, mem_allWordsUpTo_iff,
    List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hlen, hhas⟩, hall⟩
    exact ⟨hlen, hhas, fun τ hτl hτh hpref ↦ (hall τ ⟨hτl, hτh⟩).resolve_left (not_not.mpr hpref)⟩
  · rintro ⟨hlen, hhas, hall⟩
    refine ⟨⟨hlen, hhas⟩, fun τ ⟨hτl, hτh⟩ ↦ ?_⟩
    by_cases hpref : τ <+: ρ
    · exact Or.inr (hall τ hτl hτh hpref)
    · exact Or.inl hpref

private lemma isPrefixFree_boundedMinimalList (U : List Bool → ℕ → Option (List Bool))
    (b : List Bool) (s : ℕ) :
    IsPrefixFree ((boundedMinimalList U b s).toFinset : Set (List Bool)) := by
  intro u hu v hv huv
  rw [Finset.mem_coe, List.mem_toFinset, mem_boundedMinimalList_iff] at hu hv
  exact hv.2.2 u hu.1 hu.2.1 huv

private lemma exists_prefix_in_boundedMinimalList {U : List Bool → ℕ → Option (List Bool)}
    {b u : List Bool} {s : ℕ} (hu_len : u.length ≤ s) (hu_has : hasMonoOutputUpTo U b u s = true) :
    ∃ v ∈ boundedMinimalList U b s, v <+: u := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ v : List Bool, v.length = k ∧ v.length ≤ s ∧
    hasMonoOutputUpTo U b v s = true ∧ v <+: u
  have hex : ∃ k, P k := ⟨u.length, u, rfl, hu_len, hu_has, List.prefix_refl u⟩
  obtain ⟨v, hv_len, hv_s, hv_has, hv_pref⟩ := Nat.find_spec hex
  refine ⟨v, mem_boundedMinimalList_iff.mpr ⟨hv_s, hv_has, fun τ hτ_s hτ_has hτv ↦ ?_⟩, hv_pref⟩
  have hle : Nat.find hex ≤ τ.length :=
    Nat.find_min' hex ⟨τ, rfl, hτ_s, hτ_has, hτv.trans hv_pref⟩
  exact hτv.eq_of_length (le_antisymm hτv.length_le (hv_len ▸ hle))

private lemma solomonoffApproxRat_nonneg (U : List Bool → ℕ → Option (List Bool))
    (b : List Bool) (s : ℕ) : 0 ≤ solomonoffApproxRat U s b := by
  dsimp only [solomonoffApproxRat]
  refine List.sum_nonneg fun q hq ↦ ?_
  rcases List.mem_map.mp hq with ⟨ρ, _, rfl⟩
  positivity

private lemma solomonoffApproxRat_cast_eq_tsum (U : List Bool → ℕ → Option (List Bool))
    (b : List Bool) (s : ℕ) :
    (solomonoffApproxRat U s b : ℝ) =
      ∑' σ : ((boundedMinimalList U b s).toFinset : Set (List Bool)), (2 : ℝ)⁻¹ ^ σ.1.length := by
  classical
  let F := (boundedMinimalList U b s).toFinset
  have hsum : (solomonoffApproxRat U s b : ℝ) = ∑ ρ ∈ F, (2 : ℝ)⁻¹ ^ ρ.length := by
    dsimp only [solomonoffApproxRat, F]
    rw [← List.sum_toFinset _ (nodup_boundedMinimalList U b s), Rat.cast_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    simp
  let emb : {u // u ∈ F} ↪ (F : Set (List Bool)) :=
    ⟨fun u ↦ ⟨u.1, Finset.mem_coe.mpr u.2⟩, fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h)⟩
  rw [hsum, tsum_eq_sum (s := F.attach.map emb) (fun σ hσ ↦
      False.elim (hσ (Finset.mem_map.mpr
        ⟨⟨σ.1, Finset.mem_coe.mp σ.2⟩, Finset.mem_attach _ _, rfl⟩))),
    Finset.sum_map]
  exact (Finset.sum_attach F (fun ρ ↦ (2 : ℝ)⁻¹ ^ ρ.length)).symm

private lemma solomonoffApproxRat_mono (U : List Bool → ℕ → Option (List Bool))
    (b : List Bool) : Monotone (fun s ↦ solomonoffApproxRat U s b) := by
  intro s₁ s₂ hs
  have hsub : ∀ u ∈ (boundedMinimalList U b s₁).toFinset,
      ∃ v ∈ (boundedMinimalList U b s₂).toFinset, v <+: u := by
    intro u hu
    rw [List.mem_toFinset, mem_boundedMinimalList_iff] at hu
    obtain ⟨t, hts, y, hy, hby⟩ := (hasMonoOutputUpTo_eq_true_iff U b u s₁).mp hu.2.1
    have hu_has₂ : hasMonoOutputUpTo U b u s₂ = true :=
      (hasMonoOutputUpTo_eq_true_iff U b u s₂).mpr ⟨t, hts.trans_le hs, y, hy, hby⟩
    obtain ⟨v, hv, hvu⟩ := exists_prefix_in_boundedMinimalList (hu.1.trans hs) hu_has₂
    exact ⟨v, List.mem_toFinset.mpr hv, hvu⟩
  have hle := kraftENN_le_of_forall_prefix
    (isPrefixFree_boundedMinimalList U b s₁) (isPrefixFree_boundedMinimalList U b s₂) hsub
  rw [kraftENN_eq_ofReal (isPrefixFree_boundedMinimalList U b s₁),
    kraftENN_eq_ofReal (isPrefixFree_boundedMinimalList U b s₂),
    ← solomonoffApproxRat_cast_eq_tsum, ← solomonoffApproxRat_cast_eq_tsum] at hle
  exact Rat.cast_le.mp ((ENNReal.ofReal_le_ofReal_iff
    (Rat.cast_nonneg.mpr (solomonoffApproxRat_nonneg U b s₂))).mp hle)

private lemma solomonoffApproxRat_le_solomonoffSemimeasure
    (U : List Bool → ℕ → Option (List Bool)) (b : List Bool) (s : ℕ) :
    (solomonoffApproxRat U s b : ℝ) ≤ solomonoffSemimeasure U b := by
  have hsub : ∀ u ∈ (boundedMinimalList U b s).toFinset,
      ∃ v ∈ minimalPrograms U b, v <+: u := by
    intro u hu
    rw [List.mem_toFinset, mem_boundedMinimalList_iff] at hu
    obtain ⟨t, _, y, hy, hby⟩ := (hasMonoOutputUpTo_eq_true_iff U b u s).mp hu.2.1
    exact exists_mem_minimalPrograms_isPrefix ⟨t, y, hy, hby⟩
  have hle := kraftENN_le_of_forall_prefix
    (isPrefixFree_boundedMinimalList U b s) (isPrefixFree_minimalPrograms U b) hsub
  rw [kraftENN_eq_ofReal (isPrefixFree_boundedMinimalList U b s),
    kraftENN_minimalPrograms, ← solomonoffApproxRat_cast_eq_tsum] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (solomonoffSemimeasure_nonneg U b)).mp hle

private lemma tendsto_solomonoffApproxRat (U : List Bool → ℕ → Option (List Bool))
    (b : List Bool) :
    Tendsto (fun s ↦ (solomonoffApproxRat U s b : ℝ)) atTop
      (nhds (solomonoffSemimeasure U b)) := by
  classical
  have hmono : Monotone (fun s ↦ (solomonoffApproxRat U s b : ℝ)) :=
    fun s₁ s₂ hs ↦ Rat.cast_le.mpr (solomonoffApproxRat_mono U b hs)
  have hub : ∀ s : ℕ, (solomonoffApproxRat U s b : ℝ) ≤ solomonoffSemimeasure U b :=
    solomonoffApproxRat_le_solomonoffSemimeasure U b
  have hbdd : BddAbove (Set.range (fun s ↦ (solomonoffApproxRat U s b : ℝ))) :=
    ⟨solomonoffSemimeasure U b, Set.forall_mem_range.mpr hub⟩
  suffices hsup : (⨆ s, (solomonoffApproxRat U s b : ℝ)) = solomonoffSemimeasure U b by
    rw [← hsup]; exact tendsto_atTop_ciSup hmono hbdd
  refine le_antisymm (ciSup_le hub) ?_
  rw [solomonoffSemimeasure]
  refine Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun F ↦ ?_
  have hwit : ∀ u : minimalPrograms U b, ∃ t : ℕ, ∃ y, U u.1 t = some y ∧ b <+: y :=
    fun u ↦ u.2.1
  let S : ℕ := F.sup (fun u ↦ max u.1.length (Classical.choose (hwit u) + 1))
  have hF_sub :
      F.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ (boundedMinimalList U b S).toFinset := by
    intro ρ hρ
    rcases Finset.mem_map.mp hρ with ⟨u, huF, rfl⟩
    rw [List.mem_toFinset, mem_boundedMinimalList_iff]
    have hle_S : max u.1.length (Classical.choose (hwit u) + 1) ≤ S :=
      Finset.le_sup (f := fun u : minimalPrograms U b ↦
        max u.1.length (Classical.choose (hwit u) + 1)) huF
    have hlen : u.1.length ≤ S := (le_max_left _ _).trans hle_S
    have ht_lt : Classical.choose (hwit u) < S :=
      Nat.lt_of_succ_le ((le_max_right _ _).trans hle_S)
    obtain ⟨y, hy, hby⟩ := Classical.choose_spec (hwit u)
    refine ⟨hlen, (hasMonoOutputUpTo_eq_true_iff U b u.1 S).mpr ⟨_, ht_lt, y, hy, hby⟩,
      fun τ _ hτ_has hτu ↦ ?_⟩
    obtain ⟨t', _, y', hy', hby'⟩ := (hasMonoOutputUpTo_eq_true_iff U b τ S).mp hτ_has
    exact u.2.2 τ ⟨t', y', hy', hby'⟩ hτu
  have hsum_cast : (solomonoffApproxRat U S b : ℝ) =
      ∑ ρ ∈ (boundedMinimalList U b S).toFinset, (2 : ℝ)⁻¹ ^ ρ.length := by
    dsimp only [solomonoffApproxRat]
    rw [← List.sum_toFinset _ (nodup_boundedMinimalList U b S), Rat.cast_sum]
    exact Finset.sum_congr rfl fun ρ _ ↦ by simp
  calc ∑ u ∈ F, (2 : ℝ)⁻¹ ^ u.1.length
      = ∑ ρ ∈ F.map ⟨Subtype.val, Subtype.val_injective⟩, (2 : ℝ)⁻¹ ^ ρ.length := by
        rw [Finset.sum_map]; rfl
    _ ≤ ∑ ρ ∈ (boundedMinimalList U b S).toFinset, (2 : ℝ)⁻¹ ^ ρ.length :=
        Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ ↦ by positivity
    _ = (solomonoffApproxRat U S b : ℝ) := hsum_cast.symm
    _ ≤ ⨆ s, (solomonoffApproxRat U s b : ℝ) := le_ciSup hbdd S

/-- **Semi-computability of $\lambda_U$** (Section 4): for every computable monotone machine `U`
(and in particular every universal monotone machine), the Solomonoff semimeasure
`solomonoffSemimeasure U` is left-c.e. (`Computability.IsLeftCE`). -/
theorem isLeftCE_solomonoffSemimeasure {U : List Bool → ℕ → Option (List Bool)}
    (hU : Computable₂ U) :
    Computability.IsLeftCE (solomonoffSemimeasure U) :=
  Computability.isLeftCE_of_tendsto_computable_rat (solomonoffApproxRat U)
    (computable_solomonoffApproxRat hU)
    (fun b _ _ hs ↦ solomonoffApproxRat_mono U b hs)
    (tendsto_solomonoffApproxRat U)

/-- Every universal monotone machine has a left-c.e. Solomonoff semimeasure. -/
theorem IsUniversalMonotoneMachine.isLeftCE_solomonoffSemimeasure
    {U : List Bool → ℕ → Option (List Bool)} (hU : IsUniversalMonotoneMachine U) :
    Computability.IsLeftCE (solomonoffSemimeasure U) :=
  Papers.arxiv_2206_06473.isLeftCE_solomonoffSemimeasure hU.1.computable₂

end SemiComputability

end Papers.arxiv_2206_06473
