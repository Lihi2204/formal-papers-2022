module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Chaouchi, M. Kostić, D. Velinov,
   "Metrical almost periodicity: Levitan and Bebutov concepts", arXiv:2209.13576,
   https://arxiv.org/abs/2209.13576. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13576.Defs
import Mathlib.Analysis.Fourier.AddCircleMulti
import TauCeti.Analysis.Fourier.Monomial

/-!
# Structural Propositions for Metrical Levitan and Bebutov Periodicity

General metrical composition, compact-exhaustion diagonalization, uniform-limit normality,
Poisson-stable supremum identity, and Bochner/Bohr comparison results from Section 2 of
B. Chaouchi, M. Kostić, and D. Velinov (`arXiv:2209.13576v1`).

## Main declarations

- `isTrigPoly_zero`, `IsTrigPoly.add`, `IsTrigPoly.neg`, `IsTrigPoly.sub`: algebraic closure of
  trigonometric polynomials on `Λ × X`.
- `levitanSemiRhoPeriodic_comp_lipschitz`, `levitanSemiRhoPeriodic_comp_lipschitz_self`,
  `levitanSemiCoordRhoPeriodic_comp_lipschitz`, `levitanSemiCoordRhoPeriodic_comp_lipschitz_self`,
  `levitanStronglyAlmostPeriodic_comp_lipschitz`,
  `levitanStronglyAlmostPeriodic_comp_lipschitz_punit`: composition of metrical semi-periodic and
  Levitan strongly almost periodic functions with Lipschitz mappings.
- `bebutovUniformlyRecurrentType1PerK_of_bebutovPerK`,
  `bebutovUniformlyRecurrentType1_of_isFunctionalRel`: passage from Bebutov uniform recurrence to
  type-`1` Bebutov uniform recurrence via compact exhaustion.
- `cauchySubseq_of_uniform_shift`, `isLevitanNormal_of_tendsto_pair`,
  `isLevitanNormal_of_tendsto_uniform_shift`: closure of Levitan normality under metrical shift
  convergence.
- `iSup_enorm_eq_of_isUniformlyPoissonStable`: exterior supremum formula for uniformly Poisson
  stable functions on `ℝ^n`.

## Source correspondence

- `main.tex` lines 243–270 (Proposition 2.2).
- `main.tex` lines 321–336 (Proposition 2.6).
- `main.tex` lines 380–397 (Proposition 2.9).
- `main.tex` lines 399–400 (supremum formula for uniformly Poisson
  stable functions).

## Formalization Notes

- For general multivalued relations `ρ`, Proposition 2.6 fails under the literal `k`-independent
  witness quantifier of Definition 2.5(ii) (see `README.md#formalization-notes` and
  `Papers/arxiv_2209_13576/Errata.lean`); both sharp repairs — per-index witnesses
  (`bebutovUniformlyRecurrentType1PerK_of_bebutovPerK`) and functional relations
  (`bebutovUniformlyRecurrentType1_of_isFunctionalRel`) — are proved here, with `hex_mem`
  supplying `P_K`-membership for initial diagonal indices before `K ⊆ [-m, m]^n`.
-/

public section

namespace Papers.arxiv_2209_13576

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

/-! ### 1. Algebraic Closure of Trigonometric Polynomials and Pseudonorm Helpers -/

section TrigPolyAlgebra
variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {Λ : Set (EuclideanSpace ℝ (Fin n))}

/-- The zero mapping is a trigonometric polynomial on `Λ × X`. -/
@[simp] theorem isTrigPoly_zero : IsTrigPoly Λ (0 : EuclideanSpace ℝ (Fin n) → X → Y) :=
  isTrigPoly_iff.mpr ⟨0, Fin.elim0, Fin.elim0, fun _ _ _ ↦ by simp⟩

/-- Pointwise sum of two trigonometric polynomials on `Λ × X` is a trigonometric polynomial. -/
theorem IsTrigPoly.add {P₁ P₂ : EuclideanSpace ℝ (Fin n) → X → Y}
    (h₁ : IsTrigPoly Λ P₁) (h₂ : IsTrigPoly Λ P₂) : IsTrigPoly Λ (P₁ + P₂) := by
  rcases isTrigPoly_iff.mp h₁ with ⟨m₁, freqs₁, cs₁, hEq₁⟩
  rcases isTrigPoly_iff.mp h₂ with ⟨m₂, freqs₂, cs₂, hEq₂⟩
  refine isTrigPoly_iff.mpr ⟨m₁ + m₂, Fin.addCases freqs₁ freqs₂, Fin.addCases cs₁ cs₂, ?_⟩
  intro t ht x; simp [Pi.add_apply, hEq₁ t ht x, hEq₂ t ht x, Fin.sum_univ_add]

/-- Negation of a trigonometric polynomial on `Λ × X` is a trigonometric polynomial. -/
theorem IsTrigPoly.neg {P : EuclideanSpace ℝ (Fin n) → X → Y} (hP : IsTrigPoly Λ P) :
    IsTrigPoly Λ (-P) := by
  rcases isTrigPoly_iff.mp hP with ⟨m, freqs, cs, hEq⟩
  refine isTrigPoly_iff.mpr ⟨m, freqs, fun j ↦ -cs j, fun t ht x ↦ ?_⟩
  simp [Pi.neg_apply, hEq t ht x, ← Finset.sum_neg_distrib]

/-- Pointwise difference of two trigonometric polynomials on `Λ × X` is a trigonometric
polynomial. -/
theorem IsTrigPoly.sub {P₁ P₂ : EuclideanSpace ℝ (Fin n) → X → Y}
    (h₁ : IsTrigPoly Λ P₁) (h₂ : IsTrigPoly Λ P₂) : IsTrigPoly Λ (P₁ - P₂) :=
  sub_eq_add_neg P₁ P₂ ▸ h₁.add h₂.neg

end TrigPolyAlgebra

section InternalHelpers
private lemma pseudonorm_congr {α : Type*} (P : NonnegPseudometricSpace α) {g₁ g₂ : α → ℝ≥0}
    (h : g₁ = g₂) (hg₁ : g₁ ∈ P.carrier) (hg₂ : g₂ ∈ P.carrier) :
    pseudonorm P g₁ hg₁ = pseudonorm P g₂ hg₂ := by subst h; rfl
private lemma nnnorm_sub_comm {Y : Type*} [NormedAddCommGroup Y] (a b : Y) : ‖a - b‖₊ = ‖b - a‖₊ :=
  Subtype.ext (norm_sub_rev a b)
private lemma ofReal_norm_eq_enorm {Y : Type*} [NormedAddCommGroup Y] (v : Y) :
    ENNReal.ofReal ‖v‖ = ‖v‖ₑ := by rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal, eNorm_eq_nnNorm]
private lemma inv_nat_succ_lt {ε : ℝ} (hε : 0 < ε) {m₀ m : ℕ} (hm₀ : 1 / ε < m₀) (hm : m₀ ≤ m) :
    1 / ((m : ℝ) + 1) < ε := by
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
  nlinarith [(div_lt_iff₀ hε).mp hm₀, show (m₀ : ℝ) ≤ m from Nat.cast_le.mpr hm]
private lemma exists_nnreal_phi_lt {φ : ℝ≥0 → ℝ≥0} (hcont : ContinuousAt φ 0) (h0 : φ 0 = 0)
    {a : ℝ} (ha : 0 < a) : ∃ δ : ℝ≥0, 0 < δ ∧ (φ δ : ℝ) < a := by
  have hnhds : φ ⁻¹' ball 0 a ∈ 𝓝 (0 : ℝ≥0) := hcont (h0.symm ▸ Metric.ball_mem_nhds 0 ha)
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨r, hr, hrsub⟩
  let δ : ℝ≥0 := ⟨r / 2, (half_pos hr).le⟩
  have hmem : δ ∈ ball (0 : ℝ≥0) r := by
    rw [mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg δ)]
    exact half_lt_self hr
  have hd_lt := mem_ball.mp (hrsub hmem)
  rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg (φ δ))] at hd_lt
  exact ⟨δ, Subtype.mk_lt_mk.mpr (half_pos hr), hd_lt⟩
private lemma phi_add_le_of_mono_mul {φ φ' : ℝ≥0 → ℝ≥0} (hmono : Monotone φ)
    (hmul : ∀ x y, φ (x * y) ≤ φ' x * φ y) (x y : ℝ≥0) :
    φ (x + y) ≤ (φ' 2 + 1) * (φ x + φ y) := by
  have hxy : x + y ≤ 2 * max x y := by
    rw [two_mul]; exact add_le_add (le_max_left x y) (le_max_right x y)
  have hmax : φ (max x y) ≤ φ x + φ y := by
    rcases max_choice x y with h | h <;> rw [h]
    · exact le_self_add
    · exact le_add_self
  exact (hmono hxy).trans ((hmul 2 _).trans (mul_le_mul' le_self_add hmax))
private lemma phi_add3_le {φ : ℝ≥0 → ℝ≥0} {c : ℝ≥0} (hadd : ∀ x y, φ (x + y) ≤ c * (φ x + φ y))
    (a b d : ℝ≥0) : φ (a + b + d) ≤ (c * c + c + 1) * (φ a + φ b + φ d) := by
  have h1 : c * c ≤ c * c + c + 1 := le_self_add.trans le_self_add
  have h2 : c ≤ c * c + c + 1 := le_add_self.trans le_self_add
  calc
    φ (a + b + d) ≤ c * (φ (a + b) + φ d) := hadd (a + b) d
    _ ≤ c * (c * (φ a + φ b) + φ d) := mul_le_mul' le_rfl (add_le_add (hadd a b) le_rfl)
    _ = c * c * (φ a + φ b) + c * φ d := by ring
    _ ≤ (c * c + c + 1) * (φ a + φ b) + (c * c + c + 1) * φ d :=
      add_le_add (mul_le_mul' h1 le_rfl) (mul_le_mul' h2 le_rfl)
    _ = (c * c + c + 1) * (φ a + φ b + φ d) := by ring
end InternalHelpers

/-! ### 2. Lipschitz Composition of Semi-Periodic and Strongly Almost Periodic Functions -/

section LipschitzComposition
private lemma isRhoPeriodic_comp_continuous {n : ℕ} {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {Λ : Set (EuclideanSpace ℝ (Fin n))} {ρ₁ : Set (Y × Y)} {ρ₂ : Set (Z × Z)}
    {Q : EuclideanSpace ℝ (Fin n) → X → Y} {h : Y → Z} (hh : Continuous h)
    (hρ : relComp (relGraph h) ρ₁ ⊆ relComp ρ₂ (relGraph h)) (hQ : IsRhoPeriodic Λ ρ₁ Q) :
    IsRhoPeriodic Λ ρ₂ (fun t x ↦ h (Q t x)) := by
  rcases isRhoPeriodic_iff.mp hQ with ⟨ω, hω⟩
  rcases isOmegaRhoPeriodic_iff.mp hω with ⟨hne, hsh, hcont, hper⟩
  exact isRhoPeriodic_iff.mpr ⟨ω, isOmegaRhoPeriodic_iff.mpr ⟨hne, hsh, hh.comp_continuousOn hcont,
    fun t ht x ↦ mem_relImage_iff.mpr
      (relComp_graph_subset_iff.mp hρ _ _ (mem_relImage_iff.mp (hper t ht x)))⟩⟩
private lemma isCoordRhoPeriodic_comp_continuous {n : ℕ} {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {Λ : Set (EuclideanSpace ℝ (Fin n))} {ρs₁ : Fin n → Set (Y × Y)} {ρs₂ : Fin n → Set (Z × Z)}
    {Q : EuclideanSpace ℝ (Fin n) → X → Y} {h : Y → Z} (hh : Continuous h)
    (hρ : ∀ j, relComp (relGraph h) (ρs₁ j) ⊆ relComp (ρs₂ j) (relGraph h))
    (hQ : IsCoordRhoPeriodic Λ ρs₁ Q) : IsCoordRhoPeriodic Λ ρs₂ (fun t x ↦ h (Q t x)) := by
  rcases isCoordRhoPeriodic_iff.mp hQ with ⟨ω, hω⟩
  rcases isCoordOmegaRhoPeriodic_iff.mp hω with ⟨hne, hsh, hcont, hper⟩
  exact isCoordRhoPeriodic_iff.mpr ⟨ω, isCoordOmegaRhoPeriodic_iff.mpr ⟨hne, hsh,
    hh.comp_continuousOn hcont, fun j t ht x ↦ mem_relImage_iff.mpr
      (relComp_graph_subset_iff.mp (hρ j) _ _ (mem_relImage_iff.mp (hper j t ht x)))⟩⟩
private lemma approximatesOnCompact_comp_lipschitz {n : ℕ} {X Y Z : Type*}
    [NormedAddCommGroup Y] [NormedAddCommGroup Z] {Λ K : Set (EuclideanSpace ℝ (Fin n))}
    {hK : IsCompactInter Λ K} {φ φ' : ℝ≥0 → ℝ≥0} {𝔽 : CompactWeightFamily Λ}
    {P : CompactMetricFamily Λ} {B : Set X} {seq : ℕ → EuclideanSpace ℝ (Fin n) → X → Y}
    {F : EuclideanSpace ℝ (Fin n) → X → Y} {h : Y → Z} {L : ℝ≥0} (hlip : LipschitzWith L h)
    (hφ_mono : Monotone φ) (hφ_mul : ∀ x y, φ (x * y) ≤ φ' x * φ y) (hC0 : SatisfiesC0 (P K hK))
    (hC1 : SatisfiesC1 (P K hK)) (happ : ApproximatesOnCompact Λ φ 𝔽 P B K hK seq F) :
    ApproximatesOnCompact Λ φ 𝔽 P B K hK (fun k t x ↦ h (seq k t x)) (fun t x ↦ h (F t x)) := by
  rcases approximatesOnCompact_iff.mp happ with ⟨hmem, htend⟩
  rcases satisfiesC1_iff.mp hC1 with ⟨hsc, dP, hdP, hsc_le⟩
  have hle_pt : ∀ k x, weightedPhiDiff φ (𝔽 K hK) (fun t ↦ h (seq k t x)) (fun t ↦ h (F t x)) ≤
      φ' L • weightedPhiDiff φ (𝔽 K hK) (seq k · x) (F · x) := fun k x t ↦ by
    simp only [weightedPhiDiff_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm (φ' L)]
    have hdist : ‖h (seq k t.1 x) - h (F t.1 x)‖₊ ≤ L * ‖seq k t.1 x - F t.1 x‖₊ := by
      simpa [nnDist_eq_nnNorm] using hlip.nndist_le (seq k t.1 x) (F t.1 x)
    exact mul_le_mul' le_rfl ((hφ_mono hdist).trans (hφ_mul L _))
  choose hmem' hnorm' using fun k x ↦ (satisfiesC0_iff.mp hC0) (hsc (φ' L) (hmem k x)) (hle_pt k x)
  refine approximatesOnCompact_iff.mpr ⟨hmem', tendsto_supPseudonormOn_zero_iff.mpr fun ε hε ↦ ?_⟩
  have hCpos : 0 < dP * (1 + (φ' L : ℝ)) := mul_pos hdP (by positivity)
  rcases (tendsto_supPseudonormOn_zero_iff.mp htend) (ε / (dP * (1 + (φ' L : ℝ))))
    (div_pos hε hCpos) with ⟨k₀, hk₀⟩
  exact ⟨k₀, fun k hk x hx ↦ ((hnorm' k x).trans
    (hsc_le (φ' L) (hmem k x) _)).trans_lt ((lt_div_iff₀' hCpos).mp (hk₀ k hk x hx))⟩

section SemiRhoComp
variable {n : ℕ} {X Y Z : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
  {Λ : Set (EuclideanSpace ℝ (Fin n))} {φ : ℝ≥0 → ℝ≥0} {𝔽 : CompactWeightFamily Λ}
  {ℬ : Set (Set X)} {P : CompactMetricFamily Λ} {F : EuclideanSpace ℝ (Fin n) → X → Y} {L : ℝ≥0}

/-- Composition of a Levitan semi-`(φ, ρ₁, 𝔽_K, ℬ, P_K)`-periodic function with a Lipschitz map
`h : Y → Z` intertwining `(ρ₁, ρ₂)` yields a Levitan semi-`(φ, ρ₂, 𝔽_K, ℬ, P_K)`-periodic
function. -/
theorem levitanSemiRhoPeriodic_comp_lipschitz {ρ₁ : Set (Y × Y)} {ρ₂ : Set (Z × Z)} {h : Y → Z}
    (hlip : LipschitzWith L h) (hρ : relComp (relGraph h) ρ₁ ⊆ relComp ρ₂ (relGraph h))
    (hφ_mono : Monotone φ) (hφ_mul : ∃ φ' : ℝ≥0 → ℝ≥0, ∀ x y, φ (x * y) ≤ φ' x * φ y)
    (hC0 : ∀ K (hK : IsCompactInter Λ K), SatisfiesC0 (P K hK))
    (hC1 : ∀ K (hK : IsCompactInter Λ K), SatisfiesC1 (P K hK))
    (hF : IsLevitanSemiRhoPeriodic Λ φ ρ₁ 𝔽 ℬ P F) :
    IsLevitanSemiRhoPeriodic Λ φ ρ₂ 𝔽 ℬ P (fun t x ↦ h (F t x)) := by
  rcases hφ_mul with ⟨φ', hφ'⟩; refine isLevitanSemiRhoPeriodic_iff.mpr fun B hB K hK ↦ ?_
  rcases isLevitanSemiRhoPeriodic_iff.mp hF B hB K hK with ⟨seq, hper, happ⟩
  exact ⟨fun k t x ↦ h (seq k t x), fun k ↦ isRhoPeriodic_comp_continuous hlip.continuous hρ
    (hper k), approximatesOnCompact_comp_lipschitz hlip hφ_mono hφ' (hC0 K hK) (hC1 K hK) happ⟩

/-- Self-map specialization of `levitanSemiRhoPeriodic_comp_lipschitz` for `h : Y → Y`. -/
theorem levitanSemiRhoPeriodic_comp_lipschitz_self {ρ : Set (Y × Y)} {h : Y → Y}
    (hlip : LipschitzWith L h) (hρ : relComp (relGraph h) ρ ⊆ relComp ρ (relGraph h))
    (hφ_mono : Monotone φ) (hφ_mul : ∃ φ' : ℝ≥0 → ℝ≥0, ∀ x y, φ (x * y) ≤ φ' x * φ y)
    (hC0 : ∀ K (hK : IsCompactInter Λ K), SatisfiesC0 (P K hK))
    (hC1 : ∀ K (hK : IsCompactInter Λ K), SatisfiesC1 (P K hK))
    (hF : IsLevitanSemiRhoPeriodic Λ φ ρ 𝔽 ℬ P F) :
    IsLevitanSemiRhoPeriodic Λ φ ρ 𝔽 ℬ P (fun t x ↦ h (F t x)) :=
  levitanSemiRhoPeriodic_comp_lipschitz hlip hρ hφ_mono hφ_mul hC0 hC1 hF

/-- Composition of a coordinatewise Levitan semi-`(φ, ρs₁, 𝔽_K, ℬ, P_K)`-periodic function with a
Lipschitz map `h : Y → Z` intertwining `(ρs₁ j, ρs₂ j)` for each coordinate `j`. -/
theorem levitanSemiCoordRhoPeriodic_comp_lipschitz {ρs₁ : Fin n → Set (Y × Y)}
    {ρs₂ : Fin n → Set (Z × Z)} {h : Y → Z} (hlip : LipschitzWith L h)
    (hρ : ∀ j, relComp (relGraph h) (ρs₁ j) ⊆ relComp (ρs₂ j) (relGraph h)) (hφ_mono : Monotone φ)
    (hφ_mul : ∃ φ' : ℝ≥0 → ℝ≥0, ∀ x y, φ (x * y) ≤ φ' x * φ y)
    (hC0 : ∀ K (hK : IsCompactInter Λ K), SatisfiesC0 (P K hK))
    (hC1 : ∀ K (hK : IsCompactInter Λ K), SatisfiesC1 (P K hK))
    (hF : IsLevitanSemiCoordRhoPeriodic Λ φ ρs₁ 𝔽 ℬ P F) :
    IsLevitanSemiCoordRhoPeriodic Λ φ ρs₂ 𝔽 ℬ P (fun t x ↦ h (F t x)) := by
  rcases hφ_mul with ⟨φ', hφ'⟩; refine isLevitanSemiCoordRhoPeriodic_iff.mpr fun B hB K hK ↦ ?_
  rcases isLevitanSemiCoordRhoPeriodic_iff.mp hF B hB K hK with ⟨seq, hper, happ⟩
  exact ⟨fun k t x ↦ h (seq k t x), fun k ↦ isCoordRhoPeriodic_comp_continuous hlip.continuous hρ
    (hper k), approximatesOnCompact_comp_lipschitz hlip hφ_mono hφ' (hC0 K hK) (hC1 K hK) happ⟩

/-- Self-map specialization of `levitanSemiCoordRhoPeriodic_comp_lipschitz` for `h : Y → Y`. -/
theorem levitanSemiCoordRhoPeriodic_comp_lipschitz_self {ρs : Fin n → Set (Y × Y)} {h : Y → Y}
    (hlip : LipschitzWith L h) (hρ : ∀ j, relComp (relGraph h) (ρs j) ⊆ relComp (ρs j) (relGraph h))
    (hφ_mono : Monotone φ) (hφ_mul : ∃ φ' : ℝ≥0 → ℝ≥0, ∀ x y, φ (x * y) ≤ φ' x * φ y)
    (hC0 : ∀ K (hK : IsCompactInter Λ K), SatisfiesC0 (P K hK))
    (hC1 : ∀ K (hK : IsCompactInter Λ K), SatisfiesC1 (P K hK))
    (hF : IsLevitanSemiCoordRhoPeriodic Λ φ ρs 𝔽 ℬ P F) :
    IsLevitanSemiCoordRhoPeriodic Λ φ ρs 𝔽 ℬ P (fun t x ↦ h (F t x)) :=
  levitanSemiCoordRhoPeriodic_comp_lipschitz hlip hρ hφ_mono hφ_mul hC0 hC1 hF
end SemiRhoComp

private noncomputable def torusProj {n m : ℕ} (freqs : Fin m → EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n)) : UnitAddTorus (Fin m) :=
  fun j ↦ ((inner ℝ (freqs j) t / (2 * Real.pi) : ℝ) : UnitAddCircle)
private lemma fourier_one_torusProj {n m : ℕ} (freqs : Fin m → EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    (fourier 1 (torusProj freqs t j) : ℂ) =
      Complex.exp (Complex.I * (inner ℝ (freqs j) t : ℂ)) := by
  change (fourier 1 ((inner ℝ (freqs j) t / (2 * Real.pi) : ℝ) : UnitAddCircle) : ℂ) = _
  rw [fourier_coe_apply]; congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]
private lemma mFourier_torusProj {n m : ℕ} (freqs : Fin m → EuclideanSpace ℝ (Fin n))
    (k : Fin m → ℤ) (t : EuclideanSpace ℝ (Fin n)) :
    (UnitAddTorus.mFourier k (torusProj freqs t) : ℂ) =
      Complex.exp (Complex.I * (inner ℝ (∑ j : Fin m, (k j : ℝ) • freqs j) t : ℂ)) := by
  rw [show torusProj freqs t = fun j ↦ ((inner ℝ (freqs j) t / (2 * Real.pi) : ℝ) : UnitAddCircle)
    from rfl, TauCeti.UnitAddTorus.mFourier_coe_apply]; congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [sum_inner]
  simp only [real_inner_smul_left, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_div, Complex.ofReal_ofNat, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hpi]
private lemma pullback_isTrigPoly_of_span_mFourier {n m : ℕ} {X Z : Type*}
    [TopologicalSpace X] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {Λ : Set (EuclideanSpace ℝ (Fin n))} (freqs : Fin m → EuclideanSpace ℝ (Fin n))
    {β : C(UnitAddTorus (Fin m), ℂ)}
    (hβ : β ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin m)))) (v : Z) :
    ∃ R : EuclideanSpace ℝ (Fin n) → X → Z,
      IsTrigPoly Λ R ∧ ∀ t ∈ Λ, ∀ x : X, R t x = (β (torusProj freqs t) : ℂ) • v := by
  induction hβ using Submodule.span_induction with
  | mem _ hg =>
    rcases hg with ⟨k, rfl⟩
    exact ⟨fun t _ ↦ Complex.exp
        (Complex.I * (inner ℝ (∑ j : Fin m, (k j : ℝ) • freqs j) t : ℂ)) • v,
      isTrigPoly_iff.mpr ⟨1, fun _ ↦ ∑ j : Fin m, (k j : ℝ) • freqs j,
        fun _ ↦ ContinuousMap.const X v, fun _ _ _ ↦ by simp⟩,
      fun t _ _ ↦ by rw [mFourier_torusProj]⟩
  | zero => exact ⟨0, isTrigPoly_zero (X := X) (Y := Z) (Λ := Λ), fun _ _ _ ↦ by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨R₁, hR₁, hEq₁⟩; rcases ih₂ with ⟨R₂, hR₂, hEq₂⟩
    exact ⟨R₁ + R₂, hR₁.add hR₂, fun t ht x ↦ by simp [hEq₁ t ht x, hEq₂ t ht x, add_smul]⟩
  | smul c _ _ ih =>
    rcases ih with ⟨R, hR, hEq⟩; rcases isTrigPoly_iff.mp hR with ⟨N, fs, cs, hREq⟩
    refine ⟨fun t x ↦ c • R t x, isTrigPoly_iff.mpr ⟨N, fs, fun i ↦ c • cs i, fun t ht x ↦ ?_⟩,
      fun t ht x ↦ by simp [hEq t ht x, mul_smul]⟩
    simp [hREq t ht x, Finset.smul_sum, smul_comm c]
private lemma exists_pullback_isTrigPoly_finset_sum {n m : ℕ} {α X Z : Type*}
    [TopologicalSpace X] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {Λ : Set (EuclideanSpace ℝ (Fin n))} (freqs : Fin m → EuclideanSpace ℝ (Fin n)) (S : Finset α)
    (β : α → C(UnitAddTorus (Fin m), ℂ))
    (hβ : ∀ a ∈ S, β a ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin m))))
    (vs : α → Z) : ∃ R : EuclideanSpace ℝ (Fin n) → X → Z, IsTrigPoly Λ R ∧
      ∀ t ∈ Λ, ∀ x : X, R t x = ∑ a ∈ S, (β a (torusProj freqs t) : ℂ) • vs a := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0, isTrigPoly_zero (X := X) (Y := Z) (Λ := Λ), fun _ _ _ ↦ by simp⟩
  | insert a s ha ih =>
    rcases pullback_isTrigPoly_of_span_mFourier (X := X) (Λ := Λ) freqs
      (hβ a (Finset.mem_insert_self a s)) (vs a) with ⟨R₁, hR₁, hEq₁⟩
    rcases ih (fun b hb ↦ hβ b (Finset.mem_insert_of_mem hb)) with ⟨R₂, hR₂, hEq₂⟩
    exact ⟨R₁ + R₂, hR₁.add hR₂, fun t ht x ↦ by
      simp [Finset.sum_insert ha, hEq₁ t ht x, hEq₂ t ht x]⟩
private lemma exists_torus_span_mFourier_approx {m : ℕ} {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] {G : UnitAddTorus (Fin m) → Z}
    (hG : Continuous G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : Finset (UnitAddTorus (Fin m))) (β : UnitAddTorus (Fin m) → C(UnitAddTorus (Fin m), ℂ)),
      (∀ z ∈ S, β z ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin m)))) ∧
      ∀ u : UnitAddTorus (Fin m), ‖(∑ z ∈ S, (β z u : ℂ) • G z) - G u‖ ≤ δ := by
  classical
  let T := UnitAddTorus (Fin m)
  rcases Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hG)
    (δ / 2) (half_pos hδ) with ⟨r, hr, hclose⟩
  rcases isCompact_univ.elim_finite_subcover (fun z : T ↦ ball z (r / 2)) (fun _ ↦ isOpen_ball)
    (fun u _ ↦ mem_iUnion.mpr ⟨u, mem_ball_self (half_pos hr)⟩) with ⟨S, hS⟩
  have hSne : S.Nonempty := by
    rcases mem_iUnion₂.mp (hS (mem_univ (0 : T))) with ⟨z, hz, _⟩; exact ⟨z, hz⟩
  let ψ : T → T → ℝ := fun z u ↦ max 0 (r - dist u z)
  let W : T → ℝ := fun u ↦ ∑ z ∈ S, ψ z u
  have hψ_cont : ∀ z : T, Continuous (ψ z) := fun z ↦
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hW_cont : Continuous W := by fun_prop
  have hW_pos : ∀ u : T, 0 < W u := fun u ↦ by
    rcases mem_iUnion₂.mp (hS (mem_univ u)) with ⟨z₀, hz₀, hu₀⟩
    have hpos : r / 2 < ψ z₀ u := lt_max_of_lt_right (by linarith [mem_ball.mp hu₀])
    exact (half_pos hr).trans_le (hpos.le.trans
      (Finset.single_le_sum (f := fun z ↦ ψ z u) (fun _ _ ↦ le_max_left 0 _) hz₀))
  let α : T → C(T, ℂ) := fun z ↦ ⟨fun u ↦ ((ψ z u / W u : ℝ) : ℂ),
    Complex.continuous_ofReal.comp ((hψ_cont z).div hW_cont fun u ↦ (hW_pos u).ne')⟩
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
  have hex : ∀ z : T, ∃ βz : C(T, ℂ),
      βz ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin m))) ∧
      ‖βz - α z‖ < (δ / 2) / ((S.card : ℝ) * (‖G z‖ + 1)) := fun z ↦ by
    have hmem_cl : α z ∈
        (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin m)))).topologicalClosure := by
      rw [UnitAddTorus.span_mFourier_closure_eq_top]; trivial
    rcases Metric.mem_closure_iff.mp hmem_cl ((δ / 2) / ((S.card : ℝ) * (‖G z‖ + 1)))
      (div_pos (half_pos hδ) (mul_pos hcard_pos (by positivity))) with ⟨βz, hβz, hdist⟩
    exact ⟨βz, hβz, by rwa [dist_comm, dist_eq_norm] at hdist⟩
  choose β hβ_mem hβ_close using hex
  refine ⟨S, β, fun z _ ↦ hβ_mem z, fun u ↦ ?_⟩
  have hsum_one : ∑ z ∈ S, ψ z u / W u = 1 := by rw [← Finset.sum_div, div_self (hW_pos u).ne']
  have htent_bound : ‖(∑ z ∈ S, (α z u : ℂ) • G z) - G u‖ ≤ δ / 2 := by
    have htent_diff : (∑ z ∈ S, (α z u : ℂ) • G z) - G u =
        ∑ z ∈ S, ((ψ z u / W u : ℝ) : ℂ) • (G z - G u) := by
      simp only [α, ContinuousMap.coe_mk, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        ← Complex.ofReal_sum, hsum_one, Complex.ofReal_one, one_smul]
    have hterm1 : ∀ z ∈ S,
        ‖((ψ z u / W u : ℝ) : ℂ) • (G z - G u)‖ ≤ (ψ z u / W u) * (δ / 2) := fun z _ ↦ by
      have hdiv_nonneg : 0 ≤ ψ z u / W u := div_nonneg (le_max_left 0 _) (hW_pos u).le
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hdiv_nonneg]
      by_cases hψ0 : ψ z u = 0
      · simp [hψ0]
      · have hψpos : 0 < max 0 (r - dist u z) := lt_of_le_of_ne (le_max_left 0 _) (Ne.symm hψ0)
        have hpos' : 0 < r - dist u z := (lt_max_iff.mp hψpos).resolve_left (lt_irrefl 0)
        have hGlt : ‖G z - G u‖ ≤ δ / 2 := by
          rw [← dist_eq_norm, dist_comm]; exact (hclose (by linarith)).le
        exact mul_le_mul_of_nonneg_left hGlt hdiv_nonneg
    rw [htent_diff]
    exact (norm_sum_le S _).trans ((Finset.sum_le_sum hterm1).trans_eq
      (by rw [← Finset.sum_mul, hsum_one, one_mul]))
  have hspan_bound : ‖∑ z ∈ S, ((β z u - α z u : ℂ) • G z)‖ ≤ δ / 2 := by
    have hterm2 : ∀ z ∈ S, ‖(β z u - α z u : ℂ) • G z‖ ≤ (δ / 2) / S.card := fun z _ ↦ by
      rw [norm_smul]
      have hlt : ‖β z u - α z u‖ ≤ (δ / 2) / ((S.card : ℝ) * (‖G z‖ + 1)) :=
        ((β z - α z).norm_coe_le_norm u).trans (hβ_close z).le
      have hGz : ‖G z‖ + 1 ≠ 0 := by positivity
      calc
        ‖β z u - α z u‖ * ‖G z‖ ≤ ((δ / 2) / ((S.card : ℝ) * (‖G z‖ + 1))) * (‖G z‖ + 1) :=
          mul_le_mul hlt (by linarith) (norm_nonneg _) (by positivity)
        _ = (δ / 2) / S.card := by field_simp [hGz, hcard_pos.ne']
    exact (norm_sum_le S _).trans ((Finset.sum_le_sum hterm2).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']))
  have hsplit : (∑ z ∈ S, (β z u : ℂ) • G z) - G u =
      (∑ z ∈ S, (β z u - α z u : ℂ) • G z) + ((∑ z ∈ S, (α z u : ℂ) • G z) - G u) := by
    simp only [sub_smul, Finset.sum_sub_distrib, sub_add_sub_cancel]
  rw [hsplit]; exact (norm_add_le _ _).trans (by linarith)
private lemma exists_isTrigPoly_comp_approx {n : ℕ} {X Y Z : Type*}
    [TopologicalSpace X] [Subsingleton X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {Λ : Set (EuclideanSpace ℝ (Fin n))} (x₀ : X) {Q : EuclideanSpace ℝ (Fin n) → X → Y}
    (hQ : IsTrigPoly Λ Q) {h : Y → Z} (hh : Continuous h) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : EuclideanSpace ℝ (Fin n) → X → Z,
      IsTrigPoly Λ R ∧ ∀ t ∈ Λ, ∀ x : X, ‖R t x - h (Q t x)‖ ≤ δ := by
  rcases isTrigPoly_iff.mp hQ with ⟨m, freqs, cs, hQEq⟩
  let G : UnitAddTorus (Fin m) → Z := fun u ↦ h (∑ j : Fin m, (fourier 1 (u j) : ℂ) • cs j x₀)
  rcases exists_torus_span_mFourier_approx (G := G) (by fun_prop) hδ with ⟨S, β, hβ_mem, hβ_app⟩
  rcases exists_pullback_isTrigPoly_finset_sum (X := X) (Λ := Λ) freqs S β hβ_mem G
    with ⟨R, hR, hREq⟩
  refine ⟨R, hR, fun t ht x ↦ ?_⟩
  rw [Subsingleton.elim x x₀, hREq t ht x₀]
  have hGt : h (Q t x₀) = G (torusProj freqs t) := by
    rw [hQEq t ht x₀]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [fourier_one_torusProj]
  rw [hGt]; exact hβ_app (torusProj freqs t)

/-- Composition of a Levitan strongly `(φ, 𝔽_K, ℬ, P_K)`-almost periodic function on a singleton
parameter domain `[Subsingleton X]` with a Lipschitz map `h : Y → Z` is again Levitan strongly
`(φ, 𝔽_K, ℬ, P_K)`-almost periodic under conditions `(C0-K)`–`(C2-K)`. Monotonicity of `φ` and
`φ(x y) ≤ φ'(x) φ(y)` already yield `φ(x + y) ≤ (φ'(2) + 1) (φ(x) + φ(y))`, so no separate
subadditivity hypothesis on `φ` is required. -/
theorem levitanStronglyAlmostPeriodic_comp_lipschitz {n : ℕ} {X Y Z : Type*}
    [TopologicalSpace X] [Subsingleton X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {Λ : Set (EuclideanSpace ℝ (Fin n))} {φ : ℝ≥0 → ℝ≥0} {𝔽 : CompactWeightFamily Λ}
    {ℬ : Set (Set X)} {P : CompactMetricFamily Λ} {F : EuclideanSpace ℝ (Fin n) → X → Y}
    {h : Y → Z} {L : ℝ≥0} (hℬ : ∀ B ∈ ℬ, B.Nonempty) (hlip : LipschitzWith L h)
    (hφ_mono : Monotone φ) (hφ_mul : ∃ φ' : ℝ≥0 → ℝ≥0, ∀ x y, φ (x * y) ≤ φ' x * φ y)
    (hφ_cont : ContinuousAt φ 0)
    (h𝔽_mem : ∀ K (hK : IsCompactInter Λ K), 𝔽 K hK ∈ (P K hK).carrier)
    (h𝔽_lim : ∀ K (hK : IsCompactInter Λ K)
      (hsc : ∀ ε : ℝ≥0, nonnegScale ε (𝔽 K hK) ∈ (P K hK).carrier),
      Tendsto (fun ε : ℝ≥0 ↦ pseudonorm (P K hK) (nonnegScale ε (𝔽 K hK)) (hsc ε)) (𝓝[>] 0) (𝓝 0))
    (hC0 : ∀ K (hK : IsCompactInter Λ K), SatisfiesC0 (P K hK))
    (hC1 : ∀ K (hK : IsCompactInter Λ K), SatisfiesC1 (P K hK))
    (hC2 : ∀ K (hK : IsCompactInter Λ K), SatisfiesC2 (P K hK))
    (hF : IsLevitanStronglyAlmostPeriodic Λ φ 𝔽 ℬ P F) :
    IsLevitanStronglyAlmostPeriodic Λ φ 𝔽 ℬ P (fun t x ↦ h (F t x)) := by
  rcases hφ_mul with ⟨φ', hφ'⟩; refine isLevitanStronglyAlmostPeriodic_iff.mpr fun B hB K hK ↦ ?_
  rcases hℬ B hB with ⟨x₀, hx₀⟩
  rcases isLevitanStronglyAlmostPeriodic_iff.mp hF B hB K hK with ⟨Q, hQtrig, hQapp⟩
  rcases approximatesOnCompact_iff.mp hQapp with ⟨hQmem, hQlim⟩
  rcases satisfiesC1_iff.mp (hC1 K hK) with ⟨hscC1, dP, hdP, hsc_le⟩
  rcases satisfiesC2_iff.mp (hC2 K hK) with ⟨eP, heP, hc2⟩
  have hsc𝔽 : ∀ ε : ℝ≥0, nonnegScale ε (𝔽 K hK) ∈ (P K hK).carrier := fun ε ↦
    (nonnegScale_def ε (𝔽 K hK)).symm ▸ hscC1 ε (h𝔽_mem K hK)
  have hscale_small : ∀ η : ℝ, 0 < η → ∃ δ : ℝ≥0, 0 < δ ∧
      pseudonorm (P K hK) (nonnegScale (φ δ) (𝔽 K hK)) (hsc𝔽 (φ δ)) < η := fun η hη ↦ by
    by_cases hφ0 : φ 0 = 0
    · rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
        ((Metric.tendsto_nhds.mp (h𝔽_lim K hK hsc𝔽)) η hη) with ⟨U, hU, hUsub⟩
      rcases Metric.mem_nhds_iff.mp hU with ⟨ε₀, hε₀, hball⟩
      rcases exists_nnreal_phi_lt hφ_cont hφ0 hε₀ with ⟨δ, hδpos, hφδ_lt⟩
      by_cases hφδ : φ δ = 0
      · refine ⟨δ, hδpos, ?_⟩
        have hzero : nonnegScale (φ δ) (𝔽 K hK) = 0 := by ext t; simp [hφδ]
        rw [pseudonorm_congr (P K hK) hzero (hsc𝔽 (φ δ)) (P K hK).zero_mem, pseudonorm_zero]
        exact hη
      · refine ⟨δ, hδpos, ?_⟩
        have hφ_mem : φ δ ∈ ball (0 : ℝ≥0) ε₀ := by
          rw [mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
            abs_of_nonneg (NNReal.coe_nonneg (φ δ))]
          exact hφδ_lt
        have hpos : (0 : ℝ≥0) < φ δ := pos_iff_ne_zero.mpr hφδ
        have hd : dist (pseudonorm (P K hK) (nonnegScale (φ δ) (𝔽 K hK)) (hsc𝔽 (φ δ))) 0 < η :=
          hUsub ⟨hball hφ_mem, hpos⟩
        rwa [Real.dist_eq, sub_zero,
          abs_of_nonneg (pseudonorm_nonneg (P K hK) _ (hsc𝔽 (φ δ)))] at hd
    · have hφ0_zero : pseudonorm (P K hK) (nonnegScale (φ 0) (𝔽 K hK)) (hsc𝔽 (φ 0)) = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun r hr ↦ ?_) (pseudonorm_nonneg _ _ _)
        rcases (tendsto_supPseudonormOn_zero_iff.mp hQlim) r hr with ⟨k₀, hk₀⟩
        have hdom : nonnegScale (φ 0) (𝔽 K hK) ≤
            weightedPhiDiff φ (𝔽 K hK) (Q k₀ · x₀) (F · x₀) := fun t ↦ by
          simp only [nonnegScale_apply, weightedPhiDiff_apply, mul_comm (φ 0)]
          exact mul_le_mul' le_rfl (hφ_mono zero_le)
        rcases (satisfiesC0_iff.mp (hC0 K hK)) (hQmem k₀ x₀) hdom with ⟨hm₀, hle₀⟩
        rw [pseudonorm_congr (P K hK) rfl (hsc𝔽 (φ 0)) hm₀, zero_add]
        exact hle₀.trans (hk₀ k₀ le_rfl x₀ hx₀).le
      refine ⟨1, zero_lt_one, ?_⟩
      have hfact : nonnegScale (φ 1) (𝔽 K hK) = (φ 1 / φ 0) • nonnegScale (φ 0) (𝔽 K hK) := by
        ext t; simp [smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hφ0]
      have hm1 := hscC1 (φ 1 / φ 0) (hsc𝔽 (φ 0))
      rw [pseudonorm_congr (P K hK) hfact (hsc𝔽 (φ 1)) hm1]
      have hle1 := hsc_le (φ 1 / φ 0) (hsc𝔽 (φ 0)) hm1
      rw [hφ0_zero, mul_zero] at hle1; exact hle1.trans_lt hη
  let c₂ : ℝ≥0 := φ' 2 + 1
  have hc₂_pos : 0 < c₂ := by positivity
  have hC2_pos : 0 < eP * (1 + (c₂ : ℝ)) := mul_pos heP (by positivity)
  have hC1_pos : 0 < dP * (1 + (φ' L : ℝ)) := mul_pos hdP (by positivity)
  have hstep : ∀ m : ℕ, ∃ R : EuclideanSpace ℝ (Fin n) → X → Z, IsTrigPoly Λ R ∧
      ∃ hmem : ∀ x, weightedPhiDiff φ (𝔽 K hK) (R · x) (fun t ↦ h (F t x)) ∈ (P K hK).carrier,
        ∀ x ∈ B, pseudonorm (P K hK) (weightedPhiDiff φ (𝔽 K hK) (R · x) (fun t ↦ h (F t x)))
          (hmem x) < 1 / ((m : ℝ) + 1) := fun m ↦ by
    let ε : ℝ := 1 / ((m : ℝ) + 1)
    let η : ℝ := ε / (2 * (eP * (1 + (c₂ : ℝ))))
    have hη : 0 < η := div_pos (by positivity) (mul_pos zero_lt_two hC2_pos)
    rcases hscale_small η hη with ⟨δ, hδ, hδ_norm⟩
    rcases (tendsto_supPseudonormOn_zero_iff.mp hQlim) (η / (dP * (1 + (φ' L : ℝ))))
      (div_pos hη hC1_pos) with ⟨k, hk⟩
    rcases exists_isTrigPoly_comp_approx x₀ (hQtrig k) hlip.continuous
      (NNReal.coe_pos.mpr hδ) with ⟨R, hR, hRbound⟩
    have hw_le : ∀ x, weightedPhiDiff φ (𝔽 K hK) (R · x) (fun t ↦ h (F t x)) ≤
        c₂ • (nonnegScale (φ δ) (𝔽 K hK) +
          φ' L • weightedPhiDiff φ (𝔽 K hK) (Q k · x) (F · x)) := fun x t ↦ by
      have h1 : ‖R t.1 x - h (Q k t.1 x)‖₊ ≤ δ := NNReal.coe_le_coe.mp (hRbound t.1 t.2.2 x)
      have h2 : ‖h (Q k t.1 x) - h (F t.1 x)‖₊ ≤ L * ‖Q k t.1 x - F t.1 x‖₊ := by
        simpa [nnDist_eq_nnNorm] using hlip.nndist_le (Q k t.1 x) (F t.1 x)
      have htri : ‖R t.1 x - h (F t.1 x)‖₊ ≤ δ + L * ‖Q k t.1 x - F t.1 x‖₊ := by
        rw [← sub_add_sub_cancel (R t.1 x) (h (Q k t.1 x)) (h (F t.1 x))]
        exact (nnNorm_add_le _ _).trans (add_le_add h1 h2)
      have hφ_b : φ ‖R t.1 x - h (F t.1 x)‖₊ ≤ c₂ * (φ δ + φ' L * φ ‖Q k t.1 x - F t.1 x‖₊) :=
        (hφ_mono htri).trans ((phi_add_le_of_mono_mul hφ_mono hφ' δ _).trans
          (mul_le_mul' le_rfl (add_le_add le_rfl (hφ' L _))))
      simp only [weightedPhiDiff_apply, Pi.smul_apply, Pi.add_apply, nonnegScale_apply, smul_eq_mul]
      exact (mul_le_mul' le_rfl hφ_b).trans_eq (by ring)
    choose hmem hnorm_le using fun x ↦
      hc2 (hsc𝔽 (φ δ)) (hscC1 (φ' L) (hQmem k x)) hc₂_pos (hw_le x)
    refine ⟨R, hR, hmem, fun x _ ↦ ?_⟩
    have hx : x₀ = x := Subsingleton.elim x₀ x; subst hx
    have hQ_scaled : pseudonorm (P K hK) (φ' L • weightedPhiDiff φ (𝔽 K hK) (Q k · x₀) (F · x₀))
        (hscC1 (φ' L) (hQmem k x₀)) < η :=
      (hsc_le (φ' L) (hQmem k x₀) _).trans_lt ((lt_div_iff₀' hC1_pos).mp (hk k le_rfl x₀ hx₀))
    have hsum_lt : pseudonorm (P K hK) (nonnegScale (φ δ) (𝔽 K hK)) (hsc𝔽 (φ δ)) +
        pseudonorm (P K hK) (φ' L • weightedPhiDiff φ (𝔽 K hK) (Q k · x₀) (F · x₀))
          (hscC1 (φ' L) (hQmem k x₀)) < 2 * η := by linarith
    have heq_ε : eP * (1 + (c₂ : ℝ)) * (2 * η) = ε := by simp only [η]; field_simp [hC2_pos.ne']
    exact (hnorm_le x₀).trans_lt ((mul_lt_mul_of_pos_left hsum_lt hC2_pos).trans_eq heq_ε)
  choose R hR hmem hbound using hstep
  refine ⟨R, hR, approximatesOnCompact_iff.mpr ⟨hmem,
    tendsto_supPseudonormOn_zero_iff.mpr fun ε hε ↦ ?_⟩⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / ε)
  exact ⟨m₀, fun m hm x hx ↦ (hbound m x hx).trans (inv_nat_succ_lt hε hm₀ hm)⟩

/-- Specialization of `levitanStronglyAlmostPeriodic_comp_lipschitz` to `X = PUnit` and
`ℬ = {Set.univ}` matching the `X = {0}` formulation. -/
theorem levitanStronglyAlmostPeriodic_comp_lipschitz_punit {n : ℕ} {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {Λ : Set (EuclideanSpace ℝ (Fin n))} {φ : ℝ≥0 → ℝ≥0} {𝔽 : CompactWeightFamily Λ}
    {P : CompactMetricFamily Λ} {F : EuclideanSpace ℝ (Fin n) → PUnit → Y} {h : Y → Z} {L : ℝ≥0}
    (hlip : LipschitzWith L h) (hφ_mono : Monotone φ)
    (hφ_mul : ∃ φ' : ℝ≥0 → ℝ≥0, ∀ x y, φ (x * y) ≤ φ' x * φ y) (hφ_cont : ContinuousAt φ 0)
    (h𝔽_mem : ∀ K (hK : IsCompactInter Λ K), 𝔽 K hK ∈ (P K hK).carrier)
    (h𝔽_lim : ∀ K (hK : IsCompactInter Λ K)
      (hsc : ∀ ε : ℝ≥0, nonnegScale ε (𝔽 K hK) ∈ (P K hK).carrier),
      Tendsto (fun ε : ℝ≥0 ↦ pseudonorm (P K hK) (nonnegScale ε (𝔽 K hK)) (hsc ε)) (𝓝[>] 0) (𝓝 0))
    (hC0 : ∀ K (hK : IsCompactInter Λ K), SatisfiesC0 (P K hK))
    (hC1 : ∀ K (hK : IsCompactInter Λ K), SatisfiesC1 (P K hK))
    (hC2 : ∀ K (hK : IsCompactInter Λ K), SatisfiesC2 (P K hK))
    (hF : IsLevitanStronglyAlmostPeriodic Λ φ 𝔽 ({univ} : Set (Set PUnit)) P F) :
    IsLevitanStronglyAlmostPeriodic Λ φ 𝔽 ({univ} : Set (Set PUnit)) P (fun t x ↦ h (F t x)) :=
  levitanStronglyAlmostPeriodic_comp_lipschitz
    (fun _ hB ↦ hB.symm ▸ univ_nonempty) hlip hφ_mono hφ_mul hφ_cont h𝔽_mem h𝔽_lim hC0 hC1 hC2 hF
end LipschitzComposition

/-! ### 3. Compact Exhaustion for Bebutov Uniform Recurrence of Type `1` -/

section BebutovExhaustion
variable {n : ℕ} {X Y : Type*} [NormedAddCommGroup Y] {Λ Λ' : Set (EuclideanSpace ℝ (Fin n))}
  {φ : ℝ≥0 → ℝ≥0} {𝔽 : CompactWeightFamily Λ} {ℬ : Set (Set X)} {ρ : Set (Y × Y)}
  {P : CompactMetricFamily Λ} {F : EuclideanSpace ℝ (Fin n) → X → Y}

/-- Per-index Bebutov `(φ, 𝔽_K, ℬ, Λ', ρ, P_K)`-uniform recurrence implies type-`1` per-index
Bebutov uniform recurrence whenever `Λ` is nonempty, every shift `τ ∈ Λ'` admits a `P_K`-admissible
`ρ`-selection on `B`, and `P_K` satisfies compact-restriction monotonicity across `K ⊆ K'`. -/
theorem bebutovUniformlyRecurrentType1PerK_of_bebutovPerK (hΛ : Λ.Nonempty)
    (hex_mem : ∀ B ∈ ℬ, ∀ K (hK : IsCompactInter Λ K), ∀ τ ∈ Λ',
      ∃ y₀ : EuclideanSpace ℝ (Fin n) → X → Y, (∀ t ∈ Λ, ∀ x ∈ B, y₀ t x ∈ relImage ρ (F t x)) ∧
        ∀ x ∈ B, weightedPhiDiff φ (𝔽 K hK) (fun t ↦ F (t + τ) x) (y₀ · x) ∈ (P K hK).carrier)
    (hmono : ∀ K (hK : IsCompactInter Λ K), ∃ cK : ℝ, 0 < cK ∧
      ∀ K' (hK' : IsCompactInter Λ K'), K ⊆ K' → ∀ (x : X), ∀ τ ∈ Λ',
        ∀ yx : EuclideanSpace ℝ (Fin n) → Y, (∀ t ∈ Λ, yx t ∈ relImage ρ (F t x)) →
          ∀ hm' : weightedPhiDiff φ (𝔽 K' hK') (fun t ↦ F (t + τ) x) yx ∈ (P K' hK').carrier,
            ∃ hm : weightedPhiDiff φ (𝔽 K hK) (fun t ↦ F (t + τ) x) yx ∈ (P K hK).carrier,
              pseudonorm (P K hK) (weightedPhiDiff φ (𝔽 K hK) (fun t ↦ F (t + τ) x) yx) hm ≤
                cK * pseudonorm (P K' hK')
                  (weightedPhiDiff φ (𝔽 K' hK') (fun t ↦ F (t + τ) x) yx) hm')
    (hF : IsBebutovUniformlyRecurrentPerK Λ Λ' φ 𝔽 ℬ ρ P F) :
    IsBebutovUniformlyRecurrentType1PerK Λ Λ' φ 𝔽 ℬ ρ P F := by
  classical
  refine isBebutovUniformlyRecurrentType1PerK_iff.mpr fun B hB ↦ ?_
  rcases hΛ with ⟨t₀, ht₀⟩
  let Km : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun m ↦ closedBall 0 (‖t₀‖ + (m : ℝ) + 1)
  have hKm : ∀ m : ℕ, IsCompactInter Λ (Km m) := fun m ↦
    isCompactInter_iff.mpr ⟨isCompact_closedBall 0 _,
      ⟨t₀, mem_closedBall_zero_iff.mpr (by linarith), ht₀⟩⟩
  have hex : ∀ m : ℕ, ∃ v ∈ Λ', (m : ℝ) ≤ ‖v‖ ∧ ∃ ym : EuclideanSpace ℝ (Fin n) → X → Y,
      (∀ t ∈ Λ, ∀ x ∈ B, ym t x ∈ relImage ρ (F t x)) ∧
      ∃ hm : ∀ x ∈ B, weightedPhiDiff φ (𝔽 (Km m) (hKm m))
          (fun t ↦ F (t + v) x) (ym · x) ∈ (P (Km m) (hKm m)).carrier,
        ∀ x (hx : x ∈ B), pseudonorm (P (Km m) (hKm m))
          (weightedPhiDiff φ (𝔽 (Km m) (hKm m)) (fun t ↦ F (t + v) x) (ym · x)) (hm x hx) <
            1 / ((m : ℝ) + 1) := fun m ↦ by
    rcases isBebutovUniformlyRecurrentPerK_iff.mp hF B hB (Km m) (hKm m)
      with ⟨σ, hσ, hσnorm, ym, hconv⟩
    rcases bebutovConvergesOn_iff.mp hconv with ⟨hy_rel, hy_mem, hy_lim⟩
    rcases eventually_atTop.mp (hσnorm.eventually_ge_atTop (m : ℝ)) with ⟨k₁, hk₁⟩
    rcases (tendsto_supPseudonormOn_zero_iff.mp hy_lim) (1 / ((m : ℝ) + 1)) (by positivity)
      with ⟨k₂, hk₂⟩
    exact ⟨σ (max k₁ k₂), hσ _, hk₁ _ (le_max_left _ _), ym (max k₁ k₂), hy_rel _, hy_mem _,
      hk₂ _ (le_max_right _ _)⟩
  choose τ hτ hnorm y hy_rel hm_box hbox_lt using hex
  refine ⟨τ, hτ, tendsto_atTop_mono hnorm tendsto_natCast_atTop_atTop, fun K hK ↦ ?_⟩
  rcases hmono K hK with ⟨cK, hcK, hK_dom⟩
  rcases hK.isCompact.isBounded.subset_closedBall 0 with ⟨R, hRK⟩
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt R
  have hsub : ∀ m ≥ m₁, K ⊆ Km m := fun m hm ↦ hRK.trans (closedBall_subset_closedBall (by
    linarith [norm_nonneg t₀, show (m₁ : ℝ) ≤ m from Nat.cast_le.mpr hm]))
  choose y₀ hy₀_rel hm₀ using fun m : ℕ ↦ hex_mem B hB K hK (τ m) (hτ m)
  let yK : ℕ → EuclideanSpace ℝ (Fin n) → X → Y := fun m ↦ if m < m₁ then y₀ m else y m
  have hyK_rel : ∀ m, ∀ t ∈ Λ, ∀ x ∈ B, yK m t x ∈ relImage ρ (F t x) := fun m t ht x hx ↦ by
    dsimp only [yK]; split_ifs with hlt; exacts [hy₀_rel m t ht x hx, hy_rel m t ht x hx]
  have hex_m : ∀ (m : ℕ) (x : X) (hx : x ∈ B),
      ∃ hm : weightedPhiDiff φ (𝔽 K hK) (fun t ↦ F (t + τ m) x) (yK m · x) ∈ (P K hK).carrier,
        m₁ ≤ m → pseudonorm (P K hK) _ hm ≤
          cK * pseudonorm (P (Km m) (hKm m)) _ (hm_box m x hx) := fun m x hx ↦ by
    dsimp only [yK]; split_ifs with hlt
    · exact ⟨hm₀ m x hx, fun hge ↦ absurd (hlt.trans_le hge) (lt_irrefl m)⟩
    · rcases hK_dom (Km m) (hKm m) (hsub m (not_lt.mp hlt)) x (τ m) (hτ m) (y m · x)
        (fun t ht ↦ hy_rel m t ht x hx) (hm_box m x hx) with ⟨hm, hle⟩
      exact ⟨hm, fun _ ↦ hle⟩
  choose hmK hleK using hex_m
  refine ⟨yK, bebutovConvergesOn_iff.mpr ⟨hyK_rel, hmK,
    tendsto_supPseudonormOn_zero_iff.mpr fun ε hε ↦ ?_⟩⟩
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt (cK / ε)
  refine ⟨max m₁ m₂, fun m hm x hx ↦ ?_⟩
  refine ((hleK m x hx ((le_max_left _ _).trans hm)).trans_lt
    (mul_lt_mul_of_pos_left (hbox_lt m x hx) hcK)).trans ?_
  rw [mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
  nlinarith [(div_lt_iff₀ hε).mp hm₂,
    show (m₂ : ℝ) ≤ m from Nat.cast_le.mpr ((le_max_right m₁ m₂).trans hm)]

/-- For a single-valued (functional) relation `ρ`, Bebutov `(φ, 𝔽_K, ℬ, Λ', ρ, P_K)`-uniform
recurrence implies type-`1` Bebutov uniform recurrence under compact-restriction monotonicity. -/
theorem bebutovUniformlyRecurrentType1_of_isFunctionalRel (hρ : IsFunctionalRel ρ)
    (hΛ : Λ.Nonempty)
    (hex_mem : ∀ B ∈ ℬ, ∀ K (hK : IsCompactInter Λ K), ∀ τ ∈ Λ',
      ∃ y₀ : EuclideanSpace ℝ (Fin n) → X → Y, (∀ t ∈ Λ, ∀ x ∈ B, y₀ t x ∈ relImage ρ (F t x)) ∧
        ∀ x ∈ B, weightedPhiDiff φ (𝔽 K hK) (fun t ↦ F (t + τ) x) (y₀ · x) ∈ (P K hK).carrier)
    (hmono : ∀ K (hK : IsCompactInter Λ K), ∃ cK : ℝ, 0 < cK ∧
      ∀ K' (hK' : IsCompactInter Λ K'), K ⊆ K' → ∀ (x : X), ∀ τ ∈ Λ',
        ∀ yx : EuclideanSpace ℝ (Fin n) → Y, (∀ t ∈ Λ, yx t ∈ relImage ρ (F t x)) →
          ∀ hm' : weightedPhiDiff φ (𝔽 K' hK') (fun t ↦ F (t + τ) x) yx ∈ (P K' hK').carrier,
            ∃ hm : weightedPhiDiff φ (𝔽 K hK) (fun t ↦ F (t + τ) x) yx ∈ (P K hK).carrier,
              pseudonorm (P K hK) (weightedPhiDiff φ (𝔽 K hK) (fun t ↦ F (t + τ) x) yx) hm ≤
                cK * pseudonorm (P K' hK')
                  (weightedPhiDiff φ (𝔽 K' hK') (fun t ↦ F (t + τ) x) yx) hm')
    (hF : IsBebutovUniformlyRecurrent Λ Λ' φ 𝔽 ℬ ρ P F) :
    IsBebutovUniformlyRecurrentType1 Λ Λ' φ 𝔽 ℬ ρ P F := by
  rw [isBebutovUniformlyRecurrentType1_iff_perK_of_isFunctionalRel hρ]
  exact bebutovUniformlyRecurrentType1PerK_of_bebutovPerK hΛ hex_mem hmono
    ((isBebutovUniformlyRecurrent_iff_perK_of_isFunctionalRel hρ).mp hF)
end BebutovExhaustion

/-! ### 4. Closure of Levitan Normality and Poisson-Stable Supremum Formula -/

section NormalLimitsAndSupremum
private lemma exists_cantor_diagonal {α : Type*} {R : Set (ℕ → α)}
    (hR : ∀ b ∈ R, ∀ s : ℕ → ℕ, StrictMono s → (b ∘ s) ∈ R)
    {Q : ℕ → (ℕ → α) → Prop} {b : ℕ → α} (hb : b ∈ R)
    (hex : ∀ j, ∀ seq ∈ R, ∃ s : ℕ → ℕ, StrictMono s ∧ Q j (seq ∘ s)) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧
      ∀ j : ℕ, ∃ seq : ℕ → α, Q j seq ∧ ∀ m ≥ j, ∃ k ≥ m, b (sub m) = seq k := by
  classical
  choose nextSub hnextMono hnextQ using hex
  let chain : ℕ → {f : ℕ → ℕ // StrictMono f ∧ (b ∘ f) ∈ R} :=
    Nat.rec ⟨nextSub 0 b hb, hnextMono 0 b hb, hR b hb _ (hnextMono 0 b hb)⟩ fun j ih ↦
      let s := nextSub (j + 1) (b ∘ ih.1) ih.2.2
      ⟨ih.1 ∘ s, ih.2.1.comp (hnextMono _ _ _), hR (b ∘ ih.1) ih.2.2 s (hnextMono _ _ _)⟩
  have hQ_chain : ∀ j : ℕ, Q j (b ∘ (chain j).1)
    | 0 => hnextQ 0 b hb
    | j + 1 => hnextQ (j + 1) (b ∘ (chain j).1) (chain j).2.2
  have htail : ∀ d j : ℕ, ∃ r : ℕ → ℕ, StrictMono r ∧ (chain (j + d)).1 = (chain j).1 ∘ r := by
    intro d; induction d with
    | zero => exact fun _ ↦ ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      intro j; rcases ih j with ⟨r, hr, heq⟩
      let s := nextSub (j + d + 1) (b ∘ (chain (j + d)).1) (chain (j + d)).2.2
      refine ⟨r ∘ s, hr.comp (hnextMono _ _ _), ?_⟩
      change (chain (j + d)).1 ∘ s = (chain j).1 ∘ (r ∘ s); rw [heq]; rfl
  let sub : ℕ → ℕ := fun m ↦ (chain m).1 m
  have hsub : StrictMono sub := strictMono_nat_of_lt_succ fun m ↦
    (chain m).2.1 ((Nat.lt_succ_self m).trans_le
      ((hnextMono (m + 1) (b ∘ (chain m).1) (chain m).2.2).id_le (m + 1)))
  refine ⟨sub, hsub, fun j ↦ ⟨b ∘ (chain j).1, hQ_chain j, fun m hm ↦ ?_⟩⟩
  rcases htail (m - j) j with ⟨r, hr, heq⟩
  refine ⟨r m, hr.id_le m, ?_⟩
  change b ((chain m).1 m) = b ((chain j).1 (r m)); rw [← Nat.add_sub_of_le hm, heq]; rfl
/-- Cantor diagonalization extracting a Cauchy shift-subsequence from shift-uniformly convergent
approximations `Fs j → F` on a compact set `K` (`Proposition 2.9`). -/
theorem cauchySubseq_of_uniform_shift {n : ℕ} {X Y : Type*} [NormedAddCommGroup Y]
    {Λ K : Set (EuclideanSpace ℝ (Fin n))} {hK : IsCompactInter Λ K} {φ : ℝ≥0 → ℝ≥0}
    {R : Set (ℕ → EuclideanSpace ℝ (Fin n))} {B : Set X} {𝔽 : CompactWeightFamily Λ}
    {P : CompactMetricFamily Λ} {Fs : ℕ → EuclideanSpace ℝ (Fin n) → X → Y}
    {F : EuclideanSpace ℝ (Fin n) → X → Y} {b : ℕ → EuclideanSpace ℝ (Fin n)}
    (hR : ∀ seq ∈ R, ∀ s : ℕ → ℕ, StrictMono s → (seq ∘ s) ∈ R) (hb : b ∈ R)
    (hφ_mono : Monotone φ) {c : ℝ≥0} (hc_add : ∀ x y, φ (x + y) ≤ c * (φ x + φ y))
    (hC3 : SatisfiesC3 (P K hK))
    (hFs : ∀ j, ∀ seq ∈ R, ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ η : ℝ, 0 < η → ∃ M₀ : ℕ,
      ∀ k₁ ≥ M₀, ∀ k₂ ≥ M₀, ∃ hm : ∀ x, weightedPhiDiff φ (𝔽 K hK)
          (fun t ↦ Fs j (t + (seq ∘ s) k₁) x) (fun t ↦ Fs j (t + (seq ∘ s) k₂) x) ∈
            (P K hK).carrier,
        supPseudonormOn (P K hK) B (fun x ↦ weightedPhiDiff φ (𝔽 K hK)
          (fun t ↦ Fs j (t + (seq ∘ s) k₁) x) (fun t ↦ Fs j (t + (seq ∘ s) k₂) x))
          (fun x _ ↦ hm x) < ENNReal.ofReal η)
    (hmem : ∀ j k x, weightedPhiDiff φ (𝔽 K hK)
      (fun t ↦ Fs j (t + b k) x) (fun t ↦ F (t + b k) x) ∈ (P K hK).carrier)
    (htend : Tendsto (fun j ↦ ⨆ k : ℕ, supPseudonormOn (P K hK) B
      (fun x ↦ weightedPhiDiff φ (𝔽 K hK) (fun t ↦ Fs j (t + b k) x) (fun t ↦ F (t + b k) x))
      (fun x _ ↦ hmem j k x)) atTop (𝓝 0)) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ m' ≥ m₀,
      ∃ hw : ∀ x, weightedPhiDiff φ (𝔽 K hK) (fun t ↦ F (t + b (sub m)) x)
          (fun t ↦ F (t + b (sub m')) x) ∈ (P K hK).carrier,
        supPseudonormOn (P K hK) B (fun x ↦ weightedPhiDiff φ (𝔽 K hK)
          (fun t ↦ F (t + b (sub m)) x) (fun t ↦ F (t + b (sub m')) x))
          (fun x _ ↦ hw x) < ENNReal.ofReal ε := by
  rcases satisfiesC3_iff.mp hC3 with ⟨fP, hfP, hc3⟩
  let Q (j : ℕ) (seq : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
    ∀ η : ℝ, 0 < η → ∃ M₀ : ℕ, ∀ k₁ ≥ M₀, ∀ k₂ ≥ M₀, ∃ hm : ∀ x, weightedPhiDiff φ (𝔽 K hK)
        (fun t ↦ Fs j (t + seq k₁) x) (fun t ↦ Fs j (t + seq k₂) x) ∈ (P K hK).carrier,
      supPseudonormOn (P K hK) B (fun x ↦ weightedPhiDiff φ (𝔽 K hK)
        (fun t ↦ Fs j (t + seq k₁) x) (fun t ↦ Fs j (t + seq k₂) x))
        (fun x _ ↦ hm x) < ENNReal.ofReal η
  rcases exists_cantor_diagonal hR (Q := Q) hb hFs with ⟨sub, hsub, hdiag⟩
  refine ⟨sub, hsub, fun ε hε ↦ ?_⟩
  let c₃ : ℝ≥0 := c * c + c + 1
  have hc₃_pos : 0 < c₃ := by positivity
  have hCpos : 0 < fP * (1 + (c₃ : ℝ)) := mul_pos hfP (by positivity)
  let η : ℝ := ε / (6 * (fP * (1 + (c₃ : ℝ))))
  have hη : 0 < η := div_pos hε (by positivity)
  rcases eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp htend) (ENNReal.ofReal η)
    (ENNReal.ofReal_pos.mpr hη)) with ⟨j, hj⟩
  have hj_le := hj j le_rfl
  rcases hdiag j with ⟨seq, hQseq, hmatch⟩; rcases hQseq η hη with ⟨M₀, hM₀⟩
  refine ⟨max j M₀, fun m hm m' hm' ↦ ?_⟩
  rcases hmatch m ((le_max_left j M₀).trans hm) with ⟨k₁, hk₁, heq₁⟩
  rcases hmatch m' ((le_max_left j M₀).trans hm') with ⟨k₂, hk₂, heq₂⟩
  rcases hM₀ k₁ (((le_max_right j M₀).trans hm).trans hk₁)
    k₂ (((le_max_right j M₀).trans hm').trans hk₂) with ⟨hm_mid, hmid_lt⟩
  have hm_mid' : ∀ x, weightedPhiDiff φ (𝔽 K hK) (fun t ↦ Fs j (t + b (sub m)) x)
      (fun t ↦ Fs j (t + b (sub m')) x) ∈ (P K hK).carrier := fun x ↦ by
    simpa only [heq₁, heq₂] using hm_mid x
  have hdom : ∀ x, weightedPhiDiff φ (𝔽 K hK)
      (fun t ↦ F (t + b (sub m)) x) (fun t ↦ F (t + b (sub m')) x) ≤
      c₃ • (weightedPhiDiff φ (𝔽 K hK)
          (fun t ↦ Fs j (t + b (sub m)) x) (fun t ↦ F (t + b (sub m)) x) +
        weightedPhiDiff φ (𝔽 K hK)
          (fun t ↦ Fs j (t + b (sub m)) x) (fun t ↦ Fs j (t + b (sub m')) x) +
        weightedPhiDiff φ (𝔽 K hK)
          (fun t ↦ Fs j (t + b (sub m')) x) (fun t ↦ F (t + b (sub m')) x)) := fun x t ↦ by
    have htri : ‖F (t.1 + b (sub m)) x - F (t.1 + b (sub m')) x‖₊ ≤
        ‖Fs j (t.1 + b (sub m)) x - F (t.1 + b (sub m)) x‖₊ +
        ‖Fs j (t.1 + b (sub m)) x - Fs j (t.1 + b (sub m')) x‖₊ +
        ‖Fs j (t.1 + b (sub m')) x - F (t.1 + b (sub m')) x‖₊ := by
      rw [nnnorm_sub_comm (Fs j (t.1 + b (sub m)) x) (F (t.1 + b (sub m)) x)]
      calc
        ‖F (t.1 + b (sub m)) x - F (t.1 + b (sub m')) x‖₊ =
            ‖(F (t.1 + b (sub m)) x - Fs j (t.1 + b (sub m)) x) +
              (Fs j (t.1 + b (sub m)) x - Fs j (t.1 + b (sub m')) x) +
              (Fs j (t.1 + b (sub m')) x - F (t.1 + b (sub m')) x)‖₊ := by abel_nf
        _ ≤ _ := (nnNorm_add_le _ _).trans (add_le_add (nnNorm_add_le _ _) le_rfl)
    simp only [weightedPhiDiff_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact (mul_le_mul' le_rfl ((hφ_mono htri).trans (phi_add3_le hc_add _ _ _))).trans_eq (by ring)
  choose hw hw_le using fun x ↦
    hc3 (hmem j (sub m) x) (hm_mid' x) (hmem j (sub m') x) hc₃_pos (hdom x)
  refine ⟨hw, supPseudonormOn_lt_ofReal_of_le (half_pos hε).le (half_lt_self hε) fun x hx ↦ ?_⟩
  have hp₁ : pseudonorm (P K hK) _ (hmem j (sub m) x) ≤ η :=
    (supPseudonormOn_le_ofReal_iff hη.le).mp ((le_iSup _ (sub m)).trans hj_le) x hx
  have hp₃ : pseudonorm (P K hK) _ (hmem j (sub m') x) ≤ η :=
    (supPseudonormOn_le_ofReal_iff hη.le).mp ((le_iSup _ (sub m')).trans hj_le) x hx
  have hp₂ : pseudonorm (P K hK) _ (hm_mid' x) ≤ η := by
    have hlt := (le_of_supPseudonormOn_lt_ofReal hmid_lt hx).le
    rwa [pseudonorm_congr (P K hK) (by ext t; simp [heq₁, heq₂]) (hm_mid' x) (hm_mid x)]
  have hsum : pseudonorm (P K hK) _ (hmem j (sub m) x) + pseudonorm (P K hK) _ (hm_mid' x) +
      pseudonorm (P K hK) _ (hmem j (sub m') x) ≤ 3 * η := by linarith
  have heq : fP * (1 + (c₃ : ℝ)) * (3 * η) = ε / 2 := by simp only [η]; field_simp [hCpos.ne']; ring
  exact (hw_le x).trans ((mul_le_mul_of_nonneg_left hsum hCpos.le).trans_eq heq)

/-- Levitan `(φ, R, ℬ, 𝔽_K, P_K)`-normality of `F` under joint pair convergence of
`F_j(· + b_j; x) - F(· + b_k; x)` as `(j, k) → ∞` in `atTop ×ˢ atTop`, monotone quasi-subadditive
`φ`, and condition `(C3-K)`. -/
theorem isLevitanNormal_of_tendsto_pair {n : ℕ} {X Y : Type*} [NormedAddCommGroup Y]
    {Λ : Set (EuclideanSpace ℝ (Fin n))} {φ : ℝ≥0 → ℝ≥0}
    {R : Set (ℕ → EuclideanSpace ℝ (Fin n))} {ℬ : Set (Set X)} {𝔽 : CompactWeightFamily Λ}
    {P : CompactMetricFamily Λ} {Fs : ℕ → EuclideanSpace ℝ (Fin n) → X → Y}
    {F : EuclideanSpace ℝ (Fin n) → X → Y} (hφ_mono : Monotone φ)
    (hφ_add : ∃ c : ℝ≥0, 0 < c ∧ ∀ x y, φ (x + y) ≤ c * (φ x + φ y))
    (hC3 : ∀ K (hK : IsCompactInter Λ K), SatisfiesC3 (P K hK))
    (hconv : ∀ B ∈ ℬ, ∀ K (hK : IsCompactInter Λ K), ∀ b ∈ R,
      ∃ hmem : ∀ j k x, weightedPhiDiff φ (𝔽 K hK)
          (fun t ↦ Fs j (t + b j) x) (fun t ↦ F (t + b k) x) ∈ (P K hK).carrier,
        Tendsto (fun p : ℕ × ℕ ↦ supPseudonormOn (P K hK) B
          (fun x ↦ weightedPhiDiff φ (𝔽 K hK)
            (fun t ↦ Fs p.1 (t + b p.1) x) (fun t ↦ F (t + b p.2) x))
          (fun x _ ↦ hmem p.1 p.2 x)) (atTop ×ˢ atTop) (𝓝 0)) :
    IsLevitanNormal Λ φ R ℬ 𝔽 P F := by
  rcases hφ_add with ⟨c, hc_pos, hc_add⟩; refine isLevitanNormal_iff.mpr fun B hB K hK b hb ↦ ?_
  rcases satisfiesC3_iff.mp (hC3 K hK) with ⟨fP, hfP, hc3⟩
  rcases hconv B hB K hK b hb with ⟨hmem, htend⟩; refine ⟨id, strictMono_id, fun ε hε ↦ ?_⟩
  have hCpos : 0 < fP * (1 + (c : ℝ)) := mul_pos hfP (by positivity)
  let η : ℝ := ε / (4 * (fP * (1 + (c : ℝ))))
  have hη : 0 < η := div_pos hε (by positivity)
  rcases Filter.mem_prod_iff.mp ((ENNReal.tendsto_nhds_zero.mp htend) (ENNReal.ofReal η)
    (ENNReal.ofReal_pos.mpr hη)) with ⟨U, hU, V, hV, hUV⟩
  rcases eventually_atTop.mp hU with ⟨N₁, hN₁⟩; rcases eventually_atTop.mp hV with ⟨N₂, hN₂⟩
  let m₀ := max N₁ N₂; refine ⟨m₀, fun m hm m' hm' ↦ ?_⟩
  have hdom : ∀ x, weightedPhiDiff φ (𝔽 K hK) (fun t ↦ F (t + b m) x) (fun t ↦ F (t + b m') x) ≤
      c • (weightedPhiDiff φ (𝔽 K hK) (fun t ↦ Fs m₀ (t + b m₀) x) (fun t ↦ F (t + b m) x) +
        0 + weightedPhiDiff φ (𝔽 K hK) (fun t ↦ Fs m₀ (t + b m₀) x) (fun t ↦ F (t + b m') x)) :=
    fun x t ↦ by
      have htri : ‖F (t.1 + b m) x - F (t.1 + b m') x‖₊ ≤
          ‖Fs m₀ (t.1 + b m₀) x - F (t.1 + b m) x‖₊ +
            ‖Fs m₀ (t.1 + b m₀) x - F (t.1 + b m') x‖₊ := by
        rw [nnnorm_sub_comm (Fs m₀ (t.1 + b m₀) x) (F (t.1 + b m) x),
          ← sub_add_sub_cancel (F (t.1 + b m) x) (Fs m₀ (t.1 + b m₀) x) (F (t.1 + b m') x)]
        exact nnNorm_add_le _ _
      simp only [weightedPhiDiff_apply, Pi.smul_apply, Pi.add_apply, add_zero, smul_eq_mul]
      exact (mul_le_mul' le_rfl ((hφ_mono htri).trans (hc_add _ _))).trans_eq (by ring)
  choose hw hw_le using fun x ↦ hc3 (hmem m₀ m x) (P K hK).zero_mem (hmem m₀ m' x) hc_pos (hdom x)
  refine ⟨hw, supPseudonormOn_lt_ofReal_of_le (half_pos hε).le (half_lt_self hε) fun x hx ↦ ?_⟩
  have hp₁ : pseudonorm (P K hK) _ (hmem m₀ m x) ≤ η :=
    (supPseudonormOn_le_ofReal_iff hη.le).mp
      (@hUV (m₀, m) ⟨hN₁ m₀ (le_max_left _ _), hN₂ m ((le_max_right _ _).trans hm)⟩) x hx
  have hp₂ : pseudonorm (P K hK) _ (hmem m₀ m' x) ≤ η :=
    (supPseudonormOn_le_ofReal_iff hη.le).mp
      (@hUV (m₀, m') ⟨hN₁ m₀ (le_max_left _ _), hN₂ m' ((le_max_right _ _).trans hm')⟩) x hx
  have hsum : pseudonorm (P K hK) _ (hmem m₀ m x) + pseudonorm (P K hK) 0 (P K hK).zero_mem +
      pseudonorm (P K hK) _ (hmem m₀ m' x) ≤ 2 * η := by rw [pseudonorm_zero]; linarith
  have heq : fP * (1 + (c : ℝ)) * (2 * η) = ε / 2 := by simp only [η]; field_simp [hCpos.ne']; ring
  exact (hw_le x).trans ((mul_le_mul_of_nonneg_left hsum hCpos.le).trans_eq heq)

/-- Cantor-diagonalized closure of Levitan `(φ, R, ℬ, 𝔽_K, P_K)`-normality under shift-uniform
convergence `sup_k sup_{x ∈ B} ‖𝔽_K φ(‖F_j(· + b_k; x) - F(· + b_k; x)‖)‖_{P_K} → 0` as `j → ∞`
when `R` is closed under subsequences. -/
theorem isLevitanNormal_of_tendsto_uniform_shift {n : ℕ} {X Y : Type*} [NormedAddCommGroup Y]
    {Λ : Set (EuclideanSpace ℝ (Fin n))} {φ : ℝ≥0 → ℝ≥0}
    {R : Set (ℕ → EuclideanSpace ℝ (Fin n))} {ℬ : Set (Set X)} {𝔽 : CompactWeightFamily Λ}
    {P : CompactMetricFamily Λ} {Fs : ℕ → EuclideanSpace ℝ (Fin n) → X → Y}
    {F : EuclideanSpace ℝ (Fin n) → X → Y}
    (hR : ∀ b ∈ R, ∀ s : ℕ → ℕ, StrictMono s → (b ∘ s) ∈ R) (hφ_mono : Monotone φ)
    (hφ_add : ∃ c : ℝ≥0, 0 < c ∧ ∀ x y, φ (x + y) ≤ c * (φ x + φ y))
    (hC3 : ∀ K (hK : IsCompactInter Λ K), SatisfiesC3 (P K hK))
    (hFs : ∀ j, IsLevitanNormal Λ φ R ℬ 𝔽 P (Fs j))
    (hconv : ∀ B ∈ ℬ, ∀ K (hK : IsCompactInter Λ K), ∀ b ∈ R,
      ∃ hmem : ∀ j k x, weightedPhiDiff φ (𝔽 K hK)
          (fun t ↦ Fs j (t + b k) x) (fun t ↦ F (t + b k) x) ∈ (P K hK).carrier,
        Tendsto (fun j ↦ ⨆ k : ℕ, supPseudonormOn (P K hK) B
          (fun x ↦ weightedPhiDiff φ (𝔽 K hK)
            (fun t ↦ Fs j (t + b k) x) (fun t ↦ F (t + b k) x))
          (fun x _ ↦ hmem j k x)) atTop (𝓝 0)) :
    IsLevitanNormal Λ φ R ℬ 𝔽 P F := by
  rcases hφ_add with ⟨c, _, hc_add⟩; refine isLevitanNormal_iff.mpr fun B hB K hK b hb ↦ ?_
  rcases hconv B hB K hK b hb with ⟨hmem, htend⟩
  exact cauchySubseq_of_uniform_shift hR hb hφ_mono hc_add (hC3 K hK)
    (fun j seq hseq ↦ isLevitanNormal_iff.mp (hFs j) B hB K hK seq hseq) hmem htend

/-- Exterior supremum formula for a uniformly Poisson stable function `F : ℝ^n → Y`: for every
`a : ℝ`, `sup_{t ∈ ℝ^n} ‖F t‖ₑ = sup_{|t| ≥ a} ‖F t‖ₑ` in `[0, ∞]`. -/
theorem iSup_enorm_eq_of_isUniformlyPoissonStable {n : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {F : EuclideanSpace ℝ (Fin n) → Y} (hF : IsUniformlyPoissonStable F) (a : ℝ) :
    (⨆ t : EuclideanSpace ℝ (Fin n), ‖F t‖ₑ) =
      ⨆ (t : EuclideanSpace ℝ (Fin n)) (_ : a ≤ ‖t‖), ‖F t‖ₑ := by
  refine le_antisymm (iSup_le fun t₀ ↦ ?_) (iSup₂_le fun t _ ↦ le_iSup (fun s ↦ ‖F s‖ₑ) t)
  rcases isUniformlyPoissonStable_iff.mp hF with ⟨_, τ, hnorm, hconv⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rcases eventually_atTop.mp (hnorm.eventually_ge_atTop (a + ‖t₀‖)) with ⟨k₁, hk₁⟩
  rcases hconv {t₀} isCompact_singleton (ε : ℝ) (NNReal.coe_pos.mpr hε) with ⟨k₂, hk₂⟩
  let k := max k₁ k₂
  have ha_le : a ≤ ‖t₀ + τ k‖ := by
    have hrev : ‖τ k‖ ≤ ‖t₀ + τ k‖ + ‖t₀‖ := by simpa using norm_add_le (t₀ + τ k) (-t₀)
    linarith [hk₁ k (le_max_left _ _)]
  have htri : ‖F t₀‖ ≤ ‖F (t₀ + τ k)‖ + (ε : ℝ) := by
    have hsub : ‖F t₀‖ ≤ ‖F (t₀ + τ k)‖ + ‖F (t₀ + τ k) - F t₀‖ := by
      rw [norm_sub_rev]; simpa using norm_add_le (F (t₀ + τ k)) (F t₀ - F (t₀ + τ k))
    linarith [hk₂ k (le_max_right _ _) t₀ (mem_singleton t₀)]
  calc
    ‖F t₀‖ₑ = ENNReal.ofReal ‖F t₀‖ := (ofReal_norm_eq_enorm (F t₀)).symm
    _ ≤ ENNReal.ofReal (‖F (t₀ + τ k)‖ + (ε : ℝ)) := ENNReal.ofReal_le_ofReal htri
    _ = ‖F (t₀ + τ k)‖ₑ + (ε : ℝ≥0∞) := by
      rw [ENNReal.ofReal_add (norm_nonneg _) (NNReal.coe_nonneg ε), ofReal_norm_eq_enorm,
        ENNReal.ofReal_coe_nnreal]
    _ ≤ (⨆ (t : EuclideanSpace ℝ (Fin n)) (_ : a ≤ ‖t‖), ‖F t‖ₑ) + (ε : ℝ≥0∞) :=
      add_le_add (le_iSup₂_of_le (t₀ + τ k) ha_le le_rfl) le_rfl
end NormalLimitsAndSupremum

end Papers.arxiv_2209_13576
