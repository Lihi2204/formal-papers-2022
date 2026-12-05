module

/- Source paper attribution (adapted work):
Kiko Kawamura and Tobey Mathis, "Delta-revolving sequences and self-similar sets in the plane",
arXiv:2208.08505v1 (https://arxiv.org/abs/2208.08505), Copyright (c) 2022 Kiko Kawamura and
Tobey Mathis, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode; see Section 5 disclaimer of
warranties / provided without warranties). This Lean 4 formalization is an AI-generated
adaptation; the authors have not reviewed or endorsed this work (non-endorsement). -/
public import Papers.arxiv_2208_08505.KawamuraAllen

/-!
# Planar Self-Similar Dragon Examples

This module formalizes the concrete self-similar planar dragon examples from Sections 1 and 3 of
Kawamura and Mathis (`arXiv:2208.08505v1`):

1. **Mizutani–Ito Tetradragon, paper-folding dragon, and Lévy dragon (`\label{Mizutani-Ito-X}`,
lines 84, 106, and 143)**:
   Enumerates the Davis–Knuth revolving digit set $\Delta_{-\pi / 2} = \{0, 1, -i, -1, i\}$
   (`Papers.arxiv_2208_08505.deltaThetaSet_neg_pi_div_two_eq`), defines the Mizutani–Ito
   Tetradragon series set (`Papers.arxiv_2208_08505.tetradragonSeriesSet`) and identifies it
   with $X_{(1 - i) / 2, -\pi / 2}$ (`Papers.arxiv_2208_08505.tetradragonSeriesSet_eq`,
   `Papers.arxiv_2208_08505.tetradragonSeriesSet_eq_four_paperFoldingDragons`), instantiates
   the Kawamura–Allen theorem at $\alpha = (1 - i) / 2 = (1 + i)^{-1}$ with $\theta = -\pi / 2$
   (`Papers.arxiv_2208_08505.tetradragon_eq_four_paperFoldingDragons`) and $\theta = \pi / 2$
   (`Papers.arxiv_2208_08505.levyDragon_eq_four_copies`), verifies the paper-folding and Lévy
   dragon IFS branches, identifies $X^R$ (`Papers.arxiv_2208_08505.levyDragonConjSeriesSet`)
   with $X_{(1 - i) / 2, \pi / 2}$ (`Papers.arxiv_2208_08505.levyDragonConjSeriesSet_eq`,
   `Papers.arxiv_2208_08505.levyDragonConjSeriesSet_eq_four_copies`), and records positive and
   negative witnesses (`Papers.arxiv_2208_08505.tetradragon_witness`,
   `Papers.arxiv_2208_08505.not_isRevolvingAngle_zero`).
2. **Example 3.5: Heighway dragon and Twindragon**:
   Defines `Papers.arxiv_2208_08505.heighwayTypeSeries`,
   `Papers.arxiv_2208_08505.heighwayTypeSeriesSet`, `Papers.arxiv_2208_08505.heighwayTypeIFS`,
   and `Papers.arxiv_2208_08505.heighwayTypeAttractor`, proving the $0$-indexed series
   representation (`Papers.arxiv_2208_08505.revolvingPowerSeriesSet_heighwayType_eq`,
   `Papers.arxiv_2208_08505.heighwayTypeSeriesSet_eq_iUnion_attractor`), the scaling conjugacy
   $M_{\alpha, \theta} = \alpha H_{\alpha, \theta}$ and $H_{\alpha, \theta} = M_{\alpha, \theta} /
   \alpha$ (`Papers.arxiv_2208_08505.kawamuraAllenIFS_eq_mul_heighwayTypeIFS_div`,
   `Papers.arxiv_2208_08505.kawamuraAllenAttractor_eq_smul_heighwayTypeAttractor`,
   `Papers.arxiv_2208_08505.heighwayTypeAttractor_eq_div_kawamuraAllenAttractor`), and concrete
   instantiations for the Heighway dragon
   (`Papers.arxiv_2208_08505.heighwayDragon_eq_four_copies`) and Twindragon
   (`Papers.arxiv_2208_08505.twindragon_eq_two_copies`).

## Main declarations

- **Tetradragon, paper-folding dragon, and Lévy dragon (`TetradragonAndLevy`)**:
  `Papers.arxiv_2208_08505.paperFoldingAlpha`, `paperFoldingAlpha_def`, `inv_one_add_I`,
  `norm_paperFoldingAlpha_sq`, `norm_paperFoldingAlpha_lt_one`, `isRevolvingAngle_neg_pi_div_two`,
  `revolvingOrder_neg_pi_div_two`, `isRevolvingAngle_pi_div_two`, `revolvingOrder_pi_div_two`,
  `deltaThetaSet_neg_pi_div_two_eq`, `paperFoldingIFS_zero`, `paperFoldingIFS_one`,
  `tetradragon_eq_four_paperFoldingDragons`, `tetradragonSeriesSet`, `tetradragonSeriesSet_def`,
  `mem_tetradragonSeriesSet_iff`, `tetradragonSeriesSet_eq`,
  `tetradragonSeriesSet_eq_four_paperFoldingDragons`, `levyDragonIFS_zero`, `levyDragonIFS_one`,
  `levyDragon_eq_four_copies`, `levyDragonConjSeriesSet`, `levyDragonConjSeriesSet_def`,
  `mem_levyDragonConjSeriesSet_iff`, `levyDragonConjSeriesSet_eq`,
  `levyDragonConjSeriesSet_eq_four_copies`, `not_isRevolvingAngle_zero`, `tetradragon_witness`.
- **Heighway dragon and Twindragon (`HeighwayAndTwindragon`)**:
  `Papers.arxiv_2208_08505.heighwayTypeSeries`, `heighwayTypeSeries_def`,
  `heighwayTypeSeries_apply`, `summable_heighwayTypeSeries`, `heighwayTypeSeriesSet`,
  `heighwayTypeSeriesSet_def`, `mem_heighwayTypeSeriesSet_iff`, `heighwayTypeIFS`,
  `heighwayTypeIFS_def`, `heighwayTypeIFS_zero`, `heighwayTypeIFS_one`, `heighwayTypeAttractor`,
  `heighwayTypeAttractor_def`, `revolvingPowerSeriesSet_heighwayType_eq`,
  `heighwayTypeSeriesSet_eq_iUnion_attractor`, `kawamuraAllenIFS_eq_mul_heighwayTypeIFS_div`,
  `kawamuraAllenAttractor_eq_smul_heighwayTypeAttractor`,
  `heighwayTypeAttractor_eq_div_kawamuraAllenAttractor`, `heighwayAlpha`, `heighwayAlpha_def`,
  `norm_heighwayAlpha_sq`, `norm_heighwayAlpha_lt_one`, `isRevolvingAngle_pi`,
  `revolvingOrder_pi`, `heighwayDragon_eq_four_copies`, `twindragon_eq_two_copies`.

## Source correspondence

- `8-16-2022-delta-revolving.tex` (`arXiv:2208.08505v1`):
  Section 1 (`\label{Mizutani-Ito-X}`, lines 84, 106, and 143) and
  Section 3, Example 3.5.

## Formalization notes

- Sequences are $0$-indexed (`δ : ℕ → ℂ`), so `Papers.arxiv_2208_08505.heighwayTypeSeries`
  sums `δ n * α ^ n` over `n : ℕ` (matching `\eqref{eq:Heighway}`), and Example 3.5's inverse
  scaling conjugacy requires `α ≠ 0`.
-/

public section

namespace Papers.arxiv_2208_08505

section TetradragonAndLevy

/-- The contraction parameter $\alpha = (1 - i) / 2 = (1 + i)^{-1}$ for the paper-folding dragon
and Lévy dragon. -/
noncomputable def paperFoldingAlpha : ℂ := (1 - Complex.I) / 2

/-- Definitional unfolding of `Papers.arxiv_2208_08505.paperFoldingAlpha`. -/
lemma paperFoldingAlpha_def : paperFoldingAlpha = (1 - Complex.I) / 2 :=
  paperFoldingAlpha.eq_1

/-- `(1 + i)⁻¹` equals `Papers.arxiv_2208_08505.paperFoldingAlpha`. -/
theorem inv_one_add_I : (1 + Complex.I)⁻¹ = paperFoldingAlpha := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [paperFoldingAlpha_def]
  have hmul : (1 + Complex.I) * (1 - Complex.I) = (2 : ℂ) := by
    ring_nf; simp [Complex.I_sq]; norm_num
  rw [mul_div_assoc', hmul, div_self two_ne_zero]

/-- The squared complex norm of `Papers.arxiv_2208_08505.paperFoldingAlpha` is `1 / 2`. -/
theorem norm_paperFoldingAlpha_sq : ‖paperFoldingAlpha‖ ^ 2 = 1 / 2 := by
  rw [Complex.sq_norm, paperFoldingAlpha_def, map_div₀, Complex.normSq_apply,
    Complex.normSq_apply]
  norm_num

/-- `Papers.arxiv_2208_08505.paperFoldingAlpha` has complex norm strictly less than `1`. -/
theorem norm_paperFoldingAlpha_lt_one : ‖paperFoldingAlpha‖ < 1 := by
  nlinarith [norm_nonneg paperFoldingAlpha, norm_paperFoldingAlpha_sq]

/-- `-π / 2` is a revolving angle. -/
theorem isRevolvingAngle_neg_pi_div_two : IsRevolvingAngle (-Real.pi / 2) := by
  rw [isRevolvingAngle_iff]
  refine ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by linarith [Real.pi_pos],
    1, 4, by decide, by decide, by decide, ?_⟩
  rw [abs_of_neg (by linarith [Real.pi_pos])]; push_cast; ring

/-- `-π / 2` has `revolvingOrder` equal to `4`. -/
theorem revolvingOrder_neg_pi_div_two : revolvingOrder (-Real.pi / 2) = 4 := by
  refine revolvingOrder_eq_of_coprime (q := -1) (p := 4) (by decide) (by decide) ?_
  push_cast; ring

/-- `π / 2` is a revolving angle. -/
theorem isRevolvingAngle_pi_div_two : IsRevolvingAngle (Real.pi / 2) := by
  rw [isRevolvingAngle_iff]
  refine ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by positivity,
    1, 4, by decide, by decide, by decide, ?_⟩
  rw [abs_of_pos (by positivity)]; push_cast; ring

/-- `π / 2` has `revolvingOrder` equal to `4`. -/
theorem revolvingOrder_pi_div_two : revolvingOrder (Real.pi / 2) = 4 := by
  refine revolvingOrder_eq_of_coprime (q := 1) (p := 4) (by decide) (by decide) ?_
  push_cast; ring

private lemma exp_neg_pi_div_two_mul_I :
    Complex.exp (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
  have harg : (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -(Real.pi / 2 * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- Explicit 5-element enumeration of `Papers.arxiv_2208_08505.deltaThetaSet (-Real.pi / 2)` for
Davis–Knuth revolving sequences: $\Delta_{-\pi / 2} = \{0, 1, -i, -1, i\}$. -/
theorem deltaThetaSet_neg_pi_div_two_eq :
    deltaThetaSet (-Real.pi / 2) = {0, 1, -Complex.I, -1, Complex.I} := by
  ext z
  rw [mem_deltaThetaSet_iff, revolvingOrder_neg_pi_div_two]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hexp : ∀ k : ℕ,
      Complex.exp ((k : ℂ) * ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) = (-Complex.I) ^ k := by
    intro k; rw [mul_assoc, Complex.exp_nat_mul, exp_neg_pi_div_two_mul_I]
  constructor
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact .inl rfl
    · rw [hexp k]; interval_cases k
      · exact .inr (.inl (by simp))
      · exact .inr (.inr (.inl (by simp)))
      · exact .inr (.inr (.inr (.inl (by simp [Complex.I_sq]))))
      · exact .inr (.inr (.inr (.inr (by ring_nf; simp))))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact .inl rfl
    · exact .inr ⟨0, by decide, by rw [hexp 0]; simp⟩
    · exact .inr ⟨1, by decide, by rw [hexp 1]; simp⟩
    · exact .inr ⟨2, by decide, by rw [hexp 2]; simp [Complex.I_sq]⟩
    · exact .inr ⟨3, by decide, by rw [hexp 3]; ring_nf; simp⟩

/-- Zeroth branch of the paper-folding dragon IFS:
$\psi_0(z) = \frac{1 - i}{2} z$. -/
theorem paperFoldingIFS_zero (z : ℂ) :
    kawamuraAllenIFS paperFoldingAlpha (-Real.pi / 2) 0 z = ((1 - Complex.I) / 2) * z := by
  rw [kawamuraAllenIFS_zero, paperFoldingAlpha_def]

/-- First branch of the paper-folding dragon IFS:
$\psi_1(z) = \frac{-1 - i}{2} z + \frac{1 - i}{2}$. -/
theorem paperFoldingIFS_one (z : ℂ) :
    kawamuraAllenIFS paperFoldingAlpha (-Real.pi / 2) 1 z =
      ((-1 - Complex.I) / 2) * z + (1 - Complex.I) / 2 := by
  rw [kawamuraAllenIFS_one, exp_neg_pi_div_two_mul_I, paperFoldingAlpha_def]
  have hmul : (1 - Complex.I) / 2 * -Complex.I = (-1 - Complex.I) / 2 := by
    ring_nf; simp [Complex.I_sq]; ring
  rw [hmul]

/-- Mizutani–Ito Tetradragon theorem: $X_{(1 - i) / 2, -\pi / 2}$ is the union of four rotated
copies of the paper-folding dragon attractor. -/
theorem tetradragon_eq_four_paperFoldingDragons :
    kawamuraAllenSeriesSet paperFoldingAlpha (-Real.pi / 2) =
      ⋃ l ∈ Finset.range 4,
        (fun z ↦ (Complex.exp (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I)) ^ l * z) ''
          (kawamuraAllenAttractor norm_paperFoldingAlpha_lt_one (-Real.pi / 2) : Set ℂ) := by
  rw [← revolvingOrder_neg_pi_div_two]
  exact kawamuraAllenSeriesSet_eq_iUnion_attractor isRevolvingAngle_neg_pi_div_two
    norm_paperFoldingAlpha_lt_one

/-- The Mizutani–Ito Tetradragon series set
$X = \left\{ \sum_{n = 0}^\infty \delta_n (1 + i)^{-(n + 1)} :
\delta \in W_{-\pi / 2} \right\}$ (the $0$-indexed counterpart of
$\sum_{n = 1}^\infty \delta_n (1 + i)^{-n}$ over $W$). -/
noncomputable def tetradragonSeriesSet : Set ℂ :=
  { z : ℂ | ∃ δ ∈ generalizedRevolvingSeqs (-Real.pi / 2),
      z = ∑' n : ℕ, δ n * ((1 + Complex.I)⁻¹) ^ (n + 1) }

/-- Definitional unfolding of `Papers.arxiv_2208_08505.tetradragonSeriesSet`. -/
lemma tetradragonSeriesSet_def :
    tetradragonSeriesSet =
      { z : ℂ | ∃ δ ∈ generalizedRevolvingSeqs (-Real.pi / 2),
          z = ∑' n : ℕ, δ n * ((1 + Complex.I)⁻¹) ^ (n + 1) } :=
  tetradragonSeriesSet.eq_1

/-- Membership characterization for `Papers.arxiv_2208_08505.tetradragonSeriesSet`. -/
@[simp, grind =]
theorem mem_tetradragonSeriesSet_iff {z : ℂ} :
    z ∈ tetradragonSeriesSet ↔
      ∃ δ ∈ generalizedRevolvingSeqs (-Real.pi / 2),
        z = ∑' n : ℕ, δ n * ((1 + Complex.I)⁻¹) ^ (n + 1) := by
  rw [tetradragonSeriesSet_def]; rfl

/-- The Mizutani–Ito Tetradragon series set `Papers.arxiv_2208_08505.tetradragonSeriesSet`
coincides with `kawamuraAllenSeriesSet paperFoldingAlpha (-Real.pi / 2)`
($X_{(1 - i) / 2, -\pi / 2}$). -/
theorem tetradragonSeriesSet_eq :
    tetradragonSeriesSet = kawamuraAllenSeriesSet paperFoldingAlpha (-Real.pi / 2) := by
  ext z
  simp only [mem_tetradragonSeriesSet_iff, mem_kawamuraAllenSeriesSet_iff, inv_one_add_I,
    kawamuraAllenSeries_apply]

/-- The Mizutani–Ito Tetradragon series set `Papers.arxiv_2208_08505.tetradragonSeriesSet` is
the union of four rotated copies of the paper-folding dragon attractor. -/
theorem tetradragonSeriesSet_eq_four_paperFoldingDragons :
    tetradragonSeriesSet =
      ⋃ l ∈ Finset.range 4,
        (fun z ↦ (Complex.exp (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I)) ^ l * z) ''
          (kawamuraAllenAttractor norm_paperFoldingAlpha_lt_one (-Real.pi / 2) : Set ℂ) := by
  rw [tetradragonSeriesSet_eq, tetradragon_eq_four_paperFoldingDragons]

/-- Zeroth branch of the Lévy dragon IFS: $\psi_0(z) = \frac{1 - i}{2} z$. -/
theorem levyDragonIFS_zero (z : ℂ) :
    kawamuraAllenIFS paperFoldingAlpha (Real.pi / 2) 0 z = ((1 - Complex.I) / 2) * z := by
  rw [kawamuraAllenIFS_zero, paperFoldingAlpha_def]

/-- First branch of the Lévy dragon IFS: $\psi_1(z) = \frac{1 + i}{2} z + \frac{1 - i}{2}$. -/
theorem levyDragonIFS_one (z : ℂ) :
    kawamuraAllenIFS paperFoldingAlpha (Real.pi / 2) 1 z =
      ((1 + Complex.I) / 2) * z + (1 - Complex.I) / 2 := by
  rw [kawamuraAllenIFS_one, paperFoldingAlpha_def]
  have hexp : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    simp [Complex.exp_pi_div_two_mul_I]
  rw [hexp]
  have hmul : (1 - Complex.I) / 2 * Complex.I = (1 + Complex.I) / 2 := by
    ring_nf; simp [Complex.I_sq]; ring
  rw [hmul]

/-- Kawamura's Lévy dragon theorem: $X_{(1 - i) / 2, \pi / 2}$ is the union of four rotated copies
of the Lévy dragon attractor. -/
theorem levyDragon_eq_four_copies :
    kawamuraAllenSeriesSet paperFoldingAlpha (Real.pi / 2) =
      ⋃ l ∈ Finset.range 4,
        (fun z ↦ (Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) ^ l * z) ''
          (kawamuraAllenAttractor norm_paperFoldingAlpha_lt_one (Real.pi / 2) : Set ℂ) := by
  rw [← revolvingOrder_pi_div_two]
  exact kawamuraAllenSeriesSet_eq_iUnion_attractor isRevolvingAngle_pi_div_two
    norm_paperFoldingAlpha_lt_one

private lemma conj_mem_deltaThetaSet_neg {θ : ℝ} {z : ℂ} (hz : z ∈ deltaThetaSet θ) :
    starRingEnd ℂ z ∈ deltaThetaSet (-θ) := by
  have hinv : (angleUnit θ)⁻¹ = angleUnit (-θ) :=
    inv_eq_of_mul_eq_one_right (by rw [← angleUnit_add, add_neg_cancel, angleUnit_zero])
  have hord : revolvingOrder (-θ) = revolvingOrder θ := by
    rw [revolvingOrder_def, revolvingOrder_def, ← hinv, orderOf_inv]
  rcases mem_deltaThetaSet_iff.mp hz with rfl | ⟨k, hk, rfl⟩
  · simp
  · refine mem_deltaThetaSet_iff.mpr (.inr ⟨k, hord.symm ▸ hk, ?_⟩)
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring

private lemma lastNonzero_conj (δ : ℕ → ℂ) (n : ℕ) :
    lastNonzero (fun j ↦ starRingEnd ℂ (δ j)) n = lastNonzero δ n := by
  classical
  have hfilt :
      Finset.filter (fun j ↦ starRingEnd ℂ (δ j) ≠ 0) (Finset.range (n + 1)) =
        Finset.filter (fun j ↦ δ j ≠ 0) (Finset.range (n + 1)) := by
    refine Finset.filter_congr fun j _ ↦ ?_
    simp
  simp only [lastNonzero_def, hfilt]

private lemma isGeneralizedRevolvingSeq_conj {θ : ℝ} {δ : ℕ → ℂ}
    (hδ : IsGeneralizedRevolvingSeq θ δ) :
    IsGeneralizedRevolvingSeq (-θ) (fun n ↦ starRingEnd ℂ (δ n)) := by
  rw [isGeneralizedRevolvingSeq_iff] at hδ ⊢
  refine ⟨conj_mem_deltaThetaSet_neg hδ.1, fun n ↦ ⟨fun hzero ↦ ?_, fun hex ↦ ?_⟩⟩
  · refine conj_mem_deltaThetaSet_neg ((hδ.2 n).1 fun j hj ↦ ?_)
    simpa using hzero j hj
  · obtain ⟨j, hj, hjne⟩ := hex
    have hex' : ∃ j ≤ n, δ j ≠ 0 := ⟨j, hj, fun h0 ↦ hjne (by simp [h0])⟩
    rcases (hδ.2 n).2 hex' with h0 | hstep
    · exact .inl (by simp [h0])
    · right
      rw [lastNonzero_conj, hstep, map_mul, ← Complex.exp_conj]
      congr 2
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
      ring

/-- The conjugate-digit Lévy dragon series set
$X^R = \left\{ \sum_{n = 0}^\infty \overline{\delta_n} (1 + i)^{-(n + 1)} :
\delta \in W_{-\pi / 2} \right\}$ (the $0$-indexed counterpart of
$\sum_{n = 1}^\infty \overline{\delta_n} (1 + i)^{-n}$ over $W$). -/
noncomputable def levyDragonConjSeriesSet : Set ℂ :=
  { z : ℂ | ∃ δ ∈ generalizedRevolvingSeqs (-Real.pi / 2),
      z = ∑' n : ℕ, starRingEnd ℂ (δ n) * ((1 + Complex.I)⁻¹) ^ (n + 1) }

/-- Definitional unfolding of `Papers.arxiv_2208_08505.levyDragonConjSeriesSet`. -/
lemma levyDragonConjSeriesSet_def :
    levyDragonConjSeriesSet =
      { z : ℂ | ∃ δ ∈ generalizedRevolvingSeqs (-Real.pi / 2),
          z = ∑' n : ℕ, starRingEnd ℂ (δ n) * ((1 + Complex.I)⁻¹) ^ (n + 1) } :=
  levyDragonConjSeriesSet.eq_1

/-- Membership characterization for `Papers.arxiv_2208_08505.levyDragonConjSeriesSet`. -/
@[simp, grind =]
theorem mem_levyDragonConjSeriesSet_iff {z : ℂ} :
    z ∈ levyDragonConjSeriesSet ↔
      ∃ δ ∈ generalizedRevolvingSeqs (-Real.pi / 2),
        z = ∑' n : ℕ, starRingEnd ℂ (δ n) * ((1 + Complex.I)⁻¹) ^ (n + 1) := by
  rw [levyDragonConjSeriesSet_def]; rfl

/-- The conjugate-digit series set `Papers.arxiv_2208_08505.levyDragonConjSeriesSet` ($X^R$)
coincides with `kawamuraAllenSeriesSet paperFoldingAlpha (Real.pi / 2)`
($X_{(1 - i) / 2, \pi / 2}$). -/
theorem levyDragonConjSeriesSet_eq :
    levyDragonConjSeriesSet = kawamuraAllenSeriesSet paperFoldingAlpha (Real.pi / 2) := by
  ext z
  simp only [mem_levyDragonConjSeriesSet_iff, mem_kawamuraAllenSeriesSet_iff,
    mem_generalizedRevolvingSeqs_iff, inv_one_add_I, kawamuraAllenSeries_apply]
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    refine ⟨fun n ↦ starRingEnd ℂ (δ n), ?_, rfl⟩
    have hneg : -(-Real.pi / 2) = Real.pi / 2 := by ring
    exact hneg ▸ isGeneralizedRevolvingSeq_conj hδ
  · rintro ⟨δ, hδ, rfl⟩
    refine ⟨fun n ↦ starRingEnd ℂ (δ n), ?_, ?_⟩
    · have hneg : -(Real.pi / 2) = -Real.pi / 2 := by ring
      exact hneg ▸ isGeneralizedRevolvingSeq_conj hδ
    · simp

/-- The conjugate-digit series set `Papers.arxiv_2208_08505.levyDragonConjSeriesSet` ($X^R$) is
the union of four rotated copies of the Lévy dragon attractor. -/
theorem levyDragonConjSeriesSet_eq_four_copies :
    levyDragonConjSeriesSet =
      ⋃ l ∈ Finset.range 4,
        (fun z ↦ (Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) ^ l * z) ''
          (kawamuraAllenAttractor norm_paperFoldingAlpha_lt_one (Real.pi / 2) : Set ℂ) := by
  rw [levyDragonConjSeriesSet_eq, levyDragon_eq_four_copies]

/-- Negative witness: `0` is not a revolving angle. -/
theorem not_isRevolvingAngle_zero : ¬ IsRevolvingAngle 0 := by
  simp

/-- Non-degenerate positive witness for the Mizutani–Ito Tetradragon: `0` and
`Papers.arxiv_2208_08505.paperFoldingAlpha` belong to the paper-folding dragon attractor and
`-Complex.I * paperFoldingAlpha` belongs to the Tetradragon series set
$X_{(1 - i) / 2, -\pi / 2}$. -/
theorem tetradragon_witness :
    (0 : ℂ) ∈
        (kawamuraAllenAttractor norm_paperFoldingAlpha_lt_one (-Real.pi / 2) : Set ℂ) ∧
      paperFoldingAlpha ∈
        (kawamuraAllenAttractor norm_paperFoldingAlpha_lt_one (-Real.pi / 2) : Set ℂ) ∧
      (-Complex.I * paperFoldingAlpha) ∈
        kawamuraAllenSeriesSet paperFoldingAlpha (-Real.pi / 2) := by
  have hzero :
      (0 : ℂ) ∈
        (kawamuraAllenAttractor norm_paperFoldingAlpha_lt_one (-Real.pi / 2) : Set ℂ) := by
    rw [kawamuraAllenAttractor_def, revolvingAttractor_eq_series_set]
    exact ⟨fun _ ↦ 0, by simp⟩
  have halpha :
      paperFoldingAlpha ∈
        (kawamuraAllenAttractor norm_paperFoldingAlpha_lt_one (-Real.pi / 2) : Set ℂ) := by
    rw [kawamuraAllenAttractor_def, revolvingAttractor_eq_series_set]
    refine ⟨fun n ↦ if n = 0 then 1 else 0, ?_⟩
    have hterm :
        (fun n : ℕ ↦
          paperFoldingAlpha ^ n * ![0, paperFoldingAlpha] (if n = 0 then (1 : Fin 2) else 0) *
            Complex.exp (∑ j ∈ Finset.range n,
              (twoAngleSet (-Real.pi / 2) (if j = 0 then (1 : Fin 2) else 0) : ℂ) *
                Complex.I)) =
          fun n : ℕ ↦ if n = 0 then paperFoldingAlpha else 0 := by
      ext n
      cases n <;> simp
    rw [hterm, tsum_ite_eq]
  have hrot :
      (-Complex.I * paperFoldingAlpha) ∈
        kawamuraAllenSeriesSet paperFoldingAlpha (-Real.pi / 2) := by
    rw [tetradragon_eq_four_paperFoldingDragons]
    refine Set.mem_iUnion₂.mpr ⟨1, by decide, paperFoldingAlpha, halpha, ?_⟩
    rw [pow_one, exp_neg_pi_div_two_mul_I]
  exact ⟨hzero, halpha, hrot⟩

end TetradragonAndLevy

section HeighwayAndTwindragon

/-- The $0$-indexed generalized revolving power series $\sum_{n = 0}^\infty \delta_n \alpha^n$. -/
noncomputable def heighwayTypeSeries (α : ℂ) (δ : ℕ → ℂ) : ℂ :=
  ∑' n : ℕ, δ n * α ^ n

/-- Definitional unfolding of `Papers.arxiv_2208_08505.heighwayTypeSeries`. -/
lemma heighwayTypeSeries_def (α : ℂ) :
    heighwayTypeSeries α = fun δ ↦ ∑' n : ℕ, δ n * α ^ n := by
  ext δ; exact heighwayTypeSeries.eq_1 α δ

/-- Pointwise evaluation of `Papers.arxiv_2208_08505.heighwayTypeSeries`. -/
@[simp, grind =]
lemma heighwayTypeSeries_apply (α : ℂ) (δ : ℕ → ℂ) :
    heighwayTypeSeries α δ = ∑' n : ℕ, δ n * α ^ n :=
  heighwayTypeSeries.eq_1 α δ

/-- When `‖α‖ < 1` and `δ` is a generalized revolving sequence, the series defining
`Papers.arxiv_2208_08505.heighwayTypeSeries α δ` is summable. -/
theorem summable_heighwayTypeSeries {α : ℂ} (hα : ‖α‖ < 1) {θ : ℝ} {δ : ℕ → ℂ}
    (hδ : IsGeneralizedRevolvingSeq θ δ) :
    Summable (fun n : ℕ ↦ δ n * α ^ n) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg α) hα) fun n ↦ ?_
  have hδn : ‖δ n‖ ≤ 1 := norm_le_one_of_mem_deltaThetaSet (hδ.mem_deltaThetaSet n)
  rw [norm_mul, norm_pow]
  simpa using mul_le_mul_of_nonneg_right hδn (pow_nonneg (norm_nonneg α) n)

/-- The set of values of `Papers.arxiv_2208_08505.heighwayTypeSeries α` over all generalized
revolving sequences in $W_\theta$. -/
noncomputable def heighwayTypeSeriesSet (α : ℂ) (θ : ℝ) : Set ℂ :=
  { z : ℂ | ∃ δ ∈ generalizedRevolvingSeqs θ, z = heighwayTypeSeries α δ }

/-- Definitional unfolding of `Papers.arxiv_2208_08505.heighwayTypeSeriesSet`. -/
lemma heighwayTypeSeriesSet_def (α : ℂ) (θ : ℝ) :
    heighwayTypeSeriesSet α θ =
      { z : ℂ | ∃ δ ∈ generalizedRevolvingSeqs θ, z = heighwayTypeSeries α δ } :=
  heighwayTypeSeriesSet.eq_1 α θ

/-- Membership characterization for `Papers.arxiv_2208_08505.heighwayTypeSeriesSet`. -/
@[simp, grind =]
theorem mem_heighwayTypeSeriesSet_iff {α : ℂ} {θ : ℝ} {z : ℂ} :
    z ∈ heighwayTypeSeriesSet α θ ↔
      ∃ δ ∈ generalizedRevolvingSeqs θ, z = heighwayTypeSeries α δ := by
  rw [heighwayTypeSeriesSet_def]; rfl

/-- The Heighway-type two-branch IFS on $\mathbb{C}$:
$\phi_0(z) = \alpha z$ and $\phi_1(z) = (\alpha e^{i \theta}) z + 1$. -/
noncomputable def heighwayTypeIFS (α : ℂ) (θ : ℝ) : Fin 2 → ℂ → ℂ :=
  revolvingBranchIFS α (twoAngleSet θ) ![0, 1]

/-- Definitional unfolding of `Papers.arxiv_2208_08505.heighwayTypeIFS`. -/
lemma heighwayTypeIFS_def (α : ℂ) (θ : ℝ) :
    heighwayTypeIFS α θ = revolvingBranchIFS α (twoAngleSet θ) ![0, 1] :=
  heighwayTypeIFS.eq_1 α θ

/-- Zeroth branch of `Papers.arxiv_2208_08505.heighwayTypeIFS`: $\phi_0(z) = \alpha z$. -/
@[simp, grind =]
theorem heighwayTypeIFS_zero (α : ℂ) (θ : ℝ) (z : ℂ) :
    heighwayTypeIFS α θ 0 z = α * z := by
  rw [heighwayTypeIFS_def, revolvingBranchIFS_zero α (twoAngleSet_zero θ)]
  simp

/-- First branch of `Papers.arxiv_2208_08505.heighwayTypeIFS`:
$\phi_1(z) = (\alpha e^{i \theta}) z + 1$. -/
@[simp, grind =]
theorem heighwayTypeIFS_one (α : ℂ) (θ : ℝ) (z : ℂ) :
    heighwayTypeIFS α θ 1 z = α * Complex.exp ((θ : ℂ) * Complex.I) * z + 1 := by
  rw [heighwayTypeIFS_def, revolvingBranchIFS_apply, twoAngleSet_one]
  rfl

/-- The Heighway-type self-similar attractor $H_{\alpha, \theta}$ generated by
`Papers.arxiv_2208_08505.heighwayTypeIFS α θ` when `‖α‖ < 1`. -/
noncomputable def heighwayTypeAttractor {α : ℂ} (hα : ‖α‖ < 1) (θ : ℝ) :
    TopologicalSpace.NonemptyCompacts ℂ :=
  revolvingAttractor hα (twoAngleSet θ) ![0, 1]

/-- Definitional unfolding of `Papers.arxiv_2208_08505.heighwayTypeAttractor`. -/
lemma heighwayTypeAttractor_def {α : ℂ} (hα : ‖α‖ < 1) (θ : ℝ) :
    heighwayTypeAttractor hα θ = revolvingAttractor hα (twoAngleSet θ) ![0, 1] :=
  heighwayTypeAttractor.eq_1 hα θ

/-- For a revolving angle `θ`, the $\Delta$-revolving power series set for `S = {0, θ}` and
`c = ![0, 1]` equals `Papers.arxiv_2208_08505.heighwayTypeSeriesSet α θ`. -/
theorem revolvingPowerSeriesSet_heighwayType_eq (α : ℂ) {θ : ℝ} (hθ : IsRevolvingAngle θ) :
    revolvingPowerSeriesSet α (twoAngleSet θ) ![0, 1] = heighwayTypeSeriesSet α θ := by
  ext z
  simp only [mem_revolvingPowerSeriesSet_iff, mem_deltaRevolvingSeqs_iff,
    mem_heighwayTypeSeriesSet_iff, mem_generalizedRevolvingSeqs_iff]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨hδ, hprod⟩ := isGeneralizedRevolvingSeq_twoAngleDeltaSeq hθ hγ
    refine ⟨twoAngleDeltaSeq γ, hδ, ?_⟩
    rw [revolvingPowerSeries_apply, heighwayTypeSeries_apply]
    refine tsum_congr fun n ↦ ?_
    have hmul := hprod ![0, 1] rfl n
    dsimp at hmul
    rw [mul_assoc, hmul, one_mul, mul_comm]
  · rintro ⟨δ, hδ, rfl⟩
    obtain ⟨γ, hγ, hprod⟩ := exists_deltaRevolvingSeq_of_generalizedRevolvingSeq hθ hδ
    refine ⟨γ, (mem_deltaRevolvingSeqs_iff).mp hγ, ?_⟩
    rw [revolvingPowerSeries_apply, heighwayTypeSeries_apply]
    refine tsum_congr fun n ↦ ?_
    have hmul := hprod ![0, 1] rfl n
    dsimp at hmul
    rw [mul_assoc, hmul, one_mul, mul_comm]

/-- For a revolving angle `θ` and `‖α‖ < 1`,
`Papers.arxiv_2208_08505.heighwayTypeSeriesSet α θ` is the union of `revolvingOrder θ` rotated
copies of the attractor $H_{\alpha, \theta}$. -/
theorem heighwayTypeSeriesSet_eq_iUnion_attractor {θ : ℝ} (hθ : IsRevolvingAngle θ)
    {α : ℂ} (hα : ‖α‖ < 1) :
    heighwayTypeSeriesSet α θ =
      ⋃ l ∈ Finset.range (revolvingOrder θ),
        (fun z ↦ (Complex.exp ((θ : ℂ) * Complex.I)) ^ l * z) ''
          (heighwayTypeAttractor hα θ : Set ℂ) := by
  rw [← revolvingPowerSeriesSet_heighwayType_eq α hθ,
    revolvingPowerSeriesSet_eq_iUnion_revolvingAttractor (isGeneratorSet_twoAngleSet hθ) hα ![0, 1],
    revolvingGroup_twoAngleSet_eq hθ, heighwayTypeAttractor_def]
  ext z
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨_, ⟨l, hl, rfl⟩, hz⟩ ↦ ⟨l, hl, hz⟩,
    fun ⟨l, hl, hz⟩ ↦ ⟨_, ⟨l, hl, rfl⟩, hz⟩⟩

/-- Scaling conjugacy between `Papers.arxiv_2208_08505.kawamuraAllenIFS` and
`Papers.arxiv_2208_08505.heighwayTypeIFS`: $\psi_k(z) = \alpha \phi_k(z / \alpha)$ for
`α ≠ 0`. -/
theorem kawamuraAllenIFS_eq_mul_heighwayTypeIFS_div {α : ℂ} (hα0 : α ≠ 0) (θ : ℝ)
    (k : Fin 2) (z : ℂ) :
    kawamuraAllenIFS α θ k z = α * heighwayTypeIFS α θ k (z / α) := by
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, kawamuraAllenIFS_zero, heighwayTypeIFS_zero]
    rw [mul_div_cancel₀ z hα0]
  · simp only [Fin.mk_one, Fin.isValue, kawamuraAllenIFS_one, heighwayTypeIFS_one]
    rw [mul_add, mul_one]
    congr 1
    calc α * Complex.exp ((θ : ℂ) * Complex.I) * z
        = α * Complex.exp ((θ : ℂ) * Complex.I) * (α * (z / α)) := by rw [mul_div_cancel₀ z hα0]
      _ = α * (α * Complex.exp ((θ : ℂ) * Complex.I) * (z / α)) := by ring

/-- The Kawamura–Allen attractor equals the $\alpha$-scaled image of the Heighway-type attractor:
$M_{\alpha, \theta} = \alpha \cdot H_{\alpha, \theta}$. -/
theorem kawamuraAllenAttractor_eq_smul_heighwayTypeAttractor {α : ℂ} (hα : ‖α‖ < 1) (θ : ℝ) :
    (kawamuraAllenAttractor hα θ : Set ℂ) =
      (fun z ↦ α * z) '' (heighwayTypeAttractor hα θ : Set ℂ) := by
  rw [kawamuraAllenAttractor_def, heighwayTypeAttractor_def,
    revolvingAttractor_eq_series_set, revolvingAttractor_eq_series_set]
  have hconst : ∀ k : Fin 2, (![0, α] k : ℂ) = α * ![0, 1] k := fun k ↦ by
    fin_cases k <;> simp
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨∑' n : ℕ, α ^ n * ![0, 1] (x n) *
        Complex.exp (∑ j ∈ Finset.range n, (twoAngleSet θ (x j) : ℂ) * Complex.I),
      ⟨x, rfl⟩, ?_⟩
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [hconst (x n)]
    ring
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨x, ?_⟩
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [hconst (x n)]
    ring

/-- For `‖α‖ < 1` and `α ≠ 0`, $H_{\alpha, \theta} = M_{\alpha, \theta} / \alpha$. -/
theorem heighwayTypeAttractor_eq_div_kawamuraAllenAttractor {α : ℂ} (hα : ‖α‖ < 1)
    (hα0 : α ≠ 0) (θ : ℝ) :
    (heighwayTypeAttractor hα θ : Set ℂ) =
      (fun z ↦ z / α) '' (kawamuraAllenAttractor hα θ : Set ℂ) := by
  rw [kawamuraAllenAttractor_eq_smul_heighwayTypeAttractor hα θ, Set.image_image]
  have hid : (fun z : ℂ ↦ (α * z) / α) = id := by
    ext z
    exact mul_div_cancel_left₀ z hα0
  rw [hid, Set.image_id]

/-- The contraction parameter $\alpha = (1 + i) / 2$ for the Heighway dragon and Twindragon. -/
noncomputable def heighwayAlpha : ℂ :=
  (1 + Complex.I) / 2

/-- Definitional unfolding of `Papers.arxiv_2208_08505.heighwayAlpha`. -/
lemma heighwayAlpha_def : heighwayAlpha = (1 + Complex.I) / 2 :=
  heighwayAlpha.eq_1

/-- The squared complex norm of `Papers.arxiv_2208_08505.heighwayAlpha` equals `1 / 2`. -/
theorem norm_heighwayAlpha_sq : ‖heighwayAlpha‖ ^ 2 = 1 / 2 := by
  rw [Complex.sq_norm, heighwayAlpha_def, map_div₀, Complex.normSq_apply, Complex.normSq_apply]
  norm_num

/-- `Papers.arxiv_2208_08505.heighwayAlpha` has complex norm strictly less than `1`. -/
theorem norm_heighwayAlpha_lt_one : ‖heighwayAlpha‖ < 1 := by
  nlinarith [norm_nonneg heighwayAlpha, norm_heighwayAlpha_sq]

/-- `π` is a revolving angle. -/
theorem isRevolvingAngle_pi : IsRevolvingAngle Real.pi := by
  rw [isRevolvingAngle_iff]
  refine ⟨⟨by linarith [Real.pi_pos], le_rfl⟩, Real.pi_ne_zero,
    1, 2, by decide, by decide, by decide, ?_⟩
  rw [abs_of_pos Real.pi_pos]
  push_cast
  ring

/-- `π` has `revolvingOrder` equal to `2`. -/
theorem revolvingOrder_pi : revolvingOrder Real.pi = 2 := by
  refine revolvingOrder_eq_of_coprime (q := 1) (p := 2) (by decide) (by decide) ?_
  push_cast
  ring

/-- Heighway dragon theorem: for $\alpha = (1 + i) / 2$ and $\theta = \pi / 2$,
`Papers.arxiv_2208_08505.heighwayTypeSeriesSet` is the union of four rotated copies of the
Heighway dragon attractor. -/
theorem heighwayDragon_eq_four_copies :
    heighwayTypeSeriesSet heighwayAlpha (Real.pi / 2) =
      ⋃ l ∈ Finset.range 4,
        (fun z ↦ (Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) ^ l * z) ''
          (heighwayTypeAttractor norm_heighwayAlpha_lt_one (Real.pi / 2) : Set ℂ) := by
  rw [← revolvingOrder_pi_div_two]
  exact heighwayTypeSeriesSet_eq_iUnion_attractor isRevolvingAngle_pi_div_two
    norm_heighwayAlpha_lt_one

/-- Twindragon theorem: for $\alpha = (1 + i) / 2$ and $\theta = \pi$,
`Papers.arxiv_2208_08505.heighwayTypeSeriesSet` is the union of two rotated copies of the
Twindragon attractor. -/
theorem twindragon_eq_two_copies :
    heighwayTypeSeriesSet heighwayAlpha Real.pi =
      ⋃ l ∈ Finset.range 2,
        (fun z ↦ (Complex.exp ((Real.pi : ℂ) * Complex.I)) ^ l * z) ''
          (heighwayTypeAttractor norm_heighwayAlpha_lt_one Real.pi : Set ℂ) := by
  rw [← revolvingOrder_pi]
  exact heighwayTypeSeriesSet_eq_iUnion_attractor isRevolvingAngle_pi norm_heighwayAlpha_lt_one

end HeighwayAndTwindragon

end Papers.arxiv_2208_08505
