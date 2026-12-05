module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Zhang, Giuseppe Mussardo, "Hidden
   Bethe states in a partially integrable model", arXiv:2205.03425 (v1),
   https://arxiv.org/abs/2205.03425v1, DOI: https://doi.org/10.1103/PhysRevB.106.134420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03425.ManyBodyScars
public import Papers.arxiv_2205_03425.YangBaxter
public import Papers.arxiv_2205_03425.NestedBetheAnsatz
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verified Source Discrepancy Counterexamples (`arXiv:2205.03425v1`)

Formalization of verified counterexamples, sharpness checks, consistency identities, and joint
non-vacuity for `AFMXXZPRB2nd.tex` (`arXiv:2205.03425v1`) under
standard Lean axioms:

1. **Boundary wrap sign (`\eqref{eq:apbc}`, line 156) and translation signs (line 211)**:
   `apbc_eq_refuted`, `apbc_eq_refuted_of_even`, `translation_scarBasisKet_even_L_refuted`, and
   `standingAssumptions_nonvacuous`.
2. **Thermodynamic excitation gap coefficient ($2/\pi$ vs $1/\pi$, line 364)**:
   `claimed_thermo_gap_negative_at_half`, `actual_thermo_gap_pos_at_half`, and
   `tendsto_freeSectorGap_ne_claimed_two_div_pi`.
3. **Mixed-color YBE $\Delta \to \infty$ claim (line 446) and singular unreduced branches
   (lines 461–463)**: `mixedYBE_large_delta_refuted` and `unreduced_additional_branches_singular`.
4. **Appendix D monodromy inversion (lines 691–694) and rectangular $[l^s]$ stage count
   (lines 707–712)**: `monodromyPaper_ne_monodromyTransfer_example` and `rectStageCount_lt_s`.
5. **Appendix C $Q \neq 1$ sharpness (lines 625–667) and sector-wave/Yang matching witnesses**:
   `appC_leftReg_matching_ne_twoBodyBoundaryCond`,
   `isSectorAntisymmetric_betheSectorWave_witness`, `betheSectorWave_boundary_matching_witness`,
   and `yangMatchingEq_witness`.
6. **Isotropic rapidity–momentum round-trip consistency (line 429 vs Appendix D)**:
   `isotropicRapidity_liebWuMomentum`, `isotropicRapidity_cayley`, `cayley_isotropicRapidity`,
   and `liebWuMomentum_injective`.

## Source correspondence

- Source: `AFMXXZPRB2nd.tex` (`arXiv:2205.03425v1`).
- Section III.A (`\eqref{eq:apbc}` line 156, line 211), Section III.C (line 364),
  Section IV (lines 429, 446, 461–463), Appendix C (lines 625–667),
  Appendix D (lines 691–694, 707–712).
-/

public section

namespace Papers.arxiv_2205_03425

open Filter Topology

private lemma smul_ne_smul_of_ne_zero {L N : ℕ} {v : SpinChainSpace L N} (hv : v ≠ 0)
    {a b : ℂ} (hab : a ≠ b) : a • v ≠ b • v := by
  intro h
  have hsub : (a - b) • v = 0 := by rw [sub_smul, h, sub_self]
  exact hab (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv))

private lemma concrete_regularMixedDenoms (Δ : ℝ) :
    RegularMixedDenoms (Δ : ℂ) Complex.I (-1)
      ((3 : ℂ) / 5 + ((4 : ℂ) / 5) * Complex.I) := by
  rw [RegularMixedDenoms_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · have := congrArg Complex.re h; simp at this
  · have := congrArg Complex.im h; norm_num at this
  · have := congrArg Complex.re h; norm_num at this
  · have := congrArg Complex.re h; simp at this
  · have := congrArg Complex.im h; norm_num at this
  · have := congrArg Complex.re h; norm_num at this

/-! ### 1. Boundary wrap sign (`\eqref{eq:apbc}`) and even-length translation signs -/

/-- Canonical color embedding of $(4 - 2) + 1 = 3$ species into $N = 4$ colors. -/
def errataColors424 : Fin ((4 - 2) + 1) ↪ Fin 4 :=
  (Fin.castLEOrderEmb (by decide : (4 - 2) + 1 ≤ 4)).toEmbedding

@[simp]
theorem errataColors424_apply (k : Fin ((4 - 2) + 1)) :
    errataColors424 k = Fin.castLE (by decide : (4 - 2) + 1 ≤ 4) k := by rfl

/-- Ordered two-particle site configuration $a < b$ on a length-$4$ chain. -/
def pairSiteConfig4 (a b : Fin 4) (hab : a < b) : SiteConfig 4 2 :=
  OrderEmbedding.ofStrictMono ![a, b] (by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)

@[simp]
theorem pairSiteConfig4_zero (a b : Fin 4) (hab : a < b) :
    pairSiteConfig4 a b hab 0 = a := by rfl

@[simp]
theorem pairSiteConfig4_one (a b : Fin 4) (hab : a < b) :
    pairSiteConfig4 a b hab 1 = b := by rfl

/-- Joint non-vacuity: the paper's standing assumptions (`Even L`, `2 ≤ L`, `1 ≤ n ≤ L`,
`N ≥ L - n + 1`, $i_1 > 1$, regular unit-circle rapidities across $\Delta \in \mathbb{R}$, and a
logarithmic rectangular Lieb–Wu solution) are simultaneously inhabited. -/
theorem standingAssumptions_nonvacuous :
    Even 4 ∧ 2 ≤ 4 ∧ 1 ≤ 2 ∧ 2 ≤ 4 ∧ (4 - 2) + 1 ≤ 4 ∧
      (let I := pairSiteConfig4 1 3 (by decide)
       0 < (I 0 : ℕ) ∧ (⟨4 - 1, by decide⟩ : Fin 4) ∈ Set.range I ∧
         (0 : Fin 4) ∉ Set.range I ∧ scarBasisKet errataColors424 I ≠ 0) ∧
      (∀ Δ : ℝ, RegularMixedDenoms (Δ : ℂ) Complex.I (-1)
        ((3 : ℂ) / 5 + ((4 : ℂ) / 5) * Complex.I)) ∧
      (∃ (lam0 : Fin (2 * 1) → ℝ)
        (roots : ∀ r : Fin (2 - 1), Fin (rectStageRank 2 1 r) → ℝ)
        (J0 : Fin (2 * 1) → ℝ) (Jr : ∀ r : Fin (2 - 1), Fin (rectStageRank 2 1 r) → ℝ),
        IsRectLogLiebWuSolution 2 1 lam0 roots J0 Jr) := by
  refine ⟨⟨2, rfl⟩, by decide, by decide, by decide, by decide, ?_,
    concrete_regularMixedDenoms, exists_rectLogLiebWuSolution_one_two⟩
  refine ⟨by simp, ⟨1, rfl⟩, ?_, scarBasisKet_ne_zero errataColors424 _⟩
  rintro ⟨a, ha⟩; fin_cases a <;> simp at ha

private lemma wrapRight_pair13
    (hmem : (⟨4 - 1, by decide⟩ : Fin 4) ∈ Set.range (pairSiteConfig4 1 3 (by decide)))
    (hnot : (0 : Fin 4) ∉ Set.range (pairSiteConfig4 1 3 (by decide))) :
    wrapRightConfig (pairSiteConfig4 1 3 (by decide)) hmem hnot =
      pairSiteConfig4 0 1 (by decide) := by
  let I24 := pairSiteConfig4 1 3 (by decide)
  have hbond : bondSwapConfig (⟨4 - 1, by decide⟩ : Fin 4) I24 =
      pairSiteConfig4 0 1 (by decide) := by
    rw [siteConfig_eq_iff_image_eq]; ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, ← Set.mem_range,
      mem_range_bondSwapConfig_iff]
    simp only [Set.mem_range, Fin.exists_fin_two, I24, pairSiteConfig4_zero, pairSiteConfig4_one]
    fin_cases x <;> decide
  have h1 := transpositionOp_scarBasisKet (L := 4) (N := 4) (n := 2) (by decide)
    errataColors424 I24 ⟨4 - 1, by decide⟩
  have h2 := transpositionOp_scarBasisKet_wrapRight errataColors424 I24 hmem hnot
  have h3not : ((⟨4 - 1, by decide⟩ : Fin 4) + 1) ∉ Set.range I24 := by
    rw [fin_last_add_one_eq_zero 4]; exact hnot
  have hnlt : ¬ (((⟨4 - 1, by decide⟩ : Fin 4) : ℕ) + 1 < 4) := by decide
  rw [ite_eq_left_iff.mpr (fun hm ↦ absurd hmem hm),
    ite_eq_right_iff.mpr (fun hm ↦ absurd hm h3not),
    ite_eq_right_iff.mpr (fun hm ↦ absurd hm hnlt)] at h1
  have hsc : scarBasisKet errataColors424 (wrapRightConfig I24 hmem hnot) =
      scarBasisKet errataColors424 (bondSwapConfig ⟨4 - 1, by decide⟩ I24) := by
    simpa [show (-1 : ℂ) ^ 2 = 1 by norm_num] using h2.symm.trans h1
  exact ((linearIndependent_scarBasisKet errataColors424).injective hsc).trans hbond

private lemma translate_pairSiteConfig4 {a b c d : Fin 4} (hab : a < b) (hcd : c < d)
    (hiff : ∀ x : Fin 4, (a = x - 1 ∨ b = x - 1) ↔ (c = x ∨ d = x)) :
    translateSiteConfig (pairSiteConfig4 a b hab) = pairSiteConfig4 c d hcd := by
  rw [siteConfig_eq_iff_image_eq]; ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, ← Set.mem_range,
    mem_range_translateSiteConfig_iff]
  simp only [Set.mem_range, Fin.exists_fin_two, pairSiteConfig4_zero, pairSiteConfig4_one]
  exact hiff x

/-- Refutation of `\eqref{eq:apbc}` (line 156) for arbitrary even-length chains with even
particle count: $P_{L,1} |i_1, \dots, i_{n-1}, L\rangle = +|1, i_1, \dots, i_{n-1}\rangle$
whereas `\eqref{eq:P}` together with `\eqref{eq:apbc}` predicts $(-1)^{L+1} = -1$. -/
theorem apbc_eq_refuted_of_even {L N n : ℕ} [NeZero L] (hL : Even L) (hn : Even n)
    (colors : Fin ((L - n) + 1) ↪ Fin N) (I : SiteConfig L n)
    (hmem : (⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ : Fin L) ∈ Set.range I)
    (hnot : (0 : Fin L) ∉ Set.range I) :
    transpositionOp L N ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ (scarBasisKet colors I) =
        (1 : ℂ) • scarBasisKet colors (wrapRightConfig I hmem hnot) ∧
      transpositionOp L N ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ (scarBasisKet colors I) ≠
        -((-1 : ℂ) ^ L) • scarBasisKet colors (wrapRightConfig I hmem hnot) := by
  have hwrap := transpositionOp_scarBasisKet_wrapRight colors I hmem hnot
  rw [hn.neg_one_pow] at hwrap
  refine ⟨hwrap, ?_⟩
  rw [hwrap, hL.neg_one_pow]
  exact smul_ne_smul_of_ne_zero (scarBasisKet_ne_zero colors _) (by norm_num)

/-- Concrete counterexample to `\eqref{eq:apbc}` (line 156) at $L = 4, n = 2, N = 4$:
on $|2, 4\rangle$ (which satisfies $i_1 = 2 > 1$), $P_{4,1} |2, 4\rangle = |1, 2\rangle$ while
`\eqref{eq:P}` and `\eqref{eq:apbc}` require ghost phase $(-1)^{2-1} = -1 \ne (-1)^4 = 1$. -/
theorem apbc_eq_refuted :
    let colors := errataColors424
    let I_wrap := pairSiteConfig4 1 3 (by decide)
    let I12 := pairSiteConfig4 0 1 (by decide)
    0 < (I_wrap 0 : ℕ) ∧
      transpositionOp 4 4 3 (scarBasisKet colors I_wrap) = (1 : ℂ) • scarBasisKet colors I12 ∧
      transpositionOp 4 4 3 (scarBasisKet colors I_wrap) ≠
        -((-1 : ℂ) ^ 4) • scarBasisKet colors I12 ∧
      (-1 : ℂ) ^ (2 - 1 : ℕ) ≠ (-1 : ℂ) ^ 4 := by
  dsimp only
  let I_wrap := pairSiteConfig4 1 3 (by decide)
  have hmem : (⟨4 - 1, by decide⟩ : Fin 4) ∈ Set.range I_wrap := ⟨1, rfl⟩
  have hnot : (0 : Fin 4) ∉ Set.range I_wrap := by
    rintro ⟨a, ha⟩; fin_cases a <;> simp [I_wrap] at ha
  have hgen := apbc_eq_refuted_of_even (L := 4) (N := 4) (n := 2) ⟨2, rfl⟩ ⟨1, rfl⟩
    errataColors424 I_wrap hmem hnot
  rw [wrapRight_pair13 hmem hnot] at hgen
  exact ⟨by simp, hgen.1, hgen.2, by norm_num⟩

/-- Refutation of the intermediate sign steps in line 211
($T^L |1, 2\rangle = T^2 |L-1, L\rangle = -T |1, L\rangle = |1, 2\rangle$) at
$L = 4, n = 2, N = 4$: $T |1, 2\rangle = (-1)^{L-1} |2, 3\rangle = -|2, 3\rangle$,
$T |3, 4\rangle = +|1, 4\rangle \ne -|1, 4\rangle$, and
$-T |1, 4\rangle = -|1, 2\rangle \ne |1, 2\rangle$, while $T^4 |1, 2\rangle = |1, 2\rangle$. -/
theorem translation_scarBasisKet_even_L_refuted :
    let colors := errataColors424
    let I12 := pairSiteConfig4 0 1 (by decide)
    let I34 := pairSiteConfig4 2 3 (by decide)
    let I14 := pairSiteConfig4 0 3 (by decide)
    translateSiteConfig I12 = pairSiteConfig4 1 2 (by decide) ∧
      translationOp 4 4 (scarBasisKet colors I12) =
        (-1 : ℂ) • scarBasisKet colors (translateSiteConfig I12) ∧
      translationOp 4 4 (scarBasisKet colors I12) ≠
        (1 : ℂ) • scarBasisKet colors (translateSiteConfig I12) ∧
      translationOp 4 4 (scarBasisKet colors I34) = (1 : ℂ) • scarBasisKet colors I14 ∧
      translationOp 4 4 (scarBasisKet colors I34) ≠ -scarBasisKet colors I14 ∧
      -translationOp 4 4 (scarBasisKet colors I14) ≠ scarBasisKet colors I12 ∧
      (translationOp 4 4 ^ 4) (scarBasisKet colors I12) = scarBasisKet colors I12 := by
  dsimp only
  let colors := errataColors424
  let I12 := pairSiteConfig4 0 1 (by decide)
  let I34 := pairSiteConfig4 2 3 (by decide)
  let I14 := pairSiteConfig4 0 3 (by decide)
  have hnot12 : (⟨4 - 1, by decide⟩ : Fin 4) ∉ Set.range I12 := by
    rintro ⟨a, ha⟩; fin_cases a <;> simp [I12] at ha
  have hmem34 : (⟨4 - 1, by decide⟩ : Fin 4) ∈ Set.range I34 := ⟨1, rfl⟩
  have hmem14 : (⟨4 - 1, by decide⟩ : Fin 4) ∈ Set.range I14 := ⟨1, rfl⟩
  have htr01 : translateSiteConfig I12 = pairSiteConfig4 1 2 (by decide) :=
    translate_pairSiteConfig4 (by decide) (by decide) (fun x ↦ by fin_cases x <;> decide)
  have htr23 : translateSiteConfig I34 = I14 :=
    translate_pairSiteConfig4 (by decide) (by decide) (fun x ↦ by fin_cases x <;> decide)
  have htr03 : translateSiteConfig I14 = I12 :=
    translate_pairSiteConfig4 (by decide) (by decide) (fun x ↦ by fin_cases x <;> decide)
  have hT12 : translationOp 4 4 (scarBasisKet colors I12) =
      (-1 : ℂ) • scarBasisKet colors (translateSiteConfig I12) := by
    have h := translationOp_scarBasisKet colors I12
    rw [ite_eq_right_iff.mpr (fun hm ↦ absurd hm hnot12)] at h
    rw [h, show (-1 : ℂ) ^ (4 - 1) = (-1 : ℂ) by norm_num]
  have hT34 : translationOp 4 4 (scarBasisKet colors I34) =
      (1 : ℂ) • scarBasisKet colors I14 := by
    have h := translationOp_scarBasisKet colors I34
    rw [ite_eq_left_iff.mpr (fun hm ↦ absurd hmem34 hm), htr23] at h
    rw [h, show (-1 : ℂ) ^ (4 - 1) * (-1 : ℂ) ^ (2 - 1) = (1 : ℂ) by norm_num]
  have hT14 : translationOp 4 4 (scarBasisKet colors I14) =
      (1 : ℂ) • scarBasisKet colors I12 := by
    have h := translationOp_scarBasisKet colors I14
    rw [ite_eq_left_iff.mpr (fun hm ↦ absurd hmem14 hm), htr03] at h
    rw [h, show (-1 : ℂ) ^ (4 - 1) * (-1 : ℂ) ^ (2 - 1) = (1 : ℂ) by norm_num]
  refine ⟨htr01, hT12, ?_, hT34, ?_, ?_, ?_⟩
  · rw [hT12]; exact smul_ne_smul_of_ne_zero (scarBasisKet_ne_zero colors _) (by norm_num)
  · rw [hT34, ← neg_one_smul ℂ]
    exact smul_ne_smul_of_ne_zero (scarBasisKet_ne_zero colors _) (by norm_num)
  · rw [hT14, one_smul, ← neg_one_smul ℂ]
    intro h
    exact smul_ne_smul_of_ne_zero (scarBasisKet_ne_zero colors I12) (by norm_num)
      (h.trans (one_smul ℂ _).symm)
  · rw [translationOp_pow_eq_one 4 4]; rfl

/-! ### 2. Thermodynamic excitation gap coefficient ($2/\pi$ vs $1/\pi$, line 364) -/

/-- At half filling $\rho = 1/2$, the paper's claimed $2/\pi$ thermodynamic gap factor (line 364)
is strictly negative ($1 - 4/\pi < 0$). -/
theorem claimed_thermo_gap_negative_at_half :
    2 * ((1 / 2 : ℝ) - (2 / Real.pi) * Real.sin (Real.pi * (1 / 2))) < 0 := by
  rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hdiv : 1 < 4 / Real.pi := (one_lt_div Real.pi_pos).mpr Real.pi_lt_four
  have hlin : 2 * ((1 / 2 : ℝ) - (2 / Real.pi) * 1) = 1 - 4 / Real.pi := by ring
  rw [hlin]; linarith

/-- At half filling $\rho = 1/2$, the true thermodynamic gap density $1 - 2/\pi$ is strictly
positive, and for every $m \ge 1$ with $L = 4m$ and $n = 2m$, the exact finite-chain sector gap
`freeSectorGap L n` is strictly positive while the paper's $2/\pi$ formula is strictly
negative. -/
theorem actual_thermo_gap_pos_at_half :
    0 < 2 * ((1 / 2 : ℝ) - (1 / Real.pi) * Real.sin (Real.pi * (1 / 2))) ∧
      ∀ m : ℕ, 1 ≤ m →
        let L := 4 * m
        let n := 2 * m
        0 < freeSectorGap L n ∧
          2 * (L : ℝ) * ((n : ℝ) / L - (2 / Real.pi) * Real.sin (Real.pi * (n : ℝ) / L)) < 0 := by
  refine ⟨?_, fun m hm ↦ ?_⟩
  · rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hdiv : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    have hlin : 2 * ((1 / 2 : ℝ) - (1 / Real.pi) * 1) = 1 - 2 / Real.pi := by ring
    rw [hlin]; linarith
  · dsimp only
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hev : Even (2 * m) := ⟨m, by omega⟩
    have hgap : freeSectorGap (4 * m) (2 * m) =
        2 * ∑ k ∈ Finset.Icc (-(m : ℤ) + 1) (m : ℤ),
          (1 - Real.cos (2 * Real.pi * (k : ℝ) / ((4 * m : ℕ) : ℝ))) := by
      rw [freeSectorGap_def, freeSectorMinEnergy_def, ite_eq_left_iff.mpr (fun h ↦ absurd hev h),
        show 2 * m / 2 = m by omega, freeSectorEnergyEven_def]; ring
    have hm_mem : (m : ℤ) ∈ Finset.Icc (-(m : ℤ) + 1) (m : ℤ) :=
      Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hnonneg : ∀ k ∈ Finset.Icc (-(m : ℤ) + 1) (m : ℤ),
        0 ≤ 1 - Real.cos (2 * Real.pi * (k : ℝ) / ((4 * m : ℕ) : ℝ)) := fun k _ ↦
      sub_nonneg.mpr (Real.cos_le_one _)
    have hterm_m :
        1 - Real.cos (2 * Real.pi * ((m : ℤ) : ℝ) / ((4 * m : ℕ) : ℝ)) = 1 := by
      push_cast
      rw [show 2 * Real.pi * (m : ℝ) / (4 * (m : ℝ)) = Real.pi / 2 by
        field_simp [hm_pos.ne']; ring, Real.cos_pi_div_two, sub_zero]
    have hsingle := Finset.single_le_sum
      (f := fun k : ℤ ↦ 1 - Real.cos (2 * Real.pi * (k : ℝ) / ((4 * m : ℕ) : ℝ)))
      hnonneg hm_mem
    refine ⟨by linarith, ?_⟩
    have hratio : ((2 * m : ℕ) : ℝ) / ((4 * m : ℕ) : ℝ) = 1 / 2 := by
      push_cast; field_simp [hm_pos.ne']; ring
    have harg : Real.pi * ((2 * m : ℕ) : ℝ) / ((4 * m : ℕ) : ℝ) = Real.pi / 2 := by
      push_cast; field_simp [hm_pos.ne']; ring
    rw [hratio, harg, Real.sin_pi_div_two]
    have hLpos : (0 : ℝ) < ((4 * m : ℕ) : ℝ) := by positivity
    have hcl := claimed_thermo_gap_negative_at_half
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two] at hcl
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith : (1 / 2 : ℝ) - (2 / Real.pi) * 1 < 0)

/-- Along half-filling sequences $n(L) = \lfloor L/2 \rfloor$, `freeSectorGap L (L / 2) / (2L)`
does not converge to the paper's $2/\pi$ formula. -/
theorem tendsto_freeSectorGap_ne_claimed_two_div_pi :
    Tendsto (fun L ↦ freeSectorGap L (L / 2) / (2 * (L : ℝ))) atTop
        (nhds ((1 / 2 : ℝ) - Real.sin (Real.pi * (1 / 2)) / Real.pi)) ∧
      ¬ Tendsto (fun L ↦ freeSectorGap L (L / 2) / (2 * (L : ℝ))) atTop
        (nhds ((1 / 2 : ℝ) - (2 / Real.pi) * Real.sin (Real.pi * (1 / 2)))) := by
  have hhalf : Tendsto (fun L : ℕ ↦ ((L / 2 : ℕ) : ℝ) / (L : ℝ)) atTop (nhds (1 / 2)) := by
    have hinv : Tendsto (fun L : ℕ ↦ (1 : ℝ) / (L : ℝ)) atTop (nhds 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    have hlo : Tendsto (fun L : ℕ ↦ (1 / 2 : ℝ) - (1 : ℝ) / (L : ℝ)) atTop (nhds (1 / 2)) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo (tendsto_const_nhds (x := (1 / 2 : ℝ)))
      (eventually_atTop.mpr ⟨1, fun L hL ↦ ?_⟩) (eventually_atTop.mpr ⟨1, fun L hL ↦ ?_⟩)
    · have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
      have hdiv : (L : ℝ) - 1 ≤ 2 * ((L / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : L - 1 ≤ 2 * (L / 2))
      rw [le_div_iff₀ hLpos, sub_mul, div_mul_cancel₀ _ hLpos.ne']; linarith
    · have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
      have hdiv : 2 * ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.mul_div_le L 2
      rw [div_le_iff₀ hLpos]; linarith
  have ht := tendsto_freeSectorGap_div (fun L ↦ L / 2) (1 / 2) hhalf
  exact ⟨ht, fun hbad ↦ thermodynamicGapLimit_ne_paper_two_div_pi (tendsto_nhds_unique ht hbad)⟩

/-! ### 3. Mixed-color YBE $\Delta \to \infty$ breakdown and singular branches -/

private lemma tendsto_sameColorPhase_atTop {u v : ℂ} (hu : u ≠ 0) :
    Tendsto (fun Δ : ℝ ↦ sameColorPhase (Δ : ℂ) u v) atTop (nhds (-v / u)) := by
  have hinv : Tendsto (fun Δ : ℝ ↦ ((Δ : ℂ))⁻¹) atTop (nhds 0) := by
    simpa [Function.comp_def, Complex.ofReal_inv] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have hnum : Tendsto (fun Δ : ℝ ↦ -((u * v + 1) * ((Δ : ℂ))⁻¹ + 2 * v)) atTop
      (nhds (-(2 * v))) := by
    simpa using (((tendsto_const_nhds (x := u * v + 1)).mul hinv).add
      (tendsto_const_nhds (x := 2 * v))).neg
  have hden : Tendsto (fun Δ : ℝ ↦ (u * v + 1) * ((Δ : ℂ))⁻¹ + 2 * u) atTop
      (nhds (2 * u)) := by
    simpa using ((tendsto_const_nhds (x := u * v + 1)).mul hinv).add
      (tendsto_const_nhds (x := 2 * u))
  have hdiv : Tendsto (fun Δ : ℝ ↦ -((u * v + 1) * ((Δ : ℂ))⁻¹ + 2 * v) /
      ((u * v + 1) * ((Δ : ℂ))⁻¹ + 2 * u)) atTop (nhds (-v / u)) := by
    have hlim : -(2 * v) / (2 * u) = -v / u := by field_simp [hu]
    exact hlim ▸ hnum.div hden (by simp [hu])
  refine hdiv.congr' (eventually_atTop.mpr ⟨1, fun Δ hΔ ↦ ?_⟩)
  have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  dsimp only
  rw [sameColorPhase_def]
  field_simp [hΔc]

private lemma mixedYBE1_cleared_of_regular {Δ μᵢ μⱼ μₖ : ℂ}
    (hreg : RegularMixedDenoms Δ μᵢ μⱼ μₖ) (h1 : mixedYBE1 Δ μᵢ μⱼ μₖ) :
    4 * Δ * (Δ + 1) * (μᵢ - 1) * (μᵢ - μⱼ) * (μᵢ - μₖ) * (μⱼ - μₖ) * (μₖ - 1) *
      (2 * Δ * μᵢ * μⱼ + μᵢ * μⱼ ^ 2 + μᵢ * μⱼ * μₖ - 2 * μᵢ * μⱼ + μᵢ + μⱼ) = 0 := by
  rw [RegularMixedDenoms_def] at hreg
  rcases hreg with ⟨hd_ij, hd_jk, hd_ik, he_ij, he_jk, he_ik⟩
  rw [mixedYBE1_def, sameColorPhase_def, sameColorPhase_def, sameColorPhase_def,
    distinctRefl_def, distinctRefl_def, distinctRefl_def,
    distinctTrans_def, distinctTrans_def] at h1
  set E_jk := μⱼ * μₖ + 1 + 2 * Δ * μⱼ
  set D_ik := μᵢ * μₖ - 2 * μᵢ + 1
  set E_ij := μᵢ * μⱼ + 1 + 2 * Δ * μᵢ
  set D_ij := μᵢ * μⱼ - 2 * μᵢ + 1
  set E_ik := μᵢ * μₖ + 1 + 2 * Δ * μᵢ
  set D_jk := μⱼ * μₖ - 2 * μⱼ + 1
  have hsub : (-(μⱼ * μₖ + 1 + 2 * Δ * μₖ) / E_jk * (-((μᵢ - 1) * (μₖ - 1)) / D_ik) *
      (-(μᵢ * μⱼ + 1 + 2 * Δ * μⱼ) / E_ij) -
    (-((μᵢ - 1) * (μⱼ - 1)) / D_ij * (-(μᵢ * μₖ + 1 + 2 * Δ * μₖ) / E_ik) *
        (-((μⱼ - 1) * (μₖ - 1)) / D_jk) +
      -(μᵢ - μⱼ) / D_ij * (-((μᵢ - 1) * (μₖ - 1)) / D_ik) * (-(μⱼ - μₖ) / D_jk))) *
    (E_jk * D_ik * E_ij * D_ij * E_ik * D_jk) = 0 := by rw [sub_eq_zero.mpr h1, zero_mul]
  have hpoly : (-(μⱼ * μₖ + 1 + 2 * Δ * μₖ) / E_jk * (-((μᵢ - 1) * (μₖ - 1)) / D_ik) *
      (-(μᵢ * μⱼ + 1 + 2 * Δ * μⱼ) / E_ij) -
    (-((μᵢ - 1) * (μⱼ - 1)) / D_ij * (-(μᵢ * μₖ + 1 + 2 * Δ * μₖ) / E_ik) *
        (-((μⱼ - 1) * (μₖ - 1)) / D_jk) +
      -(μᵢ - μⱼ) / D_ij * (-((μᵢ - 1) * (μₖ - 1)) / D_ik) * (-(μⱼ - μₖ) / D_jk))) *
    (E_jk * D_ik * E_ij * D_ij * E_ik * D_jk) =
    4 * Δ * (Δ + 1) * (μᵢ - 1) * (μᵢ - μⱼ) * (μᵢ - μₖ) * (μⱼ - μₖ) * (μₖ - 1) *
      (2 * Δ * μᵢ * μⱼ + μᵢ * μⱼ ^ 2 + μᵢ * μⱼ * μₖ - 2 * μᵢ * μⱼ + μᵢ + μⱼ) := by
    field_simp [he_jk, hd_ik, he_ij, hd_ij, he_ik, hd_jk]
    dsimp [E_jk, D_ik, E_ij, D_ij, E_ik, D_jk]; ring
  exact hpoly.symm.trans hsub

/-- Refutation of the $\Delta \to \infty$ claim for `\eqref{eq:YBE}` (line 446): at regular
unit-circle momenta $(\mu_i, \mu_j, \mu_k) = (i, -1, \frac{3}{5} + \frac{4}{5} i)$,
`RegularMixedDenoms (Δ : ℂ) μ_i μ_j μ_k` holds for all $\Delta \in \mathbb{R}$, both
`mixedYBE1` and `mixedYBE2` fail for every $\Delta \ne 0, -1$ (in particular all $\Delta \ge 1$),
their asymptotic limits $\Theta_{ab}(\infty) = -\mu_b / \mu_a$ fail, and neither residual tends to
$0$ as $\Delta \to \infty$. -/
theorem mixedYBE_large_delta_refuted :
    let μ_i : ℂ := Complex.I
    let μ_j : ℂ := -1
    let μ_k : ℂ := (3 : ℂ) / 5 + ((4 : ℂ) / 5) * Complex.I
    ‖μ_i‖ = 1 ∧ ‖μ_j‖ = 1 ∧ ‖μ_k‖ = 1 ∧
      (∀ Δ : ℝ, RegularMixedDenoms (Δ : ℂ) μ_i μ_j μ_k) ∧
      (∀ Δ : ℝ, Δ ≠ 0 → Δ ≠ -1 →
        ¬ mixedYBE1 (Δ : ℂ) μ_i μ_j μ_k ∧ ¬ mixedYBE2 (Δ : ℂ) μ_i μ_j μ_k) ∧
      ((-μ_k / μ_j) * distinctRefl μ_i μ_k * (-μ_j / μ_i) ≠
        distinctRefl μ_i μ_j * (-μ_k / μ_i) * distinctRefl μ_j μ_k +
          distinctTrans μ_i μ_j * distinctRefl μ_i μ_k * distinctTrans μ_j μ_k) ∧
      (distinctRefl μ_j μ_k * distinctTrans μ_i μ_k * (-μ_j / μ_i) ≠
        distinctTrans μ_i μ_j * (-μ_k / μ_i) * distinctRefl μ_j μ_k +
          distinctRefl μ_i μ_j * distinctRefl μ_i μ_k * distinctTrans μ_j μ_k) ∧
      ¬ Tendsto (fun Δ : ℝ ↦
        sameColorPhase (Δ : ℂ) μ_j μ_k * distinctRefl μ_i μ_k *
            sameColorPhase (Δ : ℂ) μ_i μ_j -
          (distinctRefl μ_i μ_j * sameColorPhase (Δ : ℂ) μ_i μ_k * distinctRefl μ_j μ_k +
            distinctTrans μ_i μ_j * distinctRefl μ_i μ_k * distinctTrans μ_j μ_k))
        atTop (nhds 0) ∧
      ¬ Tendsto (fun Δ : ℝ ↦
        distinctRefl μ_j μ_k * distinctTrans μ_i μ_k * sameColorPhase (Δ : ℂ) μ_i μ_j -
          (distinctTrans μ_i μ_j * sameColorPhase (Δ : ℂ) μ_i μ_k * distinctRefl μ_j μ_k +
            distinctRefl μ_i μ_j * distinctRefl μ_i μ_k * distinctTrans μ_j μ_k))
        atTop (nhds 0) := by
  dsimp only
  let μ_i : ℂ := Complex.I
  let μ_j : ℂ := -1
  let μ_k : ℂ := (3 : ℂ) / 5 + ((4 : ℂ) / 5) * Complex.I
  have hnorm_k : ‖μ_k‖ = 1 := by
    have hsq : ‖μ_k‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [μ_k]; norm_num
    nlinarith [norm_nonneg μ_k]
  have hfail : ∀ Δ : ℝ, Δ ≠ 0 → Δ ≠ -1 →
      ¬ mixedYBE1 (Δ : ℂ) μ_i μ_j μ_k ∧ ¬ mixedYBE2 (Δ : ℂ) μ_i μ_j μ_k := by
    intro Δ hΔ0 hΔ1
    have hΔ0c : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ0
    have hΔ1c : (Δ : ℂ) + 1 ≠ 0 := fun h ↦ hΔ1 <|
      Complex.ofReal_injective (by simpa [eq_neg_iff_add_eq_zero] using h)
    have hlin : (2 * (Δ : ℂ) * μ_i * μ_j + μ_i * μ_j ^ 2 + μ_i * μ_j * μ_k -
        2 * μ_i * μ_j + μ_i + μ_j) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; dsimp [μ_i, μ_j, μ_k] at this; norm_num at this
    have hne : ∀ {a b : ℂ}, a ≠ b → a - b ≠ 0 := fun h ↦ sub_ne_zero.mpr h
    have hij : μ_i ≠ μ_j := fun h ↦ by have := congrArg Complex.re h; simp [μ_i, μ_j] at this
    have hik : μ_i ≠ μ_k := fun h ↦ by
      have := congrArg Complex.re h; dsimp [μ_i, μ_k] at this; norm_num at this
    have hjk : μ_j ≠ μ_k := fun h ↦ by
      have := congrArg Complex.re h; dsimp [μ_j, μ_k] at this; norm_num at this
    have hi1 : μ_i ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [μ_i] at this
    have hj1 : μ_j ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; dsimp [μ_j] at this; norm_num at this
    have hk1 : μ_k ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; dsimp [μ_k] at this; norm_num at this
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · have h1' := mixedYBE1_cleared_of_regular (concrete_regularMixedDenoms Δ) h1
      have hprod_ne : 4 * (Δ : ℂ) * ((Δ : ℂ) + 1) * (μ_i - 1) * (μ_i - μ_j) *
          (μ_i - μ_k) * (μ_j - μ_k) * (μ_k - 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (by norm_num) hΔ0c) hΔ1c) (hne hi1)) (hne hij))
          (hne hik)) (hne hjk)) (hne hk1)
      exact hlin ((mul_eq_zero.mp h1').resolve_left hprod_ne)
    · rcases (mixedYBE2_iff (concrete_regularMixedDenoms Δ) Complex.I_ne_zero).mp h2 with
        h | h | h | h | h | h | h
      · exact hΔ0c h
      · exact hΔ1c (by linear_combination h)
      · exact hij h
      · exact hik h
      · exact hjk h
      · exact hj1 h
      · exact hk1 h
  have hlim1 : (-μ_k / μ_j) * distinctRefl μ_i μ_k * (-μ_j / μ_i) ≠
      distinctRefl μ_i μ_j * (-μ_k / μ_i) * distinctRefl μ_j μ_k +
        distinctTrans μ_i μ_j * distinctRefl μ_i μ_k * distinctTrans μ_j μ_k := by
    intro h; have hre := congrArg Complex.re h; dsimp [μ_i, μ_j, μ_k] at hre
    simp only [distinctRefl_def, distinctTrans_def] at hre
    norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply] at hre
  have hlim2 : distinctRefl μ_j μ_k * distinctTrans μ_i μ_k * (-μ_j / μ_i) ≠
      distinctTrans μ_i μ_j * (-μ_k / μ_i) * distinctRefl μ_j μ_k +
        distinctRefl μ_i μ_j * distinctRefl μ_i μ_k * distinctTrans μ_j μ_k := by
    intro h; have hre := congrArg Complex.re h; dsimp [μ_i, μ_j, μ_k] at hre
    simp only [distinctRefl_def, distinctTrans_def] at hre
    norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply] at hre
  have ht_jk := tendsto_sameColorPhase_atTop (u := μ_j) (v := μ_k) (by norm_num [μ_j])
  have ht_ij := tendsto_sameColorPhase_atTop (u := μ_i) (v := μ_j) Complex.I_ne_zero
  have ht_ik := tendsto_sameColorPhase_atTop (u := μ_i) (v := μ_k) Complex.I_ne_zero
  have ht1 : Tendsto (fun Δ : ℝ ↦
      sameColorPhase (Δ : ℂ) μ_j μ_k * distinctRefl μ_i μ_k * sameColorPhase (Δ : ℂ) μ_i μ_j -
        (distinctRefl μ_i μ_j * sameColorPhase (Δ : ℂ) μ_i μ_k * distinctRefl μ_j μ_k +
          distinctTrans μ_i μ_j * distinctRefl μ_i μ_k * distinctTrans μ_j μ_k))
      atTop (nhds ((-μ_k / μ_j) * distinctRefl μ_i μ_k * (-μ_j / μ_i) -
        (distinctRefl μ_i μ_j * (-μ_k / μ_i) * distinctRefl μ_j μ_k +
          distinctTrans μ_i μ_j * distinctRefl μ_i μ_k * distinctTrans μ_j μ_k))) :=
    ((ht_jk.mul tendsto_const_nhds).mul ht_ij).sub
      (((tendsto_const_nhds.mul ht_ik).mul tendsto_const_nhds).add tendsto_const_nhds)
  have ht2 : Tendsto (fun Δ : ℝ ↦
      distinctRefl μ_j μ_k * distinctTrans μ_i μ_k * sameColorPhase (Δ : ℂ) μ_i μ_j -
        (distinctTrans μ_i μ_j * sameColorPhase (Δ : ℂ) μ_i μ_k * distinctRefl μ_j μ_k +
          distinctRefl μ_i μ_j * distinctRefl μ_i μ_k * distinctTrans μ_j μ_k))
      atTop (nhds (distinctRefl μ_j μ_k * distinctTrans μ_i μ_k * (-μ_j / μ_i) -
        (distinctTrans μ_i μ_j * (-μ_k / μ_i) * distinctRefl μ_j μ_k +
          distinctRefl μ_i μ_j * distinctRefl μ_i μ_k * distinctTrans μ_j μ_k))) :=
    (tendsto_const_nhds.mul ht_ij).sub
      (((tendsto_const_nhds.mul ht_ik).mul tendsto_const_nhds).add tendsto_const_nhds)
  refine ⟨by simp, by norm_num, hnorm_k, concrete_regularMixedDenoms, hfail, hlim1, hlim2,
    fun h0 ↦ hlim1 (sub_eq_zero.mp (tendsto_nhds_unique ht1 h0)),
    fun h0 ↦ hlim2 (sub_eq_zero.mp (tendsto_nhds_unique ht2 h0))⟩

private lemma unreduced_branch_denom_zero {u v : ℂ} (hu : u ≠ 0) (hv : v = 2 - 1 / u) :
    u * v - 2 * u + 1 = 0 := by
  have huv : u * v = 2 * u - 1 := by rw [hv]; field_simp [hu]
  linear_combination huv

/-- Every momentum triple satisfying any of the three additional branches in lines 461–463
($\mu_j = 2 - 1/\mu_i$, $\mu_k = 2 - 1/\mu_j$, $\mu_k = 2 - 1/\mu_i$) lies outside
`RegularMixedDenoms`, and each branch is witnessed by concrete nonzero momenta solving
`unreducedMixedYBE1 = 0 ∧ unreducedMixedYBE2 = 0` for all $\Delta$ while a distinct-species
scattering denominator $\mu_a \mu_b - 2\mu_a + 1$ vanishes. -/
theorem unreduced_additional_branches_singular :
    (∀ (Δ μ_i μ_j μ_k : ℂ), μ_i ≠ 0 → μ_j ≠ 0 →
      (μ_j = 2 - 1 / μ_i ∨ μ_k = 2 - 1 / μ_j ∨ μ_k = 2 - 1 / μ_i) →
      ¬ RegularMixedDenoms Δ μ_i μ_j μ_k) ∧
      (let μ_i : ℂ := 2; let μ_j : ℂ := 3 / 2; let μ_k : ℂ := 4
       μ_i ≠ 0 ∧ μ_j ≠ 0 ∧ μ_k ≠ 0 ∧
         ¬ (μ_k = 1 ∨ μ_j = μ_i ∨ μ_k = μ_j ∨ μ_k = μ_i) ∧
         μ_j = 2 - 1 / μ_i ∧ μ_i * μ_j - 2 * μ_i + 1 = 0 ∧
         (∀ Δ : ℂ, unreducedMixedYBE1 Δ μ_i μ_j μ_k = 0 ∧
           unreducedMixedYBE2 Δ μ_i μ_j μ_k = 0 ∧ ¬ RegularMixedDenoms Δ μ_i μ_j μ_k)) ∧
      (let μ_i : ℂ := 4; let μ_j : ℂ := 2; let μ_k : ℂ := 3 / 2
       μ_i ≠ 0 ∧ μ_j ≠ 0 ∧ μ_k ≠ 0 ∧
         ¬ (μ_k = 1 ∨ μ_j = μ_i ∨ μ_k = μ_j ∨ μ_k = μ_i) ∧
         μ_k = 2 - 1 / μ_j ∧ μ_j * μ_k - 2 * μ_j + 1 = 0 ∧
         (∀ Δ : ℂ, unreducedMixedYBE1 Δ μ_i μ_j μ_k = 0 ∧
           unreducedMixedYBE2 Δ μ_i μ_j μ_k = 0 ∧ ¬ RegularMixedDenoms Δ μ_i μ_j μ_k)) ∧
      (let μ_i : ℂ := 2; let μ_j : ℂ := 4; let μ_k : ℂ := 3 / 2
       μ_i ≠ 0 ∧ μ_j ≠ 0 ∧ μ_k ≠ 0 ∧
         ¬ (μ_k = 1 ∨ μ_j = μ_i ∨ μ_k = μ_j ∨ μ_k = μ_i) ∧
         μ_k = 2 - 1 / μ_i ∧ μ_i * μ_k - 2 * μ_i + 1 = 0 ∧
         (∀ Δ : ℂ, unreducedMixedYBE1 Δ μ_i μ_j μ_k = 0 ∧
           unreducedMixedYBE2 Δ μ_i μ_j μ_k = 0 ∧ ¬ RegularMixedDenoms Δ μ_i μ_j μ_k)) := by
  have hgen : ∀ (Δ μ_i μ_j μ_k : ℂ), μ_i ≠ 0 → μ_j ≠ 0 →
      (μ_j = 2 - 1 / μ_i ∨ μ_k = 2 - 1 / μ_j ∨ μ_k = 2 - 1 / μ_i) →
      ¬ RegularMixedDenoms Δ μ_i μ_j μ_k := by
    intro Δ μ_i μ_j μ_k hμi hμj hbr hreg
    rw [RegularMixedDenoms_def] at hreg
    rcases hreg with ⟨hd_ij, hd_jk, hd_ik, _⟩
    rcases hbr with h1 | h2 | h3
    · exact hd_ij (unreduced_branch_denom_zero hμi h1)
    · exact hd_jk (unreduced_branch_denom_zero hμj h2)
    · exact hd_ik (unreduced_branch_denom_zero hμi h3)
  refine ⟨hgen, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      fun Δ ↦ ?_⟩
    have hsol := (unreducedMixedYBE_forall_delta_iff (μᵢ := (2 : ℂ)) (μⱼ := 3 / 2) (μₖ := 4)
      (by norm_num) (by norm_num)).mpr (by norm_num) Δ
    exact ⟨hsol.1, hsol.2, hgen Δ 2 (3 / 2) 4 (by norm_num) (by norm_num) (by norm_num)⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      fun Δ ↦ ?_⟩
    have hsol := (unreducedMixedYBE_forall_delta_iff (μᵢ := (4 : ℂ)) (μⱼ := 2) (μₖ := 3 / 2)
      (by norm_num) (by norm_num)).mpr (by norm_num) Δ
    exact ⟨hsol.1, hsol.2, hgen Δ 4 2 (3 / 2) (by norm_num) (by norm_num) (by norm_num)⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      fun Δ ↦ ?_⟩
    have hsol := (unreducedMixedYBE_forall_delta_iff (μᵢ := (2 : ℂ)) (μⱼ := 4) (μₖ := 3 / 2)
      (by norm_num) (by norm_num)).mpr (by norm_num) Δ
    exact ⟨hsol.1, hsol.2, hgen Δ 2 4 (3 / 2) (by norm_num) (by norm_num) (by norm_num)⟩

/-! ### 4. Appendix D monodromy inversion and rectangular $[l^s]$ stage count -/

/-- Concrete distinction and inversion in Appendix D (lines 691–694) on `Fin 3 → ℂ` with
`permRep3` and regular rapidities `lam = ![-1, 0, 1]`: `monodromyPaper` and
`monodromyTransfer` are two-sided inverses for both `permRep3` and `conjRep permRep3`, and
have distinct eigenvalues on the one-magnon nested Bethe eigenstate at $\Lambda = \sqrt{5/12}$. -/
theorem monodromyPaper_ne_monodromyTransfer_example :
    let lam : Fin 3 → ℂ := ![(-1 : ℂ), 0, 1]
    (∀ j k : Fin 3, k ≠ j →
      (lam j - lam k + Complex.I) * (lam k - lam j + Complex.I) ≠ 0) ∧
      monodromyPaper permRep3 lam 0 * monodromyTransfer permRep3 lam 0 = 1 ∧
      monodromyTransfer permRep3 lam 0 * monodromyPaper permRep3 lam 0 = 1 ∧
      monodromyPaper (conjRep permRep3) lam 0 *
        monodromyTransfer (conjRep permRep3) lam 0 = 1 ∧
      monodromyTransfer (conjRep permRep3) lam 0 *
        monodromyPaper (conjRep permRep3) lam 0 = 1 ∧
      monodromyPaper permRep3 lam 0 ≠ monodromyTransfer permRep3 lam 0 := by
  dsimp only
  let lam : Fin 3 → ℂ := ![(-1 : ℂ), 0, 1]
  have hden : ∀ j k : Fin 3, k ≠ j →
      (lam j - lam k + Complex.I) * (lam k - lam j + Complex.I) ≠ 0 := by
    intro j k hne
    refine mul_ne_zero ?_ ?_ <;> intro h0 <;>
      have him := congrArg Complex.im h0 <;>
      fin_cases j <;> fin_cases k <;> simp [lam] at hne him
  refine ⟨hden,
    monodromyPaper_mul_monodromyTransfer permRep3 lam 0 (hden 0),
    monodromyTransfer_mul_monodromyPaper permRep3 lam 0 (hden 0),
    monodromyPaper_mul_monodromyTransfer (conjRep permRep3) lam 0 (hden 0),
    monodromyTransfer_mul_monodromyPaper (conjRep permRep3) lam 0 (hden 0),
    fun heq ↦ ?_⟩
  let Lam : ℂ := ((Real.sqrt (5 / 12) : ℝ) : ℂ)
  have hLam_sq : Lam ^ 2 - 5 / 12 = 0 := by
    dsimp [Lam]; rw [sub_eq_zero, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    push_cast; norm_num
  have hI : Complex.I ^ 2 + 1 = 0 := by linear_combination Complex.I_sq
  have hden_lam : ∀ k : Fin 3, Lam - lam k + Complex.I / 2 ≠ 0 := fun k h0 ↦ by
    have him := congrArg Complex.im h0; fin_cases k <;> simp [lam, Lam] at him
  have h1 : ∏ k : Fin 3, (Lam - lam k - Complex.I / 2) / (Lam - lam k + Complex.I / 2) = 1 := by
    rw [Fin.prod_univ_three, div_mul_div_comm, div_mul_div_comm,
      div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero (hden_lam 0) (hden_lam 1)) (hden_lam 2))]
    simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (-3 * Complex.I) * hLam_sq - (Complex.I / 4) * hI
  have hp := monodromyPaper_permRep3_nestedPropAmp lam Lam 0 (hden 0) h1
  have ht := monodromyTransfer_permRep3_nestedPropAmp lam Lam 0
    (fun k hk ↦ left_ne_zero_of_mul (hden 0 k hk)) h1
  have hv := congrArg (fun T : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) ↦
    T (nestedPropAmp 3 lam Lam) 0) heq
  rw [hp, ht, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, nestedPropAmp_zero,
    mul_one, mul_one] at hv
  obtain ⟨hm0, hp0⟩ := sub_half_I_ne_zero_of_liebWu h1 0
  have hcross : (lam 0 - Lam + Complex.I / 2) ^ 2 = (lam 0 - Lam - Complex.I / 2) ^ 2 := by
    have := (div_eq_div_iff hm0 hp0).mp hv; linear_combination this
  have hzero : lam 0 - Lam = 0 := by
    have hmul : 2 * Complex.I * (lam 0 - Lam) = 0 := by linear_combination hcross
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hre := congrArg Complex.re hzero
  simp only [lam, Matrix.cons_val_zero, Lam, Complex.sub_re, Complex.neg_re, Complex.one_re,
    Complex.ofReal_re, Complex.zero_re] at hre
  have hsqrt : 0 ≤ Real.sqrt (5 / 12) := Real.sqrt_nonneg _
  linarith

private lemma two_mul_sum_range_nat (s : ℕ) : 2 * ∑ k ∈ Finset.range s, k = s * (s - 1) := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring

/-- Rectangular $[l^s]$ stage-count identity (lines 707–712): for $2 \le s$ and $0 < l$, the
auxiliary Lieb–Wu root families $(s-1)l, \dots, l$ comprise $s - 1 < s$ stages (`Fin (s - 1)`),
starting at rank $(s - 1)l$ and ending at rank $l$ on stage $s - 2$ (1-indexed stage $s - 1$),
with every stage rank matching the cumulative tail row sum of `rectangularPartition s l hl`. -/
theorem rectStageCount_lt_s (s l : ℕ) (hs : 2 ≤ s) (hl : 0 < l) :
    0 < s - 1 ∧ s - 1 < s ∧
      rectStageRank s l ⟨0, by omega⟩ = (s - 1) * l ∧
      rectStageRank s l ⟨s - 2, by omega⟩ = l ∧
      (∀ r : Fin (s - 1), rectStageRank s l r =
        ∑ i ∈ Finset.Ico (r.1 + 1) s,
          (YoungDiagram.ofPartition (rectangularPartition s l hl)).rowLen i) ∧
      (rectangularPartition s l hl).parts.sum = s * l ∧
      2 * (∑ r : Fin (s - 1), rectStageRank s l r) = (s - 1) * s * l ∧
      ∑ r : Fin (s - 1), rectStageRank s l r = (s * (s - 1) / 2) * l := by
  have hrank : ∀ r : Fin (s - 1), rectStageRank s l r = (s - 1 - r.1) * l := fun r ↦ by
    rw [rectStageRank_eq_sum_rowLen s l hl r]
    have hc : ∀ i ∈ Finset.Ico (r.1 + 1) s,
        (YoungDiagram.ofPartition (rectangularPartition s l hl)).rowLen i = l := fun i hi ↦ by
      rw [rowLen_ofPartition_rectangularPartition]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp hi).2 h
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    congr 1; omega
  have hsum_id : ∑ r : Fin (s - 1), (s - 1 - r.1) = ∑ k ∈ Finset.range s, k := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ s - 1 - j) (s - 1)]
    have hbij : ∑ j ∈ Finset.range (s - 1), (s - 1 - j) =
        ∑ k ∈ Finset.Ico 1 s, k :=
      Finset.sum_bij (fun j _ ↦ s - 1 - j)
        (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_range] at hj₁ hj₂; omega)
        (fun k hk ↦ ⟨s - 1 - k, by rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega,
          by rw [Finset.mem_Ico] at hk; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, ← Nat.Ico_zero_eq_range s, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < s),
      zero_add]
  have hrange : 2 * ∑ k ∈ Finset.range s, k = s * (s - 1) := two_mul_sum_range_nat s
  have hrank_sum : ∑ r : Fin (s - 1), rectStageRank s l r = (∑ k ∈ Finset.range s, k) * l := by
    simp_rw [hrank, ← Finset.sum_mul, hsum_id]
  refine ⟨by omega, by omega, hrank ⟨0, by omega⟩, ?_,
    fun r ↦ rectStageRank_eq_sum_rowLen s l hl r, (rectangularPartition s l hl).parts_sum, ?_, ?_⟩
  · simpa [show s - 1 - (s - 2) = 1 by omega] using hrank ⟨s - 2, by omega⟩
  · rw [hrank_sum, ← mul_assoc, hrange, mul_comm s (s - 1)]
  · rw [hrank_sum, Finset.sum_range_id]

/-! ### 5. Appendix C $Q \neq 1$ sharpness and sector-wave / Yang matching witnesses -/

private lemma finRotate_inv_apply {n : ℕ} [NeZero n] (i : Fin n) :
    (finRotate n)⁻¹ i = i - 1 :=
  (finRotate n).symm_apply_eq.mpr (by rw [finRotate_apply, sub_add_cancel])

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private lemma zpow_two_int (z : ℂ) : z ^ (2 : ℤ) = z ^ 2 := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by decide, zpow_natCast]

private lemma zpow_three_int (z : ℂ) : z ^ (3 : ℤ) = z ^ 3 := by
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by decide, zpow_natCast]

private def errataMu3R : Fin 3 → ℝ := ![1, 100, 100000]

private lemma errataMu3R_zero : errataMu3R 0 = 1 := by rfl
private lemma errataMu3R_one : errataMu3R 1 = 100 := by rfl
private lemma errataMu3R_two : errataMu3R 2 = 100000 := by rfl

private lemma errataMu3R_pos (k : Fin 3) : 0 < errataMu3R k := by
  rcases fin3_cases k with rfl | rfl | rfl
  · rw [errataMu3R_zero]; norm_num
  · rw [errataMu3R_one]; norm_num
  · rw [errataMu3R_two]; norm_num

/-- Concrete nonvanishing injective momenta $\mu = (1, 100, 100000)$ on `Fin 3`. -/
def errataSectorMu3 : Fin 3 → ℂ := ![1, 100, 100000]

private lemma errataSectorMu3_zero : errataSectorMu3 0 = 1 := by rfl
private lemma errataSectorMu3_one : errataSectorMu3 1 = 100 := by rfl
private lemma errataSectorMu3_two : errataSectorMu3 2 = 100000 := by rfl

private lemma errataSectorMu3_cast (k : Fin 3) :
    errataSectorMu3 k = ((errataMu3R k : ℝ) : ℂ) := by
  fin_cases k
  · change (1 : ℂ) = ((1 : ℝ) : ℂ); norm_num
  · change (100 : ℂ) = ((100 : ℝ) : ℂ); norm_num
  · change (100000 : ℂ) = ((100000 : ℝ) : ℂ); norm_num

private lemma errataSectorMu3_ne_zero (k : Fin 3) : errataSectorMu3 k ≠ 0 := by
  rcases fin3_cases k with rfl | rfl | rfl
  · rw [errataSectorMu3_zero]; norm_num
  · rw [errataSectorMu3_one]; norm_num
  · rw [errataSectorMu3_two]; norm_num

private lemma errataSectorMu3_injective : Function.Injective errataSectorMu3 := by
  intro a b h
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl
  · rfl
  · rw [errataSectorMu3_zero, errataSectorMu3_one] at h; norm_num at h
  · rw [errataSectorMu3_zero, errataSectorMu3_two] at h; norm_num at h
  · rw [errataSectorMu3_one, errataSectorMu3_zero] at h; norm_num at h
  · rfl
  · rw [errataSectorMu3_one, errataSectorMu3_two] at h; norm_num at h
  · rw [errataSectorMu3_two, errataSectorMu3_zero] at h; norm_num at h
  · rw [errataSectorMu3_two, errataSectorMu3_one] at h; norm_num at h
  · rfl

/-- Concrete sector-antisymmetric matching matrix $A_{Q,P}$ on $\mathfrak{S}_3$ solving the
$\Delta = 1$ same-color two-body matching equation for `errataSectorMu3` at slots $(0, 1)$. -/
noncomputable def errataSectorAmp3 (Q P : Equiv.Perm (Fin 3)) : ℂ :=
  (Equiv.Perm.sign Q : ℂ) * (if (P 0).1 < (P 1).1 then (1 : ℂ) else -1) *
    (errataSectorMu3 (P 0) * errataSectorMu3 (P 1) + 1 + 2 * errataSectorMu3 (P 0))

private lemma errataSectorAmp3_apply (Q P : Equiv.Perm (Fin 3)) :
    errataSectorAmp3 Q P =
      (Equiv.Perm.sign Q : ℂ) * (if (P 0).1 < (P 1).1 then (1 : ℂ) else -1) *
        (errataSectorMu3 (P 0) * errataSectorMu3 (P 1) + 1 + 2 * errataSectorMu3 (P 0)) := by
  rfl

private lemma errataSectorAmp3_ne_zero (Q P : Equiv.Perm (Fin 3)) :
    errataSectorAmp3 Q P ≠ 0 := by
  rw [errataSectorAmp3_apply]
  have hsgn : (Equiv.Perm.sign Q : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign Q) with h | h <;> simp [h]
  have hite : (if (P 0).1 < (P 1).1 then (1 : ℂ) else -1) ≠ 0 := by
    split_ifs <;> norm_num
  have hp0 := errataMu3R_pos (P 0)
  have hp1 := errataMu3R_pos (P 1)
  have hpos : 0 < errataMu3R (P 0) * errataMu3R (P 1) + 1 + 2 * errataMu3R (P 0) := by
    positivity
  have hfac : errataSectorMu3 (P 0) * errataSectorMu3 (P 1) + 1 +
      2 * errataSectorMu3 (P 0) ≠ 0 := by
    rw [errataSectorMu3_cast, errataSectorMu3_cast]
    have heq : ((errataMu3R (P 0) : ℝ) : ℂ) * ((errataMu3R (P 1) : ℝ) : ℂ) + 1 +
        2 * ((errataMu3R (P 0) : ℝ) : ℂ) =
        ((errataMu3R (P 0) * errataMu3R (P 1) + 1 + 2 * errataMu3R (P 0) : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  exact mul_ne_zero (mul_ne_zero hsgn hite) hfac

private lemma errataSectorAmp3_leftReg (τ P : Equiv.Perm (Fin 3)) :
    leftRegRep 3 τ (fun Q ↦ errataSectorAmp3 Q P) =
      (Equiv.Perm.sign τ : ℂ) • (fun Q ↦ errataSectorAmp3 Q P) := by
  funext Q
  rw [leftRegRep_apply, Pi.smul_apply, smul_eq_mul, errataSectorAmp3_apply,
    errataSectorAmp3_apply, map_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul]
  ring

private lemma yangLHS_eval {n : ℕ} (Δ : ℂ) (sameColor : Bool) (a b : Fin n)
    (μ₁ μ₂ : ℂ) (ξ ξ' : Equiv.Perm (Fin n) → ℂ) (Q : Equiv.Perm (Fin n)) :
    (((μ₁ * μ₂ + 1 + (2 * Δ * (if sameColor then (1 : ℂ) else 0) - 1) * μ₂) • (1 :
          (Equiv.Perm (Fin n) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin n) → ℂ)) -
        μ₂ • leftRegRep n (Equiv.swap a b)) ξ +
      ((μ₁ * μ₂ + 1 + (2 * Δ * (if sameColor then (1 : ℂ) else 0) - 1) * μ₁) • (1 :
          (Equiv.Perm (Fin n) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin n) → ℂ)) -
        μ₁ • leftRegRep n (Equiv.swap a b)) ξ') Q =
      ((μ₁ * μ₂ + 1 + (2 * Δ * (if sameColor then (1 : ℂ) else 0) - 1) * μ₂) * ξ Q -
        μ₂ * ξ (Equiv.swap a b * Q)) +
      ((μ₁ * μ₂ + 1 + (2 * Δ * (if sameColor then (1 : ℂ) else 0) - 1) * μ₁) * ξ' Q -
        μ₁ * ξ' (Equiv.swap a b * Q)) := by
  simp only [Pi.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, leftRegRep_apply, Equiv.swap_inv]

private lemma errataSectorAmp3_matching (P : Equiv.Perm (Fin 3)) :
    (((errataSectorMu3 (P 0) * errataSectorMu3 (P 1) + 1 +
        (2 * (1 : ℂ) * (if true then (1 : ℂ) else 0) - 1) * errataSectorMu3 (P 1)) • (1 :
          (Equiv.Perm (Fin 3) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin 3) → ℂ)) -
        errataSectorMu3 (P 1) • leftRegRep 3 (Equiv.swap 0 1))
          (fun Q' ↦ errataSectorAmp3 Q' P) +
      ((errataSectorMu3 (P 0) * errataSectorMu3 (P 1) + 1 +
        (2 * (1 : ℂ) * (if true then (1 : ℂ) else 0) - 1) * errataSectorMu3 (P 0)) • (1 :
          (Equiv.Perm (Fin 3) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin 3) → ℂ)) -
        errataSectorMu3 (P 0) • leftRegRep 3 (Equiv.swap 0 1))
          (fun Q' ↦ errataSectorAmp3 Q' (P * Equiv.swap 0 1))) = 0 := by
  funext Q'
  rw [Pi.zero_apply, yangLHS_eval]
  simp only [↓reduceIte, mul_one, errataSectorAmp3_apply, map_mul,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1), Units.val_mul, Int.cast_mul,
    Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Equiv.Perm.mul_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hne : P 0 ≠ P 1 := P.injective.ne (by decide)
  have hval : (P 0).1 ≠ (P 1).1 := fun h ↦ hne (Fin.ext h)
  by_cases hlt : (P 0).1 < (P 1).1
  · have hnlt : ¬ (P 1).1 < (P 0).1 := by omega
    simp only [hlt, hnlt, ↓reduceIte]; ring
  · have hlt' : (P 1).1 < (P 0).1 := by omega
    simp only [hlt, hlt', ↓reduceIte]; ring

private lemma errataSectorAmp3_rightMatching (Q P : Equiv.Perm (Fin 3)) :
    ((errataSectorMu3 (P 0) * errataSectorMu3 (P 1) + 1 +
        (2 * (1 : ℂ) * (if true then (1 : ℂ) else 0) - 1) * errataSectorMu3 (P 1)) *
        errataSectorAmp3 Q P -
      errataSectorMu3 (P 1) * errataSectorAmp3 (Q * Equiv.swap 0 1) P) +
    ((errataSectorMu3 (P 0) * errataSectorMu3 (P 1) + 1 +
        (2 * (1 : ℂ) * (if true then (1 : ℂ) else 0) - 1) * errataSectorMu3 (P 0)) *
        errataSectorAmp3 Q (P * Equiv.swap 0 1) -
      errataSectorMu3 (P 0) * errataSectorAmp3 (Q * Equiv.swap 0 1) (P * Equiv.swap 0 1)) = 0 := by
  have hR1 : errataSectorAmp3 (Q * Equiv.swap 0 1) P =
      errataSectorAmp3 (Equiv.swap 0 1 * Q) P := by
    simp only [errataSectorAmp3_apply, map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1), Units.val_mul, Int.cast_mul,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    ring
  have hR2 : errataSectorAmp3 (Q * Equiv.swap 0 1) (P * Equiv.swap 0 1) =
      errataSectorAmp3 (Equiv.swap 0 1 * Q) (P * Equiv.swap 0 1) := by
    simp only [errataSectorAmp3_apply, map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1), Units.val_mul, Int.cast_mul,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    ring
  have h := congrFun (errataSectorAmp3_matching P) Q
  rw [Pi.zero_apply, yangLHS_eval] at h
  rw [hR1, hR2]
  exact h

private lemma errataSectorAmp3_den_ne_zero (P : Equiv.Perm (Fin 3)) :
    (errataSectorMu3 (P 0) * errataSectorMu3 (P 1) + 1 +
        2 * (1 : ℂ) * (if true then (1 : ℂ) else 0) * errataSectorMu3 (P 0)) *
      (errataSectorMu3 (P 0) * errataSectorMu3 (P 1) + 1 +
        2 * ((1 : ℂ) * (if true then (1 : ℂ) else 0) - 1) * errataSectorMu3 (P 0)) ≠ 0 := by
  have hp0 := errataMu3R_pos (P 0)
  have hp1 := errataMu3R_pos (P 1)
  have hpos1 : 0 < errataMu3R (P 0) * errataMu3R (P 1) + 1 + 2 * errataMu3R (P 0) := by
    positivity
  have hpos2 : 0 < errataMu3R (P 0) * errataMu3R (P 1) + 1 := by positivity
  have heq1 : errataSectorMu3 (P 0) * errataSectorMu3 (P 1) + 1 +
      2 * (1 : ℂ) * (if true then (1 : ℂ) else 0) * errataSectorMu3 (P 0) =
      ((errataMu3R (P 0) * errataMu3R (P 1) + 1 + 2 * errataMu3R (P 0) : ℝ) : ℂ) := by
    simp only [↓reduceIte, errataSectorMu3_cast]; push_cast; ring
  have heq2 : errataSectorMu3 (P 0) * errataSectorMu3 (P 1) + 1 +
      2 * ((1 : ℂ) * (if true then (1 : ℂ) else 0) - 1) * errataSectorMu3 (P 0) =
      ((errataMu3R (P 0) * errataMu3R (P 1) + 1 : ℝ) : ℂ) := by
    simp only [↓reduceIte, errataSectorMu3_cast]; push_cast; ring
  rw [heq1, heq2]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos1.ne') (Complex.ofReal_ne_zero.mpr hpos2.ne')

private lemma sum_pos_of_single_dom_perm3 {f : Equiv.Perm (Fin 3) → ℝ}
    (a₀ : Equiv.Perm (Fin 3)) {B : ℝ} (hdom : 5 * B < f a₀)
    (hrest : ∀ a ≠ a₀, -B ≤ f a) :
    0 < ∑ a : Equiv.Perm (Fin 3), f a := by
  have hcard : (Finset.univ.erase a₀ : Finset (Equiv.Perm (Fin 3))).card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]
    norm_num
  have hsum : -(5 * B) ≤ ∑ a ∈ Finset.univ.erase a₀, f a := by
    calc -(5 * B) = ∑ _a ∈ Finset.univ.erase a₀, (-B) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
      _ ≤ ∑ a ∈ Finset.univ.erase a₀, f a :=
          Finset.sum_le_sum fun a ha ↦ hrest a (Finset.ne_of_mem_erase ha)
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a₀)]
  linarith

private def errataWaveTermR (i j k : Fin 3) : ℝ :=
  (if i.1 < j.1 then (1 : ℝ) else -1) *
    (errataMu3R i * errataMu3R j + 1 + 2 * errataMu3R i) *
    (errataMu3R i * errataMu3R j ^ 2 * errataMu3R k ^ 3)

private lemma errataWaveTermR_dom : 5 * ((10 : ℝ) ^ 20) < errataWaveTermR 0 1 2 := by
  dsimp only [errataWaveTermR]
  rw [errataMu3R_zero, errataMu3R_one, errataMu3R_two]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : (0 : Fin 3).1 < (1 : Fin 3).1) h)]
  norm_num

private lemma errataWaveTermR_lower {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    -((10 : ℝ) ^ 20) ≤ errataWaveTermR i j k := by
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hij
    | exact absurd rfl hjk
    | exact absurd rfl hik
    | (dsimp only [errataWaveTermR]
       rw [errataMu3R_zero, errataMu3R_one, errataMu3R_two]
       split_ifs with hlt <;> first | exact absurd hlt (by decide) | norm_num)

private lemma errataSectorWave_pos_of_ordered (Q : Equiv.Perm (Fin 3))
    (x : Fin 3 → ℤ × Fin 2)
    (hx0 : (x (Q 0)).1 = 1) (hx1 : (x (Q 1)).1 = 2) (hx2 : (x (Q 2)).1 = 3)
    (hsgn : (Equiv.Perm.sign Q : ℂ) = 1) :
    betheSectorWave errataSectorAmp3 errataSectorMu3 Q x ≠ 0 := by
  have hsum : betheSectorWave errataSectorAmp3 errataSectorMu3 Q x =
      ∑ P : Equiv.Perm (Fin 3), ((errataWaveTermR (P 0) (P 1) (P 2) : ℝ) : ℂ) := by
    rw [betheSectorWave_def]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [errataSectorAmp3_apply, hsgn, one_mul, Fin.prod_univ_three]
    simp only [hx0, hx1, hx2, zpow_one, zpow_two_int, zpow_three_int]
    by_cases hlt : (P 0).1 < (P 1).1 <;>
      simp only [hlt, ↓reduceIte, errataWaveTermR, errataSectorMu3_cast] <;>
      push_cast <;> ring
  rw [hsum, ← Complex.ofReal_sum]
  refine Complex.ofReal_ne_zero.mpr
    (sum_pos_of_single_dom_perm3 (1 : Equiv.Perm (Fin 3)) (B := (10 : ℝ) ^ 20) ?_
      fun P _ ↦ ?_).ne'
  · rw [Equiv.Perm.one_apply, Equiv.Perm.one_apply, Equiv.Perm.one_apply]
    exact errataWaveTermR_dom
  · exact errataWaveTermR_lower (P.injective.ne (by decide)) (P.injective.ne (by decide))
      (P.injective.ne (by decide))

private def errataBoundaryTermR (i j k : Fin 3) : ℝ :=
  (if i.1 < j.1 then (1 : ℝ) else -1) *
    (errataMu3R i * errataMu3R j + 1 + 2 * errataMu3R i) *
    (errataMu3R i * errataMu3R j ^ 3 * errataMu3R k ^ 3 +
      errataMu3R i * errataMu3R j ^ 2 * errataMu3R k ^ 2 +
      2 * errataMu3R i * errataMu3R j ^ 2 * errataMu3R k ^ 3)

private lemma errataBoundaryTermR_dom : 5 * ((10 : ℝ) ^ 25) < errataBoundaryTermR 0 2 1 := by
  dsimp only [errataBoundaryTermR]
  rw [errataMu3R_zero, errataMu3R_one, errataMu3R_two]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : (0 : Fin 3).1 < (2 : Fin 3).1) h)]
  norm_num

private lemma errataBoundaryTermR_lower {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (hne : ¬ (i = 0 ∧ j = 2 ∧ k = 1)) :
    -((10 : ℝ) ^ 25) ≤ errataBoundaryTermR i j k := by
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hij
    | exact absurd rfl hjk
    | exact absurd rfl hik
    | exact absurd ⟨rfl, rfl, rfl⟩ hne
    | (dsimp only [errataBoundaryTermR]
       rw [errataMu3R_zero, errataMu3R_one, errataMu3R_two]
       split_ifs with hlt <;> first | exact absurd hlt (by decide) | norm_num)

private lemma errata_finRotateInv_vals :
    (finRotate 3)⁻¹ 0 = 2 ∧ (finRotate 3)⁻¹ 1 = 0 ∧ (finRotate 3)⁻¹ 2 = 1 ∧
      (Equiv.Perm.sign ((finRotate 3)⁻¹) : ℂ) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [finRotate_inv_apply]; decide
  · rw [finRotate_inv_apply]; decide
  · rw [finRotate_inv_apply]; decide
  · rw [Equiv.Perm.sign_inv, sign_finRotate, cast_units_neg_one_pow]; norm_num

/-- Sharpness counterexample for the $Q \neq 1$ slot-index vs particle-index conflation:
for $n = 3$, $a = 0$, $b = 1$, $\Delta = 1$, `sameColor = true`, $Q = (0\ 2\ 1) \neq 1$ fixing
neither $0$ nor $1$, and ordered sector coordinates $x = [(2, 0), (3, 0), (1, 0)]$ satisfying
$1 \le q_{Q 0} < q_{Q 1} < q_{Q 2}$, $q_1 = q_0 + 1$, and $q_{Q 1} = q_{Q 0} + 1$, the matrix
`errataSectorAmp3` is everywhere nonzero, transforms by `Equiv.Perm.sign` under `leftRegRep 3`,
solves the literal `leftRegRep` matching equation (and `yangYOp` relation), produces a
nonvanishing wave function, satisfies `TwoBodyBoundaryCond` at particle slots $(Q 0, Q 1)$ and in
sector $Q = 1$, yet violates `TwoBodyBoundaryCond` at fixed slots $(0, 1)$ in sector $Q$. -/
theorem appC_leftReg_matching_ne_twoBodyBoundaryCond :
    let Q : Equiv.Perm (Fin 3) := (finRotate 3)⁻¹
    let x : Fin 3 → ℤ × Fin 2 := ![(2, 0), (3, 0), (1, 0)]
    (0 : Fin 3) ≠ 1 ∧ Q ≠ 1 ∧ Q 0 ≠ 0 ∧ Q 1 ≠ 1 ∧
      Equiv.swap (0 : Fin 3) 1 * Q ≠ Q * Equiv.swap 0 1 ∧
      (∀ k : Fin 3, errataSectorMu3 k ≠ 0) ∧
      Function.Injective errataSectorMu3 ∧
      (∀ Q' P : Equiv.Perm (Fin 3), errataSectorAmp3 Q' P ≠ 0) ∧
      (∀ τ P : Equiv.Perm (Fin 3),
        leftRegRep 3 τ (fun Q' ↦ errataSectorAmp3 Q' P) =
          (Equiv.Perm.sign τ : ℂ) • (fun Q' ↦ errataSectorAmp3 Q' P)) ∧
      (∀ P : Equiv.Perm (Fin 3),
        (((errataSectorMu3 (P 0) * errataSectorMu3 (P 1) + 1 +
            (2 * (1 : ℂ) * (if true then (1 : ℂ) else 0) - 1) * errataSectorMu3 (P 1)) • (1 :
              (Equiv.Perm (Fin 3) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin 3) → ℂ)) -
            errataSectorMu3 (P 1) • leftRegRep 3 (Equiv.swap 0 1))
              (fun Q' ↦ errataSectorAmp3 Q' P) +
          ((errataSectorMu3 (P 0) * errataSectorMu3 (P 1) + 1 +
            (2 * (1 : ℂ) * (if true then (1 : ℂ) else 0) - 1) * errataSectorMu3 (P 0)) • (1 :
              (Equiv.Perm (Fin 3) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin 3) → ℂ)) -
            errataSectorMu3 (P 0) • leftRegRep 3 (Equiv.swap 0 1))
              (fun Q' ↦ errataSectorAmp3 Q' (P * Equiv.swap 0 1))) = 0) ∧
      (∀ P : Equiv.Perm (Fin 3),
        (fun Q' ↦ errataSectorAmp3 Q' (P * Equiv.swap 0 1)) =
          yangYOp 3 1 true 0 1 (errataSectorMu3 (P 0)) (errataSectorMu3 (P 1))
            (fun Q' ↦ errataSectorAmp3 Q' P)) ∧
      1 ≤ (x (Q 0)).1 ∧ (x (Q 0)).1 < (x (Q 1)).1 ∧ (x (Q 1)).1 < (x (Q 2)).1 ∧
      (x 1).1 = (x 0).1 + 1 ∧ (x (Q 1)).1 = (x (Q 0)).1 + 1 ∧
      (x 0).2 = (x 1).2 ∧ (x (Q 0)).2 = (x (Q 1)).2 ∧
      betheSectorWave errataSectorAmp3 errataSectorMu3 Q x ≠ 0 ∧
      ¬ TwoBodyBoundaryCond 1 true 0 1 (betheSectorWave errataSectorAmp3 errataSectorMu3) Q x ∧
      TwoBodyBoundaryCond 1 true (Q 0) (Q 1)
        (betheSectorWave errataSectorAmp3 errataSectorMu3) Q x ∧
      TwoBodyBoundaryCond 1 true 0 1
        (betheSectorWave errataSectorAmp3 errataSectorMu3) 1 x := by
  dsimp only
  let Q : Equiv.Perm (Fin 3) := (finRotate 3)⁻¹
  let x : Fin 3 → ℤ × Fin 2 := ![(2, 0), (3, 0), (1, 0)]
  obtain ⟨hQ0, hQ1, hQ2, hsgnQ⟩ := errata_finRotateInv_vals
  have hx0 : x 0 = (2, 0) := rfl
  have hx1 : x 1 = (3, 0) := rfl
  have hx2 : x 2 = (1, 0) := rfl
  have hQ_ne1 : Q ≠ 1 := fun h ↦ by
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h
    rw [hQ0, Equiv.Perm.one_apply] at h0
    exact absurd h0 (by decide)
  have hswap_ne : Equiv.swap (0 : Fin 3) 1 * Q ≠ Q * Equiv.swap 0 1 := fun h ↦ by
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hQ0,
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), Equiv.swap_apply_left, hQ1] at h0
    exact absurd h0 (by decide)
  have hyang : ∀ P : Equiv.Perm (Fin 3),
      (fun Q' ↦ errataSectorAmp3 Q' (P * Equiv.swap 0 1)) =
        yangYOp 3 1 true 0 1 (errataSectorMu3 (P 0)) (errataSectorMu3 (P 1))
          (fun Q' ↦ errataSectorAmp3 Q' P) := fun P ↦
    (yangMatchingEq_iff (errataSectorAmp3_den_ne_zero P) _ _).mp (errataSectorAmp3_matching P)
  have hxQ0 : (x (Q 0)).1 = 1 := by rw [hQ0, hx2]
  have hxQ1 : (x (Q 1)).1 = 2 := by rw [hQ1, hx0]
  have hxQ2 : (x (Q 2)).1 = 3 := by rw [hQ2, hx1]
  have hnot_bc :
      ¬ TwoBodyBoundaryCond 1 true 0 1 (betheSectorWave errataSectorAmp3 errataSectorMu3) Q x := by
    intro hbc
    rw [TwoBodyBoundaryCond_def] at hbc
    simp only [↓reduceIte, mul_one, betheSectorWave_def, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] at hbc
    have hsgnSQ : (Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Q) : ℂ) = -1 := by
      rw [map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1), Units.val_mul,
        Int.cast_mul, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, hsgnQ]
      norm_num
    have ha0 : (addUnitCoord 0 x (Q 0)).1 = 1 := by
      rw [addUnitCoord_def, hQ0, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0), hx2]
    have ha1 : (addUnitCoord 0 x (Q 1)).1 = 3 := by
      rw [addUnitCoord_def, hQ1, Function.update_self, hx0]; norm_num
    have ha2 : (addUnitCoord 0 x (Q 2)).1 = 3 := by
      rw [addUnitCoord_def, hQ2, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0), hx1]
    have hb0 : (subUnitCoord 1 x (Q 0)).1 = 1 := by
      rw [subUnitCoord_def, hQ0, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1), hx2]
    have hb1 : (subUnitCoord 1 x (Q 1)).1 = 2 := by
      rw [subUnitCoord_def, hQ1, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), hx0]
    have hb2 : (subUnitCoord 1 x (Q 2)).1 = 2 := by
      rw [subUnitCoord_def, hQ2, Function.update_self, hx1]; norm_num
    have hsw : ∀ k : Fin 3,
        ((x ∘ Equiv.swap (0 : Fin 3) 1) ((Equiv.swap (0 : Fin 3) 1 * Q) k)).1 =
          (x (Q k)).1 := fun k ↦ by
      rw [Function.comp_apply, ← Equiv.Perm.mul_apply (Equiv.swap (0 : Fin 3) 1), ← mul_assoc,
        Equiv.swap_mul_self, one_mul]
    have hsum : (∑ P : Equiv.Perm (Fin 3),
        (errataSectorAmp3 Q P * ∏ k : Fin 3, errataSectorMu3 (P k) ^ (addUnitCoord 0 x (Q k)).1 +
          errataSectorAmp3 Q P * ∏ k : Fin 3, errataSectorMu3 (P k) ^ (subUnitCoord 1 x (Q k)).1 -
          errataSectorAmp3 Q P * ∏ k : Fin 3, errataSectorMu3 (P k) ^ (x (Q k)).1 -
          errataSectorAmp3 (Equiv.swap (0 : Fin 3) 1 * Q) P *
            ∏ k : Fin 3,
              errataSectorMu3 (P k) ^
                ((x ∘ Equiv.swap (0 : Fin 3) 1) ((Equiv.swap (0 : Fin 3) 1 * Q) k)).1 +
          2 * (errataSectorAmp3 Q P * ∏ k : Fin 3, errataSectorMu3 (P k) ^ (x (Q k)).1))) =
        ∑ P : Equiv.Perm (Fin 3), ((errataBoundaryTermR (P 0) (P 1) (P 2) : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      simp_rw [hsw, Fin.prod_univ_three]
      rw [errataSectorAmp3_apply Q P, errataSectorAmp3_apply (Equiv.swap (0 : Fin 3) 1 * Q) P,
        hsgnQ, hsgnSQ]
      simp only [ha0, ha1, ha2, hb0, hb1, hb2, hxQ0, hxQ1, hxQ2,
        zpow_one, zpow_two_int, zpow_three_int]
      by_cases hlt : (P 0).1 < (P 1).1 <;>
        simp only [hlt, ↓reduceIte, errataBoundaryTermR, errataSectorMu3_cast] <;>
        push_cast <;> ring
    rw [hsum, ← Complex.ofReal_sum] at hbc
    have hpos : 0 < ∑ P : Equiv.Perm (Fin 3), errataBoundaryTermR (P 0) (P 1) (P 2) := by
      refine sum_pos_of_single_dom_perm3 (Equiv.swap (1 : Fin 3) 2) (B := (10 : ℝ) ^ 25) ?_
        fun P hP ↦ ?_
      · rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), Equiv.swap_apply_left,
          Equiv.swap_apply_right]
        exact errataBoundaryTermR_dom
      · have hne : ¬ (P 0 = 0 ∧ P 1 = 2 ∧ P 2 = 1) := by
          rintro ⟨h0, h1, h2⟩
          apply hP
          refine Equiv.ext fun k ↦ ?_
          rcases fin3_cases k with rfl | rfl | rfl
          · exact h0.trans
              (Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1)
                (by decide : (0 : Fin 3) ≠ 2)).symm
          · exact h1.trans (Equiv.swap_apply_left (1 : Fin 3) 2).symm
          · exact h2.trans (Equiv.swap_apply_right (1 : Fin 3) 2).symm
        exact errataBoundaryTermR_lower (P.injective.ne (by decide))
          (P.injective.ne (by decide)) (P.injective.ne (by decide)) hne
    exact hpos.ne' (Complex.ofReal_injective (hbc.trans Complex.ofReal_zero.symm))
  refine ⟨by decide, hQ_ne1, by rw [hQ0]; decide, by rw [hQ1]; decide, hswap_ne,
    errataSectorMu3_ne_zero, errataSectorMu3_injective, errataSectorAmp3_ne_zero,
    errataSectorAmp3_leftReg, errataSectorAmp3_matching, hyang,
    by rw [hxQ0], by rw [hxQ0, hxQ1]; norm_num, by rw [hxQ1, hxQ2]; norm_num,
    by change (x 1).1 = (x 0).1 + 1; rw [hx1, hx0]; norm_num,
    by rw [hxQ1, hxQ0]; norm_num,
    rfl, by rw [hQ0, hQ1]; rfl,
    errataSectorWave_pos_of_ordered Q x hxQ0 hxQ1 hxQ2 hsgnQ, hnot_bc,
    betheSectorWave_adj_boundary_of_rightMatching errataSectorAmp3 errataSectorMu3
      errataSectorMu3_ne_zero (by decide : (0 : Fin 3) ≠ 1) Q
      (errataSectorAmp3_rightMatching Q) x (by rw [hxQ1, hxQ0]; norm_num),
    betheSectorWave_boundary_of_matching_one errataSectorAmp3 errataSectorMu3
      errataSectorMu3_ne_zero (by decide : (0 : Fin 3) ≠ 1)
      errataSectorAmp3_matching x (by rw [hx1, hx0]; norm_num)⟩

/-- Joint non-vacuity witness for `isSectorAntisymmetric_betheSectorWave` and
`betheSectorWave_adj_boundary_of_rightMatching` on a finite chain ($L = 4, m = 2, n = 3$) with
nontrivial sector permutation $Q = (0\ 2\ 1) \neq 1$, showing `IsSectorAntisymmetric`, nonvanishing
`multiSpeciesKet`, nonvanishing `betheSectorWave`, and `TwoBodyBoundaryCond` at slots $(Q 0,
  Q 1)$. -/
theorem isSectorAntisymmetric_betheSectorWave_witness :
    let Q : Equiv.Perm (Fin 3) := (finRotate 3)⁻¹
    let xL : Fin 3 → Fin 4 × Fin 2 := ![(2, 0), (3, 0), (1, 0)]
    let xZ : Fin 3 → ℤ × Fin 2 := fun k ↦ (((xL k).1 : ℤ), (xL k).2)
    let multiColors : Fin (2 + (4 - 3)) ↪ Fin 3 := Function.Embedding.refl (Fin 3)
    Q ≠ 1 ∧ Function.Injective (Prod.fst ∘ xL) ∧
      multiSpeciesKet multiColors xL ≠ 0 ∧
      IsSectorAntisymmetric (L := 4) (m := 2)
        (fun Q' x' ↦ betheSectorWave errataSectorAmp3 errataSectorMu3 Q'
          (fun k ↦ (((x' k).1 : ℤ), (x' k).2))) ∧
      (∀ P : Equiv.Perm (Fin 3),
        ((errataSectorMu3 (P 0) * errataSectorMu3 (P 1) + 1 +
            (2 * (1 : ℂ) * (if true then (1 : ℂ) else 0) - 1) * errataSectorMu3 (P 1)) *
            errataSectorAmp3 Q P -
          errataSectorMu3 (P 1) * errataSectorAmp3 (Q * Equiv.swap 0 1) P) +
        ((errataSectorMu3 (P 0) * errataSectorMu3 (P 1) + 1 +
            (2 * (1 : ℂ) * (if true then (1 : ℂ) else 0) - 1) * errataSectorMu3 (P 0)) *
            errataSectorAmp3 Q (P * Equiv.swap 0 1) -
          errataSectorMu3 (P 0) *
            errataSectorAmp3 (Q * Equiv.swap 0 1) (P * Equiv.swap 0 1)) = 0) ∧
      (xZ (Q 1)).1 = (xZ (Q 0)).1 + 1 ∧
      betheSectorWave errataSectorAmp3 errataSectorMu3 Q xZ ≠ 0 ∧
      TwoBodyBoundaryCond 1 true (Q 0) (Q 1)
        (betheSectorWave errataSectorAmp3 errataSectorMu3) Q xZ := by
  dsimp only
  let Q : Equiv.Perm (Fin 3) := (finRotate 3)⁻¹
  let xL : Fin 3 → Fin 4 × Fin 2 := ![(2, 0), (3, 0), (1, 0)]
  let xZ : Fin 3 → ℤ × Fin 2 := fun k ↦ (((xL k).1 : ℤ), (xL k).2)
  let multiColors : Fin (2 + (4 - 3)) ↪ Fin 3 := Function.Embedding.refl (Fin 3)
  obtain ⟨hQ0, hQ1, hQ2, hsgnQ⟩ := errata_finRotateInv_vals
  have hQ_ne1 : Q ≠ 1 := fun h ↦ by
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h
    rw [hQ0, Equiv.Perm.one_apply] at h0
    exact absurd h0 (by decide)
  have hxinj : Function.Injective (Prod.fst ∘ xL) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  have hx0 : (xZ (Q 0)).1 = 1 := by dsimp [xZ, xL]; rw [hQ0]; decide
  have hx1 : (xZ (Q 1)).1 = 2 := by dsimp [xZ, xL]; rw [hQ1]; decide
  have hx2 : (xZ (Q 2)).1 = 3 := by dsimp [xZ, xL]; rw [hQ2]; decide
  refine ⟨hQ_ne1, hxinj, multiSpeciesKet_ne_zero multiColors hxinj,
    isSectorAntisymmetric_betheSectorWave errataSectorAmp3 errataSectorMu3
      errataSectorAmp3_leftReg,
    errataSectorAmp3_rightMatching Q,
    by change (xZ (Q 1)).1 = (xZ (Q 0)).1 + 1; rw [hx1, hx0]; norm_num,
    errataSectorWave_pos_of_ordered Q xZ hx0 hx1 hx2 hsgnQ,
    betheSectorWave_adj_boundary_of_rightMatching errataSectorAmp3 errataSectorMu3
      errataSectorMu3_ne_zero (by decide : (0 : Fin 3) ≠ 1) Q
      (errataSectorAmp3_rightMatching Q) xZ (by rw [hx1, hx0]; norm_num)⟩

/-- Joint non-vacuity witness for `betheSectorWave_boundary_of_matching` and
`betheSectorWave_boundary_of_matching_one` ($n = 3, a = 0, b = 1, Q = 1$), with positive ordered
coordinates $x = [(1, 0), (2, 0), (3, 0)]$, everywhere-nonzero coefficients, nonvanishing
wave function, and verified `TwoBodyBoundaryCond`. -/
theorem betheSectorWave_boundary_matching_witness :
    let x : Fin 3 → ℤ × Fin 2 := ![(1, 0), (2, 0), (3, 0)]
    (0 : Fin 3) ≠ 1 ∧ (1 : Equiv.Perm (Fin 3)) 0 = 0 ∧ (1 : Equiv.Perm (Fin 3)) 1 = 1 ∧
      (∀ k : Fin 3, errataSectorMu3 k ≠ 0) ∧
      (∀ Q' P : Equiv.Perm (Fin 3), errataSectorAmp3 Q' P ≠ 0) ∧
      (∀ P : Equiv.Perm (Fin 3),
        (((errataSectorMu3 (P 0) * errataSectorMu3 (P 1) + 1 +
            (2 * (1 : ℂ) * (if true then (1 : ℂ) else 0) - 1) * errataSectorMu3 (P 1)) • (1 :
              (Equiv.Perm (Fin 3) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin 3) → ℂ)) -
            errataSectorMu3 (P 1) • leftRegRep 3 (Equiv.swap 0 1))
              (fun Q' ↦ errataSectorAmp3 Q' P) +
          ((errataSectorMu3 (P 0) * errataSectorMu3 (P 1) + 1 +
            (2 * (1 : ℂ) * (if true then (1 : ℂ) else 0) - 1) * errataSectorMu3 (P 0)) • (1 :
              (Equiv.Perm (Fin 3) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin 3) → ℂ)) -
            errataSectorMu3 (P 0) • leftRegRep 3 (Equiv.swap 0 1))
              (fun Q' ↦ errataSectorAmp3 Q' (P * Equiv.swap 0 1))) = 0) ∧
      1 ≤ (x 0).1 ∧ (x 0).1 < (x 1).1 ∧ (x 1).1 < (x 2).1 ∧
      (x 1).1 = (x 0).1 + 1 ∧ (x 0).2 = (x 1).2 ∧
      betheSectorWave errataSectorAmp3 errataSectorMu3 1 x ≠ 0 ∧
      TwoBodyBoundaryCond 1 true 0 1
        (betheSectorWave errataSectorAmp3 errataSectorMu3) 1 x := by
  dsimp only
  let x : Fin 3 → ℤ × Fin 2 := ![(1, 0), (2, 0), (3, 0)]
  have hx0 : x 0 = (1, 0) := rfl
  have hx1 : x 1 = (2, 0) := rfl
  have hx2 : x 2 = (3, 0) := rfl
  have hsgn1 : (Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) : ℂ) = 1 := by
    rw [Equiv.Perm.sign_one, Units.val_one, Int.cast_one]
  refine ⟨by decide, rfl, rfl, errataSectorMu3_ne_zero, errataSectorAmp3_ne_zero,
    errataSectorAmp3_matching,
    by change 1 ≤ (x 0).1; rw [hx0],
    by change (x 0).1 < (x 1).1; rw [hx0, hx1]; norm_num,
    by change (x 1).1 < (x 2).1; rw [hx1, hx2]; norm_num,
    by change (x 1).1 = (x 0).1 + 1; rw [hx1, hx0]; norm_num,
    rfl,
    errataSectorWave_pos_of_ordered 1 x (by rw [Equiv.Perm.one_apply, hx0])
      (by rw [Equiv.Perm.one_apply, hx1]) (by rw [Equiv.Perm.one_apply, hx2]) hsgn1,
    betheSectorWave_boundary_of_matching errataSectorAmp3 errataSectorMu3
      errataSectorMu3_ne_zero (by decide : (0 : Fin 3) ≠ 1) errataSectorAmp3_matching
      1 rfl rfl x (by rw [hx1, hx0]; norm_num)⟩

/-- Non-trivial joint witness for `yangMatchingEq_iff` ($n = 3$, $\Delta = 1$, `sameColor = false`,
$a = 0$, $b = 1$, $\mu_1 = 2$, $\mu_2 = 3$) with everywhere-nonzero, non-scalar vectors
$\xi, \xi' : \mathfrak{S}_3 \to \mathbb{C}$ satisfying both sides of `yangMatchingEq_iff`. -/
theorem yangMatchingEq_witness :
    let ξ : Equiv.Perm (Fin 3) → ℂ := fun Q ↦ if Q 0 = 0 then 1 else 5
    let ξ' : Equiv.Perm (Fin 3) → ℂ := yangYOp 3 1 false 0 1 2 3 ξ
    (((2 : ℂ) * 3 + 1 + 2 * 1 * (if false then (1 : ℂ) else 0) * 2) *
        ((2 : ℂ) * 3 + 1 + 2 * (1 * (if false then (1 : ℂ) else 0) - 1) * 2) ≠ 0) ∧
      yangReflCoeff 1 false 2 3 = -(2 : ℂ) / 3 ∧
      yangTransCoeff 1 false 2 3 = (1 : ℂ) / 3 ∧
      (∀ Q : Equiv.Perm (Fin 3), ξ Q ≠ 0 ∧ ξ' Q ≠ 0) ∧
      ξ ≠ 0 ∧ ξ' ≠ 0 ∧ ξ' ≠ ξ ∧ ξ' ≠ -ξ ∧
      leftRegRep 3 (Equiv.swap 0 1) ξ ≠ ξ ∧ leftRegRep 3 (Equiv.swap 0 1) ξ ≠ -ξ ∧
      ((((2 : ℂ) * 3 + 1 + (2 * 1 * (if false then (1 : ℂ) else 0) - 1) * 3) • (1 :
            (Equiv.Perm (Fin 3) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin 3) → ℂ)) -
          (3 : ℂ) • leftRegRep 3 (Equiv.swap 0 1)) ξ +
        (((2 : ℂ) * 3 + 1 + (2 * 1 * (if false then (1 : ℂ) else 0) - 1) * 2) • (1 :
            (Equiv.Perm (Fin 3) → ℂ) →ₗ[ℂ] (Equiv.Perm (Fin 3) → ℂ)) -
          (2 : ℂ) • leftRegRep 3 (Equiv.swap 0 1)) ξ' = 0) ∧
      ξ' = yangYOp 3 1 false 0 1 2 3 ξ := by
  dsimp only
  let ξ : Equiv.Perm (Fin 3) → ℂ := fun Q ↦ if Q 0 = 0 then 1 else 5
  let ξ' : Equiv.Perm (Fin 3) → ℂ := yangYOp 3 1 false 0 1 2 3 ξ
  have hden :
      ((2 : ℂ) * 3 + 1 + 2 * 1 * (if false then (1 : ℂ) else 0) * 2) *
        ((2 : ℂ) * 3 + 1 + 2 * (1 * (if false then (1 : ℂ) else 0) - 1) * 2) ≠ 0 := by
    simp only [Bool.false_eq_true, ↓reduceIte]; norm_num
  have hrefl : yangReflCoeff 1 false 2 3 = -(2 : ℂ) / 3 := by
    rw [yangReflCoeff_false_eq_distinctRefl 1 (by norm_num) (by norm_num), distinctRefl_def]
    norm_num
  have htrans : yangTransCoeff 1 false 2 3 = (1 : ℂ) / 3 := by
    rw [yangTransCoeff_false_eq_distinctTrans 1 (by norm_num) (by norm_num), distinctTrans_def]
    norm_num
  have hξ'_eval : ∀ Q : Equiv.Perm (Fin 3),
      ξ' Q = (-(2 : ℂ) / 3) * ξ Q + (1 / 3) * ξ (Equiv.swap 0 1 * Q) := fun Q ↦ by
    change yangYOp 3 1 false 0 1 2 3 ξ Q = _
    rw [yangYOp_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      one_apply_eq_self, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      leftRegRep_apply, Equiv.swap_inv, hrefl, htrans]
  have hpt : ∀ Q : Equiv.Perm (Fin 3), ξ Q ≠ 0 ∧ ξ' Q ≠ 0 := fun Q ↦ by
    rw [hξ'_eval Q]
    rcases fin3_cases (Q 0) with h0 | h0 | h0
    · have hsw : (Equiv.swap (0 : Fin 3) 1 * Q) 0 = 1 := by
        rw [Equiv.Perm.mul_apply, h0, Equiv.swap_apply_left]
      dsimp only [ξ]
      rw [h0, hsw, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
      constructor <;> norm_num
    · have hsw : (Equiv.swap (0 : Fin 3) 1 * Q) 0 = 0 := by
        rw [Equiv.Perm.mul_apply, h0, Equiv.swap_apply_right]
      dsimp only [ξ]
      rw [h0, hsw, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      constructor <;> norm_num
    · have hsw : (Equiv.swap (0 : Fin 3) 1 * Q) 0 = 2 := by
        rw [Equiv.Perm.mul_apply, h0, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      dsimp only [ξ]
      rw [h0, hsw, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
      constructor <;> norm_num
  have hsw0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := Equiv.swap_apply_left 0 1
  have hξ_sw : ξ (Equiv.swap 0 1) = 5 := by
    dsimp only [ξ]; rw [hsw0, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
  have hξ_1 : ξ 1 = 1 := by
    dsimp only [ξ]; rw [Equiv.Perm.one_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hξ'_sw : ξ' (Equiv.swap 0 1) = -3 := by
    rw [hξ'_eval, Equiv.swap_mul_self, hξ_sw, hξ_1]; norm_num
  have hL_1 : leftRegRep 3 (Equiv.swap 0 1) ξ 1 = 5 := by
    rw [leftRegRep_apply, Equiv.swap_inv, mul_one, hξ_sw]
  refine ⟨hden, hrefl, htrans, hpt, fun h ↦ (hpt 1).1 (congrFun h 1),
    fun h ↦ (hpt 1).2 (congrFun h 1),
    fun h ↦ by
      change ξ' = ξ at h
      have h0 := congrFun h (Equiv.swap 0 1)
      rw [hξ'_sw, hξ_sw] at h0; norm_num at h0,
    fun h ↦ by
      change ξ' = -ξ at h
      have h0 := congrFun h (Equiv.swap 0 1)
      rw [hξ'_sw, Pi.neg_apply, hξ_sw] at h0; norm_num at h0,
    fun h ↦ by
      change leftRegRep 3 (Equiv.swap 0 1) ξ = ξ at h
      have h0 := congrFun h 1
      rw [hL_1, hξ_1] at h0; norm_num at h0,
    fun h ↦ by
      change leftRegRep 3 (Equiv.swap 0 1) ξ = -ξ at h
      have h0 := congrFun h 1
      rw [hL_1, Pi.neg_apply, hξ_1] at h0; norm_num at h0,
    (yangMatchingEq_iff hden ξ ξ').mpr rfl, rfl⟩

/-! ### 6. Isotropic rapidity and Lieb–Wu momentum consistency -/

/-- Exact consistency between `YangBaxter.isotropicRapidity` and
`NestedBetheAnsatz.liebWuMomentum`: $\lambda(\mu(x)) = x$ for every real rapidity $x$. -/
theorem isotropicRapidity_liebWuMomentum (x : ℝ) :
    isotropicRapidity (liebWuMomentum x) = (x : ℂ) := by
  rw [isotropicRapidity_def, rapidity_liebWuMomentum]

/-- Complex round-trip identity $\lambda\!\left(\frac{z + i/2}{z - i/2}\right) = z$ for every
$z \neq i/2$. -/
theorem isotropicRapidity_cayley {z : ℂ} (hz : z ≠ Complex.I / 2) :
    isotropicRapidity ((z + Complex.I / 2) / (z - Complex.I / 2)) = z := by
  have hden : z - Complex.I / 2 ≠ 0 := sub_ne_zero.mpr hz
  have hne1 : (z + Complex.I / 2) / (z - Complex.I / 2) ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq hden] at h
    exact Complex.I_ne_zero (by linear_combination h)
  rw [isotropicRapidity_def, div_eq_iff (sub_ne_zero.mpr hne1)]
  apply mul_right_cancel₀ hden
  rw [mul_assoc, add_mul, div_mul_cancel₀ _ hden, one_mul,
    mul_assoc, sub_mul, div_mul_cancel₀ _ hden, one_mul]
  ring

/-- Inverse round-trip identity $\frac{\lambda(\mu) + i/2}{\lambda(\mu) - i/2} = \mu$ for every
$\mu \neq 1$. -/
theorem cayley_isotropicRapidity {μ : ℂ} (hμ : μ ≠ 1) :
    (isotropicRapidity μ + Complex.I / 2) / (isotropicRapidity μ - Complex.I / 2) = μ := by
  have hsub : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ
  have hden : isotropicRapidity μ - Complex.I / 2 ≠ 0 := by
    intro h0
    have heq : (Complex.I / 2) * (μ + 1) / (μ - 1) = Complex.I / 2 := by
      rw [← isotropicRapidity_def]; exact sub_eq_zero.mp h0
    rw [div_eq_iff hsub] at heq
    exact Complex.I_ne_zero (by linear_combination heq)
  rw [div_eq_iff hden, isotropicRapidity_def]
  apply mul_right_cancel₀ hsub
  rw [add_mul, div_mul_cancel₀ _ hsub, mul_assoc μ, sub_mul, div_mul_cancel₀ _ hsub]
  ring

/-- `liebWuMomentum` is injective on `ℝ`, with left inverse `isotropicRapidity`. -/
theorem liebWuMomentum_injective : Function.Injective liebWuMomentum := by
  intro x y h
  have h' := congrArg isotropicRapidity h
  rw [isotropicRapidity_liebWuMomentum, isotropicRapidity_liebWuMomentum] at h'
  exact Complex.ofReal_injective h'

end Papers.arxiv_2205_03425

end
