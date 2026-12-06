module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai,
   "Pattern-Division Multiplexing for Continuous-Aperture MIMO", arXiv:2203.14264 (v1),
   https://arxiv.org/abs/2203.14264, DOI: https://doi.org/10.1109/ICC45855.2022.9839220. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2203_14264.DyadicGreen
public import Papers.arxiv_2203_14264.FourierExpansion
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Section III-A & Section IV-A: 3D Box and 2D Planar Lebesgue Aperture Fourier Theory

This module formalizes genuine continuous Lebesgue measure-theoretic $L^2$ Fourier series theory
on the 3D rectangular bounding box `apertureBox3D L` and the 2D planar transmit aperture
`planarAperture2D L_x L_y` from Sections III-A and IV-A of Zijian Zhang and Linglong Dai,
"Pattern-Division Multiplexing for Continuous-Aperture MIMO" (`arXiv:2203.14264v1`), under standard
Lean axioms via `UnitAddTorus`.

## Main declarations

- `fourierProj3D`: 3D spatial Fourier projection coefficient
  $\mathbf{w}_{\mathbf{n}} = \int_{\mathcal{S}_{\mathrm{T}}}
  \overline{\Psi_{\mathbf{n}}(\mathbf{s})}\mathbf{f}(\mathbf{s})\,\mathrm{d}\mu(\mathbf{s})$.
- `embedXY`, `rect2D`, `planarApertureMeasure`: Genuine 2D Lebesgue surface measure on
  `planarAperture2D L_x L_y` obtained as the pushforward of 2D Lebesgue measure on
  $[-L_x/2, L_x/2] \times [-L_y/2, L_y/2]$, with `isFiniteMeasure_planarApertureMeasure`,
  `planarApertureMeasure_real_planarAperture2D`, and `setIntegral_planarApertureMeasure`.
- `isOrthonormalModeSet_volume_apertureBox3D`, `hasSum_sq_fourierProj3D_apertureBox3D`,
  `patternPower_eq_tsum_fourierProj3D_apertureBox3D`, `hasSum_channelGainVec_apertureBox3D`,
  `channelGainVec_eq_tsum_greenFourierCoeff_apertureBox3D`: Full $L^2(\mathcal{S}_{\mathrm{T}})$
  orthonormality, Corollary 2 Parseval identity, and Corollary 1 continuous-discrete electromagnetic
  wave transformation on the 3D box `apertureBox3D L` for all $L^2$ channel tensors and patterns.
- `liftModeXY`, `isOrthonormalModeSet_planarApertureMeasure`,
  `isOrthonormalModeSet_planarApertureMeasure_modeBox3D`,
  `hasSum_sq_fourierProj3D_planarAperture2D`, `patternPower_eq_tsum_fourierProj3D_planarAperture2D`,
  `hasSum_channelGainVec_planarAperture2D`,
  `channelGainVec_eq_tsum_greenFourierCoeff_planarAperture2D`: Full $L^2$ orthonormality,
  Corollary 2 Parseval identity, and Corollary 1 continuous-discrete wave transformation on the 2D
  planar aperture `(planarAperture2D L_x L_y, planarApertureMeasure L_x L_y)` across all planar
  modes $n_z = 0$ (covering `modeBox3D ![N_x, N_y, 0]`, including $N_F = 36$ for `![5, 5, 0]`).
- `memLp_two_freeSpaceGreen_planarAperture2D`, `integrableOn_freeSpaceGreen_planarAperture2D`,
  `channelGainVec_freeSpaceGreen_eq_tsum_planarAperture2D`: Square-integrability and Corollary 1
  Fourier series exactness of the free-space dyadic Green tensor on `planarAperture2D L_x L_y` for
  every off-plane receiver $\mathbf{r}$ with $r_z \neq 0$.

## Source correspondence

- Section III-A, Eq. (11)–(12): `fourierProj3D`.
- Section III-A, Corollary 1, Eqs. (13)–(14):
  `hasSum_channelGainVec_apertureBox3D`, `channelGainVec_eq_tsum_greenFourierCoeff_apertureBox3D`,
  `hasSum_channelGainVec_planarAperture2D`,
  `channelGainVec_eq_tsum_greenFourierCoeff_planarAperture2D`.
- Section III-A, Corollary 2, Eq. (15):
  `patternPower_eq_tsum_fourierProj3D_apertureBox3D`,
  `patternPower_eq_tsum_fourierProj3D_planarAperture2D`.
- Section IV-A, Eq. (29) (`\mathcal{S}_{\mathrm{T}}`) and $N_F = 36$: `planarApertureMeasure`,
  `isOrthonormalModeSet_planarApertureMeasure_modeBox3D`,
  `memLp_two_freeSpaceGreen_planarAperture2D`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_14264

open MeasureTheory Complex Matrix Set Filter
open scoped ComplexOrder InnerProductSpace Matrix.Norms.Elementwise ComplexConjugate
open scoped Papers.arxiv_2203_14264

/-! ### 3D Spatial Fourier Projection Coefficients -/

/-- Three-dimensional spatial Fourier projection coefficient
$\mathbf{w}_{\mathbf{n}} = \int_{\mathcal{S}_{\mathrm{T}}}
\overline{\Psi_{\mathbf{n}}(\mathbf{s})}\mathbf{f}(\mathbf{s})\,\mathrm{d}\mu(\mathbf{s})$
of a function $\mathbf{f} : \mathbb{R}^3 \to E$ on the transmit aperture
$(\mathcal{S}_{\mathrm{T}}, \mu)$. -/
@[nolint defsWithUnderscore]
noncomputable def fourierProj3D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (A_T : ℝ) (L : Fin 3 → ℝ) (f : EuclideanSpace ℝ (Fin 3) → E)
    (n : Fin 3 → ℤ) : E :=
  ∫ s in S_T, star (fourierBasis3D A_T L n s) • f s ∂μ

theorem fourierProj3D_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (A_T : ℝ) (L : Fin 3 → ℝ) (f : EuclideanSpace ℝ (Fin 3) → E)
    (n : Fin 3 → ℤ) :
    fourierProj3D μ S_T A_T L f n =
      ∫ s in S_T, star (fourierBasis3D A_T L n s) • f s ∂μ := by
  rfl

private theorem continuous_fourierBasis3D' (A_T : ℝ) (L : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    Continuous (fourierBasis3D A_T L n) := by
  have hfun :
      fourierBasis3D A_T L n =
        fun s ↦ (1 / (Real.sqrt A_T : ℂ)) *
          Complex.exp (Complex.I * 2 * (Real.pi : ℂ) *
            ∑ i : Fin 3, ((n i : ℝ) / L i * s i : ℂ)) :=
    funext (fourierBasis3D_def A_T L n)
  rw [hfun]
  refine continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul ?_))
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  exact continuous_const.mul
    (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i))

private theorem integrableOn_star_fourierBasis3D_smul_of_memLp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    [IsFiniteMeasure (μ.restrict S_T)] {A_T : ℝ} (hA : 0 < A_T) (L : Fin 3 → ℝ)
    {f : EuclideanSpace ℝ (Fin 3) → E} (hf : MemLp f 2 (μ.restrict S_T))
    (n : Fin 3 → ℤ) :
    IntegrableOn (fun s ↦ star (fourierBasis3D A_T L n s) • f s) S_T μ := by
  have hf1 : Integrable f (μ.restrict S_T) := hf.integrable one_le_two
  have hcont : Continuous fun s ↦ star (fourierBasis3D A_T L n s) :=
    continuous_star.comp (continuous_fourierBasis3D' A_T L n)
  have htop : MemLp (fun s ↦ star (fourierBasis3D A_T L n s)) ⊤ (μ.restrict S_T) :=
    memLp_top_of_bound hcont.aestronglyMeasurable (1 / Real.sqrt A_T)
      (Filter.Eventually.of_forall fun s ↦ by rw [norm_star, norm_fourierBasis3D hA])
  exact hf1.smul_of_top_right htop

private theorem integrableOn_fourierBasis3D_smul_of_memLp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    [IsFiniteMeasure (μ.restrict S_T)] {A_T : ℝ} (hA : 0 < A_T) (L : Fin 3 → ℝ)
    {f : EuclideanSpace ℝ (Fin 3) → E} (hf : MemLp f 2 (μ.restrict S_T))
    (n : Fin 3 → ℤ) :
    IntegrableOn (fun s ↦ fourierBasis3D A_T L n s • f s) S_T μ := by
  have hf1 : Integrable f (μ.restrict S_T) := hf.integrable one_le_two
  have hcont : Continuous (fourierBasis3D A_T L n) := continuous_fourierBasis3D' A_T L n
  have htop : MemLp (fourierBasis3D A_T L n) ⊤ (μ.restrict S_T) :=
    memLp_top_of_bound hcont.aestronglyMeasurable (1 / Real.sqrt A_T)
      (Filter.Eventually.of_forall fun s ↦ by rw [norm_fourierBasis3D hA])
  exact hf1.smul_of_top_right htop

private noncomputable def coordProjCLM (i : Fin 3) : EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ where
  toFun v := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 _ i

private noncomputable def matrixEntryCLM (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ →L[ℂ] ℂ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp (continuous_apply i)

private theorem fourierProj3D_coord
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    [IsFiniteMeasure (μ.restrict S_T)] {A_T : ℝ} (hA : 0 < A_T) (L : Fin 3 → ℝ)
    {θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (hθ : MemLp θ 2 (μ.restrict S_T)) (n : Fin 3 → ℤ) (i : Fin 3) :
    fourierProj3D μ S_T A_T L θ n i =
      fourierProj3D μ S_T A_T L (fun s ↦ θ s i) n := by
  have hint := integrableOn_star_fourierBasis3D_smul_of_memLp hA L hθ n
  have hcomm := (coordProjCLM i).integral_comp_comm hint
  rw [fourierProj3D_def, fourierProj3D_def]
  exact hcomm.symm

private theorem greenFourierCoeff_entry
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    [IsFiniteMeasure (μ.restrict S_T)] {A_T : ℝ} (hA : 0 < A_T) (L : Fin 3 → ℝ)
    {G_k : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ}
    (hG : MemLp G_k 2 (μ.restrict S_T)) (n : Fin 3 → ℤ) (i j : Fin 3) :
    greenFourierCoeff μ S_T A_T L G_k n i j =
      star (fourierProj3D μ S_T A_T L (fun s ↦ star (G_k s i j)) n) := by
  have hint := integrableOn_fourierBasis3D_smul_of_memLp hA L hG n
  have hcomm := (matrixEntryCLM i j).integral_comp_comm hint
  rw [greenFourierCoeff_def, fourierProj3D_def]
  calc
    (∫ s in S_T, fourierBasis3D A_T L n s • G_k s ∂μ) i j
        = (matrixEntryCLM i j) (∫ s in S_T, fourierBasis3D A_T L n s • G_k s ∂μ) := rfl
    _ = ∫ s in S_T, (matrixEntryCLM i j) (fourierBasis3D A_T L n s • G_k s) ∂μ := hcomm.symm
    _ = ∫ s in S_T, fourierBasis3D A_T L n s * G_k s i j ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun s ↦ rfl)
    _ = star (∫ s in S_T, star (fourierBasis3D A_T L n s) • star (G_k s i j) ∂μ) := by
        rw [Complex.star_def]
        have hconj :
            (starRingEnd ℂ)
                (∫ s in S_T, star (fourierBasis3D A_T L n s) • star (G_k s i j) ∂μ) =
              ∫ s in S_T, (starRingEnd ℂ)
                (star (fourierBasis3D A_T L n s) • star (G_k s i j)) ∂μ :=
          integral_conj.symm
        refine Eq.trans ?_ hconj.symm
        refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
        simp [smul_eq_mul]

private theorem memLp_coord_of_memLp
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    {θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (hθ : MemLp θ 2 (μ.restrict S_T)) (i : Fin 3) :
    MemLp (fun s ↦ θ s i) 2 (μ.restrict S_T) :=
  (coordProjCLM i).comp_memLp' hθ

private theorem memLp_star_matrixEntry_of_memLp
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    {G_k : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ}
    (hG : MemLp G_k 2 (μ.restrict S_T)) (i j : Fin 3) :
    MemLp (fun s ↦ star (G_k s i j)) 2 (μ.restrict S_T) := by
  let conjEntry : Matrix (Fin 3) (Fin 3) ℂ →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp ((matrixEntryCLM i j).restrictScalars ℝ)
  exact conjEntry.comp_memLp' hG

/-! ### Genuine 2D Planar Aperture Lebesgue Measure -/

/-- Canonical isometric embedding $(u_x, u_y) \mapsto (u_x, u_y, 0)$ of the 2D coordinate plane
into $\mathbb{R}^3$. -/
@[nolint defsWithUnderscore]
def embedXY (u : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u 0, u 1, 0]

theorem embedXY_def (u : Fin 2 → ℝ) :
    embedXY u = WithLp.toLp 2 ![u 0, u 1, 0] := by
  rfl

@[simp, grind =]
theorem embedXY_zero_apply (u : Fin 2 → ℝ) : embedXY u 0 = u 0 := by
  rfl

@[simp, grind =]
theorem embedXY_one_apply (u : Fin 2 → ℝ) : embedXY u 1 = u 1 := by
  rfl

@[simp, grind =]
theorem embedXY_two_apply (u : Fin 2 → ℝ) : embedXY u 2 = 0 := by
  rfl

theorem continuous_embedXY : Continuous embedXY := by
  rw [show embedXY = fun u : Fin 2 → ℝ ↦ WithLp.toLp 2 ![u 0, u 1, 0] from rfl]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_const

theorem measurable_embedXY : Measurable embedXY :=
  continuous_embedXY.measurable

/-- Centered 2D rectangle $[-L_x/2, L_x/2] \times [-L_y/2, L_y/2] \subset \mathbb{R}^2$. -/
@[nolint defsWithUnderscore]
def rect2D (L_x L_y : ℝ) : Set (Fin 2 → ℝ) :=
  {u | |u 0| ≤ L_x / 2 ∧ |u 1| ≤ L_y / 2}

@[simp, grind =]
theorem mem_rect2D_iff (L_x L_y : ℝ) (u : Fin 2 → ℝ) :
    u ∈ rect2D L_x L_y ↔ |u 0| ≤ L_x / 2 ∧ |u 1| ≤ L_y / 2 :=
  Iff.rfl

private theorem rect2D_eq_univ_pi (L_x L_y : ℝ) :
    rect2D L_x L_y = Set.univ.pi ![Icc (-L_x / 2) (L_x / 2), Icc (-L_y / 2) (L_y / 2)] := by
  ext u
  rw [mem_rect2D_iff, Set.mem_univ_pi]
  constructor
  · intro ⟨h0, h1⟩ i
    fin_cases i
    · simpa [abs_le, neg_div] using h0
    · simpa [abs_le, neg_div] using h1
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h 0
      simpa [abs_le, neg_div] using h0
    · have h1 := h 1
      simpa [abs_le, neg_div] using h1

theorem measurableSet_rect2D (L_x L_y : ℝ) : MeasurableSet (rect2D L_x L_y) := by
  rw [rect2D_eq_univ_pi]
  refine MeasurableSet.univ_pi fun i ↦ ?_
  fin_cases i <;> exact measurableSet_Icc

theorem measurableSet_planarAperture2D (L_x L_y : ℝ) :
    MeasurableSet (planarAperture2D L_x L_y) := by
  have heq : planarAperture2D L_x L_y =
      {s : EuclideanSpace ℝ (Fin 3) | |s 0| ≤ L_x / 2 ∧ |s 1| ≤ L_y / 2 ∧ s 2 = 0} := by
    ext s; exact mem_planarAperture2D_iff L_x L_y s
  rw [heq]
  have h0 : Continuous fun s : EuclideanSpace ℝ (Fin 3) ↦ |s 0| :=
    continuous_abs.comp (PiLp.continuous_apply 2 _ 0)
  have h1 : Continuous fun s : EuclideanSpace ℝ (Fin 3) ↦ |s 1| :=
    continuous_abs.comp (PiLp.continuous_apply 2 _ 1)
  have h2 : Continuous fun s : EuclideanSpace ℝ (Fin 3) ↦ s 2 := PiLp.continuous_apply 2 _ 2
  exact ((isClosed_le h0 continuous_const).inter
    ((isClosed_le h1 continuous_const).inter (isClosed_eq h2 continuous_const))).measurableSet

theorem isCompact_planarAperture2D (L_x L_y : ℝ) :
    IsCompact (planarAperture2D L_x L_y) := by
  have heq : planarAperture2D L_x L_y = embedXY '' rect2D L_x L_y := by
    ext s
    rw [mem_planarAperture2D_iff]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨![s 0, s 1], ⟨h0, h1⟩, ?_⟩
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact h2.symm
    · rintro ⟨u, ⟨h0, h1⟩, rfl⟩
      exact ⟨h0, h1, rfl⟩
  rw [heq]
  have hcomp : IsCompact (rect2D L_x L_y) := by
    rw [rect2D_eq_univ_pi]
    refine isCompact_univ_pi fun i ↦ ?_
    fin_cases i <;> exact isCompact_Icc
  exact hcomp.image continuous_embedXY

/-- Genuine 2D Lebesgue surface area measure on the $xy$-plane transmit aperture
$\mathrm{planarAperture2D}(L_x, L_y)$, defined as the pushforward along `embedXY` of 2D Lebesgue
measure restricted to $[-L_x/2, L_x/2] \times [-L_y/2, L_y/2]$. -/
@[nolint defsWithUnderscore]
noncomputable def planarApertureMeasure (L_x L_y : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 3)) :=
  Measure.map embedXY ((volume : Measure (Fin 2 → ℝ)).restrict (rect2D L_x L_y))

theorem planarApertureMeasure_def (L_x L_y : ℝ) :
    planarApertureMeasure L_x L_y =
      Measure.map embedXY ((volume : Measure (Fin 2 → ℝ)).restrict (rect2D L_x L_y)) := by
  rfl

private theorem volume_rect2D_of_nonneg {L_x L_y : ℝ} (hLx : 0 ≤ L_x) :
    (volume : Measure (Fin 2 → ℝ)) (rect2D L_x L_y) = ENNReal.ofReal (L_x * L_y) := by
  rw [rect2D_eq_univ_pi, volume_pi, Measure.pi_pi]
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Icc]
  have hx : L_x / 2 - (-L_x / 2) = L_x := by ring
  have hy : L_y / 2 - (-L_y / 2) = L_y := by ring
  rw [hx, hy, ENNReal.ofReal_mul hLx]

private theorem volume_rect2D_lt_top (L_x L_y : ℝ) :
    (volume : Measure (Fin 2 → ℝ)) (rect2D L_x L_y) < ⊤ := by
  have hcomp : IsCompact (rect2D L_x L_y) := by
    rw [rect2D_eq_univ_pi]
    refine isCompact_univ_pi fun i ↦ ?_
    fin_cases i <;> exact isCompact_Icc
  exact hcomp.measure_lt_top

instance isFiniteMeasure_planarApertureMeasure (L_x L_y : ℝ) :
    IsFiniteMeasure (planarApertureMeasure L_x L_y) := by
  rw [planarApertureMeasure_def]
  have : IsFiniteMeasure ((volume : Measure (Fin 2 → ℝ)).restrict (rect2D L_x L_y)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using volume_rect2D_lt_top L_x L_y⟩
  exact Measure.isFiniteMeasure_map _ embedXY

/-- Restricting `planarApertureMeasure L_x L_y` to `planarAperture2D L_x L_y` leaves the measure
unchanged. -/
theorem restrict_planarApertureMeasure_planarAperture2D (L_x L_y : ℝ) :
    (planarApertureMeasure L_x L_y).restrict (planarAperture2D L_x L_y) =
      planarApertureMeasure L_x L_y := by
  rw [planarApertureMeasure_def]
  rw [Measure.restrict_map measurable_embedXY (measurableSet_planarAperture2D L_x L_y)]
  have hpre : embedXY ⁻¹' planarAperture2D L_x L_y = rect2D L_x L_y := by
    ext u
    simp [mem_planarAperture2D_iff, mem_rect2D_iff]
  rw [hpre, Measure.restrict_restrict (measurableSet_rect2D L_x L_y), Set.inter_self]

/-- The surface measure of `planarAperture2D L_x L_y` under `planarApertureMeasure L_x L_y` equals
the physical aperture area $A_{\mathrm{T}} = L_x L_y$ for $L_x, L_y \ge 0$. -/
theorem planarApertureMeasure_real_planarAperture2D {L_x L_y : ℝ}
    (hLx : 0 ≤ L_x) (hLy : 0 ≤ L_y) :
    (planarApertureMeasure L_x L_y).real (planarAperture2D L_x L_y) = L_x * L_y := by
  rw [Measure.real, planarApertureMeasure_def,
    Measure.map_apply measurable_embedXY (measurableSet_planarAperture2D L_x L_y)]
  have hpre : embedXY ⁻¹' planarAperture2D L_x L_y = rect2D L_x L_y := by
    ext u
    simp [mem_planarAperture2D_iff, mem_rect2D_iff]
  rw [hpre, Measure.restrict_apply (measurableSet_rect2D L_x L_y), Set.inter_self,
    volume_rect2D_of_nonneg hLx, ENNReal.toReal_ofReal (mul_nonneg hLx hLy)]

/-- Bochner integrals on `planarAperture2D L_x L_y` with respect to `planarApertureMeasure L_x L_y`
reduce to genuine 2D Lebesgue integrals over $[-L_x/2, L_x/2] \times [-L_y/2, L_y/2]$. -/
theorem setIntegral_planarApertureMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L_x L_y : ℝ) {f : EuclideanSpace ℝ (Fin 3) → E}
    (hf : AEStronglyMeasurable f (planarApertureMeasure L_x L_y)) :
    (∫ s in planarAperture2D L_x L_y, f s ∂(planarApertureMeasure L_x L_y)) =
      ∫ u in rect2D L_x L_y, f (embedXY u) := by
  rw [restrict_planarApertureMeasure_planarAperture2D, planarApertureMeasure_def]
  exact integral_map measurable_embedXY.aemeasurable hf

/-! ### Generic `UnitAddTorus` Pushforward Engine -/

private noncomputable def torusRep (d : Type*) (z : UnitAddTorus d) : d → ℝ :=
  (UnitAddTorus.measurableEquivPiIoc (fun _ : d ↦ (-1 / 2 : ℝ)) z).1

private theorem measurable_torusRep (d : Type*) : Measurable (torusRep d) :=
  measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc _).measurable

private theorem coe_torusRep_eq (d : Type*) (z : UnitAddTorus d) :
    (fun i : d ↦ (torusRep d z i : UnitAddCircle)) = z := by
  change (UnitAddTorus.measurableEquivPiIoc (fun _ : d ↦ (-1 / 2 : ℝ))).symm
    (UnitAddTorus.measurableEquivPiIoc (fun _ : d ↦ (-1 / 2 : ℝ)) z) = z
  exact (UnitAddTorus.measurableEquivPiIoc _).left_inv z

private theorem mFourier_torusRep (d : Type*) [Fintype d] (n : d → ℤ) (z : UnitAddTorus d) :
    UnitAddTorus.mFourier n z =
      Complex.exp (Complex.I * 2 * (Real.pi : ℂ) *
        ∑ i : d, ((n i : ℝ) * torusRep d z i : ℂ)) := by
  conv_lhs => rw [← coe_torusRep_eq d z]
  rw [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  simp_rw [fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  ring

private theorem map_torusRep_volume (d : Type*) [Fintype d] :
    Measure.map (torusRep d) (volume : Measure (UnitAddTorus d)) =
      (volume : Measure (d → ℝ)).restrict (Set.univ.pi fun _ ↦ Ioc (-1 / 2 : ℝ) (1 / 2)) := by
  have hmp := UnitAddTorus.measurePreserving_equivPiIoc (d := d) (fun _ : d ↦ (-1 / 2 : ℝ))
  have hvol : (volume : Measure (UnitAddTorus d)) =
      Measure.pi (fun _ : d ↦ AddCircle.haarAddCircle) :=
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle
  have h1 : Measure.map (UnitAddTorus.measurableEquivPiIoc (fun _ : d ↦ (-1 / 2 : ℝ)))
      (volume : Measure (UnitAddTorus d)) = Measure.comap Subtype.val volume := by
    rw [hvol]
    exact hmp.map_eq
  rw [show torusRep d = Subtype.val ∘ UnitAddTorus.measurableEquivPiIoc (fun _ : d ↦ (-1 / 2 : ℝ))
      from rfl, ← Measure.map_map measurable_subtype_coe
      (UnitAddTorus.measurableEquivPiIoc _).measurable, h1]
  have hmeas : MeasurableSet {x : d → ℝ | ∀ i : d, x i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} := by
    rw [show {x : d → ℝ | ∀ i : d, x i ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} =
        Set.univ.pi fun _ : d ↦ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) by ext; simp]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  erw [(MeasurableEmbedding.subtype_coe hmeas).map_comap, Subtype.range_coe]
  congr 1
  ext x
  simp [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]

private noncomputable def diagLM {d : Type*} [Fintype d] [DecidableEq d] (L : d → ℝ) :
    (d → ℝ) →ₗ[ℝ] (d → ℝ) :=
  Matrix.toLin' (Matrix.diagonal L)

private theorem diagLM_apply {d : Type*} [Fintype d] [DecidableEq d] (L : d → ℝ)
    (x : d → ℝ) (i : d) :
    diagLM L x i = L i * x i := by
  rw [diagLM, Matrix.toLin'_apply, Matrix.mulVec_diagonal]

private theorem det_diagLM {d : Type*} [Fintype d] [DecidableEq d] (L : d → ℝ) :
    LinearMap.det (diagLM L) = ∏ i : d, L i := by
  rw [diagLM, LinearMap.det_toLin', Matrix.det_diagonal]

private theorem continuous_diagLM {d : Type*} [Fintype d] [DecidableEq d] (L : d → ℝ) :
    Continuous (diagLM L) :=
  (diagLM L).continuous_of_finiteDimensional

private theorem map_diagLM_volume {d : Type*} [Fintype d] [DecidableEq d]
    {L : d → ℝ} (hL : ∀ i, 0 < L i) :
    Measure.map (diagLM L) (volume : Measure (d → ℝ)) =
      ENNReal.ofReal ((∏ i : d, L i)⁻¹) • (volume : Measure (d → ℝ)) := by
  have hdet_pos : 0 < LinearMap.det (diagLM L) := by
    rw [det_diagLM]
    exact Finset.prod_pos fun i _ ↦ hL i
  rw [Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hdet_pos.ne']
  rw [det_diagLM, abs_of_pos (inv_pos.mpr (Finset.prod_pos fun i _ ↦ hL i))]

private theorem unitIoc_ae_eq_unitIcc (d : Type*) [Fintype d] :
    (Set.univ.pi fun _ : d ↦ Ioc (-1 / 2 : ℝ) (1 / 2)) =ᵐ[(volume : Measure (d → ℝ))]
      Set.univ.pi fun _ : d ↦ Icc (-1 / 2 : ℝ) (1 / 2) := by
  rw [volume_pi]
  exact Measure.pi_Ioc_ae_eq_pi_Icc

private noncomputable def torusPullback {d : Type*}
    (A_T : ℝ) (Ψ : UnitAddTorus d → EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℂ) (z : UnitAddTorus d) : ℂ :=
  (Real.sqrt A_T : ℂ) * f (Ψ z)

private theorem isFiniteMeasure_of_torusPushforward {d : Type*} [Fintype d]
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    {A_T : ℝ} {Ψ : UnitAddTorus d → EuclideanSpace ℝ (Fin 3)}
    (hmap : μ.restrict S_T = ENNReal.ofReal A_T • Measure.map Ψ volume) :
    IsFiniteMeasure (μ.restrict S_T) := by
  rw [hmap]
  have : IsFiniteMeasure (Measure.map Ψ (volume : Measure (UnitAddTorus d))) :=
    Measure.isFiniteMeasure_map _ Ψ
  exact ⟨by
    change ENNReal.ofReal A_T * Measure.map Ψ (volume : Measure (UnitAddTorus d)) Set.univ < ⊤
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

private theorem map_torusPushforward_eq_inv_smul_restrict {d : Type*} [Fintype d]
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    {A_T : ℝ} (hA : 0 < A_T) {Ψ : UnitAddTorus d → EuclideanSpace ℝ (Fin 3)}
    (hmap : μ.restrict S_T = ENNReal.ofReal A_T • Measure.map Ψ volume) :
    Measure.map Ψ (volume : Measure (UnitAddTorus d)) =
      ENNReal.ofReal A_T⁻¹ • (μ.restrict S_T) := by
  rw [hmap, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hA.le), inv_mul_cancel₀ hA.ne',
    ENNReal.ofReal_one, one_smul]

private theorem memLp_torusPullback {d : Type*} [Fintype d]
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    {A_T : ℝ} (hA : 0 < A_T)
    {Ψ : UnitAddTorus d → EuclideanSpace ℝ (Fin 3)} (hΨ : Measurable Ψ)
    (hmap : μ.restrict S_T = ENNReal.ofReal A_T • Measure.map Ψ volume)
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : MemLp f 2 (μ.restrict S_T)) :
    MemLp (torusPullback A_T Ψ f) 2 (volume : Measure (UnitAddTorus d)) := by
  have hf_map : MemLp f 2 (Measure.map Ψ (volume : Measure (UnitAddTorus d))) := by
    rw [map_torusPushforward_eq_inv_smul_restrict hA hmap]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  have hcomp : MemLp (f ∘ Ψ) 2 (volume : Measure (UnitAddTorus d)) :=
    (memLp_map_measure_iff hf_map.aestronglyMeasurable hΨ.aemeasurable).mp hf_map
  have hconst := hcomp.const_smul (Real.sqrt A_T : ℂ)
  have heq : ((Real.sqrt A_T : ℂ) • (f ∘ Ψ)) = torusPullback A_T Ψ f := by
    ext z
    simp [torusPullback, smul_eq_mul]
  rwa [heq] at hconst

private theorem mFourierCoeff_torusPullback_eq {d : Type*} [Fintype d]
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    {A_T : ℝ} (hA : 0 < A_T) (L₀ : Fin 3 → ℝ)
    (lift : (d → ℤ) → (Fin 3 → ℤ))
    {Ψ : UnitAddTorus d → EuclideanSpace ℝ (Fin 3)} (hΨ : Measurable Ψ)
    (hmap : μ.restrict S_T = ENNReal.ofReal A_T • Measure.map Ψ volume)
    (hbasis : ∀ n z, fourierBasis3D A_T L₀ (lift n) (Ψ z) =
      (1 / (Real.sqrt A_T : ℂ)) * UnitAddTorus.mFourier n z)
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : MemLp f 2 (μ.restrict S_T))
    (n : d → ℤ) :
    UnitAddTorus.mFourierCoeff (torusPullback A_T Ψ f) n =
      fourierProj3D μ S_T A_T L₀ f (lift n) := by
  have : IsFiniteMeasure (μ.restrict S_T) := isFiniteMeasure_of_torusPushforward hmap
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have h1 :
      (fun z : UnitAddTorus d ↦
        UnitAddTorus.mFourier (-n) z • torusPullback A_T Ψ f z) =
      fun z ↦ (A_T : ℂ) * (star (fourierBasis3D A_T L₀ (lift n) (Ψ z)) * f (Ψ z)) := by
    ext z
    rw [smul_eq_mul, UnitAddTorus.mFourier_neg, torusPullback]
    have hb := congrArg star (hbasis n z)
    simp only [star_mul', star_div₀, star_one, Complex.star_def, Complex.conj_ofReal] at hb
    have hsqrt_ne : (Real.sqrt A_T : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hA)
    have hm : (Real.sqrt A_T : ℂ) * (Real.sqrt A_T : ℂ) = (A_T : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt hA.le
    calc
      (starRingEnd ℂ) (UnitAddTorus.mFourier n z) * ((Real.sqrt A_T : ℂ) * f (Ψ z))
          = ((Real.sqrt A_T : ℂ) * (1 / (Real.sqrt A_T : ℂ)) *
              (starRingEnd ℂ) (UnitAddTorus.mFourier n z)) * ((Real.sqrt A_T : ℂ) * f (Ψ z)) := by
            rw [mul_one_div_cancel hsqrt_ne, one_mul]
      _ = ((Real.sqrt A_T : ℂ) * (Real.sqrt A_T : ℂ)) *
            ((1 / (Real.sqrt A_T : ℂ) * (starRingEnd ℂ) (UnitAddTorus.mFourier n z)) *
              f (Ψ z)) := by ring
      _ = (A_T : ℂ) * (star (fourierBasis3D A_T L₀ (lift n) (Ψ z)) * f (Ψ z)) := by
            rw [hm, ← hb]
            rfl
  rw [h1, integral_const_mul]
  have hint_fn : Integrable (fun s ↦ star (fourierBasis3D A_T L₀ (lift n) s) * f s)
      (μ.restrict S_T) :=
    integrableOn_star_fourierBasis3D_smul_of_memLp hA L₀ hf (lift n)
  have hint_map : Integrable (fun s ↦ star (fourierBasis3D A_T L₀ (lift n) s) * f s)
      (Measure.map Ψ (volume : Measure (UnitAddTorus d))) := by
    rw [map_torusPushforward_eq_inv_smul_restrict hA hmap]
    exact hint_fn.smul_measure ENNReal.ofReal_ne_top
  rw [← integral_map hΨ.aemeasurable hint_map.aestronglyMeasurable, fourierProj3D_def]
  change (A_T : ℂ) *
      ∫ s, star (fourierBasis3D A_T L₀ (lift n) s) * f s
        ∂(Measure.map Ψ (volume : Measure (UnitAddTorus d))) =
    ∫ s, star (fourierBasis3D A_T L₀ (lift n) s) * f s ∂(μ.restrict S_T)
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal hA.le, Complex.real_smul]

private theorem orthonormal_of_torusPushforward {d : Type*} [Fintype d]
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    {A_T : ℝ} (hA : 0 < A_T) (L₀ : Fin 3 → ℝ)
    (lift : (d → ℤ) → (Fin 3 → ℤ))
    {Ψ : UnitAddTorus d → EuclideanSpace ℝ (Fin 3)} (hΨ : Measurable Ψ)
    (hmap : μ.restrict S_T = ENNReal.ofReal A_T • Measure.map Ψ volume)
    (hbasis : ∀ n z, fourierBasis3D A_T L₀ (lift n) (Ψ z) =
      (1 / (Real.sqrt A_T : ℂ)) * UnitAddTorus.mFourier n z)
    (m n : d → ℤ) :
    (∫ s in S_T,
      star (fourierBasis3D A_T L₀ (lift m) s) * fourierBasis3D A_T L₀ (lift n) s ∂μ) =
      if m = n then 1 else 0 := by
  have hcont :
      Continuous fun s ↦ star (fourierBasis3D A_T L₀ (lift m) s) *
        fourierBasis3D A_T L₀ (lift n) s :=
    (continuous_star.comp (continuous_fourierBasis3D' A_T L₀ (lift m))).mul
      (continuous_fourierBasis3D' A_T L₀ (lift n))
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal hA.le, Complex.real_smul,
    integral_map hΨ.aemeasurable hcont.aestronglyMeasurable]
  have hfn :
      (fun z : UnitAddTorus d ↦
        star (fourierBasis3D A_T L₀ (lift m) (Ψ z)) *
          fourierBasis3D A_T L₀ (lift n) (Ψ z)) =
      fun z ↦ (1 / (A_T : ℂ)) * (star (UnitAddTorus.mFourier m z) * UnitAddTorus.mFourier n z) := by
    ext z
    rw [hbasis m z, hbasis n z]
    have hm_sq : (1 / (Real.sqrt A_T : ℂ)) * (1 / (Real.sqrt A_T : ℂ)) = 1 / (A_T : ℂ) := by
      have hs : (Real.sqrt A_T : ℂ) * (Real.sqrt A_T : ℂ) = (A_T : ℂ) := by
        norm_cast
        exact Real.mul_self_sqrt hA.le
      rw [div_mul_div_comm, one_mul, hs]
    rw [star_mul', star_div₀, star_one, Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def]
    calc
      (1 / (Real.sqrt A_T : ℂ)) * star (UnitAddTorus.mFourier m z) *
          ((1 / (Real.sqrt A_T : ℂ)) * UnitAddTorus.mFourier n z)
          = ((1 / (Real.sqrt A_T : ℂ)) * (1 / (Real.sqrt A_T : ℂ))) *
              (star (UnitAddTorus.mFourier m z) * UnitAddTorus.mFourier n z) := by ring
      _ = (1 / (A_T : ℂ)) * (star (UnitAddTorus.mFourier m z) * UnitAddTorus.mFourier n z) := by
          rw [hm_sq]
  rw [hfn, MeasureTheory.integral_const_mul (1 / (A_T : ℂ)), ← mul_assoc,
    mul_one_div_cancel (Complex.ofReal_ne_zero.mpr hA.ne'), one_mul]
  have horth := (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := d))) m n
  have hinner :
      (∫ z : UnitAddTorus d,
        star (UnitAddTorus.mFourier m z) * UnitAddTorus.mFourier n z ∂volume) =
        ⟪UnitAddTorus.mFourierLp (d := d) 2 m, UnitAddTorus.mFourierLp (d := d) 2 n⟫_ℂ := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    dsimp only [UnitAddTorus.mFourierLp]
    rw [ContinuousMap.inner_toLp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [Complex.star_def, mul_comm]
  rw [hinner, horth]

private theorem hasSum_prod_of_torusPushforward {d : Type*} [Fintype d]
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    {A_T : ℝ} (hA : 0 < A_T) (L₀ : Fin 3 → ℝ)
    (lift : (d → ℤ) → (Fin 3 → ℤ))
    {Ψ : UnitAddTorus d → EuclideanSpace ℝ (Fin 3)} (hΨ : Measurable Ψ)
    (hmap : μ.restrict S_T = ENNReal.ofReal A_T • Measure.map Ψ volume)
    (hbasis : ∀ n z, fourierBasis3D A_T L₀ (lift n) (Ψ z) =
      (1 / (Real.sqrt A_T : ℂ)) * UnitAddTorus.mFourier n z)
    {f g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : MemLp f 2 (μ.restrict S_T)) (hg : MemLp g 2 (μ.restrict S_T)) :
    HasSum
      (fun n : d → ℤ ↦
        star (fourierProj3D μ S_T A_T L₀ f (lift n)) * fourierProj3D μ S_T A_T L₀ g (lift n))
      (∫ s in S_T, star (f s) * g s ∂μ) := by
  let ν : Measure (UnitAddTorus d) := Measure.pi fun _ ↦ AddCircle.haarAddCircle
  have hν : (volume : Measure (UnitAddTorus d)) = ν :=
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle
  have hpf_vol := memLp_torusPullback hA hΨ hmap hf
  have hpg_vol := memLp_torusPullback hA hΨ hmap hg
  have hpf : MemLp (torusPullback A_T Ψ f) 2 ν := by rwa [← hν]
  have hpg : MemLp (torusPullback A_T Ψ g) 2 ν := by rwa [← hν]
  let fp := hpf.toLp (torusPullback A_T Ψ f)
  let gp := hpg.toLp (torusPullback A_T Ψ g)
  have hsum := UnitAddTorus.hasSum_prod_mFourierCoeff (d := d) fp gp
  have hcoeff_f (n : d → ℤ) :
      UnitAddTorus.mFourierCoeff fp n = fourierProj3D μ S_T A_T L₀ f (lift n) := by
    rw [← mFourierCoeff_torusPullback_eq hA L₀ lift hΨ hmap hbasis hf n]
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    refine integral_congr_ae ?_
    have hae : (fp : UnitAddTorus d → ℂ) =ᵐ[volume] torusPullback A_T Ψ f := by
      rw [hν]
      exact hpf.coeFn_toLp
    filter_upwards [hae] with z hz
    rw [hz]
  have hcoeff_g (n : d → ℤ) :
      UnitAddTorus.mFourierCoeff gp n = fourierProj3D μ S_T A_T L₀ g (lift n) := by
    rw [← mFourierCoeff_torusPullback_eq hA L₀ lift hΨ hmap hbasis hg n]
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    refine integral_congr_ae ?_
    have hae : (gp : UnitAddTorus d → ℂ) =ᵐ[volume] torusPullback A_T Ψ g := by
      rw [hν]
      exact hpg.coeFn_toLp
    filter_upwards [hae] with z hz
    rw [hz]
  have hint_lhs :
      (∫ z : UnitAddTorus d, conj (fp z) * gp z ∂ν) =
        ∫ s in S_T, star (f s) * g s ∂μ := by
    have h1 :
        (∫ z : UnitAddTorus d, conj (fp z) * gp z ∂ν) =
          ∫ z : UnitAddTorus d,
            star (torusPullback A_T Ψ f z) * torusPullback A_T Ψ g z ∂volume := by
      have hint_ae :
          (∫ z : UnitAddTorus d, conj (fp z) * gp z ∂ν) =
            ∫ z : UnitAddTorus d,
              star (torusPullback A_T Ψ f z) * torusPullback A_T Ψ g z ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hpf.coeFn_toLp, hpg.coeFn_toLp] with z hzf hzg
        rw [hzf, hzg, Complex.star_def]
      rw [hν]
      exact hint_ae
    rw [h1]
    have h2 :
        (fun z : UnitAddTorus d ↦
          star (torusPullback A_T Ψ f z) * torusPullback A_T Ψ g z) =
        fun z ↦ (A_T : ℂ) * (star (f (Ψ z)) * g (Ψ z)) := by
      ext z
      simp only [torusPullback, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hm : (Real.sqrt A_T : ℂ) * (Real.sqrt A_T : ℂ) = (A_T : ℂ) := by
        norm_cast
        exact Real.mul_self_sqrt hA.le
      calc
        (Real.sqrt A_T : ℂ) * (starRingEnd ℂ) (f (Ψ z)) * ((Real.sqrt A_T : ℂ) * g (Ψ z))
            = ((Real.sqrt A_T : ℂ) * (Real.sqrt A_T : ℂ)) *
                ((starRingEnd ℂ) (f (Ψ z)) * g (Ψ z)) := by ring
        _ = (A_T : ℂ) * ((starRingEnd ℂ) (f (Ψ z)) * g (Ψ z)) := by rw [hm]
    rw [h2, integral_const_mul]
    have hprod_int : Integrable (fun s ↦ star (f s) * g s) (μ.restrict S_T) := by
      let f_conj : EuclideanSpace ℝ (Fin 3) → ℂ := fun s ↦ star (f s)
      have hf_conj : MemLp f_conj 2 (μ.restrict S_T) :=
        Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf
      exact hf_conj.integrable_mul hg
    have hprod_map : Integrable (fun s ↦ star (f s) * g s)
        (Measure.map Ψ (volume : Measure (UnitAddTorus d))) := by
      rw [map_torusPushforward_eq_inv_smul_restrict hA hmap]
      exact hprod_int.smul_measure ENNReal.ofReal_ne_top
    rw [← integral_map hΨ.aemeasurable hprod_map.aestronglyMeasurable]
    change (A_T : ℂ) *
        ∫ s, star (f s) * g s ∂(Measure.map Ψ (volume : Measure (UnitAddTorus d))) =
      ∫ s, star (f s) * g s ∂(μ.restrict S_T)
    rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal hA.le, Complex.real_smul]
  have hsum' :
      HasSum
        (fun n : d → ℤ ↦
          star (UnitAddTorus.mFourierCoeff fp n) * UnitAddTorus.mFourierCoeff gp n)
        (∫ s in S_T, star (f s) * g s ∂μ) := by
    rw [← hint_lhs]
    exact hsum
  refine hsum'.congr_fun fun n ↦ ?_
  rw [hcoeff_f n, hcoeff_g n, Complex.star_def]

private theorem hasSum_sq_of_torusPushforward {d : Type*} [Fintype d]
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    {A_T : ℝ} (hA : 0 < A_T) (L₀ : Fin 3 → ℝ)
    (lift : (d → ℤ) → (Fin 3 → ℤ))
    {Ψ : UnitAddTorus d → EuclideanSpace ℝ (Fin 3)} (hΨ : Measurable Ψ)
    (hmap : μ.restrict S_T = ENNReal.ofReal A_T • Measure.map Ψ volume)
    (hbasis : ∀ n z, fourierBasis3D A_T L₀ (lift n) (Ψ z) =
      (1 / (Real.sqrt A_T : ℂ)) * UnitAddTorus.mFourier n z)
    {θ_k : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (hθ : MemLp θ_k 2 (μ.restrict S_T)) :
    HasSum (fun n : d → ℤ ↦ ‖fourierProj3D μ S_T A_T L₀ θ_k (lift n)‖ ^ 2)
      (patternPower μ S_T θ_k) := by
  have : IsFiniteMeasure (μ.restrict S_T) := isFiniteMeasure_of_torusPushforward hmap
  have hcoord : ∀ i : Fin 3,
      HasSum (fun n : d → ℤ ↦ ‖fourierProj3D μ S_T A_T L₀ θ_k (lift n) i‖ ^ 2)
        (∫ s in S_T, ‖θ_k s i‖ ^ 2 ∂μ) := by
    intro i
    have hθi := memLp_coord_of_memLp hθ i
    have hprod := hasSum_prod_of_torusPushforward hA L₀ lift hΨ hmap hbasis hθi hθi
    have hre := Complex.reCLM.hasSum hprod
    have hcongr :
        (fun n : d → ℤ ↦
          Complex.reCLM
            (star (fourierProj3D μ S_T A_T L₀ (fun s ↦ θ_k s i) (lift n)) *
              fourierProj3D μ S_T A_T L₀ (fun s ↦ θ_k s i) (lift n))) =
        fun n ↦ ‖fourierProj3D μ S_T A_T L₀ θ_k (lift n) i‖ ^ 2 := by
      ext n
      rw [Complex.reCLM_apply, ← fourierProj3D_coord hA L₀ hθ (lift n) i, Complex.star_def,
        mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hint_re :
        Complex.reCLM (∫ s in S_T, star (θ_k s i) * θ_k s i ∂μ) =
          ∫ s in S_T, ‖θ_k s i‖ ^ 2 ∂μ := by
      have hint_star : IntegrableOn (fun s ↦ star (θ_k s i) * θ_k s i) S_T μ :=
        (Complex.conjCLE.toContinuousLinearMap.comp_memLp' hθi).integrable_mul hθi
      rw [← Complex.reCLM.integral_comp_comm hint_star]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only
      rw [Complex.reCLM_apply, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hint_re] at hre
    exact hre.congr_fun fun n ↦ (congrFun hcongr n).symm
  have hsum := hasSum_sum (s := Finset.univ) fun i _ ↦ hcoord i
  have hfun :
      (fun n : d → ℤ ↦ ∑ i : Fin 3, ‖fourierProj3D μ S_T A_T L₀ θ_k (lift n) i‖ ^ 2) =
        fun n ↦ ‖fourierProj3D μ S_T A_T L₀ θ_k (lift n)‖ ^ 2 := by
    ext n
    exact (EuclideanSpace.norm_sq_eq _).symm
  have hint_sum :
      (∑ i : Fin 3, ∫ s in S_T, ‖θ_k s i‖ ^ 2 ∂μ) = patternPower μ S_T θ_k := by
    have hint_i : ∀ i : Fin 3, IntegrableOn (fun s ↦ ‖θ_k s i‖ ^ 2) S_T μ :=
      fun i ↦ integrableOn_norm_sq_of_memLp (memLp_coord_of_memLp hθ i)
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint_i i, patternPower_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    exact (EuclideanSpace.norm_sq_eq (θ_k s)).symm
  rw [hint_sum] at hsum
  exact hsum.congr_fun fun n ↦ (congrFun hfun n).symm

private theorem hasSum_channelGainVec_of_torusPushforward {d : Type*} [Fintype d]
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {S_T : Set (EuclideanSpace ℝ (Fin 3))}
    {A_T : ℝ} (hA : 0 < A_T) (L₀ : Fin 3 → ℝ)
    (lift : (d → ℤ) → (Fin 3 → ℤ))
    {Ψ : UnitAddTorus d → EuclideanSpace ℝ (Fin 3)} (hΨ : Measurable Ψ)
    (hmap : μ.restrict S_T = ENNReal.ofReal A_T • Measure.map Ψ volume)
    (hbasis : ∀ n z, fourierBasis3D A_T L₀ (lift n) (Ψ z) =
      (1 / (Real.sqrt A_T : ℂ)) * UnitAddTorus.mFourier n z)
    {G_k : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ}
    {θ_j : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (hG : MemLp G_k 2 (μ.restrict S_T)) (hθ : MemLp θ_j 2 (μ.restrict S_T)) :
    HasSum
      (fun n : d → ℤ ↦
        matVecMul (greenFourierCoeff μ S_T A_T L₀ G_k (lift n))
          (fourierProj3D μ S_T A_T L₀ θ_j (lift n)))
      (channelGainVec μ S_T G_k θ_j) := by
  have : IsFiniteMeasure (μ.restrict S_T) := isFiniteMeasure_of_torusPushforward hmap
  have hcomp : ∀ i : Fin 3,
      HasSum
        (fun n : d → ℤ ↦
          matVecMul (greenFourierCoeff μ S_T A_T L₀ G_k (lift n))
            (fourierProj3D μ S_T A_T L₀ θ_j (lift n)) i)
        (channelGainVec μ S_T G_k θ_j i) := by
    intro i
    have hterm : ∀ l : Fin 3,
        HasSum
          (fun n : d → ℤ ↦
            greenFourierCoeff μ S_T A_T L₀ G_k (lift n) i l *
              fourierProj3D μ S_T A_T L₀ θ_j (lift n) l)
          (∫ s in S_T, G_k s i l * θ_j s l ∂μ) := by
      intro l
      have hG_il := memLp_star_matrixEntry_of_memLp hG i l
      have hθ_l := memLp_coord_of_memLp hθ l
      have hprod := hasSum_prod_of_torusPushforward hA L₀ lift hΨ hmap hbasis hG_il hθ_l
      have heq_l :
          (∫ s in S_T, star (star (G_k s i l)) * θ_j s l ∂μ) =
            ∫ s in S_T, G_k s i l * θ_j s l ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun s ↦
          congrArg (· * θ_j s l) (star_star (G_k s i l)))
      rw [← heq_l]
      exact hprod.congr_fun fun n ↦ by
        rw [greenFourierCoeff_entry hA L₀ hG (lift n) i l,
          fourierProj3D_coord hA L₀ hθ (lift n) l]
    have hsum := hasSum_sum (s := Finset.univ) fun l _ ↦ hterm l
    have hfun :
        (fun n : d → ℤ ↦
          ∑ l : Fin 3,
            greenFourierCoeff μ S_T A_T L₀ G_k (lift n) i l *
              fourierProj3D μ S_T A_T L₀ θ_j (lift n) l) =
          fun n ↦
            matVecMul (greenFourierCoeff μ S_T A_T L₀ G_k (lift n))
              (fourierProj3D μ S_T A_T L₀ θ_j (lift n)) i := by
      ext n
      simp [matVecMul_apply, mulVec, dotProduct]
    have hint_l : ∀ l : Fin 3, IntegrableOn (fun s ↦ G_k s i l * θ_j s l) S_T μ := by
      intro l
      exact ((matrixEntryCLM i l).comp_memLp' hG).integrable_mul (memLp_coord_of_memLp hθ l)
    have hint_eq :
        (∑ l : Fin 3, ∫ s in S_T, G_k s i l * θ_j s l ∂μ) =
          channelGainVec μ S_T G_k θ_j i := by
      rw [← MeasureTheory.integral_finsetSum Finset.univ fun l _ ↦ hint_l l, channelGainVec_def]
      have hint_mat := integrableOn_matVecMul_of_memLp_two hG hθ
      have hcomm := (coordProjCLM i).integral_comp_comm hint_mat
      change (∫ s in S_T, ∑ l : Fin 3, G_k s i l * θ_j s l ∂μ) =
        coordProjCLM i (∫ s in S_T, matVecMul (G_k s) (θ_j s) ∂μ)
      rw [← hcomm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      change ∑ l : Fin 3, G_k s i l * θ_j s l = (matVecMul (G_k s) (θ_j s)) i
      rw [matVecMul_apply]
      rfl
    rw [hint_eq, hfun] at hsum
    exact hsum
  have hvec : ∀ i : Fin 3,
      HasSum
        (fun n : d → ℤ ↦
          (matVecMul (greenFourierCoeff μ S_T A_T L₀ G_k (lift n))
            (fourierProj3D μ S_T A_T L₀ θ_j (lift n)) i) • EuclideanSpace.single i (1 : ℂ))
        ((channelGainVec μ S_T G_k θ_j i) • EuclideanSpace.single i (1 : ℂ)) := by
    intro i
    let smulCLM : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (EuclideanSpace.single i (1 : ℂ))
    exact smulCLM.hasSum (hcomp i)
  have hsum := hasSum_sum (s := Finset.univ) fun i _ ↦ hvec i
  have heq_target :
      (∑ i : Fin 3, (channelGainVec μ S_T G_k θ_j i) • EuclideanSpace.single i (1 : ℂ)) =
        channelGainVec μ S_T G_k θ_j := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_three]
  rw [heq_target] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  ext j
  fin_cases j <;> simp [Fin.sum_univ_three]

/-! ### 3D Rectangular Box `apertureBox3D L` Fourier Theory -/

theorem measurableSet_apertureBox3D (L : Fin 3 → ℝ) : MeasurableSet (apertureBox3D L) := by
  have heq : apertureBox3D L =
      {s : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |s i| ≤ L i / 2} := by
    ext s; exact mem_apertureBox3D_iff L s
  rw [heq]
  have hclosed : IsClosed {s : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |s i| ≤ L i / 2} := by
    have : {s : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, |s i| ≤ L i / 2} =
        ⋂ i : Fin 3, {s : EuclideanSpace ℝ (Fin 3) | |s i| ≤ L i / 2} := by
      ext s; simp
    rw [this]
    refine isClosed_iInter fun i ↦ ?_
    exact isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ i)) continuous_const
  exact hclosed.measurableSet

theorem isCompact_apertureBox3D (L : Fin 3 → ℝ) : IsCompact (apertureBox3D L) := by
  have heq : apertureBox3D L =
      (@WithLp.toLp 2 (Fin 3 → ℝ)) '' (Set.univ.pi fun i ↦ Icc (-L i / 2) (L i / 2)) := by
    ext s
    rw [mem_apertureBox3D_iff]
    constructor
    · intro h
      refine ⟨s.ofLp, fun i _ ↦ ?_, rfl⟩
      simpa [abs_le, neg_div] using h i
    · rintro ⟨x, hx, rfl⟩ i
      simpa [abs_le, neg_div] using hx i (Set.mem_univ i)
  rw [heq]
  have hcomp : IsCompact (Set.univ.pi fun i : Fin 3 ↦ Icc (-L i / 2) (L i / 2)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hcomp.image (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ))

theorem volume_apertureBox3D_ne_top (L : Fin 3 → ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))) (apertureBox3D L) ≠ ⊤ :=
  (isCompact_apertureBox3D L).measure_lt_top.ne

/-- The 3D Lebesgue volume of `apertureBox3D L` equals $L_x L_y L_z$ for $L_x, L_y, L_z \ge 0$. -/
theorem volume_real_apertureBox3D {L : Fin 3 → ℝ} (hL : ∀ i, 0 ≤ L i) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (apertureBox3D L) = L 0 * L 1 * L 2 := by
  have hpre :
      apertureBox3D L =
        (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' (Set.univ.pi fun i ↦ Icc (-L i / 2) (L i / 2)) := by
    ext s
    rw [Set.mem_preimage, Set.mem_univ_pi, mem_apertureBox3D_iff]
    refine forall_congr' fun i ↦ ?_
    simp [abs_le, neg_div]
  rw [Measure.real, hpre, (PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
  rw [volume_pi, Measure.pi_pi, Fin.prod_univ_three]
  simp only [Real.volume_Icc]
  have hsub (i : Fin 3) : L i / 2 - (-L i / 2) = L i := by ring
  rw [hsub 0, hsub 1, hsub 2, ← ENNReal.ofReal_mul (hL 0),
    ← ENNReal.ofReal_mul (mul_nonneg (hL 0) (hL 1)),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (hL 0) (hL 1)) (hL 2))]

private noncomputable def torusToBox3D (L : Fin 3 → ℝ) (z : UnitAddTorus (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (diagLM L (torusRep (Fin 3) z))

private theorem measurable_torusToBox3D (L : Fin 3 → ℝ) : Measurable (torusToBox3D L) :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    (continuous_diagLM L)).measurable.comp (measurable_torusRep (Fin 3))

private theorem fourierBasis3D_torusToBox3D (A_T : ℝ) {L : Fin 3 → ℝ} (hL : ∀ i, 0 < L i)
    (n : Fin 3 → ℤ) (z : UnitAddTorus (Fin 3)) :
    fourierBasis3D A_T L n (torusToBox3D L z) =
      (1 / (Real.sqrt A_T : ℂ)) * UnitAddTorus.mFourier n z := by
  rw [fourierBasis3D_def, mFourier_torusRep (Fin 3) n z]
  congr 3
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : torusToBox3D L z i = L i * torusRep (Fin 3) z i := by
    change (WithLp.toLp 2 (diagLM L (torusRep (Fin 3) z))).ofLp i = L i * torusRep (Fin 3) z i
    rw [PiLp.toLp_apply, diagLM_apply]
  have hLi : (L i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hL i).ne'
  rw [hs]
  push_cast
  field_simp [hLi]

private theorem restrict_volume_apertureBox3D_eq {A_T : ℝ} {L : Fin 3 → ℝ}
    (hL : ∀ i, 0 < L i) (hA : A_T = L 0 * L 1 * L 2) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict (apertureBox3D L) =
      ENNReal.ofReal A_T • Measure.map (torusToBox3D L) volume := by
  let Φ : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3) := fun x ↦ WithLp.toLp 2 (diagLM L x)
  have hΦ_meas : Measurable Φ :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_diagLM L)).measurable
  have hprod : (∏ i : Fin 3, L i) = A_T := by
    rw [Fin.prod_univ_three, hA]
  have hA_pos : 0 < A_T := by rw [← hprod]; exact Finset.prod_pos fun i _ ↦ hL i
  have htoLp_meas : AEMeasurable (@WithLp.toLp 2 (Fin 3 → ℝ)) volume :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.aemeasurable
  have hmap_Φ :
      Measure.map Φ (volume : Measure (Fin 3 → ℝ)) =
        ENNReal.ofReal A_T⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
    rw [show Φ = (@WithLp.toLp 2 (Fin 3 → ℝ)) ∘ diagLM L from rfl,
      ← Measure.map_map (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable
        (continuous_diagLM L).measurable,
      map_diagLM_volume hL, hprod, Measure.map_smul _ htoLp_meas,
      (PiLp.volume_preserving_toLp (ι := Fin 3)).map_eq]
  have hpre :
      Φ ⁻¹' apertureBox3D L = Set.univ.pi fun _ : Fin 3 ↦ Icc (-1 / 2 : ℝ) (1 / 2) := by
    ext x
    simp only [Set.mem_preimage, mem_apertureBox3D_iff, Set.mem_univ_pi, Set.mem_Icc, Φ,
      diagLM_apply]
    constructor
    · intro h i
      have hi := h i
      have hLi := hL i
      rw [abs_mul, abs_of_pos hLi] at hi
      have hdiv : |x i| ≤ 1 / 2 := by
        rw [le_div_iff₀ (by norm_num)]
        have hmul : L i * (|x i| * 2) ≤ L i * 1 := by linarith
        exact (mul_le_mul_iff_of_pos_left hLi).mp hmul
      have hdiv' := abs_le.mp hdiv
      exact ⟨by linarith, by linarith⟩
    · intro h i
      have hLi := hL i
      have hxi : |x i| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [(h i).1], by linarith [(h i).2]⟩
      rw [abs_mul, abs_of_pos hLi]
      calc
        L i * |x i| ≤ L i * (1 / 2) := mul_le_mul_of_nonneg_left hxi hLi.le
        _ = L i / 2 := by ring
  have hres := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 3)) ↦ ν.restrict (apertureBox3D L))
    hmap_Φ
  rw [Measure.restrict_map hΦ_meas (measurableSet_apertureBox3D L), hpre,
    ← Measure.restrict_congr_set (unitIoc_ae_eq_unitIcc (Fin 3)),
    ← map_torusRep_volume (Fin 3),
    Measure.map_map hΦ_meas (measurable_torusRep (Fin 3))] at hres
  have hsm :
      ((ENNReal.ofReal A_T⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin 3)))).restrict
          (apertureBox3D L)) =
        ENNReal.ofReal A_T⁻¹ •
          ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict (apertureBox3D L)) :=
    Measure.restrict_smul _ _ _
  rw [hsm] at hres
  have hmul := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 3)) ↦ ENNReal.ofReal A_T • ν) hres
  rw [smul_smul, ← ENNReal.ofReal_mul hA_pos.le, mul_inv_cancel₀ hA_pos.ne', ENNReal.ofReal_one,
    one_smul] at hmul
  exact hmul.symm

/-- **3D Rectangular Box Mode Orthonormality**: On the 3D bounding box `apertureBox3D L` with
Lebesgue volume and $A_{\mathrm{T}} = L_x L_y L_z > 0$, the entire infinite 3D Fourier basis
$\{\Psi_{\mathbf{n}}\}_{\mathbf{n} \in \mathbb{Z}^3}$ forms an orthonormal mode set. -/
theorem isOrthonormalModeSet_volume_apertureBox3D {A_T : ℝ} {L : Fin 3 → ℝ}
    (hL : ∀ i, 0 < L i) (hA : A_T = L 0 * L 1 * L 2) :
    IsOrthonormalModeSet (volume : Measure (EuclideanSpace ℝ (Fin 3))) (apertureBox3D L)
      A_T L univ := by
  have hA_pos : 0 < A_T := by rw [hA]; exact mul_pos (mul_pos (hL 0) (hL 1)) (hL 2)
  rw [isOrthonormalModeSet_def]
  intro m _ n _
  exact orthonormal_of_torusPushforward hA_pos L id (measurable_torusToBox3D L)
    (restrict_volume_apertureBox3D_eq hL hA) (fourierBasis3D_torusToBox3D A_T hL) m n

/-- **3D Box Corollary 2 (`HasSum` form)**: On `(apertureBox3D L, volume)` with
$A_{\mathrm{T}} = L_x L_y L_z > 0$, every square-integrable pattern $\bm{\theta}_k \in
L^2(\mathcal{S}_{\mathrm{T}})$ satisfies Parseval's identity
$\sum_{\mathbf{n} \in \mathbb{Z}^3} \|\mathbf{w}_{k,\mathbf{n}}\|^2 =
\int_{\mathcal{S}_{\mathrm{T}}} \|\bm{\theta}_k(\mathbf{s})\|^2\,\mathrm{d}\mathbf{s}$. -/
theorem hasSum_sq_fourierProj3D_apertureBox3D {A_T : ℝ} {L : Fin 3 → ℝ}
    (hL : ∀ i, 0 < L i) (hA : A_T = L 0 * L 1 * L 2)
    {θ_k : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (hθ : MemLp θ_k 2 ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict (apertureBox3D L))) :
    HasSum
      (fun n : Fin 3 → ℤ ↦
        ‖fourierProj3D (volume : Measure (EuclideanSpace ℝ (Fin 3))) (apertureBox3D L)
          A_T L θ_k n‖ ^ 2)
      (patternPower (volume : Measure (EuclideanSpace ℝ (Fin 3))) (apertureBox3D L) θ_k) := by
  have hA_pos : 0 < A_T := by rw [hA]; exact mul_pos (mul_pos (hL 0) (hL 1)) (hL 2)
  exact hasSum_sq_of_torusPushforward hA_pos L id (measurable_torusToBox3D L)
    (restrict_volume_apertureBox3D_eq hL hA) (fourierBasis3D_torusToBox3D A_T hL) hθ

/-- **Corollary 2 (Continuous-discrete transformation for power constraint, 3D $L^2$ form)**:
On `(apertureBox3D L, volume)` with $A_{\mathrm{T}} = L_x L_y L_z > 0$, for every
$\bm{\theta}_k \in L^2(\mathcal{S}_{\mathrm{T}})$,
$\int_{\mathcal{S}_{\mathrm{T}}} \|\bm{\theta}_k(\mathbf{s})\|^2\,\mathrm{d}\mathbf{s} =
\sum_{\mathbf{n} \in \mathbb{Z}^3} \|\mathbf{w}_{k,\mathbf{n}}\|^2$. -/
theorem patternPower_eq_tsum_fourierProj3D_apertureBox3D {A_T : ℝ} {L : Fin 3 → ℝ}
    (hL : ∀ i, 0 < L i) (hA : A_T = L 0 * L 1 * L 2)
    {θ_k : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (hθ : MemLp θ_k 2 ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict (apertureBox3D L))) :
    patternPower (volume : Measure (EuclideanSpace ℝ (Fin 3))) (apertureBox3D L) θ_k =
      ∑' n : Fin 3 → ℤ,
        ‖fourierProj3D (volume : Measure (EuclideanSpace ℝ (Fin 3))) (apertureBox3D L)
          A_T L θ_k n‖ ^ 2 :=
  (hasSum_sq_fourierProj3D_apertureBox3D hL hA hθ).tsum_eq.symm

/-- **3D Box Corollary 1 (`HasSum` form)**: On `(apertureBox3D L, volume)` with
$A_{\mathrm{T}} = L_x L_y L_z > 0$, for any square-integrable dyadic Green tensor $\mathbf{G}_k$
and pattern $\bm{\theta}_j \in L^2(\mathcal{S}_{\mathrm{T}})$, the series
$\sum_{\mathbf{n} \in \mathbb{Z}^3} \bm{\Omega}_{k,\mathbf{n}}\mathbf{w}_{j,\mathbf{n}}$
sums unconditionally to $\int_{\mathcal{S}_{\mathrm{T}}} \mathbf{G}_k(\mathbf{s})
\bm{\theta}_j(\mathbf{s})\,\mathrm{d}\mathbf{s}$. -/
theorem hasSum_channelGainVec_apertureBox3D {A_T : ℝ} {L : Fin 3 → ℝ}
    (hL : ∀ i, 0 < L i) (hA : A_T = L 0 * L 1 * L 2)
    {G_k : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ}
    {θ_j : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (hG : MemLp G_k 2 ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict (apertureBox3D L)))
    (hθ : MemLp θ_j 2 ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict (apertureBox3D L))) :
    HasSum
      (fun n : Fin 3 → ℤ ↦
        matVecMul
          (greenFourierCoeff (volume : Measure (EuclideanSpace ℝ (Fin 3)))
            (apertureBox3D L) A_T L G_k n)
          (fourierProj3D (volume : Measure (EuclideanSpace ℝ (Fin 3)))
            (apertureBox3D L) A_T L θ_j n))
      (channelGainVec (volume : Measure (EuclideanSpace ℝ (Fin 3))) (apertureBox3D L) G_k θ_j) := by
  have hA_pos : 0 < A_T := by rw [hA]; exact mul_pos (mul_pos (hL 0) (hL 1)) (hL 2)
  exact hasSum_channelGainVec_of_torusPushforward hA_pos L id (measurable_torusToBox3D L)
    (restrict_volume_apertureBox3D_eq hL hA) (fourierBasis3D_torusToBox3D A_T hL) hG hθ

/-- **Corollary 1 (Continuous-discrete transformation for electromagnetic waves, 3D $L^2$ form)**:
On `(apertureBox3D L, volume)` with $A_{\mathrm{T}} = L_x L_y L_z > 0$, for every
$\mathbf{G}_k, \bm{\theta}_j \in L^2(\mathcal{S}_{\mathrm{T}})$,
$\int_{\mathcal{S}_{\mathrm{T}}} \mathbf{G}_k(\mathbf{s})\bm{\theta}_j(\mathbf{s})\,
\mathrm{d}\mathbf{s} = \sum_{\mathbf{n} \in \mathbb{Z}^3} \bm{\Omega}_{k,\mathbf{n}}
\mathbf{w}_{j,\mathbf{n}}$. -/
theorem channelGainVec_eq_tsum_greenFourierCoeff_apertureBox3D {A_T : ℝ} {L : Fin 3 → ℝ}
    (hL : ∀ i, 0 < L i) (hA : A_T = L 0 * L 1 * L 2)
    {G_k : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ}
    {θ_j : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (hG : MemLp G_k 2 ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict (apertureBox3D L)))
    (hθ : MemLp θ_j 2 ((volume : Measure (EuclideanSpace ℝ (Fin 3))).restrict (apertureBox3D L))) :
    channelGainVec (volume : Measure (EuclideanSpace ℝ (Fin 3))) (apertureBox3D L) G_k θ_j =
      ∑' n : Fin 3 → ℤ,
        matVecMul
          (greenFourierCoeff (volume : Measure (EuclideanSpace ℝ (Fin 3)))
            (apertureBox3D L) A_T L G_k n)
          (fourierProj3D (volume : Measure (EuclideanSpace ℝ (Fin 3)))
            (apertureBox3D L) A_T L θ_j n) :=
  (hasSum_channelGainVec_apertureBox3D hL hA hG hθ).tsum_eq.symm

/-! ### 2D Planar Aperture `(planarAperture2D L_x L_y, planarApertureMeasure L_x L_y)` Theory -/

/-- Canonical lift $(n_x, n_y) \mapsto (n_x, n_y, 0)$ of 2D planar Fourier mode indices into
$\mathbb{Z}^3$. -/
@[nolint defsWithUnderscore]
def liftModeXY (n : Fin 2 → ℤ) : Fin 3 → ℤ :=
  ![n 0, n 1, 0]

theorem liftModeXY_def (n : Fin 2 → ℤ) :
    liftModeXY n = ![n 0, n 1, 0] := by
  rfl

@[simp, grind =]
theorem liftModeXY_two (n : Fin 2 → ℤ) : liftModeXY n 2 = 0 := by
  rfl

/-- Equivalence between `Fin 2 → ℤ` and the $n_z = 0$ planar mode slice
$\{\mathbf{n} \in \mathbb{Z}^3 \mid n_z = 0\}$. -/
@[nolint defsWithUnderscore]
def liftModeXYEquiv : (Fin 2 → ℤ) ≃ {n : Fin 3 → ℤ // n 2 = 0} where
  toFun n := ⟨liftModeXY n, rfl⟩
  invFun m := ![m.1 0, m.1 1]
  left_inv n := by
    ext i
    fin_cases i <;> rfl
  right_inv m := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact m.2.symm

@[simp]
theorem liftModeXYEquiv_apply (n : Fin 2 → ℤ) :
    (liftModeXYEquiv n).1 = liftModeXY n := by
  rfl

@[simp]
theorem liftModeXYEquiv_symm_apply (m : {n : Fin 3 → ℤ // n 2 = 0}) :
    liftModeXYEquiv.symm m = ![m.1 0, m.1 1] := by
  rfl

/-- Every mode in a zero-thickness box `modeBox3D ![N_x, N_y, 0]` satisfies $n_z = 0$. -/
theorem mem_modeBox3D_xy_eq_zero {N_x N_y : ℕ} {n : Fin 3 → ℤ}
    (hn : n ∈ modeBox3D ![N_x, N_y, 0]) : n 2 = 0 := by
  rw [mem_modeBox3D_iff] at hn
  have h2 : n 2 ∈ modeRange1D 0 := hn 2
  rw [mem_modeRange1D_iff, Nat.cast_zero] at h2
  have h0_lo : ⌊-(0 : ℚ) / 2⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
  have h0_hi : ⌊(0 : ℚ) / 2⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
  rw [h0_lo, h0_hi] at h2
  omega

private noncomputable def torusToPlanar2D (L_x L_y : ℝ) (z : UnitAddTorus (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  embedXY (diagLM ![L_x, L_y] (torusRep (Fin 2) z))

private theorem measurable_torusToPlanar2D (L_x L_y : ℝ) : Measurable (torusToPlanar2D L_x L_y) :=
  measurable_embedXY.comp
    ((continuous_diagLM ![L_x, L_y]).measurable.comp (measurable_torusRep (Fin 2)))

private theorem fourierBasis3D_torusToPlanar2D (A_T L_x L_y L_z : ℝ)
    (hLx : 0 < L_x) (hLy : 0 < L_y) (n : Fin 2 → ℤ) (z : UnitAddTorus (Fin 2)) :
    fourierBasis3D A_T ![L_x, L_y, L_z] (liftModeXY n) (torusToPlanar2D L_x L_y z) =
      (1 / (Real.sqrt A_T : ℂ)) * UnitAddTorus.mFourier n z := by
  rw [fourierBasis3D_def, mFourier_torusRep (Fin 2) n z]
  congr 3
  rw [Fin.sum_univ_three, Fin.sum_univ_two]
  have hs0 : torusToPlanar2D L_x L_y z 0 = L_x * torusRep (Fin 2) z 0 :=
    diagLM_apply ![L_x, L_y] (torusRep (Fin 2) z) 0
  have hs1 : torusToPlanar2D L_x L_y z 1 = L_y * torusRep (Fin 2) z 1 :=
    diagLM_apply ![L_x, L_y] (torusRep (Fin 2) z) 1
  have hs2 : torusToPlanar2D L_x L_y z 2 = 0 := rfl
  have hn0 : ((liftModeXY n 0 : ℤ) : ℝ) = (n 0 : ℝ) := rfl
  have hn1 : ((liftModeXY n 1 : ℤ) : ℝ) = (n 1 : ℝ) := rfl
  have hn2 : ((liftModeXY n 2 : ℤ) : ℝ) = 0 := by simp
  have hLx_c : (L_x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLx.ne'
  have hLy_c : (L_y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLy.ne'
  have h0 : ![L_x, L_y, L_z] 0 = L_x := rfl
  have h1 : ![L_x, L_y, L_z] 1 = L_y := rfl
  have h2 : ![L_x, L_y, L_z] 2 = L_z := rfl
  rw [hs0, hs1, hs2, hn0, hn1, hn2, h0, h1, h2]
  simp only [Complex.ofReal_zero, zero_div, zero_mul, add_zero]
  push_cast
  field_simp [hLx_c, hLy_c]

private theorem restrict_planarApertureMeasure_eq {A_T L_x L_y : ℝ}
    (hLx : 0 < L_x) (hLy : 0 < L_y) (hA : A_T = L_x * L_y) :
    (planarApertureMeasure L_x L_y).restrict (planarAperture2D L_x L_y) =
      ENNReal.ofReal A_T • Measure.map (torusToPlanar2D L_x L_y) volume := by
  let L₂ : Fin 2 → ℝ := ![L_x, L_y]
  have hL₂ : ∀ i : Fin 2, 0 < L₂ i := fun i ↦ by fin_cases i <;> [exact hLx; exact hLy]
  have hprod : (∏ i : Fin 2, L₂ i) = A_T := by
    rw [Fin.prod_univ_two, hA]
    rfl
  have hA_pos : 0 < A_T := hA.symm ▸ mul_pos hLx hLy
  have hmap_L :
      Measure.map (diagLM L₂) (volume : Measure (Fin 2 → ℝ)) =
        ENNReal.ofReal A_T⁻¹ • (volume : Measure (Fin 2 → ℝ)) := by
    rw [map_diagLM_volume hL₂, hprod]
  have hpre :
      (diagLM L₂) ⁻¹' rect2D L_x L_y = Set.univ.pi fun _ : Fin 2 ↦ Icc (-1 / 2 : ℝ) (1 / 2) := by
    ext u
    simp only [Set.mem_preimage, mem_rect2D_iff, Set.mem_univ_pi, Set.mem_Icc, diagLM_apply]
    constructor
    · intro ⟨h0, h1⟩ i
      fin_cases i
      · have h0' : L_x * |u 0| ≤ L_x / 2 := by
          simpa [L₂, abs_mul, abs_of_pos hLx] using h0
        have ha : |u 0| ≤ 1 / 2 := by
          nlinarith
        have ha' := abs_le.mp ha
        dsimp
        exact ⟨by linarith, by linarith⟩
      · have h1' : L_y * |u 1| ≤ L_y / 2 := by
          simpa [L₂, abs_mul, abs_of_pos hLy] using h1
        have ha : |u 1| ≤ 1 / 2 := by
          nlinarith
        have ha' := abs_le.mp ha
        dsimp
        exact ⟨by linarith, by linarith⟩
    · intro h
      have h0 : |u 0| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [(h 0).1], by linarith [(h 0).2]⟩
      have h1 : |u 1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [(h 1).1], by linarith [(h 1).2]⟩
      refine ⟨?_, ?_⟩
      · change |L_x * u 0| ≤ L_x / 2
        rw [abs_mul, abs_of_pos hLx]
        nlinarith
      · change |L_y * u 1| ≤ L_y / 2
        rw [abs_mul, abs_of_pos hLy]
        nlinarith
  have hres := congrArg (fun ν : Measure (Fin 2 → ℝ) ↦ ν.restrict (rect2D L_x L_y)) hmap_L
  rw [Measure.restrict_map (continuous_diagLM L₂).measurable (measurableSet_rect2D L_x L_y), hpre,
    ← Measure.restrict_congr_set (unitIoc_ae_eq_unitIcc (Fin 2)),
    ← map_torusRep_volume (Fin 2),
    Measure.map_map (continuous_diagLM L₂).measurable (measurable_torusRep (Fin 2)),
    Measure.restrict_smul] at hres
  have hrect :
      (volume : Measure (Fin 2 → ℝ)).restrict (rect2D L_x L_y) =
        ENNReal.ofReal A_T •
          Measure.map (diagLM L₂ ∘ torusRep (Fin 2)) (volume : Measure (UnitAddTorus (Fin 2))) := by
    have hmul := congrArg (fun ν : Measure (Fin 2 → ℝ) ↦ ENNReal.ofReal A_T • ν) hres
    rw [smul_smul, ← ENNReal.ofReal_mul hA_pos.le, mul_inv_cancel₀ hA_pos.ne', ENNReal.ofReal_one,
      one_smul] at hmul
    exact hmul.symm
  rw [restrict_planarApertureMeasure_planarAperture2D, planarApertureMeasure_def, hrect,
    Measure.map_smul _ measurable_embedXY.aemeasurable,
    Measure.map_map measurable_embedXY
      ((continuous_diagLM L₂).measurable.comp (measurable_torusRep (Fin 2)))]
  rfl

/-- **2D Planar Aperture Mode Orthonormality**: On the genuine 2D planar Lebesgue aperture
`(planarAperture2D L_x L_y, planarApertureMeasure L_x L_y)` with $A_{\mathrm{T}} = L_x L_y > 0$,
all 2D spatial Fourier modes $\{\Psi_{(n_x, n_y, 0)}\}_{(n_x, n_y) \in \mathbb{Z}^2}$ form an
orthonormal mode set. -/
theorem isOrthonormalModeSet_planarApertureMeasure {A_T L_x L_y L_z : ℝ}
    (hLx : 0 < L_x) (hLy : 0 < L_y) (hA : A_T = L_x * L_y) :
    IsOrthonormalModeSet (planarApertureMeasure L_x L_y) (planarAperture2D L_x L_y)
      A_T ![L_x, L_y, L_z] {n : Fin 3 → ℤ | n 2 = 0} := by
  have hA_pos : 0 < A_T := hA.symm ▸ mul_pos hLx hLy
  rw [isOrthonormalModeSet_def]
  intro m hm n hn
  let m' : Fin 2 → ℤ := ![m 0, m 1]
  let n' : Fin 2 → ℤ := ![n 0, n 1]
  have hm_eq : liftModeXY m' = m := by
    ext i; fin_cases i <;> [rfl; rfl; exact hm.symm]
  have hn_eq : liftModeXY n' = n := by
    ext i; fin_cases i <;> [rfl; rfl; exact hn.symm]
  have heq_mn : liftModeXY m' = liftModeXY n' ↔ m' = n' := by
    constructor
    · intro h
      ext i
      fin_cases i
      · exact congrFun h 0
      · exact congrFun h 1
    · intro h
      rw [h]
  simp_rw [← hm_eq, ← hn_eq, heq_mn]
  exact orthonormal_of_torusPushforward hA_pos ![L_x, L_y, L_z] liftModeXY
    (measurable_torusToPlanar2D L_x L_y)
    (restrict_planarApertureMeasure_eq hLx hLy hA)
    (fourierBasis3D_torusToPlanar2D A_T L_x L_y L_z hLx hLy) m' n'

/-- **Truncated 2D Planar Mode Box Orthonormality**: For all truncation orders $N_x, N_y \in
\mathbb{N}$ (including the Section IV-A simulation setup $N_x = 5, N_y = 5, N_z = 0$ with
$N_F = 36$), `modeBox3D ![N_x, N_y, 0]` is an orthonormal mode set on
`(planarAperture2D L_x L_y, planarApertureMeasure L_x L_y)`. -/
theorem isOrthonormalModeSet_planarApertureMeasure_modeBox3D {A_T L_x L_y L_z : ℝ}
    (hLx : 0 < L_x) (hLy : 0 < L_y) (hA : A_T = L_x * L_y) (N_x N_y : ℕ) :
    IsOrthonormalModeSet (planarApertureMeasure L_x L_y) (planarAperture2D L_x L_y)
      A_T ![L_x, L_y, L_z] (modeBox3D ![N_x, N_y, 0] : Set (Fin 3 → ℤ)) :=
  isOrthonormalModeSet_mono (fun _ hn ↦ mem_modeBox3D_xy_eq_zero hn)
    (isOrthonormalModeSet_planarApertureMeasure hLx hLy hA)

/-- **2D Planar Aperture Corollary 2 (`HasSum` form)**: On `(planarAperture2D L_x L_y,
planarApertureMeasure L_x L_y)` with $A_{\mathrm{T}} = L_x L_y > 0$, every square-integrable
pattern $\bm{\theta}_k \in L^2(\mathcal{S}_{\mathrm{T}})$ satisfies Parseval's identity across the
2D Fourier modes $(n_x, n_y, 0)$. -/
theorem hasSum_sq_fourierProj3D_planarAperture2D {A_T L_x L_y L_z : ℝ}
    (hLx : 0 < L_x) (hLy : 0 < L_y) (hA : A_T = L_x * L_y)
    {θ_k : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (hθ : MemLp θ_k 2 ((planarApertureMeasure L_x L_y).restrict (planarAperture2D L_x L_y))) :
    HasSum
      (fun n : Fin 2 → ℤ ↦
        ‖fourierProj3D (planarApertureMeasure L_x L_y) (planarAperture2D L_x L_y)
          A_T ![L_x, L_y, L_z] θ_k (liftModeXY n)‖ ^ 2)
      (patternPower (planarApertureMeasure L_x L_y) (planarAperture2D L_x L_y) θ_k) := by
  have hA_pos : 0 < A_T := hA.symm ▸ mul_pos hLx hLy
  exact hasSum_sq_of_torusPushforward hA_pos ![L_x, L_y, L_z] liftModeXY
    (measurable_torusToPlanar2D L_x L_y)
    (restrict_planarApertureMeasure_eq hLx hLy hA)
    (fourierBasis3D_torusToPlanar2D A_T L_x L_y L_z hLx hLy) hθ

/-- **Corollary 2 (Continuous-discrete transformation for power constraint, 2D planar $L^2$ form)**:
On `(planarAperture2D L_x L_y, planarApertureMeasure L_x L_y)` with
$A_{\mathrm{T}} = L_x L_y > 0$, for every $\bm{\theta}_k \in L^2(\mathcal{S}_{\mathrm{T}})$,
$\int_{\mathcal{S}_{\mathrm{T}}} \|\bm{\theta}_k(\mathbf{s})\|^2\,\mathrm{d}\mu(\mathbf{s}) =
\sum'_{n_z = 0} \|\mathbf{w}_{k,\mathbf{n}}\|^2$. -/
theorem patternPower_eq_tsum_fourierProj3D_planarAperture2D {A_T L_x L_y L_z : ℝ}
    (hLx : 0 < L_x) (hLy : 0 < L_y) (hA : A_T = L_x * L_y)
    {θ_k : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (hθ : MemLp θ_k 2 ((planarApertureMeasure L_x L_y).restrict (planarAperture2D L_x L_y))) :
    patternPower (planarApertureMeasure L_x L_y) (planarAperture2D L_x L_y) θ_k =
      ∑' n : {n : Fin 3 → ℤ // n 2 = 0},
        ‖fourierProj3D (planarApertureMeasure L_x L_y) (planarAperture2D L_x L_y)
          A_T ![L_x, L_y, L_z] θ_k n.1‖ ^ 2 := by
  have hs := (liftModeXYEquiv.hasSum_iff (f := fun m : {n : Fin 3 → ℤ // n 2 = 0} ↦
    ‖fourierProj3D (planarApertureMeasure L_x L_y) (planarAperture2D L_x L_y)
      A_T ![L_x, L_y, L_z] θ_k m.1‖ ^ 2)).mp
    (hasSum_sq_fourierProj3D_planarAperture2D hLx hLy hA hθ)
  exact hs.tsum_eq.symm

/-- **2D Planar Aperture Corollary 1 (`HasSum` form)**: On `(planarAperture2D L_x L_y,
planarApertureMeasure L_x L_y)` with $A_{\mathrm{T}} = L_x L_y > 0$, for any
$\mathbf{G}_k, \bm{\theta}_j \in L^2(\mathcal{S}_{\mathrm{T}})$, the 2D Fourier series
$\sum_{n_x, n_y \in \mathbb{Z}} \bm{\Omega}_{k,(n_x, n_y, 0)}\mathbf{w}_{j,(n_x, n_y, 0)}$ sums
unconditionally to $\int_{\mathcal{S}_{\mathrm{T}}} \mathbf{G}_k(\mathbf{s})
\bm{\theta}_j(\mathbf{s})\,\mathrm{d}\mu(\mathbf{s})$. -/
theorem hasSum_channelGainVec_planarAperture2D {A_T L_x L_y L_z : ℝ}
    (hLx : 0 < L_x) (hLy : 0 < L_y) (hA : A_T = L_x * L_y)
    {G_k : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ}
    {θ_j : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (hG : MemLp G_k 2 ((planarApertureMeasure L_x L_y).restrict (planarAperture2D L_x L_y)))
    (hθ : MemLp θ_j 2 ((planarApertureMeasure L_x L_y).restrict (planarAperture2D L_x L_y))) :
    HasSum
      (fun n : Fin 2 → ℤ ↦
        matVecMul
          (greenFourierCoeff (planarApertureMeasure L_x L_y) (planarAperture2D L_x L_y)
            A_T ![L_x, L_y, L_z] G_k (liftModeXY n))
          (fourierProj3D (planarApertureMeasure L_x L_y) (planarAperture2D L_x L_y)
            A_T ![L_x, L_y, L_z] θ_j (liftModeXY n)))
      (channelGainVec (planarApertureMeasure L_x L_y) (planarAperture2D L_x L_y) G_k θ_j) := by
  have hA_pos : 0 < A_T := hA.symm ▸ mul_pos hLx hLy
  exact hasSum_channelGainVec_of_torusPushforward hA_pos ![L_x, L_y, L_z] liftModeXY
    (measurable_torusToPlanar2D L_x L_y)
    (restrict_planarApertureMeasure_eq hLx hLy hA)
    (fourierBasis3D_torusToPlanar2D A_T L_x L_y L_z hLx hLy) hG hθ

/-- **Corollary 1 (Continuous-discrete transformation for electromagnetic waves, 2D planar $L^2$
form)**: On `(planarAperture2D L_x L_y, planarApertureMeasure L_x L_y)` with
$A_{\mathrm{T}} = L_x L_y > 0$, for every $\mathbf{G}_k, \bm{\theta}_j \in
L^2(\mathcal{S}_{\mathrm{T}})$,
$\int_{\mathcal{S}_{\mathrm{T}}} \mathbf{G}_k(\mathbf{s})\bm{\theta}_j(\mathbf{s})\,
\mathrm{d}\mu(\mathbf{s}) = \sum'_{n_z = 0} \bm{\Omega}_{k,\mathbf{n}}\mathbf{w}_{j,\mathbf{n}}$.
-/
theorem channelGainVec_eq_tsum_greenFourierCoeff_planarAperture2D {A_T L_x L_y L_z : ℝ}
    (hLx : 0 < L_x) (hLy : 0 < L_y) (hA : A_T = L_x * L_y)
    {G_k : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ}
    {θ_j : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (hG : MemLp G_k 2 ((planarApertureMeasure L_x L_y).restrict (planarAperture2D L_x L_y)))
    (hθ : MemLp θ_j 2 ((planarApertureMeasure L_x L_y).restrict (planarAperture2D L_x L_y))) :
    channelGainVec (planarApertureMeasure L_x L_y) (planarAperture2D L_x L_y) G_k θ_j =
      ∑' n : {n : Fin 3 → ℤ // n 2 = 0},
        matVecMul
          (greenFourierCoeff (planarApertureMeasure L_x L_y) (planarAperture2D L_x L_y)
            A_T ![L_x, L_y, L_z] G_k n.1)
          (fourierProj3D (planarApertureMeasure L_x L_y) (planarAperture2D L_x L_y)
            A_T ![L_x, L_y, L_z] θ_j n.1) := by
  have hs := (liftModeXYEquiv.hasSum_iff (f := fun m : {n : Fin 3 → ℤ // n 2 = 0} ↦
    matVecMul
      (greenFourierCoeff (planarApertureMeasure L_x L_y) (planarAperture2D L_x L_y)
        A_T ![L_x, L_y, L_z] G_k m.1)
      (fourierProj3D (planarApertureMeasure L_x L_y) (planarAperture2D L_x L_y)
        A_T ![L_x, L_y, L_z] θ_j m.1))).mp
    (hasSum_channelGainVec_planarAperture2D hLx hLy hA hG hθ)
  exact hs.tsum_eq.symm

/-! ### Free-Space Dyadic Green Tensor Regularity on `planarAperture2D` -/

/-- Any receiver position $\mathbf{r} \in \mathbb{R}^3$ with nonzero height $r_z \neq 0$ lies
outside the $xy$-plane transmit aperture `planarAperture2D L_x L_y`. -/
theorem notMem_planarAperture2D_of_z_ne_zero {L_x L_y : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r 2 ≠ 0) : r ∉ planarAperture2D L_x L_y := by
  intro hmem
  rw [mem_planarAperture2D_iff] at hmem
  exact hr hmem.2.2

/-- For every off-plane receiver $\mathbf{r}$ ($r_z \neq 0$), the free-space dyadic Green tensor
$\mathbf{G}(\mathbf{r}, \cdot)$ lies in $L^2(\mathrm{planarAperture2D}(L_x, L_y),
\mathrm{planarApertureMeasure}(L_x, L_y))$. -/
theorem memLp_two_freeSpaceGreen_planarAperture2D (κ Z₀ L_x L_y : ℝ)
    {r : EuclideanSpace ℝ (Fin 3)} (hr : r 2 ≠ 0) :
    MemLp (fun s ↦ freeSpaceGreen κ Z₀ r s) 2
      ((planarApertureMeasure L_x L_y).restrict (planarAperture2D L_x L_y)) :=
  memLp_two_freeSpaceGreen_of_isCompact κ Z₀ (isCompact_planarAperture2D L_x L_y)
    (measure_ne_top _ _) (notMem_planarAperture2D_of_z_ne_zero hr)

/-- For every off-plane receiver $\mathbf{r}$ ($r_z \neq 0$), the free-space dyadic Green tensor
$\mathbf{G}(\mathbf{r}, \cdot)$ is integrable on `planarAperture2D L_x L_y` under
`planarApertureMeasure L_x L_y`. -/
theorem integrableOn_freeSpaceGreen_planarAperture2D (κ Z₀ L_x L_y : ℝ)
    {r : EuclideanSpace ℝ (Fin 3)} (hr : r 2 ≠ 0) :
    IntegrableOn (fun s ↦ freeSpaceGreen κ Z₀ r s)
      (planarAperture2D L_x L_y) (planarApertureMeasure L_x L_y) :=
  (memLp_two_freeSpaceGreen_planarAperture2D κ Z₀ L_x L_y hr).integrable one_le_two

/-- **Corollary 1 for the Physical Free-Space Dyadic Green Tensor on the 2D Planar Aperture**:
For any $L_x, L_y > 0$, $A_{\mathrm{T}} = L_x L_y$, any off-plane receiver $\mathbf{r}$ with
$r_z \neq 0$, and any $L^2$ transmit pattern $\bm{\theta}_j$, the physical radiated field integral
$\int_{\mathcal{S}_{\mathrm{T}}} \mathbf{G}(\mathbf{r}, \mathbf{s})\bm{\theta}_j(\mathbf{s})\,
\mathrm{d}\mu(\mathbf{s})$ equals its 2D spatial Fourier series expansion. -/
theorem channelGainVec_freeSpaceGreen_eq_tsum_planarAperture2D
    (κ Z₀ : ℝ) {A_T L_x L_y L_z : ℝ} (hLx : 0 < L_x) (hLy : 0 < L_y)
    (hA : A_T = L_x * L_y) {r : EuclideanSpace ℝ (Fin 3)} (hr : r 2 ≠ 0)
    {θ_j : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)}
    (hθ : MemLp θ_j 2 ((planarApertureMeasure L_x L_y).restrict (planarAperture2D L_x L_y))) :
    channelGainVec (planarApertureMeasure L_x L_y) (planarAperture2D L_x L_y)
        (fun s ↦ freeSpaceGreen κ Z₀ r s) θ_j =
      ∑' n : {n : Fin 3 → ℤ // n 2 = 0},
        matVecMul
          (greenFourierCoeff (planarApertureMeasure L_x L_y) (planarAperture2D L_x L_y)
            A_T ![L_x, L_y, L_z] (fun s ↦ freeSpaceGreen κ Z₀ r s) n.1)
          (fourierProj3D (planarApertureMeasure L_x L_y) (planarAperture2D L_x L_y)
            A_T ![L_x, L_y, L_z] θ_j n.1) :=
  channelGainVec_eq_tsum_greenFourierCoeff_planarAperture2D hLx hLy hA
    (memLp_two_freeSpaceGreen_planarAperture2D κ Z₀ L_x L_y hr) hθ

end Papers.arxiv_2203_14264
