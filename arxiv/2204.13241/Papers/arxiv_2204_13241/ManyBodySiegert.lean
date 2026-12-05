module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaswat Mohanty, Christopher B. Cooper, Hui
   Wang, Mengning Liang, Wei Cai, "Computational Approaches to Model X-ray Photon Correlation
   Spectroscopy from Molecular Dynamics", arXiv:2204.13241v2,
   https://arxiv.org/abs/2204.13241, DOI: https://doi.org/10.1088/1361-651X/ac860c. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13241.BrownianDiffusion

import Mathlib.Probability.Independence.Integration

/-!
# Many-Body Periodic Brownian Ensemble Autocorrelation and Finite-$N$ Siegert Relation

Formalization (under standard Lean axioms) of the many-body periodic-box Brownian mean scattering
intensity, the exact 4-index two-time intensity expectation, the finite-$N$ Siegert relation
$g_2(\bm{q}, \tau) = 1 + (1 - 1 / N)\,\exp(-2 D \lvert\bm{q}\rvert^2 \tau)$, the zero-lag
ensemble optical contrast $\beta_0 = 1 - 1 / N$, the contrast--ISF factorization, the
thermodynamic $N \to \infty$ Gaussian-field limit, and a nontrivial continuous-path Wiener-space
joint witness in `namespace Papers.arxiv_2204_13241` from Shaswat Mohanty, Christopher B.
Cooper, Hui Wang, Mengning Liang, and Wei Cai, *Computational Approaches to Model X-ray Photon
Correlation Spectroscopy from Molecular Dynamics*, `arXiv:2204.13241v2`
(`XPCS_paper.tex`, Section 2.3, lines 404--419, and Section 4.2,
lines 706--708).

## Main declarations

- **Many-body periodic Brownian intensity & 4-index expectation**:
  `integral_manyBody_brownian_scatteringIntensity`,
  `integral_manyBody_brownian_scatteringIntensity_mul`.
- **Finite-$N$ Siegert relation, contrast, and $N \to \infty$ limit**:
  `siegert_manyBody_brownian_g2`, `contrast_manyBody_brownian_zero`,
  `siegert_manyBody_brownian_eq_contrast_mul_isf_sq`,
  `tendsto_siegert_manyBody_brownian_g2_atTop`.
- **Wiener-space non-vacuity witness**:
  `exists_manyBody_brownian_siegert_wiener_witness`.
-/

public section

namespace Papers.arxiv_2204_13241

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Many-Body Periodic Brownian Ensemble Autocorrelation and Finite-$N$ Siegert Relation -/

private lemma norm_exp_neg_I_mul_ofReal (x : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  rw [show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-x)

private lemma measurable_atomTrajectoryEval (D : ℝ) (s : ℝ≥0) :
    Measurable (fun p : EuclideanSpace ℝ (Fin 3) × (Fin 3 → ℝ≥0 → ℝ) ↦
      p.1 + Real.sqrt (2 * D) • WithLp.toLp 2 (fun μ : Fin 3 ↦ p.2 μ s)) :=
  measurable_fst.add (((WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
    (Measurable.of_eval fun μ ↦
      (measurable_pi_apply s).comp ((measurable_pi_apply μ).comp measurable_snd))).const_smul
    (Real.sqrt (2 * D)))

private lemma aemeasurable_atomTrajectory
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R₀ : Ω → EuclideanSpace ℝ (Fin 3)} (hR₀ : AEMeasurable R₀ P)
    (D : ℝ) {W : Fin 3 → ℝ≥0 → Ω → ℝ} (hW : IsIndepPreBrownian W P) (s : ℝ≥0) :
    AEMeasurable (brownianParticleTrajectory R₀ D W s) P := by
  have heq : brownianParticleTrajectory R₀ D W s =
      fun ω ↦ R₀ ω + Real.sqrt (2 * D) • WithLp.toLp 2 (fun μ : Fin 3 ↦ W μ s ω) := by
    ext ω; rw [brownianParticleTrajectory_def]
  rw [heq]
  exact hR₀.add (((WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp_aemeasurable
    (AEMeasurable.of_eval fun μ ↦ (hW.coord μ).aemeasurable s)).const_smul (Real.sqrt (2 * D)))

private lemma four_index_zero_sum_cases {N : ℕ} {i j k l : Fin N}
    (h : ∀ a : Fin N,
      ((if i = a then (1 : ℤ) else 0) - (if j = a then 1 else 0)) +
        ((if k = a then 1 else 0) - (if l = a then 1 else 0)) = 0) :
    (i = j ∧ k = l) ∨ (i ≠ j ∧ k = j ∧ l = i) := by
  by_cases hij : i = j
  · left
    refine ⟨hij, ?_⟩
    have hk := h k
    subst hij
    by_cases hlk : l = k
    · exact hlk.symm
    · simp [hlk] at hk
  · right
    have hi := h i
    have hli : l = i := by
      by_contra hli
      have hji : j ≠ i := Ne.symm hij
      simp only [↓reduceIte, hji, hli, sub_zero] at hi
      by_cases hki : k = i <;> simp [hki] at hi
    have hj := h j
    have hkj : k = j := by
      by_contra hkj
      have hlj : l ≠ j := hli ▸ hij
      simp [hij, hkj, hlj] at hj
    exact ⟨hij, hkj, hli⟩

private lemma integral_exp_inner_atom_comb_eq_zero_of_add_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L_box : ℝ} (hL : 0 < L_box) (D : ℝ) {q : EuclideanSpace ℝ (Fin 3)} (hq_ne : q ≠ 0)
    (hq : q ∈ reciprocalLattice (cubicLattice L_box))
    {R₀ : Ω → EuclideanSpace ℝ (Fin 3)} {W : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hindep_init : IndepFun R₀ (fun ω μ s ↦ W μ s ω) P)
    (hlaw_init : HasLaw R₀ (uniformCubeMeasure L_box) P)
    (hW : IsIndepPreBrownian W P) (t τ : ℝ≥0) {c₁ c₂ : ℤ} (hc : c₁ + c₂ ≠ 0) :
    ∫ ω, Complex.exp (-Complex.I * ↑(inner ℝ q
      ((c₁ : ℝ) • brownianParticleTrajectory R₀ D W t ω +
        (c₂ : ℝ) • brownianParticleTrajectory R₀ D W (t + τ) ω))) ∂P = 0 := by
  let q' : EuclideanSpace ℝ (Fin 3) := ((c₁ + c₂ : ℤ) : ℝ) • q
  have hq'_ne : q' ≠ 0 := smul_ne_zero (Int.cast_ne_zero.mpr hc) hq_ne
  have hq'_mem : q' ∈ reciprocalLattice (cubicLattice L_box) := by
    dsimp only [q']
    rw [Int.cast_smul_eq_zsmul ℝ (c₁ + c₂) q]
    exact Submodule.smul_mem _ (c₁ + c₂) hq
  let U : Ω → ℂ := fun ω ↦ Complex.exp (-Complex.I * ↑(inner ℝ q' (R₀ ω)))
  let V : Ω → ℂ := fun ω ↦ Complex.exp (-Complex.I * ↑(inner ℝ q
    (Real.sqrt (2 * D) •
      WithLp.toLp 2 (fun μ : Fin 3 ↦ (c₁ : ℝ) * W μ t ω + (c₂ : ℝ) * W μ (t + τ) ω))))
  have hsplit : (fun ω ↦ Complex.exp (-Complex.I * ↑(inner ℝ q
        ((c₁ : ℝ) • brownianParticleTrajectory R₀ D W t ω +
          (c₂ : ℝ) • brownianParticleTrajectory R₀ D W (t + τ) ω)))) =
      fun ω ↦ U ω * V ω := by
    ext ω
    dsimp only [U, V, q']
    rw [brownianParticleTrajectory_def, brownianParticleTrajectory_def, smul_add, smul_add]
    have hvec : (c₁ : ℝ) • R₀ ω + (c₁ : ℝ) • Real.sqrt (2 * D) •
          WithLp.toLp 2 (fun μ : Fin 3 ↦ W μ t ω) +
        ((c₂ : ℝ) • R₀ ω + (c₂ : ℝ) • Real.sqrt (2 * D) •
          WithLp.toLp 2 (fun μ : Fin 3 ↦ W μ (t + τ) ω)) =
        (((c₁ + c₂ : ℤ) : ℝ) • R₀ ω) +
          Real.sqrt (2 * D) •
            WithLp.toLp 2 (fun μ : Fin 3 ↦ (c₁ : ℝ) * W μ t ω + (c₂ : ℝ) * W μ (t + τ) ω) := by
      ext μ
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change (c₁ : ℝ) * R₀ ω μ + (c₁ : ℝ) * (Real.sqrt (2 * D) * W μ t ω) +
          ((c₂ : ℝ) * R₀ ω μ + (c₂ : ℝ) * (Real.sqrt (2 * D) * W μ (t + τ) ω)) =
        ((c₁ + c₂ : ℤ) : ℝ) * R₀ ω μ +
          Real.sqrt (2 * D) * ((c₁ : ℝ) * W μ t ω + (c₂ : ℝ) * W μ (t + τ) ω)
      push_cast; ring
    rw [hvec, inner_add_right, inner_smul_right, inner_smul_left, RCLike.conj_to_real,
      Complex.ofReal_add, mul_add, Complex.exp_add]
  have hcontU : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (-Complex.I * ↑(inner ℝ q' x))) := by fun_prop
  have hcontV : Continuous (fun v : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (-Complex.I * ↑(inner ℝ q (Real.sqrt (2 * D) • v)))) := by fun_prop
  have hmW : Measurable (fun (w : Fin 3 → ℝ≥0 → ℝ) ↦
      Complex.exp (-Complex.I * ↑(inner ℝ q (Real.sqrt (2 * D) •
        WithLp.toLp 2 (fun μ : Fin 3 ↦ (c₁ : ℝ) * w μ t + (c₂ : ℝ) * w μ (t + τ)))))) :=
    hcontV.measurable.comp ((WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
      (Measurable.of_eval fun μ ↦ by
        have h1 : Measurable (fun w : Fin 3 → ℝ≥0 → ℝ ↦ w μ t) :=
          (measurable_pi_apply t).comp (measurable_pi_apply μ)
        have h2 : Measurable (fun w : Fin 3 → ℝ≥0 → ℝ ↦ w μ (t + τ)) :=
          (measurable_pi_apply (t + τ)).comp (measurable_pi_apply μ)
        fun_prop))
  have hind_UV : IndepFun U V P := hindep_init.comp hcontU.measurable hmW
  have hU_asm : AEStronglyMeasurable U P :=
    hcontU.aestronglyMeasurable.comp_aemeasurable hlaw_init.aemeasurable
  have hV_asm : AEStronglyMeasurable V P :=
    hcontV.aestronglyMeasurable.comp_aemeasurable
      ((WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp_aemeasurable
        (AEMeasurable.of_eval fun μ ↦
          (((hW.coord μ).aemeasurable t).const_mul (c₁ : ℝ)).add
            (((hW.coord μ).aemeasurable (t + τ)).const_mul (c₂ : ℝ))))
  have hU_zero : ∫ ω, U ω ∂P = 0 :=
    (hlaw_init.integral_comp hcontU.aestronglyMeasurable).trans
      (integral_exp_inner_uniformCubeMeasure_of_mem_reciprocalLattice hL hq'_ne hq'_mem)
  rw [hsplit, hind_UV.integral_fun_mul_eq_mul_integral hU_asm hV_asm, hU_zero, zero_mul]

/-- **Many-Body Periodic Brownian Mean Scattering Intensity**: for `0 < N` mutually independent 3D
Brownian atoms uniformly initialized in `(0, L_box]^3` sharing form factor `f₀` at a nonzero
reciprocal-lattice wavevector `q ∈ reciprocalLattice (cubicLattice L_box)`, all distinct-atom static
interference terms vanish and the ensemble mean scattered intensity equals `N * f₀ ^ 2`. -/
theorem integral_manyBody_brownian_scatteringIntensity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} (hN : 0 < N)
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {L_box D f₀ : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    {R₀ : Fin N → Ω → EuclideanSpace ℝ (Fin 3)} {W : Fin N → Fin 3 → ℝ≥0 → Ω → ℝ}
    (hL : 0 < L_box) (hD : 0 ≤ D) (hq_ne : q ≠ 0)
    (hq : q ∈ reciprocalLattice (cubicLattice L_box))
    (hf : ∀ i : Fin N, f i q = f₀)
    (hindep_atoms : iIndepFun (fun i ω ↦ (R₀ i ω, fun μ s ↦ W i μ s ω)) P)
    (hindep_init : ∀ i : Fin N, IndepFun (R₀ i) (fun ω μ s ↦ W i μ s ω) P)
    (hlaw_init : ∀ i : Fin N, HasLaw (R₀ i) (uniformCubeMeasure L_box) P)
    (hW : ∀ i : Fin N, IsIndepPreBrownian (W i) P) (t : ℝ≥0) :
    ∫ ω, scatteringIntensity f (fun i ↦ brownianParticleTrajectory (R₀ i) D (W i) t ω) q ∂P =
      (N : ℝ) * f₀ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  let S : ℂ := ∫ ω, (∑ i : Fin N, ∑ j : Fin N,
    Complex.exp (-Complex.I * ↑(inner ℝ q
      (brownianParticleTrajectory (R₀ i) D (W i) t ω -
        brownianParticleTrajectory (R₀ j) D (W j) (t + 0) ω)))) ∂P
  have hrew : (fun ω ↦ (scatteringIntensity f
        (fun i ↦ brownianParticleTrajectory (R₀ i) D (W i) t ω) q : ℂ)) =
      fun ω ↦ (f₀ : ℂ) ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
        Complex.exp (-Complex.I * ↑(inner ℝ q
          (brownianParticleTrajectory (R₀ i) D (W i) t ω -
            brownianParticleTrajectory (R₀ j) D (W j) (t + 0) ω))) := by
    ext ω
    rw [ofReal_scatteringIntensity_eq_double_sum, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hf i, hf j, sq, mul_assoc]
  rw [hrew, integral_const_mul]
  change (f₀ : ℂ) ^ 2 * S = _
  have hpure : (1 / (N : ℂ)) * S = 1 := by
    have h0 := integral_manyBody_brownian_pure_isf_of_mem_reciprocalLattice hN hL hD hq_ne hq
      hindep_atoms hindep_init hlaw_init hW t 0
    simpa [S] using h0
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum_eq : S = (N : ℂ) := by
    calc S = (N : ℂ) * ((1 / (N : ℂ)) * S) := by field_simp [hN_ne]
      _ = (N : ℂ) := by rw [hpure, mul_one]
  rw [hsum_eq]; push_cast; ring

/-- **Exact 4-Index Many-Body Periodic Brownian Two-Time Intensity Expectation**: for `0 < N`
mutually independent 3D Brownian atoms uniformly initialized in `(0, L_box]^3` sharing form factor
`f₀` at a nonzero reciprocal-lattice wavevector `q ∈ reciprocalLattice (cubicLattice L_box)`,
expanding `I(q, t) * I(q, t + τ)` into all `N ^ 4` quadruples `(i, j, k, l)` annihilates every
quadruple except `i = j ∧ k = l` (`N ^ 2` static terms equal to `1`) and `i ≠ j ∧ k = j ∧ l = i`
(`N * (N - 1)` distinct-pair diffusive interference terms equal to `exp(-2 * D * ‖q‖^2 * τ)`). -/
theorem integral_manyBody_brownian_scatteringIntensity_mul
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} (hN : 0 < N)
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {L_box D f₀ : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    {R₀ : Fin N → Ω → EuclideanSpace ℝ (Fin 3)} {W : Fin N → Fin 3 → ℝ≥0 → Ω → ℝ}
    (hL : 0 < L_box) (hD : 0 ≤ D) (hq_ne : q ≠ 0)
    (hq : q ∈ reciprocalLattice (cubicLattice L_box))
    (hf : ∀ i : Fin N, f i q = f₀)
    (hindep_atoms : iIndepFun (fun i ω ↦ (R₀ i ω, fun μ s ↦ W i μ s ω)) P)
    (hindep_init : ∀ i : Fin N, IndepFun (R₀ i) (fun ω μ s ↦ W i μ s ω) P)
    (hlaw_init : ∀ i : Fin N, HasLaw (R₀ i) (uniformCubeMeasure L_box) P)
    (hW : ∀ i : Fin N, IsIndepPreBrownian (W i) P) (t τ : ℝ≥0) :
    ∫ ω, scatteringIntensity f (fun i ↦ brownianParticleTrajectory (R₀ i) D (W i) t ω) q *
        scatteringIntensity f (fun i ↦ brownianParticleTrajectory (R₀ i) D (W i) (t + τ) ω) q ∂P =
      f₀ ^ 4 * ((N : ℝ) ^ 2 +
        (N : ℝ) * ((N : ℝ) - 1) * Real.exp (-2 * diffusiveDecayRate D q * (τ : ℝ))) := by
  have : IsProbabilityMeasure P := (hW ⟨0, hN⟩).isProbabilityMeasure
  let R : Fin N → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3) :=
    fun i s ω ↦ brownianParticleTrajectory (R₀ i) D (W i) s ω
  have hR_meas : ∀ (i : Fin N) (s : ℝ≥0), AEMeasurable (R i s) P :=
    fun i s ↦ aemeasurable_atomTrajectory (hlaw_init i).aemeasurable D (hW i) s
  let Idx := (Fin N × Fin N) × (Fin N × Fin N)
  let Φ : Idx → Ω → ℂ := fun p ω ↦
    Complex.exp (-Complex.I * ↑(inner ℝ q
      ((R p.1.1 t ω - R p.1.2 t ω) + (R p.2.1 (t + τ) ω - R p.2.2 (t + τ) ω))))
  have hΦ_int : ∀ p : Idx, Integrable (Φ p) P := fun p ↦ by
    have hasm : AEStronglyMeasurable (Φ p) P :=
      (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦
        Complex.exp (-Complex.I * ↑(inner ℝ q v))).aestronglyMeasurable.comp_aemeasurable
        (((hR_meas p.1.1 t).sub (hR_meas p.1.2 t)).add
          ((hR_meas p.2.1 (t + τ)).sub (hR_meas p.2.2 (t + τ))))
    exact Integrable.of_bound hasm 1 (ae_of_all _ fun ω ↦ (norm_exp_neg_I_mul_ofReal _).le)
  let eC : ℂ := (Real.exp (-2 * diffusiveDecayRate D q * (τ : ℝ)) : ℂ)
  have hΦ_eval : ∀ p : Idx, ∫ ω, Φ p ω ∂P =
      if p.1.1 = p.1.2 ∧ p.2.1 = p.2.2 then 1
      else if p.1.1 ≠ p.1.2 ∧ p.2.1 = p.1.2 ∧ p.2.2 = p.1.1 then eC else 0 := fun p ↦ by
    rcases p with ⟨⟨i, j⟩, ⟨k, l⟩⟩
    dsimp only
    let c₁ : Fin N → ℤ := fun a ↦ (if i = a then 1 else 0) - (if j = a then 1 else 0)
    let c₂ : Fin N → ℤ := fun a ↦ (if k = a then 1 else 0) - (if l = a then 1 else 0)
    let φ_atom : Fin N → EuclideanSpace ℝ (Fin 3) × (Fin 3 → ℝ≥0 → ℝ) → ℂ := fun a z ↦
      Complex.exp (-Complex.I * ↑(inner ℝ q
        ((c₁ a : ℝ) • (z.1 + Real.sqrt (2 * D) • WithLp.toLp 2 (fun μ : Fin 3 ↦ z.2 μ t)) +
          (c₂ a : ℝ) •
            (z.1 + Real.sqrt (2 * D) • WithLp.toLp 2 (fun μ : Fin 3 ↦ z.2 μ (t + τ))))))
    let X : Fin N → Ω → ℂ := fun a ω ↦
      Complex.exp (-Complex.I * ↑(inner ℝ q
        ((c₁ a : ℝ) • R a t ω + (c₂ a : ℝ) • R a (t + τ) ω)))
    have hX_fun : X = fun a ↦ φ_atom a ∘ fun ω ↦ (R₀ a ω, fun μ s ↦ W a μ s ω) := by
      ext a ω
      dsimp only [X, φ_atom, R, Function.comp_apply]
      rw [brownianParticleTrajectory_def, brownianParticleTrajectory_def]
    have hφ_meas : ∀ a : Fin N, Measurable (φ_atom a) := fun a ↦
      (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦
        Complex.exp (-Complex.I * ↑(inner ℝ q v))).measurable.comp
        (((measurable_atomTrajectoryEval D t).const_smul (c₁ a : ℝ)).add
          ((measurable_atomTrajectoryEval D (t + τ)).const_smul (c₂ a : ℝ)))
    have hind_X : iIndepFun X P := by
      rw [hX_fun]
      exact hindep_atoms.comp φ_atom hφ_meas
    have hX_asm : ∀ a : Fin N, AEStronglyMeasurable (X a) P := fun a ↦
      (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦
        Complex.exp (-Complex.I * ↑(inner ℝ q v))).aestronglyMeasurable.comp_aemeasurable
        (((hR_meas a t).const_smul (c₁ a : ℝ)).add ((hR_meas a (t + τ)).const_smul (c₂ a : ℝ)))
    have hΦ_prod : Φ ((i, j), (k, l)) = fun ω ↦ ∏ a : Fin N, X a ω := by
      ext ω
      dsimp only [Φ, X]
      have hsum_vec : (∑ a : Fin N, ((c₁ a : ℝ) • R a t ω + (c₂ a : ℝ) • R a (t + τ) ω)) =
          (R i t ω - R j t ω) + (R k (t + τ) ω - R l (t + τ) ω) := by
        have hc1 : ∀ a : Fin N, (c₁ a : ℝ) • R a t ω =
            (if i = a then R a t ω else 0) - (if j = a then R a t ω else 0) := fun a ↦ by
          dsimp only [c₁]; push_cast; rw [sub_smul]
          congr 1 <;> split_ifs <;> simp
        have hc2 : ∀ a : Fin N, (c₂ a : ℝ) • R a (t + τ) ω =
            (if k = a then R a (t + τ) ω else 0) -
              (if l = a then R a (t + τ) ω else 0) := fun a ↦ by
          dsimp only [c₂]; push_cast; rw [sub_smul]
          congr 1 <;> split_ifs <;> simp
        simp_rw [hc1, hc2]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        simp
      rw [← hsum_vec, inner_sum, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    rw [hΦ_prod, hind_X.integral_fun_prod_eq_prod_integral hX_asm]
    by_cases hall : ∀ a : Fin N, c₁ a + c₂ a = 0
    · rcases four_index_zero_sum_cases hall with ⟨hij, hkl⟩ | ⟨hij, hkj, hli⟩
      · simp only [hij, hkl, and_self, ↓reduceIte]
        refine Finset.prod_eq_one fun a _ ↦ ?_
        have hX1 : X a = fun _ ↦ 1 := by
          ext ω; simp [X, c₁, c₂, hij, hkl]
        rw [hX1, integral_const]; simp
      · have hcond1 : ¬(i = j ∧ k = l) := fun h ↦ hij h.1
        have hcond2 : i ≠ j ∧ k = j ∧ l = i := ⟨hij, hkj, hli⟩
        rw [ite_eq_right hcond1, ite_eq_left hcond2]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) _
            (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        have hrest : ∏ a ∈ (Finset.univ.erase i).erase j, ∫ ω, X a ω ∂P = 1 := by
          refine Finset.prod_eq_one fun a ha ↦ ?_
          have haj : a ≠ j := (Finset.mem_erase.mp ha).1
          have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          have hXa : X a = fun _ ↦ 1 := by
            ext ω; simp [X, c₁, c₂, hkj, hli, hai.symm, haj.symm]
          rw [hXa, integral_const]; simp
        have hXi : ∫ ω, X i ω ∂P = (Real.exp (-diffusiveDecayRate D q * (τ : ℝ)) : ℂ) := by
          have heq_i : X i = fun ω ↦ Complex.exp (-Complex.I * ↑(inner ℝ q
              (R i t ω - R i (t + τ) ω))) := by
            ext ω; simp [X, c₁, c₂, hkj, hli, hij.symm, sub_eq_add_neg]
          rw [heq_i]
          exact integral_exp_inner_brownianParticleTrajectory (R₀ i) hD (hW i) t τ q
        have hXj : ∫ ω, X j ω ∂P = (Real.exp (-diffusiveDecayRate D q * (τ : ℝ)) : ℂ) := by
          have heq_j : X j = fun ω ↦ Complex.exp (-Complex.I * ↑(inner ℝ (-q)
              (R j t ω - R j (t + τ) ω))) := by
            ext ω
            dsimp only [X, c₁, c₂]
            simp only [hkj, hli, hij, ↓reduceIte, zero_sub, sub_zero, Int.cast_neg, Int.cast_one,
              neg_one_smul, one_smul, inner_neg_left]
            rw [show -R j t ω + R j (t + τ) ω = -(R j t ω - R j (t + τ) ω) by abel,
              inner_neg_right]
          rw [heq_j, integral_exp_inner_brownianParticleTrajectory (R₀ j) hD (hW j) t τ (-q),
            diffusiveDecayRate_def, norm_neg, ← diffusiveDecayRate_def]
        rw [hrest, mul_one, hXi, hXj, ← Complex.ofReal_mul, ← Real.exp_add]
        dsimp only [eC]
        have hexp2 : -diffusiveDecayRate D q * (τ : ℝ) + -diffusiveDecayRate D q * (τ : ℝ) =
            -2 * diffusiveDecayRate D q * (τ : ℝ) := by ring
        rw [hexp2]
    · push Not at hall
      obtain ⟨a₀, ha₀⟩ := hall
      have hneq1 : ¬(i = j ∧ k = l) := by
        rintro ⟨rfl, rfl⟩; exact ha₀ (by simp [c₁, c₂])
      have hneq2 : ¬(i ≠ j ∧ k = j ∧ l = i) := by
        rintro ⟨_, rfl, rfl⟩; exact ha₀ (by dsimp only [c₁, c₂]; ring)
      rw [ite_eq_right hneq1, ite_eq_right hneq2]
      exact Finset.prod_eq_zero (Finset.mem_univ a₀)
        (integral_exp_inner_atom_comb_eq_zero_of_add_ne_zero hL D hq_ne hq (hindep_init a₀)
          (hlaw_init a₀) (hW a₀) t τ ha₀)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have hprod_sum : (fun ω ↦ ((scatteringIntensity f (fun i ↦ R i t ω) q *
        scatteringIntensity f (fun i ↦ R i (t + τ) ω) q : ℝ) : ℂ)) =
      fun ω ↦ (f₀ : ℂ) ^ 4 * ∑ p : Idx, Φ p ω := by
    ext ω
    rw [Complex.ofReal_mul, ofReal_scatteringIntensity_eq_double_sum,
      ofReal_scatteringIntensity_eq_double_sum]
    have hfac : ∀ s : ℝ≥0,
        (∑ i : Fin N, ∑ j : Fin N, (f i q : ℂ) * (f j q : ℂ) *
            Complex.exp (-Complex.I * ↑(inner ℝ q (R i s ω - R j s ω)))) =
          (f₀ : ℂ) ^ 2 * ∑ ij : Fin N × Fin N,
            Complex.exp (-Complex.I * ↑(inner ℝ q (R ij.1 s ω - R ij.2 s ω))) := fun s ↦ by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hf i, hf j, sq, mul_assoc]
    rw [hfac t, hfac (t + τ)]
    have hmul : ((f₀ : ℂ) ^ 2 * ∑ ij : Fin N × Fin N,
          Complex.exp (-Complex.I * ↑(inner ℝ q (R ij.1 t ω - R ij.2 t ω)))) *
        ((f₀ : ℂ) ^ 2 * ∑ kl : Fin N × Fin N,
          Complex.exp (-Complex.I * ↑(inner ℝ q (R kl.1 (t + τ) ω - R kl.2 (t + τ) ω)))) =
        (f₀ : ℂ) ^ 4 * ((∑ ij : Fin N × Fin N,
          Complex.exp (-Complex.I * ↑(inner ℝ q (R ij.1 t ω - R ij.2 t ω)))) *
        (∑ kl : Fin N × Fin N,
          Complex.exp (-Complex.I * ↑(inner ℝ q (R kl.1 (t + τ) ω - R kl.2 (t + τ) ω))))) := by
      ring
    rw [hmul]; congr 1
    symm
    rw [Fintype.sum_prod_type]
    symm
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun kl _ ↦ ?_
    dsimp only [Φ]
    rw [← Complex.exp_add, inner_add_right, Complex.ofReal_add, mul_add]
  change (∫ ω, ((scatteringIntensity f (fun i ↦ R i t ω) q *
      scatteringIntensity f (fun i ↦ R i (t + τ) ω) q : ℝ) : ℂ) ∂P) = _
  rw [hprod_sum, integral_const_mul, integral_finsetSum Finset.univ fun p _ ↦ hΦ_int p]
  simp_rw [hΦ_eval]
  rw [Fintype.sum_prod_type]
  have hinner_kl : ∀ ij : Fin N × Fin N,
      (∑ kl : Fin N × Fin N,
        (if ij.1 = ij.2 ∧ kl.1 = kl.2 then (1 : ℂ)
         else if ij.1 ≠ ij.2 ∧ kl.1 = ij.2 ∧ kl.2 = ij.1 then eC else 0)) =
      if ij.1 = ij.2 then (N : ℂ) else eC := fun ⟨i, j⟩ ↦ by
    by_cases hij : i = j
    · subst hij
      simp only [true_and, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
        Fintype.sum_prod_type]
      simp
    · rw [Fintype.sum_prod_type]
      have hrow : ∀ k : Fin N,
          (∑ l : Fin N,
            (if i = j ∧ k = l then (1 : ℂ) else if i ≠ j ∧ k = j ∧ l = i then eC else 0)) =
          if k = j then eC else 0 := fun k ↦ by
        have hstep : ∀ l : Fin N,
            (if i = j ∧ k = l then (1 : ℂ) else if i ≠ j ∧ k = j ∧ l = i then eC else 0) =
            if k = j ∧ l = i then eC else 0 := fun l ↦ by
          rw [ite_eq_right (fun h ↦ hij h.1)]
          by_cases hkl : k = j ∧ l = i
          · rw [ite_eq_left ⟨hij, hkl.1, hkl.2⟩, ite_eq_left hkl]
          · rw [ite_eq_right (fun h ↦ hkl ⟨h.2.1, h.2.2⟩), ite_eq_right hkl]
        simp_rw [hstep]
        by_cases hkj : k = j
        · rw [ite_eq_left hkj]
          simp only [hkj, true_and]
          rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
        · rw [ite_eq_right hkj]
          simp [hkj]
      simp_rw [hrow]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j), ite_eq_right hij]
  simp_rw [hinner_kl]
  rw [Fintype.sum_prod_type]
  have hrow_j : ∀ i : Fin N, (∑ j : Fin N, if i = j then (N : ℂ) else eC) =
      (N : ℂ) + (((N : ℝ) - 1 : ℝ) : ℂ) * eC := fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have herase : (∑ j ∈ Finset.univ.erase i, if i = j then (N : ℂ) else eC) =
        ∑ _j ∈ Finset.univ.erase i, eC :=
      Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.mem_erase.mp hj).1.symm
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
      nsmul_eq_mul, Nat.cast_sub hN]
    push_cast; rfl
  simp_rw [hrow_j, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  dsimp only [eC]; push_cast; ring

/-- **Exact Finite-$N$ Many-Body Periodic Brownian Siegert Theorem**: for `0 < N` mutually
independent 3D Brownian atoms uniformly initialized in `(0, L_box]^3` sharing nonzero form factor
`f₀ ≠ 0` at a nonzero reciprocal-lattice wavevector `q ∈ reciprocalLattice (cubicLattice L_box)`,
the normalized two-time ensemble intensity autocorrelation equals
$1 + (1 - 1 / N)\,\exp(-2 D \lvert\bm{q}\rvert^2 \tau)$. -/
theorem siegert_manyBody_brownian_g2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} (hN : 0 < N)
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {L_box D f₀ : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    {R₀ : Fin N → Ω → EuclideanSpace ℝ (Fin 3)} {W : Fin N → Fin 3 → ℝ≥0 → Ω → ℝ}
    (hL : 0 < L_box) (hD : 0 ≤ D) (hq_ne : q ≠ 0)
    (hq : q ∈ reciprocalLattice (cubicLattice L_box))
    (hf₀ : f₀ ≠ 0) (hf : ∀ i : Fin N, f i q = f₀)
    (hindep_atoms : iIndepFun (fun i ω ↦ (R₀ i ω, fun μ s ↦ W i μ s ω)) P)
    (hindep_init : ∀ i : Fin N, IndepFun (R₀ i) (fun ω μ s ↦ W i μ s ω) P)
    (hlaw_init : ∀ i : Fin N, HasLaw (R₀ i) (uniformCubeMeasure L_box) P)
    (hW : ∀ i : Fin N, IsIndepPreBrownian (W i) P) (t τ : ℝ≥0) :
    (∫ ω, scatteringIntensity f (fun i ↦ brownianParticleTrajectory (R₀ i) D (W i) t ω) q *
        scatteringIntensity f (fun i ↦ brownianParticleTrajectory (R₀ i) D (W i) (t + τ) ω) q ∂P) /
      (∫ ω, scatteringIntensity f
        (fun i ↦ brownianParticleTrajectory (R₀ i) D (W i) t ω) q ∂P) ^ 2 =
      1 + (1 - 1 / (N : ℝ)) * Real.exp (-2 * diffusiveDecayRate D q * (τ : ℝ)) := by
  rw [integral_manyBody_brownian_scatteringIntensity_mul hN hL hD hq_ne hq hf hindep_atoms
      hindep_init hlaw_init hW t τ,
    integral_manyBody_brownian_scatteringIntensity hN hL hD hq_ne hq hf hindep_atoms hindep_init
      hlaw_init hW t]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hN_ne, hf₀]

/-- **Zero-Lag Ensemble Optical Contrast of $N$ Periodic Brownian Scatterers**: at zero lag, the
normalized intensity variance `(⟨I^2⟩ - ⟨I⟩^2) / ⟨I⟩^2` of `N` independent periodic Brownian atoms
equals `1 - 1 / N`. -/
theorem contrast_manyBody_brownian_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} (hN : 0 < N)
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {L_box D f₀ : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    {R₀ : Fin N → Ω → EuclideanSpace ℝ (Fin 3)} {W : Fin N → Fin 3 → ℝ≥0 → Ω → ℝ}
    (hL : 0 < L_box) (hD : 0 ≤ D) (hq_ne : q ≠ 0)
    (hq : q ∈ reciprocalLattice (cubicLattice L_box))
    (hf₀ : f₀ ≠ 0) (hf : ∀ i : Fin N, f i q = f₀)
    (hindep_atoms : iIndepFun (fun i ω ↦ (R₀ i ω, fun μ s ↦ W i μ s ω)) P)
    (hindep_init : ∀ i : Fin N, IndepFun (R₀ i) (fun ω μ s ↦ W i μ s ω) P)
    (hlaw_init : ∀ i : Fin N, HasLaw (R₀ i) (uniformCubeMeasure L_box) P)
    (hW : ∀ i : Fin N, IsIndepPreBrownian (W i) P) (t : ℝ≥0) :
    (∫ ω, scatteringIntensity f (fun i ↦ brownianParticleTrajectory (R₀ i) D (W i) t ω) q ^ 2 ∂P -
        (∫ ω, scatteringIntensity f
          (fun i ↦ brownianParticleTrajectory (R₀ i) D (W i) t ω) q ∂P) ^ 2) /
      (∫ ω, scatteringIntensity f
        (fun i ↦ brownianParticleTrajectory (R₀ i) D (W i) t ω) q ∂P) ^ 2 =
      1 - 1 / (N : ℝ) := by
  have hg2 := siegert_manyBody_brownian_g2 hN hL hD hq_ne hq hf₀ hf hindep_atoms hindep_init
    hlaw_init hW t 0
  simp only [add_zero, ← sq, NNReal.coe_zero, mul_zero, Real.exp_zero, mul_one] at hg2
  have hmean := integral_manyBody_brownian_scatteringIntensity hN hL hD hq_ne hq hf hindep_atoms
    hindep_init hlaw_init hW t
  have hden_ne : (∫ ω, scatteringIntensity f
      (fun i ↦ brownianParticleTrajectory (R₀ i) D (W i) t ω) q ∂P) ^ 2 ≠ 0 := by
    rw [hmean]
    exact pow_ne_zero 2 (mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (pow_ne_zero 2 hf₀))
  rw [sub_div, div_self hden_ne, hg2]
  ring

/-- **Many-Body Periodic Brownian Siegert Identity in Contrast--ISF Form**: for every finite atom
count `0 < N`, the ensemble intensity autocorrelation satisfies
$g_{2,\mathrm{ens}}(\bm{q}, \tau) = 1 + \beta_{0,\mathrm{ens}}(\bm{q})\,
\lvert \hat{F}_{\mathrm{ens}}(\bm{q}, \tau)\rvert^2$ directly in terms of the ensemble optical
contrast and the normalized ensemble intermediate scattering function. -/
theorem siegert_manyBody_brownian_eq_contrast_mul_isf_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} (hN : 0 < N)
    {f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ} {L_box D f₀ : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    {R₀ : Fin N → Ω → EuclideanSpace ℝ (Fin 3)} {W : Fin N → Fin 3 → ℝ≥0 → Ω → ℝ}
    (hL : 0 < L_box) (hD : 0 ≤ D) (hq_ne : q ≠ 0)
    (hq : q ∈ reciprocalLattice (cubicLattice L_box))
    (hf₀ : f₀ ≠ 0) (hf : ∀ i : Fin N, f i q = f₀)
    (hindep_atoms : iIndepFun (fun i ω ↦ (R₀ i ω, fun μ s ↦ W i μ s ω)) P)
    (hindep_init : ∀ i : Fin N, IndepFun (R₀ i) (fun ω μ s ↦ W i μ s ω) P)
    (hlaw_init : ∀ i : Fin N, HasLaw (R₀ i) (uniformCubeMeasure L_box) P)
    (hW : ∀ i : Fin N, IsIndepPreBrownian (W i) P) (t τ : ℝ≥0) :
    (∫ ω, scatteringIntensity f (fun i ↦ brownianParticleTrajectory (R₀ i) D (W i) t ω) q *
        scatteringIntensity f (fun i ↦ brownianParticleTrajectory (R₀ i) D (W i) (t + τ) ω) q ∂P) /
      (∫ ω, scatteringIntensity f
        (fun i ↦ brownianParticleTrajectory (R₀ i) D (W i) t ω) q ∂P) ^ 2 =
      1 +
        ((∫ ω, scatteringIntensity f
              (fun i ↦ brownianParticleTrajectory (R₀ i) D (W i) t ω) q ^ 2 ∂P -
            (∫ ω, scatteringIntensity f
              (fun i ↦ brownianParticleTrajectory (R₀ i) D (W i) t ω) q ∂P) ^ 2) /
          (∫ ω, scatteringIntensity f
            (fun i ↦ brownianParticleTrajectory (R₀ i) D (W i) t ω) q ∂P) ^ 2) *
        ‖((∫ ω, (∑ i : Fin N, ∑ j : Fin N, (f i q : ℂ) * (f j q : ℂ) *
              Complex.exp (-Complex.I * ↑(inner ℝ q
                (brownianParticleTrajectory (R₀ i) D (W i) t ω -
                  brownianParticleTrajectory (R₀ j) D (W j) (t + τ) ω)))) ∂P) /
            (formFactorSqSum f q : ℂ)) /
          ((∫ ω, (∑ i : Fin N, ∑ j : Fin N, (f i q : ℂ) * (f j q : ℂ) *
              Complex.exp (-Complex.I * ↑(inner ℝ q
                (brownianParticleTrajectory (R₀ i) D (W i) t ω -
                  brownianParticleTrajectory (R₀ j) D (W j) (t + 0) ω)))) ∂P) /
            (formFactorSqSum f q : ℂ))‖ ^ 2 := by
  have hf_ex : ∃ j : Fin N, f j q ≠ 0 := ⟨⟨0, hN⟩, (hf ⟨0, hN⟩).trans_ne hf₀⟩
  rw [siegert_manyBody_brownian_g2 hN hL hD hq_ne hq hf₀ hf hindep_atoms hindep_init hlaw_init
      hW t τ,
    contrast_manyBody_brownian_zero hN hL hD hq_ne hq hf₀ hf hindep_atoms hindep_init hlaw_init
      hW t,
    integral_manyBody_brownian_normalized_isf_of_mem_reciprocalLattice hL hD hq_ne hq hf_ex
      hindep_atoms hindep_init hlaw_init hW t τ,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add]
  have hexp2 : -diffusiveDecayRate D q * (τ : ℝ) + -diffusiveDecayRate D q * (τ : ℝ) =
      -2 * diffusiveDecayRate D q * (τ : ℝ) := by ring
  rw [hexp2]

/-- **Thermodynamic $N \to \infty$ Limit of the Many-Body Brownian Siegert Relation**: as the atom
count `N` tends to infinity, the finite-`N` ensemble intensity autocorrelation
`1 + (1 - 1 / N) * exp(-2 * D * ‖q‖^2 * τ)` converges to the coherent circular complex Gaussian
Siegert limit `1 + exp(-2 * D * ‖q‖^2 * τ)` with unit contrast `β₀ → 1`. -/
theorem tendsto_siegert_manyBody_brownian_g2_atTop
    (D : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (τ : ℝ≥0) :
    Tendsto
      (fun N : ℕ ↦ 1 + (1 - 1 / (N : ℝ)) * Real.exp (-2 * diffusiveDecayRate D q * (τ : ℝ)))
      atTop (nhds (1 + Real.exp (-2 * diffusiveDecayRate D q * (τ : ℝ)))) := by
  have h1 : Tendsto (fun N : ℕ ↦ 1 - 1 / (N : ℝ)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
  simpa using tendsto_const_nhds.add
    (h1.mul_const (Real.exp (-2 * diffusiveDecayRate D q * (τ : ℝ))))

/-- **Concrete Continuous-Path Wiener-Space Witness for Many-Body Brownian Siegert & ISF**: for
every `1 < N`, `0 < L_box`, and `0 < D`, there exists a nontrivial probability space `(Ω, P)`
carrying `N` mutually independent continuous-path 3D Brownian motions (`IsIndepBrownian`),
independent uniform periodic-box initial positions `R₀`, a positive Gaussian-sum atomic form factor
`f` with common value `f₀ > 0` at `q ∈ reciprocalLattice (cubicLattice L_box)` (`q ≠ 0`), strictly
positive ensemble optical contrast `0 < 1 - 1 / N`, strictly positive mean intensity, and both the
normalized diffusive ISF law and the exact finite-`N` Siegert relation holding simultaneously. -/
theorem exists_manyBody_brownian_siegert_wiener_witness
    {N : ℕ} (hN : 1 < N) {L_box D : ℝ} (hL : 0 < L_box) (hD : 0 < D) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ) (f₀ : ℝ) (q : EuclideanSpace ℝ (Fin 3))
      (R₀ : Fin N → Ω → EuclideanSpace ℝ (Fin 3)) (W : Fin N → Fin 3 → ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ q ≠ 0 ∧ q ∈ reciprocalLattice (cubicLattice L_box) ∧
      0 < f₀ ∧ (∀ i : Fin N, f i q = f₀) ∧ 0 < 1 - 1 / (N : ℝ) ∧
      0 < diffusiveDecayRate D q ∧
      iIndepFun (fun i ω ↦ (R₀ i ω, fun μ s ↦ W i μ s ω)) P ∧
      (∀ i : Fin N, IndepFun (R₀ i) (fun ω μ s ↦ W i μ s ω) P) ∧
      (∀ i : Fin N, HasLaw (R₀ i) (uniformCubeMeasure L_box) P) ∧
      (∀ i : Fin N, IsIndepBrownian (W i) P) ∧
      (∀ t : ℝ≥0,
        0 < ∫ ω, scatteringIntensity f
          (fun i ↦ brownianParticleTrajectory (R₀ i) D (W i) t ω) q ∂P) ∧
      (∀ t τ : ℝ≥0,
        ((∫ ω, (∑ i : Fin N, ∑ j : Fin N, (f i q : ℂ) * (f j q : ℂ) *
            Complex.exp (-Complex.I * ↑(inner ℝ q
              (brownianParticleTrajectory (R₀ i) D (W i) t ω -
                brownianParticleTrajectory (R₀ j) D (W j) (t + τ) ω)))) ∂P) /
          (formFactorSqSum f q : ℂ)) /
        ((∫ ω, (∑ i : Fin N, ∑ j : Fin N, (f i q : ℂ) * (f j q : ℂ) *
            Complex.exp (-Complex.I * ↑(inner ℝ q
              (brownianParticleTrajectory (R₀ i) D (W i) t ω -
                brownianParticleTrajectory (R₀ j) D (W j) (t + 0) ω)))) ∂P) /
          (formFactorSqSum f q : ℂ)) =
          (Real.exp (-diffusiveDecayRate D q * (τ : ℝ)) : ℂ)) ∧
      (∀ t τ : ℝ≥0,
        (∫ ω, scatteringIntensity f
              (fun i ↦ brownianParticleTrajectory (R₀ i) D (W i) t ω) q *
            scatteringIntensity f
              (fun i ↦ brownianParticleTrajectory (R₀ i) D (W i) (t + τ) ω) q ∂P) /
          (∫ ω, scatteringIntensity f
            (fun i ↦ brownianParticleTrajectory (R₀ i) D (W i) t ω) q ∂P) ^ 2 =
          1 + (1 - 1 / (N : ℝ)) * Real.exp (-2 * diffusiveDecayRate D q * (τ : ℝ))) := by
  have hN_pos : 0 < N := Nat.zero_lt_of_lt hN
  obtain ⟨Ω, mΩ, hnt, P, _, q, R₀, W, hprob, _, hq_ne, hq_grid, _, hΓ_pos, hindep_atoms,
    hindep_init, hlaw_init, hW_bm, _⟩ :=
    exists_manyBody_brownian_wiener_witness hN_pos hL hD
  let fAtom := gaussianSumFormFactor (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 1) 1
  let f : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ fAtom
  let f₀ : ℝ := fAtom q
  have hf₀_pos : 0 < f₀ :=
    gaussianSumFormFactor_pos (fun _ : Fin 1 ↦ (1 : ℝ)) one_pos (fun _ ↦ zero_le_one) q
  have hf_const : ∀ i : Fin N, f i q = f₀ := fun _ ↦ rfl
  have hf_ex : ∃ j : Fin N, f j q ≠ 0 := ⟨⟨0, hN_pos⟩, hf₀_pos.ne'⟩
  have hq_mem : q ∈ reciprocalLattice (cubicLattice L_box) :=
    (mem_reciprocalLattice_cubicLattice_iff hL).mpr hq_grid
  have hW_pre : ∀ i : Fin N, IsIndepPreBrownian (W i) P :=
    fun i ↦ (hW_bm i).toIsIndepPreBrownian
  have hcontrast_pos : 0 < 1 - 1 / (N : ℝ) := by
    have hN1 : (1 : ℝ) < (N : ℝ) := Nat.one_lt_cast.mpr hN
    linarith [div_lt_one (by positivity : (0 : ℝ) < (N : ℝ)) |>.mpr hN1]
  refine ⟨Ω, mΩ, hnt, P, f, f₀, q, R₀, W, hprob, hq_ne, hq_mem, hf₀_pos, hf_const,
    hcontrast_pos, hΓ_pos, hindep_atoms, hindep_init, hlaw_init, hW_bm,
    fun t ↦ ?_, fun t τ ↦ ?_, fun t τ ↦ ?_⟩
  · rw [integral_manyBody_brownian_scatteringIntensity hN_pos hL hD.le hq_ne hq_mem hf_const
      hindep_atoms hindep_init hlaw_init hW_pre t]
    exact mul_pos (Nat.cast_pos.mpr hN_pos) (pow_pos hf₀_pos 2)
  · exact integral_manyBody_brownian_normalized_isf_of_mem_reciprocalLattice hL hD.le hq_ne hq_mem
      hf_ex hindep_atoms hindep_init hlaw_init hW_pre t τ
  · exact siegert_manyBody_brownian_g2 hN_pos hL hD.le hq_ne hq_mem hf₀_pos.ne' hf_const
      hindep_atoms hindep_init hlaw_init hW_pre t τ

end Papers.arxiv_2204_13241
