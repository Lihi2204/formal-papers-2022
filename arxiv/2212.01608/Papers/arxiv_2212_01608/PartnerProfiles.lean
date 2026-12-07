module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Rahul Ghosh, Sauvik Sen,
   "Refractive index profiles for a $\mathcal{PT}$-symmetric optical structure",
   arXiv:2212.01608 (v2), https://arxiv.org/abs/2212.01608, DOI:
   https://doi.org/10.1142/S0217732324500822. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_01608.SupersymmetricHelmholtz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 3.1 & 3.2: Partner Refractive Index Profiles for $\mathcal{PT}$-Symmetric Waveguides

Formalization of Subsections 3.1 (`Main.tex:254-333`) and 3.2 (`Main.tex:340-392`) of Bagchi,
Ghosh, and Sen (`arXiv:2212.01608v2`):

* **Subsection 3.1 (`v(z) = v_0 e^{i\beta z}`)**:
  - Perturbation representation $n^{(+)}(z) = n_0(1 + v_0 e^{i\beta z})$, its optical
    $\mathcal{PT}$-symmetry $n^{(+)}(z) = \overline{n^{(+)}(-z)}$, and
    the upper-partner Riccati relation together with its equivalence to
    the coupled real/imaginary ODE system (`Main.tex:271-274`).
  - Exact solution by $f(z) = -\beta\frac{v_0}{2}\sin(\beta z)$,
    $g(z) = \beta\frac{v_0}{2}\cos(\beta z)$, and
    $W(z) = -\frac{\beta v_0}{2}(\sin(\beta z) - i\cos(\beta z))$ under
    $\beta = \pm 2k$ and $k = \pm\sqrt{\varepsilon - \lambda}$ (`Main.tex:278-283`).
  - Sharp repaired trigonometric formula `partnerPotentialMinus_planeWave_eq_repaired` for
    $V^{(-)} = W^2 - W' + \lambda$, alongside counterexample theorem
    `partnerPotentialMinus_planeWave_ne_printed` documenting the extraneous $+1$ shift in printed
     (`Main.tex:300-301`) and `planeWave_figure2_parameters_witness`.
  - Superpartner refractive index $n^{(-)}(z) = n_0(1 - v_0 e^{i\beta z})$ (`Main.tex:303`), its
    lower-partner Riccati identity, $\mathcal{PT}$-symmetry, opposite gain/loss imaginary part, and
    the constant-sum law $n^{(+)}(z) + n^{(-)}(z) = 2 n_0$ (, `Main.tex:305`).

* **Subsection 3.2 (`v(z) = \nu_1 \cos 2\beta z + i \nu_2 \sin 2\beta z`)**:
  - Bichromatic periodic profile $n^{(+)}(z) = \eta_0 + \eta_1 \cos(2\beta z) + i\eta_2 \sin(2\beta
    z) = \eta_0(1 + \nu_1 \cos(2\beta z) + i\nu_2 \sin(2\beta z))$ (`Main.tex:343, 368`) and its
    optical $\mathcal{PT}$-symmetry.
  - Repaired upper-partner Riccati equation $k^2(1 + \nu_1 \cos 2\beta z + i\nu_2 \sin 2\beta z)^2
    = \varepsilon - \lambda - (W^2 + W')$ and equivalence with the coupled real/imaginary ODE
    system (`Main.tex:371-376`), paired with counterexample theorem
    `bichromatic_printed_riccati_false` refuting the literal $W^2 - W'$ sign typo in printed
     (`Main.tex:366`) and `bichromatic_figure3_parameters_witness`.
  - Exact solution by $f(z) = -\nu_1\beta\sin(2\beta z)$ and $g(z) = \nu_2\beta\cos(2\beta z)$
    under $\beta = \pm k$ and $\varepsilon - \lambda = k^2(1 + \nu_1^2 - \nu_2^2)$
    (`Main.tex:380-385`).
  - Superpartner refractive index $n^{(-)}(z) = \eta_0(1 - \nu_1 \cos(2\beta z) - i\nu_2
    \sin(2\beta z))$ (`Main.tex:389`), its lower-partner Riccati identity, $\mathcal{PT}$-symmetry,
    opposite gain/loss imaginary part, and the constant-sum law $n^{(+)}(z) + n^{(-)}(z) = 2\eta_0$
    (`Main.tex:391`).

## Main declarations

* `Papers.arxiv_2212_01608.isPTSymmetric_planeWaveIndexPlus`,
  `Papers.arxiv_2212_01608.planeWave_riccati_iff_coupled_re_im`,
  `Papers.arxiv_2212_01608.planeWave_superpotential_solves_riccati`
* `Papers.arxiv_2212_01608.partnerPotentialMinus_planeWave_eq_repaired`,
  `Papers.arxiv_2212_01608.partnerPotentialMinus_planeWave_ne_printed`,
  `Papers.arxiv_2212_01608.planeWave_figure2_parameters_witness`
* `Papers.arxiv_2212_01608.planeWaveIndexMinus_superpartner_properties`
* `Papers.arxiv_2212_01608.isPTSymmetric_bichromaticIndexPlus`,
  `Papers.arxiv_2212_01608.bichromatic_riccati_iff_coupled_re_im`,
  `Papers.arxiv_2212_01608.bichromatic_superpotential_solves_riccati`
* `Papers.arxiv_2212_01608.bichromatic_printed_riccati_false`,
  `Papers.arxiv_2212_01608.bichromatic_figure3_parameters_witness`
* `Papers.arxiv_2212_01608.bichromaticIndexMinus_superpartner_properties`

## Source correspondence

* Subsection 3.1 (`Main.tex:254-333`): , ,
  , , ,
* Subsection 3.2 (`Main.tex:340-392`): , coupled equations
  (`Main.tex:371-376`), superpotential solution (`Main.tex:380-385`), superpartner index and sum
  identity (`Main.tex:389-391`)

## Formalization Notes

*  (`Main.tex:300-301`): extraneous $+1$ inside $\gamma(\cdots)$ shifts $V^{(-)}$
  by $+\gamma = \beta^2 v_0^2 / 4$ whenever $\beta \neq 0$ and $v_0 \neq 0$; proved via
  `partnerPotentialMinus_planeWave_ne_printed` and repaired via
  `partnerPotentialMinus_planeWave_eq_repaired`.
*  (`Main.tex:366`): printed RHS writes $W^2 - W'$ instead of the upper
  partner sign $W^2 + W'$ used in (`Main.tex:371-391`); proved via
  `bichromatic_printed_riccati_false` and repaired via `bichromatic_superpotential_solves_riccati`.
-/

public section

namespace Papers.arxiv_2212_01608

/-! ### Trigonometric and Complex-Exponential Helpers -/

private lemma exp_I_mul_real_eq_cos_add_I_sin (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
  rw [mul_comm, Complex.exp_ofReal_mul_I]
  ring

private lemma ofReal_add_I_mul_eq_iff (a₁ b₁ a₂ b₂ : ℝ) :
    (a₁ : ℂ) + Complex.I * (b₁ : ℂ) = (a₂ : ℂ) + Complex.I * (b₂ : ℂ) ↔
      a₁ = a₂ ∧ b₁ = b₂ := by
  rw [Complex.ext_iff]
  simp

private lemma ofReal_mul_im (a : ℝ) (w : ℂ) : ((a : ℂ) * w).im = a * w.im := by
  simp

private lemma conj_exp_I_mul_neg (β z : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (β : ℂ) * ((-z : ℝ) : ℂ))) =
      Complex.exp (Complex.I * (β : ℂ) * (z : ℂ)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp

private lemma hasDerivAt_real_sin_mul (α z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (α * t)) (α * Real.cos (α * z)) z := by
  have hlin : HasDerivAt (fun t : ℝ ↦ α * t) α z := by
    simpa [mul_one] using (hasDerivAt_id z).const_mul α
  simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_sin (α * z)).comp z hlin

private lemma hasDerivAt_real_cos_mul (α z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (α * t)) (-α * Real.sin (α * z)) z := by
  have hlin : HasDerivAt (fun t : ℝ ↦ α * t) α z := by
    simpa [mul_one] using (hasDerivAt_id z).const_mul α
  simpa [Function.comp_def, mul_comm, neg_mul] using (Real.hasDerivAt_cos (α * z)).comp z hlin

/-! ### Subsection 3.1: Plane-Wave Perturbation $v(z) = v_0 e^{i \beta z}$ -/

/-- Perturbation identity $n^{(+)}(z) = n_0 (1 + v(z))$ and
optical $\mathcal{PT}$-symmetry $n^{(+)}(z) = \overline{n^{(+)}(-z)}$ for the plane-wave profile
$v(z) = v_0 e^{i\beta z}$ (`Main.tex:255-265`). -/
theorem isPTSymmetric_planeWaveIndexPlus (n₀ v₀ β : ℝ) :
    planeWaveIndexPlus n₀ v₀ β = perturbedIndex n₀ (planeWavePerturbation v₀ β) ∧
      IsPTSymmetric (planeWaveIndexPlus n₀ v₀ β) := by
  refine ⟨?_, ?_⟩
  · ext z
    simp [planeWaveIndexPlus_apply, perturbedIndex_apply, planeWavePerturbation_apply]
  · rw [isPTSymmetric_iff]
    intro z
    rw [planeWaveIndexPlus_apply, planeWaveIndexPlus_apply, map_mul, map_add, map_one,
      map_mul, Complex.conj_ofReal, Complex.conj_ofReal, conj_exp_I_mul_neg]

/-- Normalized square expansion $k^2 (n^{(+)}(z)/n_0)^2 = k^2 (1 + 2 v_0 e^{i\beta z} + v_0^2
e^{i 2\beta z})$ (, `Main.tex:265-266`) for $n_0 \neq 0$. -/
theorem planeWaveIndexPlus_sq_expansion {n₀ : ℝ} (hn₀ : n₀ ≠ 0) (k v₀ β z : ℝ) :
    (k : ℂ) ^ 2 * (planeWaveIndexPlus n₀ v₀ β z / (n₀ : ℂ)) ^ 2 =
      (k : ℂ) ^ 2 *
        (1 + 2 * (v₀ : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (z : ℂ)) +
          (v₀ : ℂ) ^ 2 * Complex.exp (Complex.I * (2 * (β : ℂ) * (z : ℂ)))) := by
  have hn₀C : (n₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn₀
  have hquot : planeWaveIndexPlus n₀ v₀ β z / (n₀ : ℂ) =
      1 + (v₀ : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (z : ℂ)) := by
    simp only [planeWaveIndexPlus_apply]
    exact mul_div_cancel_left₀ _ hn₀C
  rw [hquot]
  have hexp2 : Complex.exp (Complex.I * (β : ℂ) * (z : ℂ)) ^ 2 =
      Complex.exp (Complex.I * (2 * (β : ℂ) * (z : ℂ))) := by
    rw [sq, ← Complex.exp_add]
    congr 1
    ring
  calc
    (k : ℂ) ^ 2 * (1 + (v₀ : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (z : ℂ))) ^ 2
      = (k : ℂ) ^ 2 *
          (1 + 2 * (v₀ : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (z : ℂ)) +
            (v₀ : ℂ) ^ 2 * Complex.exp (Complex.I * (β : ℂ) * (z : ℂ)) ^ 2) := by ring
    _ = (k : ℂ) ^ 2 *
          (1 + 2 * (v₀ : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (z : ℂ)) +
            (v₀ : ℂ) ^ 2 * Complex.exp (Complex.I * (2 * (β : ℂ) * (z : ℂ)))) := by rw [hexp2]

/-- Equivalence between the complex plane-wave Riccati equation  and the
coupled real/imaginary differential system (`Main.tex:271-274`) for $W = f + i g$. -/
theorem planeWave_riccati_iff_coupled_re_im (ε lam k v₀ β : ℝ) {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℝ) :
    ((k : ℂ) ^ 2 *
        (1 + 2 * (v₀ : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (z : ℂ)) +
          (v₀ : ℂ) ^ 2 * Complex.exp (Complex.I * (2 * (β : ℂ) * (z : ℂ)))) =
      (ε : ℂ) - (lam : ℂ) -
        (complexSuperpotential f g z ^ 2 + deriv (complexSuperpotential f g) z)) ↔
      (k ^ 2 * (1 + 2 * v₀ * Real.cos (β * z) + v₀ ^ 2 * Real.cos (2 * β * z)) =
          ε - (f z ^ 2 - g z ^ 2 + deriv f z + lam) ∧
        k ^ 2 * (2 * v₀ * Real.sin (β * z) + v₀ ^ 2 * Real.sin (2 * β * z)) =
          -(2 * f z * g z + deriv g z)) := by
  obtain ⟨hd, _, _, _, _⟩ := complexSuperpotential_riccati_re_im hf hg z
  have he1 : Complex.exp (Complex.I * (β : ℂ) * (z : ℂ)) =
      (Real.cos (β * z) : ℂ) + Complex.I * (Real.sin (β * z) : ℂ) := by
    simpa [mul_assoc, Complex.ofReal_mul] using exp_I_mul_real_eq_cos_add_I_sin (β * z)
  have he2 : Complex.exp (Complex.I * (2 * (β : ℂ) * (z : ℂ))) =
      (Real.cos (2 * β * z) : ℂ) + Complex.I * (Real.sin (2 * β * z) : ℂ) := by
    simpa [mul_assoc, Complex.ofReal_mul] using exp_I_mul_real_eq_cos_add_I_sin (2 * β * z)
  have hlhs : (k : ℂ) ^ 2 *
      (1 + 2 * (v₀ : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (z : ℂ)) +
        (v₀ : ℂ) ^ 2 * Complex.exp (Complex.I * (2 * (β : ℂ) * (z : ℂ)))) =
      ((k ^ 2 * (1 + 2 * v₀ * Real.cos (β * z) + v₀ ^ 2 * Real.cos (2 * β * z)) : ℝ) : ℂ) +
        Complex.I *
          ((k ^ 2 * (2 * v₀ * Real.sin (β * z) + v₀ ^ 2 * Real.sin (2 * β * z)) : ℝ) : ℂ) := by
    rw [he1, he2]
    push_cast
    ring
  have hrhs : (ε : ℂ) - (lam : ℂ) -
      (complexSuperpotential f g z ^ 2 + deriv (complexSuperpotential f g) z) =
      ((ε - (f z ^ 2 - g z ^ 2 + deriv f z + lam) : ℝ) : ℂ) +
        Complex.I * ((-(2 * f z * g z + deriv g z) : ℝ) : ℂ) := by
    rw [hd, complexSuperpotential_apply]
    push_cast
    linear_combination -((g z : ℂ) ^ 2) * Complex.I_sq
  rw [hlhs, hrhs, ofReal_add_I_mul_eq_iff]

/-- Equivalence of the trigonometric representation `planeWaveSuperpotential`, the real/imaginary
decomposition `complexSuperpotential (planeWaveF v₀ β) (planeWaveG v₀ β)`, and the complex
exponential form $i \frac{\beta v_0}{2} e^{i\beta z}$ (, `Main.tex:278-283`).
-/
theorem planeWaveSuperpotential_representations (v₀ β z : ℝ) :
    planeWaveSuperpotential v₀ β z =
        complexSuperpotential (planeWaveF v₀ β) (planeWaveG v₀ β) z ∧
      planeWaveSuperpotential v₀ β z =
        Complex.I * ((β : ℂ) * (v₀ : ℂ) / 2) *
          Complex.exp (Complex.I * (β : ℂ) * (z : ℂ)) := by
  have he1 : Complex.exp (Complex.I * (β : ℂ) * (z : ℂ)) =
      (Real.cos (β * z) : ℂ) + Complex.I * (Real.sin (β * z) : ℂ) := by
    simpa [mul_assoc, Complex.ofReal_mul] using exp_I_mul_real_eq_cos_add_I_sin (β * z)
  refine ⟨?_, ?_⟩
  · simp only [planeWaveSuperpotential_apply, complexSuperpotential_apply, planeWaveF_apply,
      planeWaveG_apply]
    push_cast
    ring
  · rw [he1, planeWaveSuperpotential_apply]
    linear_combination
      -(((β : ℂ) * (v₀ : ℂ) / 2) * (Real.sin (β * z) : ℂ)) * Complex.I_sq

private lemma hasDerivAt_planeWaveF (v₀ β z : ℝ) :
    HasDerivAt (planeWaveF v₀ β) (-β ^ 2 * (v₀ / 2) * Real.cos (β * z)) z := by
  have hfun : planeWaveF v₀ β = fun t ↦ (-β * (v₀ / 2)) * Real.sin (β * t) := by
    ext t; simp [planeWaveF_apply, mul_assoc]
  rw [hfun]
  convert (hasDerivAt_real_sin_mul β z).const_mul (-β * (v₀ / 2)) using 1
  ring

private lemma hasDerivAt_planeWaveG (v₀ β z : ℝ) :
    HasDerivAt (planeWaveG v₀ β) (-β ^ 2 * (v₀ / 2) * Real.sin (β * z)) z := by
  have hfun : planeWaveG v₀ β = fun t ↦ (β * (v₀ / 2)) * Real.cos (β * t) := by
    ext t; simp [planeWaveG_apply, mul_assoc]
  rw [hfun]
  convert (hasDerivAt_real_cos_mul β z).const_mul (β * (v₀ / 2)) using 1
  ring

private lemma hasDerivAt_planeWaveSuperpotential (v₀ β z : ℝ) :
    HasDerivAt (planeWaveSuperpotential v₀ β)
      (-((β : ℂ) ^ 2 * (v₀ : ℂ) / 2) * Complex.exp (Complex.I * (β : ℂ) * (z : ℂ))) z := by
  have hfun : planeWaveSuperpotential v₀ β =
      fun t : ℝ ↦ Complex.I * ((β : ℂ) * (v₀ : ℂ) / 2) *
        Complex.exp (Complex.I * (β : ℂ) * (t : ℂ)) := by
    ext t
    exact (planeWaveSuperpotential_representations v₀ β t).2
  rw [hfun]
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (β : ℂ) * (t : ℂ)))
      (Complex.I * (β : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (z : ℂ))) z := by
    have hofR : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 z := by
      have hfun : (fun t : ℝ ↦ (t : ℂ)) = ⇑Complex.ofRealCLM := by
        ext t; simp
      rw [hfun]
      simpa using (Complex.ofRealCLM.hasFDerivAt).comp_hasDerivAt z (hasDerivAt_id z)
    have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (β : ℂ) * (t : ℂ))
        (Complex.I * (β : ℂ)) z := by
      simpa [mul_one] using hofR.const_mul (Complex.I * (β : ℂ))
    simpa [mul_comm, mul_left_comm, mul_assoc] using hlin.cexp
  convert hexp.const_mul (Complex.I * ((β : ℂ) * (v₀ : ℂ) / 2)) using 1
  linear_combination
    -(((β : ℂ) ^ 2 * (v₀ : ℂ) / 2) * Complex.exp (Complex.I * (β : ℂ) * (z : ℂ))) * Complex.I_sq

/-- Under the matching conditions $\beta = \pm 2 k$ and $k = \pm\sqrt{\varepsilon - \lambda}$ with
$\lambda \le \varepsilon$ (`Main.tex:278-283`), the functions `planeWaveF`, `planeWaveG`, and
`planeWaveSuperpotential` solve the coupled system (`Main.tex:271-274`) and match the positive
partner potential $V^{(+)}$ to the optical potential of $n^{(+)}(z) = n_0(1 + v_0 e^{i\beta z})$.
-/
theorem planeWave_superpotential_solves_riccati {ε lam k n₀ v₀ β : ℝ}
    (hn₀ : n₀ ≠ 0) (hlam_le : lam ≤ ε)
    (hβ : β = 2 * k ∨ β = -2 * k)
    (hk : k = Real.sqrt (ε - lam) ∨ k = -Real.sqrt (ε - lam)) (z : ℝ) :
    (k ^ 2 * (1 + 2 * v₀ * Real.cos (β * z) + v₀ ^ 2 * Real.cos (2 * β * z)) =
        ε - (planeWaveF v₀ β z ^ 2 - planeWaveG v₀ β z ^ 2 +
          deriv (planeWaveF v₀ β) z + lam)) ∧
      (k ^ 2 * (2 * v₀ * Real.sin (β * z) + v₀ ^ 2 * Real.sin (2 * β * z)) =
        -(2 * planeWaveF v₀ β z * planeWaveG v₀ β z + deriv (planeWaveG v₀ β) z)) ∧
      partnerPotentialPlus lam (planeWaveSuperpotential v₀ β) z =
        opticalPotential ε k n₀ (planeWaveIndexPlus n₀ v₀ β) z := by
  have hβ_sq : β ^ 2 = 4 * k ^ 2 := by
    rcases hβ with rfl | rfl <;> ring
  have hk_sq : k ^ 2 = ε - lam := by
    have hnonneg : 0 ≤ ε - lam := sub_nonneg.mpr hlam_le
    rcases hk with rfl | rfl
    · exact Real.sq_sqrt hnonneg
    · rw [neg_sq, Real.sq_sqrt hnonneg]
  have hf_diff : Differentiable ℝ (planeWaveF v₀ β) :=
    fun t ↦ (hasDerivAt_planeWaveF v₀ β t).differentiableAt
  have hg_diff : Differentiable ℝ (planeWaveG v₀ β) :=
    fun t ↦ (hasDerivAt_planeWaveG v₀ β t).differentiableAt
  have hcos2 : Real.cos (2 * β * z) = Real.cos (β * z) ^ 2 - Real.sin (β * z) ^ 2 := by
    rw [show 2 * β * z = 2 * (β * z) by ring, Real.cos_two_mul']
  have hsin2 : Real.sin (2 * β * z) = 2 * Real.sin (β * z) * Real.cos (β * z) := by
    rw [show 2 * β * z = 2 * (β * z) by ring, Real.sin_two_mul]
  have hre_eq : k ^ 2 * (1 + 2 * v₀ * Real.cos (β * z) + v₀ ^ 2 * Real.cos (2 * β * z)) =
      ε - (planeWaveF v₀ β z ^ 2 - planeWaveG v₀ β z ^ 2 +
        deriv (planeWaveF v₀ β) z + lam) := by
    rw [(hasDerivAt_planeWaveF v₀ β z).deriv, planeWaveF_apply, planeWaveG_apply, hcos2]
    linear_combination
      -(v₀ * Real.cos (β * z) / 2 +
          v₀ ^ 2 * (Real.cos (β * z) ^ 2 - Real.sin (β * z) ^ 2) / 4) * hβ_sq + hk_sq
  have him_eq : k ^ 2 * (2 * v₀ * Real.sin (β * z) + v₀ ^ 2 * Real.sin (2 * β * z)) =
      -(2 * planeWaveF v₀ β z * planeWaveG v₀ β z + deriv (planeWaveG v₀ β) z) := by
    rw [(hasDerivAt_planeWaveG v₀ β z).deriv, planeWaveF_apply, planeWaveG_apply, hsin2]
    linear_combination
      -(v₀ * Real.sin (β * z) / 2 + v₀ ^ 2 * Real.sin (β * z) * Real.cos (β * z) / 2) * hβ_sq
  refine ⟨hre_eq, him_eq, ?_⟩
  have hW_eq : planeWaveSuperpotential v₀ β =
      complexSuperpotential (planeWaveF v₀ β) (planeWaveG v₀ β) :=
    funext fun t ↦ (planeWaveSuperpotential_representations v₀ β t).1
  have hricc := (planeWave_riccati_iff_coupled_re_im ε lam k v₀ β hf_diff hg_diff z).mpr
    ⟨hre_eq, him_eq⟩
  rw [← hW_eq, ← planeWaveIndexPlus_sq_expansion hn₀ k v₀ β z] at hricc
  simp only [partnerPotentialPlus_apply, opticalPotential_apply]
  linear_combination hricc

/-- Repaired negative supersymmetric partner potential $V^{(-)}(z) = W(z)^2 - W'(z) + \lambda$ for
the plane-wave superpotential (, `Main.tex:299-302`): for $v_0 \neq 0$,
$V^{(-)}(z) = \gamma \left(-(\cos 2\beta z - \frac{2}{v_0}\cos\beta z) -
i(\sin 2\beta z - \frac{2}{v_0}\sin\beta z)\right) + \lambda$ with $\gamma = \beta^2 v_0^2 / 4$. -/
theorem partnerPotentialMinus_planeWave_eq_repaired (lam : ℝ) {v₀ : ℝ} (hv₀ : v₀ ≠ 0)
    (β z : ℝ) :
    partnerPotentialMinus lam (planeWaveSuperpotential v₀ β) z =
      planeWavePotentialMinusRepaired lam v₀ β z := by
  have hv₀C : (v₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv₀
  have hW := (planeWaveSuperpotential_representations v₀ β z).2
  have hdW := (hasDerivAt_planeWaveSuperpotential v₀ β z).deriv
  have he1 : Complex.exp (Complex.I * (β : ℂ) * (z : ℂ)) =
      (Real.cos (β * z) : ℂ) + Complex.I * (Real.sin (β * z) : ℂ) := by
    simpa [mul_assoc, Complex.ofReal_mul] using exp_I_mul_real_eq_cos_add_I_sin (β * z)
  have he2 : Complex.exp (Complex.I * (β : ℂ) * (z : ℂ)) ^ 2 =
      (Real.cos (2 * β * z) : ℂ) + Complex.I * (Real.sin (2 * β * z) : ℂ) := by
    rw [sq, ← Complex.exp_add]
    have harg : Complex.I * (β : ℂ) * (z : ℂ) + Complex.I * (β : ℂ) * (z : ℂ) =
        Complex.I * ((2 * β * z : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, exp_I_mul_real_eq_cos_add_I_sin]
  simp only [partnerPotentialMinus_apply, planeWavePotentialMinusRepaired_apply,
    planeWaveGamma_apply, hW, hdW]
  calc
    (Complex.I * ((β : ℂ) * (v₀ : ℂ) / 2) * Complex.exp (Complex.I * (β : ℂ) * (z : ℂ))) ^ 2 -
        -((β : ℂ) ^ 2 * (v₀ : ℂ) / 2) * Complex.exp (Complex.I * (β : ℂ) * (z : ℂ)) + (lam : ℂ)
      = -((β : ℂ) ^ 2 * (v₀ : ℂ) ^ 2 / 4) * Complex.exp (Complex.I * (β : ℂ) * (z : ℂ)) ^ 2 +
          ((β : ℂ) ^ 2 * (v₀ : ℂ) / 2) * Complex.exp (Complex.I * (β : ℂ) * (z : ℂ)) +
          (lam : ℂ) := by
        linear_combination
          (((β : ℂ) ^ 2 * (v₀ : ℂ) ^ 2 / 4) *
            Complex.exp (Complex.I * (β : ℂ) * (z : ℂ)) ^ 2) * Complex.I_sq
    _ = ((β ^ 2 * v₀ ^ 2 / 4 : ℝ) : ℂ) *
          (-((Real.cos (2 * β * z) : ℂ) - 2 / (v₀ : ℂ) * (Real.cos (β * z) : ℂ)) -
            Complex.I *
              ((Real.sin (2 * β * z) : ℂ) - 2 / (v₀ : ℂ) * (Real.sin (β * z) : ℂ))) +
          (lam : ℂ) := by
        rw [he2, he1]
        push_cast
        field_simp [hv₀C]
        ring

/-- Equation-level discrepancy in printed  (`Main.tex:300-301`): under all
standing and matching hypotheses of Subsection 3.1 with $k \neq 0$ and $v_0 \neq 0$, the upper
partner potential matches $n^{(+)}$, while `planeWavePotentialMinusPrinted` differs from
$V^{(-)}(z) = W(z)^2 - W'(z) + \lambda$ at every $z \in \mathbb{R}$ by the nonzero constant
$+\gamma = \beta^2 v_0^2 / 4$. -/
theorem partnerPotentialMinus_planeWave_ne_printed {ε lam k n₀ v₀ β : ℝ}
    (hn₀ : n₀ ≠ 0) (hv₀ : v₀ ≠ 0) (hk : k ≠ 0) (hlam_le : lam ≤ ε)
    (hβ : β = 2 * k ∨ β = -2 * k)
    (hk_eq : k = Real.sqrt (ε - lam) ∨ k = -Real.sqrt (ε - lam)) (z : ℝ) :
    partnerPotentialPlus lam (planeWaveSuperpotential v₀ β) z =
        opticalPotential ε k n₀ (planeWaveIndexPlus n₀ v₀ β) z ∧
      planeWavePotentialMinusPrinted lam v₀ β z -
          partnerPotentialMinus lam (planeWaveSuperpotential v₀ β) z =
        (planeWaveGamma v₀ β : ℂ) ∧
      partnerPotentialMinus lam (planeWaveSuperpotential v₀ β) z ≠
        planeWavePotentialMinusPrinted lam v₀ β z := by
  have hplus := (planeWave_superpotential_solves_riccati (v₀ := v₀) hn₀ hlam_le hβ hk_eq z).2.2
  have hdiff : planeWavePotentialMinusPrinted lam v₀ β z -
      partnerPotentialMinus lam (planeWaveSuperpotential v₀ β) z =
      (planeWaveGamma v₀ β : ℂ) := by
    rw [partnerPotentialMinus_planeWave_eq_repaired lam hv₀ β z]
    simp only [planeWavePotentialMinusPrinted_apply, planeWavePotentialMinusRepaired_apply]
    ring
  have hβ_ne : β ≠ 0 := by
    rcases hβ with rfl | rfl <;> simp [hk]
  have hγ_ne : (planeWaveGamma v₀ β : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, planeWaveGamma_apply]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hβ_ne) (pow_ne_zero 2 hv₀)) (by norm_num)
  refine ⟨hplus, hdiff, ?_⟩
  intro heq
  rw [heq, sub_self] at hdiff
  exact hγ_ne hdiff.symm

/-- Superpartner refractive index $n^{(-)}(z) = n_0 (1 - v_0 e^{i\beta z})$ (`Main.tex:303-308`):
satisfies the lower-partner Riccati index equation $k^2 (n^{(-)}/n_0)^2 = \varepsilon - \lambda -
(W^2 - W')$, matches $V^{(-)}$, is $\mathcal{PT}$-symmetric, reverses the gain/loss imaginary part
of $n^{(+)}$, and sums with $n^{(+)}$ to the constant $2 n_0$. -/
theorem planeWaveIndexMinus_superpartner_properties {ε lam k n₀ v₀ β : ℝ}
    (hn₀ : n₀ ≠ 0) (hlam_le : lam ≤ ε)
    (hβ : β = 2 * k ∨ β = -2 * k)
    (hk_eq : k = Real.sqrt (ε - lam) ∨ k = -Real.sqrt (ε - lam)) :
    (∀ z : ℝ,
        (k : ℂ) ^ 2 * (planeWaveIndexMinus n₀ v₀ β z / (n₀ : ℂ)) ^ 2 =
          (ε : ℂ) - (lam : ℂ) -
            (planeWaveSuperpotential v₀ β z ^ 2 -
              deriv (planeWaveSuperpotential v₀ β) z)) ∧
      (∀ z : ℝ,
        partnerPotentialMinus lam (planeWaveSuperpotential v₀ β) z =
          opticalPotential ε k n₀ (planeWaveIndexMinus n₀ v₀ β) z) ∧
      IsPTSymmetric (planeWaveIndexMinus n₀ v₀ β) ∧
      (∀ z : ℝ, (planeWaveIndexMinus n₀ v₀ β z).im = -(planeWaveIndexPlus n₀ v₀ β z).im) ∧
      (∀ z : ℝ,
        planeWaveIndexPlus n₀ v₀ β z + planeWaveIndexMinus n₀ v₀ β z = 2 * (n₀ : ℂ)) := by
  have hn₀C : (n₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn₀
  have hβ_sq : β ^ 2 = 4 * k ^ 2 := by
    rcases hβ with rfl | rfl <;> ring
  have hk_sq : k ^ 2 = ε - lam := by
    have hnonneg : 0 ≤ ε - lam := sub_nonneg.mpr hlam_le
    rcases hk_eq with rfl | rfl
    · exact Real.sq_sqrt hnonneg
    · rw [neg_sq, Real.sq_sqrt hnonneg]
  have hβC : (β : ℂ) ^ 2 = 4 * (k : ℂ) ^ 2 := by exact_mod_cast hβ_sq
  have hkC : (k : ℂ) ^ 2 = (ε : ℂ) - (lam : ℂ) := by exact_mod_cast hk_sq
  have hricc : ∀ z : ℝ,
      (k : ℂ) ^ 2 * (planeWaveIndexMinus n₀ v₀ β z / (n₀ : ℂ)) ^ 2 =
        (ε : ℂ) - (lam : ℂ) -
          (planeWaveSuperpotential v₀ β z ^ 2 -
            deriv (planeWaveSuperpotential v₀ β) z) := by
    intro z
    have hquot : planeWaveIndexMinus n₀ v₀ β z / (n₀ : ℂ) =
        1 - (v₀ : ℂ) * Complex.exp (Complex.I * (β : ℂ) * (z : ℂ)) := by
      simp only [planeWaveIndexMinus_apply]
      exact mul_div_cancel_left₀ _ hn₀C
    rw [hquot, (planeWaveSuperpotential_representations v₀ β z).2,
      (hasDerivAt_planeWaveSuperpotential v₀ β z).deriv]
    set E : ℂ := Complex.exp (Complex.I * (β : ℂ) * (z : ℂ))
    linear_combination
      hkC + ((v₀ : ℂ) / 2 * E - (v₀ : ℂ) ^ 2 / 4 * E ^ 2) * hβC +
        ((β : ℂ) ^ 2 * (v₀ : ℂ) ^ 2 / 4 * E ^ 2) * Complex.I_sq
  refine ⟨hricc, ?_, ?_, ?_, ?_⟩
  · exact (partnerIndex_riccati_iff ε lam k n₀ (planeWaveSuperpotential v₀ β)
      (planeWaveIndexPlus n₀ v₀ β) (planeWaveIndexMinus n₀ v₀ β)).2.mpr hricc
  · rw [isPTSymmetric_iff]
    intro z
    rw [planeWaveIndexMinus_apply, planeWaveIndexMinus_apply, map_mul, map_sub, map_one,
      map_mul, Complex.conj_ofReal, Complex.conj_ofReal, conj_exp_I_mul_neg]
  · intro z
    rw [planeWaveIndexMinus_apply, planeWaveIndexPlus_apply, ofReal_mul_im, ofReal_mul_im,
      Complex.sub_im, Complex.add_im, Complex.one_im]
    ring
  · intro z
    simp only [planeWaveIndexPlus_apply, planeWaveIndexMinus_apply]
    ring

/-- Joint non-vacuity and concrete evaluation on the Figure 2 benchmark parameters
$n_0 = 1, k = 1, \beta = 2, \varepsilon = 1, \lambda = 0, v_0 = 1$ (`Main.tex:331`): all Subsection
3.1 standing and matching hypotheses hold simultaneously, $V^{(-)}(0) = 1$, and the literal printed
 evaluates to $2 \neq 1$. -/
theorem planeWave_figure2_parameters_witness :
    (1 : ℝ) ≠ 0 ∧ (0 : ℝ) ≤ 1 ∧
      ((2 : ℝ) = 2 * 1 ∨ (2 : ℝ) = -2 * 1) ∧
      ((1 : ℝ) = Real.sqrt (1 - 0) ∨ (1 : ℝ) = -Real.sqrt (1 - 0)) ∧
      partnerPotentialMinus 0 (planeWaveSuperpotential 1 2) 0 = 1 ∧
      planeWavePotentialMinusPrinted 0 1 2 0 = 2 := by
  refine ⟨one_ne_zero, by norm_num, Or.inl (by norm_num), Or.inl (by norm_num), ?_, ?_⟩
  · rw [partnerPotentialMinus_planeWave_eq_repaired 0 one_ne_zero 2 0]
    norm_num [planeWavePotentialMinusRepaired_apply, planeWaveGamma_apply]
  · norm_num [planeWavePotentialMinusPrinted_apply, planeWaveGamma_apply]

/-! ### Subsection 3.2: Bichromatic Perturbation -/

/-- Perturbation representation $n^{(+)}(z) = \eta_0 (1 + \nu_1 \cos 2\beta z + i\nu_2 \sin 2\beta
z)$ with $\nu_1 = \eta_1 / \eta_0$, $\nu_2 = \eta_2 / \eta_0$ (`Main.tex:343, 368`) and optical
$\mathcal{PT}$-symmetry $n^{(+)}(z) = \overline{n^{(+)}(-z)}$. -/
theorem isPTSymmetric_bichromaticIndexPlus {η₀ : ℝ} (hη₀ : η₀ ≠ 0) (η₁ η₂ β : ℝ) :
    bichromaticIndexPlus η₀ η₁ η₂ β =
        perturbedIndex η₀ (bichromaticPerturbation (η₁ / η₀) (η₂ / η₀) β) ∧
      IsPTSymmetric (bichromaticIndexPlus η₀ η₁ η₂ β) := by
  have hη₀C : (η₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη₀
  refine ⟨?_, ?_⟩
  · ext z
    simp only [bichromaticIndexPlus_apply, perturbedIndex_apply, bichromaticPerturbation_apply,
      Complex.ofReal_div]
    field_simp [hη₀C]
    ring
  · rw [isPTSymmetric_iff]
    intro z
    rw [bichromaticIndexPlus_apply, bichromaticIndexPlus_apply, show 2 * β * -z = -(2 * β * z) by
      ring, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, map_add, map_add, map_mul, map_mul,
      map_mul, map_neg, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring

/-- Equivalence between the repaired upper-partner Riccati relation
$k^2 (1 + \nu_1 \cos 2\beta z + i\nu_2 \sin 2\beta z)^2 = \varepsilon - \lambda - (W^2 + W')$ and
the coupled real/imaginary differential system (`Main.tex:371-376`) for $W = f + i g$. -/
theorem bichromatic_riccati_iff_coupled_re_im (ε lam k ν₁ ν₂ β : ℝ) {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℝ) :
    ((k : ℂ) ^ 2 *
        (1 + (ν₁ : ℂ) * (Real.cos (2 * β * z) : ℂ) +
          Complex.I * (ν₂ : ℂ) * (Real.sin (2 * β * z) : ℂ)) ^ 2 =
      (ε : ℂ) - (lam : ℂ) -
        (complexSuperpotential f g z ^ 2 + deriv (complexSuperpotential f g) z)) ↔
      (k ^ 2 *
          (1 + ν₁ ^ 2 * Real.cos (2 * β * z) ^ 2 - ν₂ ^ 2 * Real.sin (2 * β * z) ^ 2 +
            2 * ν₁ * Real.cos (2 * β * z)) =
          ε - f z ^ 2 + g z ^ 2 - deriv f z - lam ∧
        k ^ 2 *
          (2 * ν₁ * ν₂ * Real.cos (2 * β * z) * Real.sin (2 * β * z) +
            2 * ν₂ * Real.sin (2 * β * z)) =
          -2 * f z * g z - deriv g z) := by
  obtain ⟨hd, _, _, _, _⟩ := complexSuperpotential_riccati_re_im hf hg z
  set C : ℝ := Real.cos (2 * β * z)
  set S : ℝ := Real.sin (2 * β * z)
  have hlhs : (k : ℂ) ^ 2 *
      (1 + (ν₁ : ℂ) * (C : ℂ) + Complex.I * (ν₂ : ℂ) * (S : ℂ)) ^ 2 =
      ((k ^ 2 * (1 + ν₁ ^ 2 * C ^ 2 - ν₂ ^ 2 * S ^ 2 + 2 * ν₁ * C) : ℝ) : ℂ) +
        Complex.I * ((k ^ 2 * (2 * ν₁ * ν₂ * C * S + 2 * ν₂ * S) : ℝ) : ℂ) := by
    push_cast
    linear_combination ((k : ℂ) ^ 2 * (ν₂ : ℂ) ^ 2 * (S : ℂ) ^ 2) * Complex.I_sq
  have hrhs : (ε : ℂ) - (lam : ℂ) -
      (complexSuperpotential f g z ^ 2 + deriv (complexSuperpotential f g) z) =
      ((ε - f z ^ 2 + g z ^ 2 - deriv f z - lam : ℝ) : ℂ) +
        Complex.I * ((-2 * f z * g z - deriv g z : ℝ) : ℂ) := by
    rw [hd, complexSuperpotential_apply]
    push_cast
    linear_combination -((g z : ℂ) ^ 2) * Complex.I_sq
  rw [hlhs, hrhs, ofReal_add_I_mul_eq_iff]

private lemma hasDerivAt_bichromaticF (ν₁ β z : ℝ) :
    HasDerivAt (bichromaticF ν₁ β) (-2 * ν₁ * β ^ 2 * Real.cos (2 * β * z)) z := by
  have hfun : bichromaticF ν₁ β = fun t ↦ (-ν₁ * β) * Real.sin ((2 * β) * t) := by
    ext t; simp [bichromaticF_apply, mul_assoc]
  rw [hfun]
  convert (hasDerivAt_real_sin_mul (2 * β) z).const_mul (-ν₁ * β) using 1
  ring

private lemma hasDerivAt_bichromaticG (ν₂ β z : ℝ) :
    HasDerivAt (bichromaticG ν₂ β) (-2 * ν₂ * β ^ 2 * Real.sin (2 * β * z)) z := by
  have hfun : bichromaticG ν₂ β = fun t ↦ (ν₂ * β) * Real.cos ((2 * β) * t) := by
    ext t; simp [bichromaticG_apply, mul_assoc]
  rw [hfun]
  convert (hasDerivAt_real_cos_mul (2 * β) z).const_mul (ν₂ * β) using 1
  ring

private lemma differentiable_bichromaticF (ν₁ β : ℝ) :
    Differentiable ℝ (bichromaticF ν₁ β) :=
  fun t ↦ (hasDerivAt_bichromaticF ν₁ β t).differentiableAt

private lemma differentiable_bichromaticG (ν₂ β : ℝ) :
    Differentiable ℝ (bichromaticG ν₂ β) :=
  fun t ↦ (hasDerivAt_bichromaticG ν₂ β t).differentiableAt

private lemma bichromaticSuperpotential_eq_complex (ν₁ ν₂ β : ℝ) :
    bichromaticSuperpotential ν₁ ν₂ β =
      complexSuperpotential (bichromaticF ν₁ β) (bichromaticG ν₂ β) :=
  funext (bichromaticSuperpotential_apply ν₁ ν₂ β)

private lemma deriv_bichromaticSuperpotential (ν₁ ν₂ β z : ℝ) :
    deriv (bichromaticSuperpotential ν₁ ν₂ β) z =
      ((-2 * ν₁ * β ^ 2 * Real.cos (2 * β * z) : ℝ) : ℂ) +
        Complex.I * ((-2 * ν₂ * β ^ 2 * Real.sin (2 * β * z) : ℝ) : ℂ) := by
  rw [bichromaticSuperpotential_eq_complex ν₁ ν₂ β,
    (complexSuperpotential_riccati_re_im (differentiable_bichromaticF ν₁ β)
      (differentiable_bichromaticG ν₂ β) z).1,
    (hasDerivAt_bichromaticF ν₁ β z).deriv, (hasDerivAt_bichromaticG ν₂ β z).deriv]

/-- Under $\beta = \pm k$ and $\varepsilon - \lambda = k^2(1 + \nu_1^2 - \nu_2^2)$
(`Main.tex:380-385`), `bichromaticF`, `bichromaticG`, and `bichromaticSuperpotential` solve the
coupled system (`Main.tex:371-376`), the repaired upper-partner Riccati relation, and the optical
potential relation $V^{(+)}(z) = \varepsilon - k^2 (n^{(+)}(z)/\eta_0)^2$. -/
theorem bichromatic_superpotential_solves_riccati {ε lam k η₀ η₁ η₂ ν₁ ν₂ β : ℝ}
    (hη₀ : η₀ ≠ 0) (hν₁ : ν₁ = η₁ / η₀) (hν₂ : ν₂ = η₂ / η₀)
    (hβ : β = k ∨ β = -k)
    (hε : ε - lam = k ^ 2 * (1 + ν₁ ^ 2 - ν₂ ^ 2)) (z : ℝ) :
    (k ^ 2 *
        (1 + ν₁ ^ 2 * Real.cos (2 * β * z) ^ 2 - ν₂ ^ 2 * Real.sin (2 * β * z) ^ 2 +
          2 * ν₁ * Real.cos (2 * β * z)) =
        ε - bichromaticF ν₁ β z ^ 2 + bichromaticG ν₂ β z ^ 2 -
          deriv (bichromaticF ν₁ β) z - lam) ∧
      (k ^ 2 *
        (2 * ν₁ * ν₂ * Real.cos (2 * β * z) * Real.sin (2 * β * z) +
          2 * ν₂ * Real.sin (2 * β * z)) =
        -2 * bichromaticF ν₁ β z * bichromaticG ν₂ β z - deriv (bichromaticG ν₂ β) z) ∧
      ((k : ℂ) ^ 2 *
        (1 + (ν₁ : ℂ) * (Real.cos (2 * β * z) : ℂ) +
          Complex.I * (ν₂ : ℂ) * (Real.sin (2 * β * z) : ℂ)) ^ 2 =
        (ε : ℂ) - (lam : ℂ) -
          (bichromaticSuperpotential ν₁ ν₂ β z ^ 2 +
            deriv (bichromaticSuperpotential ν₁ ν₂ β) z)) ∧
      partnerPotentialPlus lam (bichromaticSuperpotential ν₁ ν₂ β) z =
        opticalPotential ε k η₀ (bichromaticIndexPlus η₀ η₁ η₂ β) z := by
  have hβ_sq : β ^ 2 = k ^ 2 := by
    rcases hβ with rfl | rfl <;> ring
  have hpyth : Real.cos (2 * β * z) ^ 2 + Real.sin (2 * β * z) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (2 * β * z)
  have hre_eq :
      k ^ 2 *
          (1 + ν₁ ^ 2 * Real.cos (2 * β * z) ^ 2 - ν₂ ^ 2 * Real.sin (2 * β * z) ^ 2 +
            2 * ν₁ * Real.cos (2 * β * z)) =
        ε - bichromaticF ν₁ β z ^ 2 + bichromaticG ν₂ β z ^ 2 -
          deriv (bichromaticF ν₁ β) z - lam := by
    rw [(hasDerivAt_bichromaticF ν₁ β z).deriv, bichromaticF_apply, bichromaticG_apply]
    linear_combination
      -hε + (k ^ 2 * (ν₁ ^ 2 - ν₂ ^ 2)) * hpyth +
        (ν₁ ^ 2 * Real.sin (2 * β * z) ^ 2 - ν₂ ^ 2 * Real.cos (2 * β * z) ^ 2 -
          2 * ν₁ * Real.cos (2 * β * z)) * hβ_sq
  have him_eq :
      k ^ 2 *
          (2 * ν₁ * ν₂ * Real.cos (2 * β * z) * Real.sin (2 * β * z) +
            2 * ν₂ * Real.sin (2 * β * z)) =
        -2 * bichromaticF ν₁ β z * bichromaticG ν₂ β z - deriv (bichromaticG ν₂ β) z := by
    rw [(hasDerivAt_bichromaticG ν₂ β z).deriv, bichromaticF_apply, bichromaticG_apply]
    linear_combination
      -(2 * ν₁ * ν₂ * Real.cos (2 * β * z) * Real.sin (2 * β * z) +
          2 * ν₂ * Real.sin (2 * β * z)) * hβ_sq
  have hricc :
      (k : ℂ) ^ 2 *
          (1 + (ν₁ : ℂ) * (Real.cos (2 * β * z) : ℂ) +
            Complex.I * (ν₂ : ℂ) * (Real.sin (2 * β * z) : ℂ)) ^ 2 =
        (ε : ℂ) - (lam : ℂ) -
          (bichromaticSuperpotential ν₁ ν₂ β z ^ 2 +
            deriv (bichromaticSuperpotential ν₁ ν₂ β) z) := by
    rw [bichromaticSuperpotential_eq_complex ν₁ ν₂ β]
    exact (bichromatic_riccati_iff_coupled_re_im ε lam k ν₁ ν₂ β
      (differentiable_bichromaticF ν₁ β) (differentiable_bichromaticG ν₂ β) z).mpr
      ⟨hre_eq, him_eq⟩
  have hquot : bichromaticIndexPlus η₀ η₁ η₂ β z / (η₀ : ℂ) =
      1 + (ν₁ : ℂ) * (Real.cos (2 * β * z) : ℂ) +
        Complex.I * (ν₂ : ℂ) * (Real.sin (2 * β * z) : ℂ) := by
    have hη₀C : (η₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη₀
    rw [hν₁, hν₂]
    simp only [bichromaticIndexPlus_apply, Complex.ofReal_div]
    field_simp [hη₀C]
  refine ⟨hre_eq, him_eq, hricc, ?_⟩
  simp only [partnerPotentialPlus_apply, opticalPotential_apply, hquot]
  linear_combination hricc

/-- Equation-level sign discrepancy in printed  (`Main.tex:366`): under
all standing and matching hypotheses of Subsection 3.2 with $k \neq 0$ and $(\nu_1, \nu_2) \neq
(0, 0)$, the superpotential `bichromaticSuperpotential` (`Main.tex:380`) satisfies the upper
partner relation $V^{(+)} = \varepsilon - k^2 (n^{(+)}/\eta_0)^2$, whereas the literal printed
equation with $W^2 - W'$ on the right-hand side does not hold for all $z \in \mathbb{R}$. -/
theorem bichromatic_printed_riccati_false {ε lam k η₀ η₁ η₂ ν₁ ν₂ β : ℝ}
    (hη₀ : η₀ ≠ 0) (hk : k ≠ 0) (hν_ne : ν₁ ≠ 0 ∨ ν₂ ≠ 0)
    (hν₁ : ν₁ = η₁ / η₀) (hν₂ : ν₂ = η₂ / η₀)
    (hβ : β = k ∨ β = -k)
    (hε : ε - lam = k ^ 2 * (1 + ν₁ ^ 2 - ν₂ ^ 2)) :
    (∀ z : ℝ,
        partnerPotentialPlus lam (bichromaticSuperpotential ν₁ ν₂ β) z =
          opticalPotential ε k η₀ (bichromaticIndexPlus η₀ η₁ η₂ β) z) ∧
      ¬ (∀ z : ℝ,
          (k : ℂ) ^ 2 *
              (1 + (ν₁ : ℂ) * (Real.cos (2 * β * z) : ℂ) +
                Complex.I * (ν₂ : ℂ) * (Real.sin (2 * β * z) : ℂ)) ^ 2 =
            (ε : ℂ) - (lam : ℂ) -
              (bichromaticSuperpotential ν₁ ν₂ β z ^ 2 -
                deriv (bichromaticSuperpotential ν₁ ν₂ β) z)) := by
  refine ⟨fun z ↦ (bichromatic_superpotential_solves_riccati hη₀ hν₁ hν₂ hβ hε z).2.2.2, ?_⟩
  intro hprinted
  have hβ_ne : β ≠ 0 := by
    rcases hβ with rfl | rfl <;> simp [hk]
  have hd_zero : ∀ z : ℝ, deriv (bichromaticSuperpotential ν₁ ν₂ β) z = 0 := by
    intro z
    have htrue := (bichromatic_superpotential_solves_riccati hη₀ hν₁ hν₂ hβ hε z).2.2.1
    have hfalse := hprinted z
    have htwo : 2 * deriv (bichromaticSuperpotential ν₁ ν₂ β) z = 0 := by
      linear_combination htrue - hfalse
    exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
  rcases hν_ne with hν₁_ne | hν₂_ne
  · have hz0 : ((-2 * ν₁ * β ^ 2 * Real.cos (2 * β * 0) : ℝ) : ℂ) +
        Complex.I * ((-2 * ν₂ * β ^ 2 * Real.sin (2 * β * 0) : ℝ) : ℂ) =
        ((0 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) := by
      rw [← deriv_bichromaticSuperpotential, hd_zero 0]
      simp
    have hre := ((ofReal_add_I_mul_eq_iff _ _ 0 0).mp hz0).1
    rw [mul_zero, Real.cos_zero, mul_one] at hre
    have hprod_ne : -2 * ν₁ * β ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hν₁_ne) (pow_ne_zero 2 hβ_ne)
    exact hprod_ne hre
  · have hz1 : ((-2 * ν₁ * β ^ 2 * Real.cos (2 * β * (Real.pi / (4 * β))) : ℝ) : ℂ) +
        Complex.I * ((-2 * ν₂ * β ^ 2 * Real.sin (2 * β * (Real.pi / (4 * β))) : ℝ) : ℂ) =
        ((0 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) := by
      rw [← deriv_bichromaticSuperpotential, hd_zero (Real.pi / (4 * β))]
      simp
    have harg : 2 * β * (Real.pi / (4 * β)) = Real.pi / 2 := by
      field_simp [hβ_ne]
      ring
    have him := ((ofReal_add_I_mul_eq_iff _ _ 0 0).mp hz1).2
    rw [harg, Real.sin_pi_div_two, mul_one] at him
    have hprod_ne : -2 * ν₂ * β ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hν₂_ne) (pow_ne_zero 2 hβ_ne)
    exact hprod_ne him

/-- Superpartner refractive index $n^{(-)}(z) = \eta_0 (1 - \nu_1 \cos 2\beta z - i\nu_2
\sin 2\beta z)$ (`Main.tex:389-391`): satisfies the lower-partner Riccati index equation
$k^2 (n^{(-)}/\eta_0)^2 = \varepsilon - \lambda - (W^2 - W')$, matches $V^{(-)}$, is
$\mathcal{PT}$-symmetric, reverses the gain/loss imaginary part of $n^{(+)}$, and sums with
$n^{(+)}$ to the constant $2 \eta_0$. -/
theorem bichromaticIndexMinus_superpartner_properties {ε lam k η₀ η₁ η₂ ν₁ ν₂ β : ℝ}
    (hη₀ : η₀ ≠ 0) (hν₁ : ν₁ = η₁ / η₀) (hν₂ : ν₂ = η₂ / η₀)
    (hβ : β = k ∨ β = -k)
    (hε : ε - lam = k ^ 2 * (1 + ν₁ ^ 2 - ν₂ ^ 2)) :
    (∀ z : ℝ,
        (k : ℂ) ^ 2 * (bichromaticIndexMinus η₀ ν₁ ν₂ β z / (η₀ : ℂ)) ^ 2 =
          (ε : ℂ) - (lam : ℂ) -
            (bichromaticSuperpotential ν₁ ν₂ β z ^ 2 -
              deriv (bichromaticSuperpotential ν₁ ν₂ β) z)) ∧
      (∀ z : ℝ,
        partnerPotentialMinus lam (bichromaticSuperpotential ν₁ ν₂ β) z =
          opticalPotential ε k η₀ (bichromaticIndexMinus η₀ ν₁ ν₂ β) z) ∧
      IsPTSymmetric (bichromaticIndexMinus η₀ ν₁ ν₂ β) ∧
      (∀ z : ℝ,
        (bichromaticIndexMinus η₀ ν₁ ν₂ β z).im = -(bichromaticIndexPlus η₀ η₁ η₂ β z).im) ∧
      (∀ z : ℝ,
        bichromaticIndexPlus η₀ η₁ η₂ β z + bichromaticIndexMinus η₀ ν₁ ν₂ β z =
          2 * (η₀ : ℂ)) := by
  have hη₀C : (η₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη₀
  have hβ_sq : β ^ 2 = k ^ 2 := by
    rcases hβ with rfl | rfl <;> ring
  have hricc : ∀ z : ℝ,
      (k : ℂ) ^ 2 * (bichromaticIndexMinus η₀ ν₁ ν₂ β z / (η₀ : ℂ)) ^ 2 =
        (ε : ℂ) - (lam : ℂ) -
          (bichromaticSuperpotential ν₁ ν₂ β z ^ 2 -
            deriv (bichromaticSuperpotential ν₁ ν₂ β) z) := by
    intro z
    have hquot : bichromaticIndexMinus η₀ ν₁ ν₂ β z / (η₀ : ℂ) =
        1 - (ν₁ : ℂ) * (Real.cos (2 * β * z) : ℂ) -
          Complex.I * (ν₂ : ℂ) * (Real.sin (2 * β * z) : ℂ) := by
      simp only [bichromaticIndexMinus_apply]
      exact mul_div_cancel_left₀ _ hη₀C
    obtain ⟨hd_m, _, _, _, _⟩ :=
      complexSuperpotential_riccati_re_im (differentiable_bichromaticF ν₁ β)
        (differentiable_bichromaticG ν₂ β) z
    have hpyth : Real.cos (2 * β * z) ^ 2 + Real.sin (2 * β * z) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (2 * β * z)
    set C : ℝ := Real.cos (2 * β * z)
    set S : ℝ := Real.sin (2 * β * z)
    have hlhs_m : (k : ℂ) ^ 2 *
        (1 - (ν₁ : ℂ) * (C : ℂ) - Complex.I * (ν₂ : ℂ) * (S : ℂ)) ^ 2 =
        ((k ^ 2 * (1 + ν₁ ^ 2 * C ^ 2 - ν₂ ^ 2 * S ^ 2 - 2 * ν₁ * C) : ℝ) : ℂ) +
          Complex.I * ((k ^ 2 * (2 * ν₁ * ν₂ * C * S - 2 * ν₂ * S) : ℝ) : ℂ) := by
      push_cast
      linear_combination ((k : ℂ) ^ 2 * (ν₂ : ℂ) ^ 2 * (S : ℂ) ^ 2) * Complex.I_sq
    have hrhs_m : (ε : ℂ) - (lam : ℂ) -
        (complexSuperpotential (bichromaticF ν₁ β) (bichromaticG ν₂ β) z ^ 2 -
          deriv (complexSuperpotential (bichromaticF ν₁ β) (bichromaticG ν₂ β)) z) =
        ((ε - bichromaticF ν₁ β z ^ 2 + bichromaticG ν₂ β z ^ 2 +
            deriv (bichromaticF ν₁ β) z - lam : ℝ) : ℂ) +
          Complex.I *
            ((-2 * bichromaticF ν₁ β z * bichromaticG ν₂ β z +
                deriv (bichromaticG ν₂ β) z : ℝ) : ℂ) := by
      rw [hd_m, complexSuperpotential_apply]
      push_cast
      linear_combination -((bichromaticG ν₂ β z : ℂ) ^ 2) * Complex.I_sq
    rw [hquot, bichromaticSuperpotential_eq_complex ν₁ ν₂ β, hlhs_m, hrhs_m,
      ofReal_add_I_mul_eq_iff, (hasDerivAt_bichromaticF ν₁ β z).deriv,
      (hasDerivAt_bichromaticG ν₂ β z).deriv, bichromaticF_apply, bichromaticG_apply]
    refine ⟨?_, ?_⟩
    · linear_combination
        -hε + (k ^ 2 * (ν₁ ^ 2 - ν₂ ^ 2)) * hpyth +
          (ν₁ ^ 2 * Real.sin (2 * β * z) ^ 2 - ν₂ ^ 2 * Real.cos (2 * β * z) ^ 2 +
            2 * ν₁ * Real.cos (2 * β * z)) * hβ_sq
    · linear_combination
        -(2 * ν₁ * ν₂ * Real.cos (2 * β * z) * Real.sin (2 * β * z) -
            2 * ν₂ * Real.sin (2 * β * z)) * hβ_sq
  refine ⟨hricc, ?_, ?_, ?_, ?_⟩
  · exact (partnerIndex_riccati_iff ε lam k η₀ (bichromaticSuperpotential ν₁ ν₂ β)
      (bichromaticIndexPlus η₀ η₁ η₂ β) (bichromaticIndexMinus η₀ ν₁ ν₂ β)).2.mpr hricc
  · rw [isPTSymmetric_iff]
    intro z
    rw [bichromaticIndexMinus_apply, bichromaticIndexMinus_apply,
      show 2 * β * -z = -(2 * β * z) by ring, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
      map_mul, map_sub, map_sub, map_one, map_mul, map_mul, map_mul, map_neg,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  · intro z
    rw [hν₁, hν₂, bichromaticIndexMinus_apply, bichromaticIndexPlus_apply]
    set C : ℝ := Real.cos (2 * β * z)
    set S : ℝ := Real.sin (2 * β * z)
    have hexpand_m : (η₀ : ℂ) * (1 - ((η₁ / η₀ : ℝ) : ℂ) * (C : ℂ) -
        Complex.I * ((η₂ / η₀ : ℝ) : ℂ) * (S : ℂ)) =
        ((η₀ - η₁ * C : ℝ) : ℂ) + Complex.I * ((-η₂ * S : ℝ) : ℂ) := by
      push_cast
      field_simp [hη₀C]
      ring
    have hexpand_p : (η₀ : ℂ) + (η₁ : ℂ) * (C : ℂ) + Complex.I * (η₂ : ℂ) * (S : ℂ) =
        ((η₀ + η₁ * C : ℝ) : ℂ) + Complex.I * ((η₂ * S : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hexpand_m, hexpand_p]
    simp
  · intro z
    rw [hν₁, hν₂]
    simp only [bichromaticIndexPlus_apply, bichromaticIndexMinus_apply, Complex.ofReal_div]
    field_simp [hη₀C]
    ring

/-- Joint non-vacuity and concrete evaluation on the Figure 3 benchmark parameters
$\eta_0 = 1, \eta_1 = 4, \eta_2 = 2, \nu_1 = 4, \nu_2 = 2, k = 1, \beta = 1, \lambda = 0,
\varepsilon = 13$ (`Main.tex:358`): all Subsection 3.2 standing and matching hypotheses hold
simultaneously, while at $z = 0$ the left-hand side of  equals $25$ and
the literal printed right-hand side $\varepsilon - \lambda - (W(0)^2 - W'(0))$ evaluates to $9$. -/
theorem bichromatic_figure3_parameters_witness :
    (1 : ℝ) ≠ 0 ∧ ((4 : ℝ) ≠ 0 ∨ (2 : ℝ) ≠ 0) ∧
      (4 : ℝ) = 4 / 1 ∧ (2 : ℝ) = 2 / 1 ∧
      ((1 : ℝ) = 1 ∨ (1 : ℝ) = -1) ∧
      (13 : ℝ) - 0 = 1 ^ 2 * (1 + 4 ^ 2 - 2 ^ 2) ∧
      ((1 : ℂ) ^ 2 *
          (1 + (4 : ℂ) * (Real.cos (2 * 1 * 0) : ℂ) +
            Complex.I * (2 : ℂ) * (Real.sin (2 * 1 * 0) : ℂ)) ^ 2) = 25 ∧
      ((13 : ℂ) - (0 : ℂ) -
          (bichromaticSuperpotential 4 2 1 0 ^ 2 -
            deriv (bichromaticSuperpotential 4 2 1) 0)) = 9 := by
  refine ⟨one_ne_zero, Or.inl (by norm_num), by norm_num, by norm_num, Or.inl rfl, by norm_num,
    ?_, ?_⟩
  · norm_num [Real.cos_zero, Real.sin_zero]
  · rw [deriv_bichromaticSuperpotential, bichromaticSuperpotential_apply,
      complexSuperpotential_apply, bichromaticF_apply, bichromaticG_apply]
    norm_num [Real.sin_zero, Real.cos_zero, Complex.ext_iff, sq]

end Papers.arxiv_2212_01608
