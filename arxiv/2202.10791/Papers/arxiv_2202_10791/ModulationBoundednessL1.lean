module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aparajita Dasgupta, Anirudha Poria,
   "Localization Operators On Discrete Modulation Spaces", arXiv:2202.10791,
   https://arxiv.org/abs/2202.10791, DOI: https://doi.org/10.1007/s43037-023-00286-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10791.ModulationBoundedness

import TauCeti.Analysis.Fourier.Monomial

/-!
# $M^p(\mathbb{Z}^n)$ Boundedness for $L^1$ Symbols (Theorem 4.13)

Formalizes Theorem 4.13 (`th3`, `main.tex:569-583`) of `arXiv:2202.10791v2`:
for $\varsigma \in L^1(\mathbb{Z}^n \times \mathbb{T}^n)$, $g_1 \in \ell^2(\mathbb{Z}^n)$,
$g_2 \in M^p(\mathbb{Z}^n)$, and $1 \le p \le 2$, the localization operator
$\mathfrak{L}^{g_1, g_2}_\varsigma$ is a bounded linear operator on $M^p(\mathbb{Z}^n)$ with
$$\Vert \mathfrak{L}^{g_1, g_2}_\varsigma \Vert_{\mathcal{B}(M^p(\mathbb{Z}^n))} \le
\Vert \varsigma \Vert_{L^1(\mathbb{Z}^n \times \mathbb{T}^n)} \,
\Vert g_1 \Vert_{\ell^2(\mathbb{Z}^n)} \, \Vert g_2 \Vert_{M^p(\mathbb{Z}^n)}.$$

## Main declarations

* `Papers.arxiv_2202_10791.ell2ToModSpace`: contractive embedding
  $\ell^2(\mathbb{Z}^n) \hookrightarrow M^{p'}(\mathbb{Z}^n)$ for $1 \le p \le 2$.
* `Papers.arxiv_2202_10791.locOpModL1Form`, `Papers.arxiv_2202_10791.locOpModL1`:
  localization operator $\mathfrak{L}^{g_1, g_2}_\varsigma \in \mathcal{B}(M^p(\mathbb{Z}^n))$ for
  $\varsigma \in L^1(\mathbb{Z}^n \times \mathbb{T}^n)$, $g_1 \in \ell^2(\mathbb{Z}^n)$,
  $g_2 \in M^p(\mathbb{Z}^n)$ ($1 \le p \le 2$).
* `Papers.arxiv_2202_10791.thm4_13_locOpModL1`: Theorem 4.13 (`th3`, `main.tex:569-583`).
* `Papers.arxiv_2202_10791.locOpModL1_apply`, `Papers.arxiv_2202_10791.locOpModL1_pairing`,
  `Papers.arxiv_2202_10791.locOpModL1_eq_locOpL1`,
  `Papers.arxiv_2202_10791.locOpModL1_of_modPhase_eq_locOpModGeneral`:
  pointwise representation, duality pairing for all $1 \le p \le 2$, and agreement with
  `locOpL1` at $p = 2$ and `locOpModGeneral` on $M^1 \subset L^1$.
* `Papers.arxiv_2202_10791.thm4_13_locOpModL1_nonvacuity`: unconditional non-degenerate witness.

## Source correspondence

* `main.tex` (`arXiv:2202.10791v2`):
  * Theorem 4.13 (`main.tex:569-583`, label `th3`).
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace Topology lp

namespace Papers.arxiv_2202_10791

/-! ### 1. Conjugate Exponent and $\ell^2(\mathbb{Z}^n) \hookrightarrow M^{p'}(\mathbb{Z}^n)$ -/

/-- For $1 \le p \le 2$, the Hölder conjugate exponent satisfies $2 \le p'$. -/
theorem two_le_conjExponent_of_le_two {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    2 ≤ ENNReal.conjExponent p := by
  by_contra hlt
  push Not at hlt
  have hconj : p.HolderConjugate (ENNReal.conjExponent p) :=
    ENNReal.HolderConjugate.conjExponent hp1
  have hinv_p : (2 : ℝ≥0∞)⁻¹ ≤ p⁻¹ := ENNReal.inv_le_inv.mpr hp2
  have hinv_q : (2 : ℝ≥0∞)⁻¹ < (ENNReal.conjExponent p)⁻¹ := ENNReal.inv_lt_inv.mpr hlt
  have h2_inv_ne : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have hlt_one : (1 : ℝ≥0∞) < p⁻¹ + (ENNReal.conjExponent p)⁻¹ := by
    calc (1 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_two_add_inv_two.symm
      _ < p⁻¹ + (ENNReal.conjExponent p)⁻¹ := ENNReal.add_lt_add_of_le_of_lt h2_inv_ne hinv_p hinv_q
  rw [hconj.inv_add_inv_eq_one] at hlt_one
  exact lt_irrefl _ hlt_one

/-- Contractive embedding $\ell^2(\mathbb{Z}^n) \hookrightarrow M^{p'}(\mathbb{Z}^n)$ for
$1 \le p \le 2$ (`main.tex:580`). -/
def ell2ToModSpace {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2) (g : ell2 n) :
    ModSpace n (ENNReal.conjExponent p) :=
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  ModSpace.mono (two_le_conjExponent_of_le_two Fact.out hp2) ((ModSpace.toEllP n 2).symm g)

theorem ell2ToModSpace_toEllP {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2) (g : ell2 n)
    (k : Lat n) :
    have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
    ModSpace.toEllP n (ENNReal.conjExponent p) (ell2ToModSpace hp2 g) k = g k := by
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  have h2 : (2 : ℝ≥0∞) ≤ ENNReal.conjExponent p := two_le_conjExponent_of_le_two Fact.out hp2
  dsimp only [ell2ToModSpace]
  rw [ModSpace.toEllP_apply, ModSpace.mono_toDual h2, ModSpace.toEllP_symm_toDual,
    SchwartzDual.ofEllP_apply, tsum_eq_single k]
  · simp [SchwartzSeq.single_apply]
  · intro j hj; simp [SchwartzSeq.single_apply, hj]

theorem norm_ell2ToModSpace_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2) (g : ell2 n) :
    ‖ell2ToModSpace hp2 g‖ ≤ ‖g‖ := by
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  calc ‖ell2ToModSpace hp2 g‖
      ≤ ‖(ModSpace.toEllP n 2).symm g‖ :=
        ModSpace.norm_mono_le (two_le_conjExponent_of_le_two Fact.out hp2) _
    _ = ‖g‖ := LinearIsometryEquiv.norm_map _ _

/-! ### 2. Sesquilinear Form and $L^1$-Symbol Localization Operator (`th3`, `main.tex:569-583`) -/

private lemma continuous_stftFun_mod {n : ℕ} {q₁ q₂ : ℝ≥0∞}
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [q₁.HolderConjugate q₂]
    (g : ModSpace n q₁) (f : ModSpace n q₂) :
    Continuous fun z : Lat n × Torus n ↦
      stftFun (⇑(ModSpace.toEllP n q₁ g)) (⇑(ModSpace.toEllP n q₂ f)) z := by
  refine continuous_prod_of_discrete_left.mpr fun m ↦ ?_
  let F := fourierZn fun j ↦ ModSpace.toEllP n q₂ f j * conj (ModSpace.toEllP n q₁ g (j - m))
  have hF : (fun w : Torus n ↦
      stftFun (⇑(ModSpace.toEllP n q₁ g)) (⇑(ModSpace.toEllP n q₂ f)) (m, w)) = F :=
    funext fun w ↦ stftFun_eq_fourierZn _ _ m w
  rw [hF]
  exact continuous_fourierZn (stftFun_mod_summable_of_holder g f m)

private lemma stftFun_ell2_mod_eq {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ ENNReal.conjExponent p)] (hp2 : p ≤ 2)
    (g₁ : ell2 n) (f : ModSpace n p) (z : Lat n × Torus n) :
    stftFun (⇑g₁) (⇑(ModSpace.toEllP n p f)) z =
      stftFun (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) (ell2ToModSpace hp2 g₁)))
        (⇑(ModSpace.toEllP n p f)) z := by
  have hg : (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) (ell2ToModSpace hp2 g₁)) :
      Lat n → ℂ) = ⇑g₁ := funext fun k ↦ ell2ToModSpace_toEllP hp2 g₁ k
  rw [hg]

private lemma integrable_L1_stft_mod {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ ENNReal.conjExponent p)] (hp2 : p ≤ 2)
    (ς : PhaseLp n 1) (g₁ : ell2 n) (g₂ : ModSpace n p) (f : ModSpace n p)
    (h : ModSpace n (ENNReal.conjExponent p)) :
    Integrable (fun z : Lat n × Torus n ↦
      (ς : Lat n × Torus n → ℂ) z *
        stftFun (⇑g₁) (⇑(ModSpace.toEllP n p f)) z *
        conj (stftFun (⇑(ModSpace.toEllP n p g₂))
          (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) h)) z))
      (phaseMeas n) := by
  have : p.HolderConjugate (ENNReal.conjExponent p) := ENNReal.HolderConjugate.conjExponent Fact.out
  have : (ENNReal.conjExponent p).HolderConjugate p := this.symm
  have h1 : Integrable (⇑ς) (phaseMeas n) := memLp_one_iff_integrable.mp (Lp.memLp ς)
  have hc1 : Continuous fun z : Lat n × Torus n ↦ stftFun (⇑g₁) (⇑(ModSpace.toEllP n p f)) z := by
    have heq : (fun z : Lat n × Torus n ↦ stftFun (⇑g₁) (⇑(ModSpace.toEllP n p f)) z) =
        fun z ↦ stftFun (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) (ell2ToModSpace hp2 g₁)))
          (⇑(ModSpace.toEllP n p f)) z := funext (stftFun_ell2_mod_eq hp2 g₁ f)
    rw [heq]
    exact continuous_stftFun_mod (ell2ToModSpace hp2 g₁) f
  have hc2 : Continuous fun z : Lat n × Torus n ↦
      conj (stftFun (⇑(ModSpace.toEllP n p g₂))
        (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) h)) z) :=
    continuous_star.comp (continuous_stftFun_mod g₂ h)
  have hb : Integrable (fun z : Lat n × Torus n ↦ (ς : Lat n × Torus n → ℂ) z *
      (stftFun (⇑g₁) (⇑(ModSpace.toEllP n p f)) z *
        conj (stftFun (⇑(ModSpace.toEllP n p g₂))
          (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) h)) z))) (phaseMeas n) := by
    refine Integrable.mono' (h1.norm.mul_const (‖f‖ * ‖g₁‖ * (‖h‖ * ‖g₂‖))) ?_ ?_
    · exact (Lp.aestronglyMeasurable ς).mul (hc1.mul hc2).aestronglyMeasurable
    · refine Eventually.of_forall fun ⟨m, w⟩ ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, stftFun_ell2_mod_eq hp2 g₁ f]
      have hst1 : ‖stftFun (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) (ell2ToModSpace hp2 g₁)))
          (⇑(ModSpace.toEllP n p f)) (m, w)‖ ≤ ‖f‖ * ‖g₁‖ :=
        (stftFun_mod_norm_le (ell2ToModSpace hp2 g₁) f m w).trans
          (mul_le_mul_of_nonneg_left (norm_ell2ToModSpace_le hp2 g₁) (norm_nonneg f))
      have hst2 := stftFun_mod_norm_le g₂ h m w
      gcongr
  simpa only [mul_assoc] using hb

/-- Sesquilinear form defining $\mathfrak{L}^{g_1, g_2}_\varsigma$ on $M^p(\mathbb{Z}^n)$ for
$\varsigma \in L^1(\mathbb{Z}^n \times \mathbb{T}^n)$, $g_1 \in \ell^2(\mathbb{Z}^n)$,
$g_2 \in M^p(\mathbb{Z}^n)$, and $1 \le p \le 2$ (`main.tex:574-579`). -/
def locOpModL1Form {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (_hp2 : p ≤ 2)
    (ς : PhaseLp n 1) (g₁ : ell2 n) (g₂ : ModSpace n p)
    (f : ModSpace n p) (h : ModSpace n (ENNReal.conjExponent p)) : ℂ :=
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  ∫ z : Lat n × Torus n,
    (ς : Lat n × Torus n → ℂ) z *
      stftFun (⇑g₁) (⇑(ModSpace.toEllP n p f)) z *
      conj (stftFun (⇑(ModSpace.toEllP n p g₂))
        (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) h)) z)
    ∂phaseMeas n

theorem locOpModL1Form_eq_tsum_integral {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2)
    (ς : PhaseLp n 1) (g₁ : ell2 n) (g₂ : ModSpace n p)
    (f : ModSpace n p) (h : ModSpace n (ENNReal.conjExponent p)) :
    have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
    locOpModL1Form hp2 ς g₁ g₂ f h = ∑' m : Lat n, ∫ w : Torus n,
      (ς : Lat n × Torus n → ℂ) (m, w) *
        stftFun (⇑g₁) (⇑(ModSpace.toEllP n p f)) (m, w) *
        conj (stftFun (⇑(ModSpace.toEllP n p g₂))
          (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) h)) (m, w)) := by
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  rw [locOpModL1Form]
  exact integral_phaseMeas (integrable_L1_stft_mod hp2 ς g₁ g₂ f h)

private lemma norm_locOpModL1Form_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2)
    (ς : PhaseLp n 1) (g₁ : ell2 n) (g₂ : ModSpace n p)
    (f : ModSpace n p) (h : ModSpace n (ENNReal.conjExponent p)) :
    ‖locOpModL1Form hp2 ς g₁ g₂ f h‖ ≤ (‖ς‖ * ‖g₁‖ * ‖g₂‖) * ‖f‖ * ‖h‖ := by
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  have : p.HolderConjugate (ENNReal.conjExponent p) := ENNReal.HolderConjugate.conjExponent Fact.out
  have : (ENNReal.conjExponent p).HolderConjugate p := this.symm
  have h1 : Integrable (⇑ς) (phaseMeas n) := memLp_one_iff_integrable.mp (Lp.memLp ς)
  have hnorm1 : (∫ z : Lat n × Torus n, ‖(ς : Lat n × Torus n → ℂ) z‖ ∂phaseMeas n) = ‖ς‖ := by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable ς),
      integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable ς)]
  rw [locOpModL1Form]
  calc ‖∫ z : Lat n × Torus n,
          (ς : Lat n × Torus n → ℂ) z *
            stftFun (⇑g₁) (⇑(ModSpace.toEllP n p f)) z *
            conj (stftFun (⇑(ModSpace.toEllP n p g₂))
              (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) h)) z)
          ∂phaseMeas n‖
      ≤ ∫ z : Lat n × Torus n,
          ‖(ς : Lat n × Torus n → ℂ) z *
            stftFun (⇑g₁) (⇑(ModSpace.toEllP n p f)) z *
            conj (stftFun (⇑(ModSpace.toEllP n p g₂))
              (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) h)) z)‖
          ∂phaseMeas n := norm_integral_le_integral_norm _
    _ ≤ ∫ z : Lat n × Torus n,
          ‖(ς : Lat n × Torus n → ℂ) z‖ * (‖f‖ * ‖g₁‖ * (‖h‖ * ‖g₂‖)) ∂phaseMeas n := by
        refine integral_mono (integrable_L1_stft_mod hp2 ς g₁ g₂ f h).norm
          (h1.norm.mul_const _) fun ⟨m, w⟩ ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc, stftFun_ell2_mod_eq hp2 g₁ f]
        have hst1 : ‖stftFun (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) (ell2ToModSpace hp2 g₁)))
            (⇑(ModSpace.toEllP n p f)) (m, w)‖ ≤ ‖f‖ * ‖g₁‖ :=
          (stftFun_mod_norm_le (ell2ToModSpace hp2 g₁) f m w).trans
            (mul_le_mul_of_nonneg_left (norm_ell2ToModSpace_le hp2 g₁) (norm_nonneg f))
        have hst2 := stftFun_mod_norm_le g₂ h m w
        gcongr
    _ = ‖ς‖ * (‖f‖ * ‖g₁‖ * (‖h‖ * ‖g₂‖)) := by rw [integral_mul_const, hnorm1]
    _ = (‖ς‖ * ‖g₁‖ * ‖g₂‖) * ‖f‖ * ‖h‖ := by ring

private lemma locOpModL1Form_add_left {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2)
    (ς : PhaseLp n 1) (g₁ : ell2 n) (g₂ : ModSpace n p)
    (f₁ f₂ : ModSpace n p) (h : ModSpace n (ENNReal.conjExponent p)) :
    locOpModL1Form hp2 ς g₁ g₂ (f₁ + f₂) h =
      locOpModL1Form hp2 ς g₁ g₂ f₁ h + locOpModL1Form hp2 ς g₁ g₂ f₂ h := by
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  have : (ENNReal.conjExponent p).HolderConjugate p :=
    (ENNReal.HolderConjugate.conjExponent Fact.out).symm
  rw [locOpModL1Form, locOpModL1Form, locOpModL1Form,
    ← integral_add (integrable_L1_stft_mod hp2 ς g₁ g₂ f₁ h)
      (integrable_L1_stft_mod hp2 ς g₁ g₂ f₂ h)]
  refine integral_congr_ae (Eventually.of_forall fun ⟨m, w⟩ ↦ ?_)
  dsimp only
  rw [stftFun_ell2_mod_eq hp2 g₁ (f₁ + f₂), stftFun_ell2_mod_eq hp2 g₁ f₁,
    stftFun_ell2_mod_eq hp2 g₁ f₂, stftFun_mod_add_left]; ring

private lemma locOpModL1Form_smul_left {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2)
    (ς : PhaseLp n 1) (g₁ : ell2 n) (g₂ : ModSpace n p)
    (c : ℂ) (f : ModSpace n p) (h : ModSpace n (ENNReal.conjExponent p)) :
    locOpModL1Form hp2 ς g₁ g₂ (c • f) h = c * locOpModL1Form hp2 ς g₁ g₂ f h := by
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  rw [locOpModL1Form, locOpModL1Form, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ⟨m, w⟩ ↦ ?_)
  dsimp only
  rw [stftFun_ell2_mod_eq hp2 g₁ (c • f), stftFun_ell2_mod_eq hp2 g₁ f,
    stftFun_mod_smul_left]; ring

private lemma locOpModL1Form_add_right {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2)
    (ς : PhaseLp n 1) (g₁ : ell2 n) (g₂ : ModSpace n p)
    (f : ModSpace n p) (h₁ h₂ : ModSpace n (ENNReal.conjExponent p)) :
    locOpModL1Form hp2 ς g₁ g₂ f (h₁ + h₂) =
      locOpModL1Form hp2 ς g₁ g₂ f h₁ + locOpModL1Form hp2 ς g₁ g₂ f h₂ := by
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  have : p.HolderConjugate (ENNReal.conjExponent p) := ENNReal.HolderConjugate.conjExponent Fact.out
  rw [locOpModL1Form, locOpModL1Form, locOpModL1Form,
    ← integral_add (integrable_L1_stft_mod hp2 ς g₁ g₂ f h₁)
      (integrable_L1_stft_mod hp2 ς g₁ g₂ f h₂)]
  refine integral_congr_ae (Eventually.of_forall fun ⟨m, w⟩ ↦ ?_)
  dsimp only
  rw [stftFun_mod_add_left, map_add]; ring

private lemma locOpModL1Form_smul_right {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2)
    (ς : PhaseLp n 1) (g₁ : ell2 n) (g₂ : ModSpace n p)
    (c : ℂ) (f : ModSpace n p) (h : ModSpace n (ENNReal.conjExponent p)) :
    locOpModL1Form hp2 ς g₁ g₂ f (c • h) = conj c * locOpModL1Form hp2 ς g₁ g₂ f h := by
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  rw [locOpModL1Form, locOpModL1Form, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ⟨m, w⟩ ↦ ?_)
  dsimp only
  rw [stftFun_mod_smul_left, map_mul]; ring

/-- Localization operator $\mathfrak{L}^{g_1, g_2}_\varsigma : M^p(\mathbb{Z}^n) \to
M^p(\mathbb{Z}^n)$ for $\varsigma \in L^1(\mathbb{Z}^n \times \mathbb{T}^n)$,
$g_1 \in \ell^2(\mathbb{Z}^n)$, $g_2 \in M^p(\mathbb{Z}^n)$, and $1 \le p \le 2$
(`main.tex:569-583`, label `th3`). -/
def locOpModL1 {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2)
    (ς : PhaseLp n 1) (g₁ : ell2 n) (g₂ : ModSpace n p) :
    ModSpace n p →L[ℂ] ModSpace n p :=
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  modOpOfForm (locOpModL1Form hp2 ς g₁ g₂)
    (locOpModL1Form_add_left hp2 ς g₁ g₂)
    (locOpModL1Form_smul_left hp2 ς g₁ g₂)
    (locOpModL1Form_add_right hp2 ς g₁ g₂)
    (locOpModL1Form_smul_right hp2 ς g₁ g₂)
    (‖ς‖ * ‖g₁‖ * ‖g₂‖) (by positivity) (norm_locOpModL1Form_le hp2 ς g₁ g₂)

/-- **Theorem 4.13** (`th3`, `main.tex:569-583`): for $\varsigma \in L^1(\mathbb{Z}^n \times
\mathbb{T}^n)$, $g_1 \in \ell^2(\mathbb{Z}^n)$, $g_2 \in M^p(\mathbb{Z}^n)$, and $1 \le p \le 2$,
$\mathfrak{L}^{g_1, g_2}_\varsigma \in \mathcal{B}(M^p(\mathbb{Z}^n))$ with
$\Vert \mathfrak{L}^{g_1, g_2}_\varsigma \Vert_{\mathcal{B}(M^p(\mathbb{Z}^n))} \le
\Vert \varsigma \Vert_{L^1(\mathbb{Z}^n \times \mathbb{T}^n)}
\Vert g_1 \Vert_{\ell^2(\mathbb{Z}^n)} \Vert g_2 \Vert_{M^p(\mathbb{Z}^n)}$. -/
theorem thm4_13_locOpModL1 {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2)
    (ς : PhaseLp n 1) (g₁ : ell2 n) (g₂ : ModSpace n p) :
    ‖locOpModL1 hp2 ς g₁ g₂‖ ≤ ‖ς‖ * ‖g₁‖ * ‖g₂‖ := by
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  rw [locOpModL1]
  exact modOpOfForm_norm_le _ _ _ _ _ _ _ _

/-- Pointwise evaluation of `locOpModL1`. -/
theorem locOpModL1_apply {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2)
    (ς : PhaseLp n 1) (g₁ : ell2 n) (g₂ : ModSpace n p) (f : ModSpace n p) (k : Lat n) :
    ModSpace.toEllP n p (locOpModL1 hp2 ς g₁ g₂ f) k =
      ∑' m : Lat n, ∫ w : Torus n,
        (ς : Lat n × Torus n → ℂ) (m, w) *
          stftFun (⇑g₁) (⇑(ModSpace.toEllP n p f)) (m, w) *
          modFun w (transFun m (⇑(ModSpace.toEllP n p g₂))) k := by
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  rw [locOpModL1, modOpOfForm_apply_single, locOpModL1Form_eq_tsum_integral]
  exact tsum_congr fun m ↦ integral_congr_ae (Eventually.of_forall fun w ↦ by
    dsimp only; rw [conj_stftFun_modSingle])

/-- Duality pairing characterization of `locOpModL1` for all $1 \le p \le 2$ (including $p = 1$). -/
theorem locOpModL1_pairing {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2)
    (ς : PhaseLp n 1) (g₁ : ell2 n) (g₂ : ModSpace n p) (f : ModSpace n p)
    (h : ModSpace n (ENNReal.conjExponent p)) :
    have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
    ModSpace.pairing (locOpModL1 hp2 ς g₁ g₂ f) h = locOpModL1Form hp2 ς g₁ g₂ f h := by
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  have : p.HolderConjugate (ENNReal.conjExponent p) := ENNReal.HolderConjugate.conjExponent Fact.out
  have : (ENNReal.conjExponent p).HolderConjugate p := this.symm
  dsimp only
  rcases eq_or_ne p 1 with rfl | hp_ne1
  · let q' := ENNReal.conjExponent (1 : ℝ≥0∞)
    have hq'_fact : Fact (1 ≤ q') := fact_one_le_conjExponent
    have hq'_top : q' = ∞ := by
      have hc : (1 : ℝ≥0∞).HolderConjugate q' := ENNReal.HolderConjugate.conjExponent le_rfl
      exact ENNReal.HolderConjugate.unique 1 q' ∞
    let F : Lat n → Lat n × Torus n → ℂ := fun k z ↦
      (ς : Lat n × Torus n → ℂ) z * stftFun (⇑g₁) (⇑(ModSpace.toEllP n 1 f)) z *
        (modFun z.2 (transFun z.1 (⇑(ModSpace.toEllP n 1 g₂))) k *
          conj (ModSpace.toEllP n q' h k))
    have hterm : ∀ k : Lat n,
        ModSpace.toEllP n 1 (locOpModL1 hp2 ς g₁ g₂ f) k * conj (ModSpace.toEllP n q' h k) =
          ∫ z : Lat n × Torus n, F k z ∂phaseMeas n := fun k ↦ by
      rw [locOpModL1, modOpOfForm_apply_single, locOpModL1Form, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun ⟨m, w⟩ ↦ ?_)
      dsimp only [F]
      rw [conj_stftFun_modSingle, mul_assoc]
    have hF_meas : ∀ k : Lat n, AEStronglyMeasurable (F k) (phaseMeas n) := fun k ↦ by
      have hc1 : Continuous fun z : Lat n × Torus n ↦
          stftFun (⇑g₁) (⇑(ModSpace.toEllP n 1 f)) z := by
        have heq : (fun z : Lat n × Torus n ↦ stftFun (⇑g₁) (⇑(ModSpace.toEllP n 1 f)) z) =
            fun z ↦ stftFun (⇑(ModSpace.toEllP n q' (ell2ToModSpace hp2 g₁)))
              (⇑(ModSpace.toEllP n 1 f)) z := funext (stftFun_ell2_mod_eq hp2 g₁ f)
        rw [heq]; exact continuous_stftFun_mod (ell2ToModSpace hp2 g₁) f
      have hc2 : Continuous fun z : Lat n × Torus n ↦
          modFun z.2 (transFun z.1 (⇑(ModSpace.toEllP n 1 g₂))) k *
            conj (ModSpace.toEllP n q' h k) := by
        refine (continuous_prod_of_discrete_left.mpr fun m ↦ ?_).mul continuous_const
        have heq : (fun w : Torus n ↦ modFun w (transFun m (⇑(ModSpace.toEllP n 1 g₂))) k) =
            fun w ↦ UnitAddTorus.mFourier k w * ModSpace.toEllP n 1 g₂ (k - m) :=
          funext fun w ↦ by rw [modFun_apply, transFun_apply]
        rw [heq]
        exact (UnitAddTorus.mFourier k).continuous.mul continuous_const
      exact ((Lp.aestronglyMeasurable ς).mul hc1.aestronglyMeasurable).mul
        hc2.aestronglyMeasurable
    have htsum_en : ∑' k : Lat n, ∫⁻ z : Lat n × Torus n, ‖F k z‖ₑ ∂phaseMeas n ≠ ∞ := by
      have hst1 : ∀ z : Lat n × Torus n,
          ‖stftFun (⇑g₁) (⇑(ModSpace.toEllP n 1 f)) z‖ₑ ≤ ENNReal.ofReal (‖f‖ * ‖g₁‖) := fun z ↦ by
        rw [← ofReal_norm, stftFun_ell2_mod_eq hp2 g₁ f]
        exact ENNReal.ofReal_le_ofReal
          ((stftFun_mod_norm_le (ell2ToModSpace hp2 g₁) f z.1 z.2).trans
            (mul_le_mul_of_nonneg_left (norm_ell2ToModSpace_le hp2 g₁) (norm_nonneg f)))
      have hh : ∀ k : Lat n, ‖conj (ModSpace.toEllP n q' h k)‖ₑ ≤ ENNReal.ofReal ‖h‖ := fun k ↦ by
        rw [← ofReal_norm, Complex.norm_conj]
        exact ENNReal.ofReal_le_ofReal ((lp.norm_apply_le_norm (by simp [hq'_top]) _ k).trans_eq
          ((ModSpace.toEllP n q').norm_map h))
      have htsum_g2 : ∀ m : Lat n,
          ∑' k : Lat n, ‖ModSpace.toEllP n 1 g₂ (k - m)‖ₑ = ENNReal.ofReal ‖g₂‖ := fun m ↦ by
        have h1 : ∑' u : Lat n, ‖ModSpace.toEllP n 1 g₂ u‖ₑ = ENNReal.ofReal ‖g₂‖ := by
          have hlp := eLpNorm_count_eq_ofReal_norm (ModSpace.toEllP n 1 g₂)
          rw [eLpNorm_count_eq_tsum _ one_ne_zero ENNReal.one_ne_top] at hlp
          simpa [(ModSpace.toEllP n 1).norm_map g₂] using hlp
        exact ((Equiv.subRight m).tsum_eq fun u ↦ ‖ModSpace.toEllP n 1 g₂ u‖ₑ).trans h1
      have hle_z : ∀ z : Lat n × Torus n, ∑' k : Lat n, ‖F k z‖ₑ ≤
          ENNReal.ofReal (‖f‖ * ‖g₁‖) * ENNReal.ofReal ‖h‖ * ENNReal.ofReal ‖g₂‖ *
            ‖(ς : Lat n × Torus n → ℂ) z‖ₑ := fun ⟨m, w⟩ ↦ by
        have hpt : ∀ k : Lat n, ‖F k (m, w)‖ₑ ≤
            (ENNReal.ofReal (‖f‖ * ‖g₁‖) * ENNReal.ofReal ‖h‖ *
              ‖(ς : Lat n × Torus n → ℂ) (m, w)‖ₑ) * ‖ModSpace.toEllP n 1 g₂ (k - m)‖ₑ := fun k ↦ by
          dsimp only [F]
          rw [eNorm_mul, eNorm_mul, eNorm_mul, modFun_apply, transFun_apply, eNorm_mul,
            ← ofReal_norm (UnitAddTorus.mFourier k w), UnitAddTorus.norm_mFourier_apply,
            ENNReal.ofReal_one, one_mul]
          calc ‖(ς : Lat n × Torus n → ℂ) (m, w)‖ₑ *
                  ‖stftFun (⇑g₁) (⇑(ModSpace.toEllP n 1 f)) (m, w)‖ₑ *
                  (‖ModSpace.toEllP n 1 g₂ (k - m)‖ₑ * ‖conj (ModSpace.toEllP n q' h k)‖ₑ)
              ≤ ‖(ς : Lat n × Torus n → ℂ) (m, w)‖ₑ * ENNReal.ofReal (‖f‖ * ‖g₁‖) *
                  (‖ModSpace.toEllP n 1 g₂ (k - m)‖ₑ * ENNReal.ofReal ‖h‖) := by
                gcongr
                · exact hst1 (m, w)
                · exact hh k
            _ = (ENNReal.ofReal (‖f‖ * ‖g₁‖) * ENNReal.ofReal ‖h‖ *
                  ‖(ς : Lat n × Torus n → ℂ) (m, w)‖ₑ) * ‖ModSpace.toEllP n 1 g₂ (k - m)‖ₑ := by
                ring
        calc ∑' k : Lat n, ‖F k (m, w)‖ₑ
            ≤ ∑' k : Lat n, (ENNReal.ofReal (‖f‖ * ‖g₁‖) * ENNReal.ofReal ‖h‖ *
                ‖(ς : Lat n × Torus n → ℂ) (m, w)‖ₑ) * ‖ModSpace.toEllP n 1 g₂ (k - m)‖ₑ :=
              tsum_le_tsum hpt
          _ = (ENNReal.ofReal (‖f‖ * ‖g₁‖) * ENNReal.ofReal ‖h‖ *
                ‖(ς : Lat n × Torus n → ℂ) (m, w)‖ₑ) * ENNReal.ofReal ‖g₂‖ := by
              rw [ENNReal.tsum_mul_left, htsum_g2 m]
          _ = ENNReal.ofReal (‖f‖ * ‖g₁‖) * ENNReal.ofReal ‖h‖ * ENNReal.ofReal ‖g₂‖ *
                ‖(ς : Lat n × Torus n → ℂ) (m, w)‖ₑ := by ring
      have hς_lt : ∫⁻ z : Lat n × Torus n, ‖(ς : Lat n × Torus n → ℂ) z‖ₑ ∂phaseMeas n < ∞ :=
        (memLp_one_iff_integrable.mp (Lp.memLp ς)).2
      refine ne_of_lt ?_
      calc ∑' k : Lat n, ∫⁻ z : Lat n × Torus n, ‖F k z‖ₑ ∂phaseMeas n
          = ∫⁻ z : Lat n × Torus n, ∑' k : Lat n, ‖F k z‖ₑ ∂phaseMeas n :=
            (lintegral_tsum fun k ↦ (hF_meas k).eNorm).symm
        _ ≤ ∫⁻ z : Lat n × Torus n,
              ENNReal.ofReal (‖f‖ * ‖g₁‖) * ENNReal.ofReal ‖h‖ * ENNReal.ofReal ‖g₂‖ *
                ‖(ς : Lat n × Torus n → ℂ) z‖ₑ ∂phaseMeas n := lintegral_mono hle_z
        _ = ENNReal.ofReal (‖f‖ * ‖g₁‖) * ENNReal.ofReal ‖h‖ * ENNReal.ofReal ‖g₂‖ *
              ∫⁻ z : Lat n × Torus n, ‖(ς : Lat n × Torus n → ℂ) z‖ₑ ∂phaseMeas n :=
            lintegral_const_mul' _ _ (ENNReal.mul_ne_top
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
              ENNReal.ofReal_ne_top)
        _ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
            ENNReal.ofReal_lt_top) hς_lt
    rw [ModSpace.pairing_def, tsum_congr hterm, ← integral_tsum hF_meas htsum_en, locOpModL1Form]
    refine integral_congr_ae (Eventually.of_forall fun ⟨m, w⟩ ↦ ?_)
    dsimp only [F]
    rw [tsum_mul_left]
    congr 1
    rw [stftFun_apply, Complex.conj_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [modFun_apply, transFun_apply, map_mul, map_mul, starRingEnd_self_apply, conj_mFourier,
      neg_neg]; ring
  · rw [locOpModL1]
    exact modOpOfForm_pairing_of_ne_one _ _ _ _ _ _ _ _ hp_ne1 f h

/-! ### 3. Compatibility with `locOpL1` ($p = 2$) and `locOpModGeneral` ($M^1 \subset L^1$) -/

/-- At $p = 2$, `locOpModL1` coincides with the $\ell^2(\mathbb{Z}^n)$ localization operator
`locOpL1` under the isometric identification `ModSpace.toEllP n 2`. -/
theorem locOpModL1_eq_locOpL1 {n : ℕ} (ς : PhaseLp n 1) (g₁ : ell2 n) (g₂ : ModSpace n 2)
    (f : ModSpace n 2) :
    ModSpace.toEllP n 2 (locOpModL1 le_rfl ς g₁ g₂ f) =
      locOpL1 ς g₁ (ModSpace.toEllP n 2 g₂) (ModSpace.toEllP n 2 f) := by
  ext k
  rw [locOpModL1_apply, locOpL1_apply]

private lemma ae_slice_phaseMeas_L1 {n : ℕ} {P : Lat n × Torus n → Prop}
    (h : ∀ᵐ z ∂phaseMeas n, P z) (m : Lat n) : ∀ᵐ w : Torus n, P (m, w) := by
  let S : Set (Lat n × Torus n) := toMeasurable (phaseMeas n) {z | ¬ P z}
  have hS_meas : MeasurableSet S := measurableSet_toMeasurable _ _
  have hS0 : phaseMeas n S = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp h
  have hlin0 : ∫⁻ z, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂phaseMeas n = 0 := by
    rw [lintegral_indicator hS_meas, setLIntegral_one, hS0]
  rw [lintegral_phaseMeas (measurable_const.indicator hS_meas)] at hlin0
  have hm0 : ∫⁻ w : Torus n, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (m, w) = 0 :=
    (tsum_eq_zero_iff.mp hlin0) m
  have hslice_meas : MeasurableSet {w : Torus n | (m, w) ∈ S} :=
    hS_meas.preimage (measurable_const.prodMk measurable_id)
  have hvol0 : (volume : Measure (Torus n)) {w : Torus n | (m, w) ∈ S} = 0 := by
    rw [← setLIntegral_one, ← lintegral_indicator hslice_meas]
    convert hm0 using 1
    refine lintegral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    by_cases hw : (m, w) ∈ S <;> simp [Set.indicator, hw]
  exact ae_iff.mpr (measure_mono_null (fun w hw ↦ subset_toMeasurable (phaseMeas n) _ hw) hvol0)

/-- On symbols $\varsigma_0 \in M^1(\mathbb{Z}^n \times \mathbb{T}^n) \hookrightarrow
L^1(\mathbb{Z}^n \times \mathbb{T}^n)$, `locOpModL1` coincides with `locOpModGeneral`. -/
theorem locOpModL1_of_modPhase_eq_locOpModGeneral {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2)
    (ς₀ : ModPhase n 1) (g₁ : ell2 n) (g₂ : ModSpace n p) :
    locOpModL1 hp2 ς₀.toPhaseLpOne g₁ g₂ = locOpModGeneral ς₀ (ell2ToModSpace hp2 g₁) g₂ := by
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  refine ContinuousLinearMap.ext fun f ↦ (ModSpace.toEllP n p).injective ?_
  ext k
  rw [locOpModL1_apply, locOpModGeneral_apply, locOpModGeneralFun_def]
  refine tsum_congr fun m ↦ integral_congr_ae ?_
  filter_upwards [ae_slice_phaseMeas_L1 ς₀.toPhaseLpOne_ae m] with w hw
  rw [hw, stftFun_ell2_mod_eq hp2 g₁ f]

/-! ### 4. Joint Non-Vacuity Witness for Theorem 4.13 -/

/-- Unconditional non-degenerate witness for Theorem 4.13 (`thm4_13_locOpModL1`): for every
$n \in \mathbb{N}$ and $1 \le p \le 2$, there exist unit-norm $\varsigma \in L^1(\mathbb{Z}^n
\times \mathbb{T}^n)$, $g_1 \in \ell^2(\mathbb{Z}^n)$, and $g_2 \in M^p(\mathbb{Z}^n)$ such that
$\mathfrak{L}^{g_1, g_2}_\varsigma \ne 0$ and $\Vert \mathfrak{L}^{g_1, g_2}_\varsigma \Vert \le
\Vert \varsigma \Vert_{L^1} \Vert g_1 \Vert_{\ell^2} \Vert g_2 \Vert_{M^p}$. -/
theorem thm4_13_locOpModL1_nonvacuity (n : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : p ≤ 2) :
    ∃ (ς : PhaseLp n 1) (g₁ : ell2 n) (g₂ : ModSpace n p),
      ‖ς‖ = 1 ∧ ‖g₁‖ = 1 ∧ ‖g₂‖ = 1 ∧
        locOpModL1 hp2 ς g₁ g₂ ≠ 0 ∧
        ‖locOpModL1 hp2 ς g₁ g₂‖ ≤ ‖ς‖ * ‖g₁‖ * ‖g₂‖ := by
  let φ : Lat n × Torus n → ℂ := fun z ↦ if z.1 = 0 then 1 else 0
  have hφ_cont : Continuous φ :=
    continuous_prod_of_discrete_left.mpr fun m ↦
      (continuous_const : Continuous fun _ : Torus n ↦ if m = 0 then (1 : ℂ) else 0)
  have hφ_enorm : ∫⁻ z : Lat n × Torus n, ‖φ z‖ₑ ∂phaseMeas n = 1 := by
    rw [lintegral_phaseMeas hφ_cont.measurable.eNorm, tsum_eq_single (0 : Lat n)]
    · simp [φ]
    · intro m hm; simp [φ, hm]
  have hφ_mem : MemLp φ 1 (phaseMeas n) := by
    rw [MemLp, eLpNorm_one_eq_lintegral_eNorm hφ_cont.aestronglyMeasurable, hφ_enorm]
    exact ENNReal.one_lt_top
  let ς : PhaseLp n 1 := hφ_mem.toLp φ
  have hς_ae : (ς : Lat n × Torus n → ℂ) =ᵐ[phaseMeas n] φ := hφ_mem.coeFn_toLp
  have hς_norm : ‖ς‖ = 1 := by
    rw [Lp.norm_def, eLpNorm_congr_ae hς_ae,
      eLpNorm_one_eq_lintegral_eNorm hφ_cont.aestronglyMeasurable, hφ_enorm, ENNReal.toReal_one]
  let g₁ : ell2 n := ModSpace.toEllP n 2 (modSingle n 2 0)
  let g₂ : ModSpace n p := modSingle n p 0
  have hg₁_norm : ‖g₁‖ = 1 := by
    dsimp only [g₁]
    rw [(ModSpace.toEllP n 2).norm_map, ← (ModSpace.toEllP n 2).norm_map,
      lp.norm_eq_tsum_rpow (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_div]
    rw [tsum_eq_single (0 : Lat n) fun k hk ↦ by rw [modSingle_toEllP]; simp [hk],
      modSingle_toEllP]
    simp
  have hg₂_norm : ‖g₂‖ = 1 := by
    dsimp only [g₂]
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    have hp_top : p ≠ ∞ := (hp2.trans_lt (by simp)).ne
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    rw [← (ModSpace.toEllP n p).norm_map, lp.norm_eq_tsum_rpow hpr,
      tsum_eq_single (0 : Lat n) fun k hk ↦ by rw [modSingle_toEllP]; simp [hk, hpr.ne'],
      modSingle_toEllP]
    simp
  have hne : locOpModL1 hp2 ς g₁ g₂ ≠ 0 := by
    intro h0
    have hev := congrArg (fun T : ModSpace n p →L[ℂ] ModSpace n p ↦
      ModSpace.toEllP n p (T g₂) 0) h0
    simp only [zero_apply, map_zero, lp.coeFn_zero, Pi.zero_apply] at hev
    rw [locOpModL1_apply] at hev
    have hts : (∑' m : Lat n, ∫ w : Torus n,
        (ς : Lat n × Torus n → ℂ) (m, w) *
          stftFun (⇑g₁) (⇑(ModSpace.toEllP n p g₂)) (m, w) *
          modFun w (transFun m (⇑(ModSpace.toEllP n p g₂))) 0) = 1 := by
      have hslice : ∀ m : Lat n, (∫ w : Torus n,
          (ς : Lat n × Torus n → ℂ) (m, w) *
            stftFun (⇑g₁) (⇑(ModSpace.toEllP n p g₂)) (m, w) *
            modFun w (transFun m (⇑(ModSpace.toEllP n p g₂))) 0) =
          if m = 0 then (1 : ℂ) else 0 := fun m ↦ by
        have hcongr : (∫ w : Torus n,
            (ς : Lat n × Torus n → ℂ) (m, w) *
              stftFun (⇑g₁) (⇑(ModSpace.toEllP n p g₂)) (m, w) *
              modFun w (transFun m (⇑(ModSpace.toEllP n p g₂))) 0) =
            ∫ w : Torus n, φ (m, w) *
              stftFun (⇑g₁) (⇑(ModSpace.toEllP n p g₂)) (m, w) *
              modFun w (transFun m (⇑(ModSpace.toEllP n p g₂))) 0 := by
          refine integral_congr_ae ?_
          filter_upwards [ae_slice_phaseMeas_L1 hς_ae m] with w hw
          rw [hw]
        rw [hcongr]
        rcases eq_or_ne m 0 with rfl | hm
        · have hst : ∀ w : Torus n,
              stftFun (⇑g₁) (⇑(ModSpace.toEllP n p g₂)) (0, w) = 1 := fun w ↦ by
            rw [stftFun_apply, tsum_eq_single (0 : Lat n)]
            · dsimp only [g₁, g₂]
              rw [sub_zero, modSingle_toEllP, modSingle_toEllP]
              simp [UnitAddTorus.mFourier_zero]
            · intro k hk
              dsimp only [g₂]
              rw [modSingle_toEllP]
              simp [hk]
          have hmod : ∀ w : Torus n,
              modFun w (transFun (0 : Lat n) (⇑(ModSpace.toEllP n p g₂))) 0 = 1 := fun w ↦ by
            dsimp only [g₂]
            rw [modFun_apply, transFun_apply, sub_zero, modSingle_toEllP]
            simp [UnitAddTorus.mFourier_zero]
          have hconst : (fun w : Torus n ↦ φ (0, w) *
              stftFun (⇑g₁) (⇑(ModSpace.toEllP n p g₂)) (0, w) *
              modFun w (transFun (0 : Lat n) (⇑(ModSpace.toEllP n p g₂))) 0) = fun _ ↦ 1 :=
            funext fun w ↦ by rw [hst w, hmod w]; simp [φ]
          rw [hconst, integral_const]; simp
        · simp [φ, hm]
      simp_rw [hslice, tsum_ite_eq]
    rw [hts] at hev
    exact one_ne_zero hev
  exact ⟨ς, g₁, g₂, hς_norm, hg₁_norm, hg₂_norm, hne, thm4_13_locOpModL1 hp2 ς g₁ g₂⟩

end Papers.arxiv_2202_10791

end
