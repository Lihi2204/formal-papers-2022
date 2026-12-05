module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, and Melike Erol-Kantarci,
"On the Impacts of Phase Shifting Design and Eavesdropping Uncertainty on Secrecy Metrics of
RIS-aided Systems", arXiv:2202.05979 (v1), https://arxiv.org/abs/2202.05979. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.MeijerG.MellinConvolution
public import Papers.arxiv_2202_05979.CoherentDistributions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Imperfect Coherent Phase-Shifting Secrecy Outage Series (Eq. 12)

This module formalizes the exact series representation $\mathcal{P}_{\mathrm{out}}^C$ of the
secrecy outage probability under imperfect coherent phase shifting from Long Kong, Steven Kisseleff,
Symeon Chatzinotas, Björn Ottersten, and Melike Erol-Kantarci, *"On the Impacts of Phase Shifting
Design and Eavesdropping Uncertainty on Secrecy Metrics of RIS-aided Systems"*,
`arXiv:2202.05979v1` (Section III.A, Proposition 3, Eq. 12, and Appendix B, Eq. 21), together with
the valid $k \le L$ termwise Mellin-convolution derivation and the Case-2 disproof of the infinite
series against the defining SOP integral. The coherent SOP lower bound (Eq. 13) and probability of
non-zero secrecy capacity (Eq. 14) are formalized in
`Papers.arxiv_2202_05979.CoherentSecrecy`. All results in this module are proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2202_05979.sopCoherentTerm`, `Papers.arxiv_2202_05979.sopCoherentSeries`,
  `Papers.arxiv_2202_05979.sopCoherent_term_eq_integral`:
  Series representation of the coherent secrecy outage probability $\mathcal{P}_{\mathrm{out}}^C$
  in terms of `Real.meijerG` $G_{3,3}^{2,3}$ and its termwise Mellin-convolution integral
  derivation for $k \le L$.
* `Papers.arxiv_2202_05979.not_meijerGSeparated_sopCoherentTerm_of_lt`,
  `Papers.arxiv_2202_05979.not_integrableOn_sopCoherent_term_of_lt`,
  `Papers.arxiv_2202_05979.sopCoherentTerm_eq_zero_of_lt`,
  `Papers.arxiv_2202_05979.exists_sopCoherentSeries_ne_sopIntegral`,
  `Papers.arxiv_2202_05979.sectionIV_exists_sopCoherentSeries_ne_sopIntegral`,
  `Papers.arxiv_2202_05979.sectionIVChannel_positive_witness`:
  Pole-collision vanishing of the $G_{3,3}^{2,3}$ summands and divergence (non-integrability) of
  the Appendix B termwise integrals for $k > L$, disproof of the infinite-series formula Eq. (12)
  against the defining SOP integral `sopIntegral`, and standing-hypothesis non-vacuity witness
  `sectionIVChannel_positive_witness`.

## Source correspondence

* Section III.A, Proposition 3, Eq. (12) and Appendix B, Eq. (21):
  `sopCoherentTerm`, `sopCoherentSeries`, `sopCoherent_term_eq_integral`,
  `not_meijerGSeparated_sopCoherentTerm_of_lt`, `not_integrableOn_sopCoherent_term_of_lt`,
  `sopCoherentTerm_eq_zero_of_lt`, `exists_sopCoherentSeries_ne_sopIntegral`,
  `sectionIV_exists_sopCoherentSeries_ne_sopIntegral`, `sectionIVChannel_positive_witness`.

## Formalization notes

* In Section III.A, Proposition 3, Eq. (12), expanding
  $G_{0,2}^{2,0}\!\left(\frac{R_s \gamma + W}{4\bar{\gamma}_B} \;\middle|\; L, 0\right)$ in a
  power series in $W$ and integrating termwise via Gradshteyn–Ryzhik Eq. (7.811.1) yields
  $G_{3,3}^{2,3}\!\left(\frac{R_i^\delta \bar{\gamma}_B}{\bar{\gamma}_E R_s} \;\middle|\;
  0, -\frac{2}{\delta}, k - L; L - 1, 0, -1 - \frac{2}{\delta}\right)$ whose Mellin–Barnes
  upper and lower pole sets collide ($a_3 - b_2 = k - L \in \mathbb{Z}_{\ge 1}$) whenever
  $k \ge L + 1$ (`not_meijerGSeparated_sopCoherentTerm_of_lt`), and whose corresponding Appendix B
  termwise integrand fails to be integrable on $(0, \infty)$
  (`not_integrableOn_sopCoherent_term_of_lt`). Under the canonical totalized `Real.meijerG`, the
  summands vanish for all $k > L$ (`sopCoherentTerm_eq_zero_of_lt`), reducing the series to a
  finite polynomial in $W = 2^{R_t} - 1$ that diverges as $R_t \to \infty$ and therefore cannot
  equal the defining SOP integral `sopIntegral` (`exists_sopCoherentSeries_ne_sopIntegral`).
* See `Papers/arxiv_2202_05979/README.md` (`## Refuted Key Results` and `## Formalization Notes`)
  for complete details on Eq. (12) and Eq. (13).
-/

public section

noncomputable section

open Filter MeasureTheory Set

open scoped Interval Real Topology

namespace Papers.arxiv_2202_05979

/-! ### 1. Exact Coherent SOP Series (Eq. 12) and Case-2 Disproof -/

/-- The $k$-th series summand in Eq. (12) of the secrecy outage probability
$\mathcal{P}_{\mathrm{out}}^C$ under imperfect coherent phase shifting:
$$\frac{1}{k!} \left(\frac{-W}{4\bar{\gamma}_B}\right)^k
  \left[R_2^{2+\delta} G_{3,3}^{2,3}\!\left(\frac{R_2^\delta \bar{\gamma}_B}{\bar{\gamma}_E R_s}
    \;\middle|\; 0, -\frac{2}{\delta}, k - L; L - 1, 0, -1 - \frac{2}{\delta}\right) -
  R_1^{2+\delta} G_{3,3}^{2,3}\!\left(\frac{R_1^\delta \bar{\gamma}_B}{\bar{\gamma}_E R_s}
    \;\middle|\; 0, -\frac{2}{\delta}, k - L; L - 1, 0, -1 - \frac{2}{\delta}\right)\right].$$ -/
def sopCoherentTerm (δ L γBarB γBarE R₁ R₂ Rs W : ℝ) (k : ℕ) : ℝ :=
  (1 / (k.factorial : ℝ)) * (-W / (4 * γBarB)) ^ k *
    (R₂ ^ (2 + δ) *
        Real.meijerG 2 3 ![0, -2 / δ, (k : ℝ) - L] ![L - 1, 0, -1 - 2 / δ]
          (R₂ ^ δ * γBarB / (γBarE * Rs)) -
      R₁ ^ (2 + δ) *
        Real.meijerG 2 3 ![0, -2 / δ, (k : ℝ) - L] ![L - 1, 0, -1 - 2 / δ]
          (R₁ ^ δ * γBarB / (γBarE * Rs)))

theorem sopCoherentTerm_def (δ L γBarB γBarE R₁ R₂ Rs W : ℝ) (k : ℕ) :
    sopCoherentTerm δ L γBarB γBarE R₁ R₂ Rs W k =
      (1 / (k.factorial : ℝ)) * (-W / (4 * γBarB)) ^ k *
        (R₂ ^ (2 + δ) *
            Real.meijerG 2 3 ![0, -2 / δ, (k : ℝ) - L] ![L - 1, 0, -1 - 2 / δ]
              (R₂ ^ δ * γBarB / (γBarE * Rs)) -
          R₁ ^ (2 + δ) *
            Real.meijerG 2 3 ![0, -2 / δ, (k : ℝ) - L] ![L - 1, 0, -1 - 2 / δ]
              (R₁ ^ δ * γBarB / (γBarE * Rs))) := by
  rfl

/-- Series expression in Eq. (12) for the secrecy outage probability
$\mathcal{P}_{\mathrm{out}}^C$ under imperfect coherent phase shifting. -/
def sopCoherentSeries (δ L γBarB γBarE R₁ R₂ Rs W : ℝ) : ℝ :=
  1 - (2 * γBarB / (Rs * δ * γBarE * Real.Gamma L * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
    ∑' k : ℕ, sopCoherentTerm δ L γBarB γBarE R₁ R₂ Rs W k

theorem sopCoherentSeries_def (δ L γBarB γBarE R₁ R₂ Rs W : ℝ) :
    sopCoherentSeries δ L γBarB γBarE R₁ R₂ Rs W =
      1 - (2 * γBarB / (Rs * δ * γBarE * Real.Gamma L * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
        ∑' k : ℕ, sopCoherentTerm δ L γBarB γBarE R₁ R₂ Rs W k := by
  rfl

/-- Termwise Mellin-convolution integral derivation of the $k$-th summand of the coherent SOP
series for $k \le L$ via Gradshteyn–Ryzhik Eq. (7.811.1). -/
theorem sopCoherent_term_eq_integral {δ L γBarB γBarE R₁ R₂ Rs W : ℝ} (k : ℕ)
    (hδ : 0 < δ) (hL : 0 < L) (hk : (k : ℝ) ≤ L)
    (hB : 0 < γBarB) (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hRs : 0 < Rs) :
    (1 / (2 * δ * γBarE * Real.Gamma L * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
        (1 / (k.factorial : ℝ)) * (-W / (4 * γBarB)) ^ k *
        (R₂ ^ (2 + δ) *
            (∫ γ in Ioi (0 : ℝ),
              Real.meijerG 2 0 ![] ![L - k, 0] (Rs * γ / (4 * γBarB)) *
                Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ]
                  (R₂ ^ δ * γ / (4 * γBarE))) -
          R₁ ^ (2 + δ) *
            (∫ γ in Ioi (0 : ℝ),
              Real.meijerG 2 0 ![] ![L - k, 0] (Rs * γ / (4 * γBarB)) *
                Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ]
                  (R₁ ^ δ * γ / (4 * γBarE)))) =
      (2 * γBarB / (Rs * δ * γBarE * Real.Gamma L * Real.Gamma L * (R₂ ^ 2 - R₁ ^ 2))) *
        sopCoherentTerm δ L γBarB γBarE R₁ R₂ Rs W k := by
  have hR₂ : 0 < R₂ := hR₁.trans hR
  have hα : 0 < Rs / (4 * γBarB) := by positivity
  have h2δ : 0 < 2 / δ := div_pos two_pos hδ
  have hstrip1 : max (-(L - 1)) (-(0 : ℝ)) < 1 + 2 / δ := max_lt (by linarith) (by linarith)
  have hstrip2 : max (-(L - 1)) (-(0 : ℝ)) < 1 + (L - (k : ℝ)) :=
    max_lt (by linarith) (by linarith)
  have hstrip3 : max (-(L - 1)) (-(0 : ℝ)) < 1 + (0 : ℝ) := max_lt (by linarith) (by norm_num)
  have hneg : -(2 / δ) = -2 / δ := (neg_div δ 2).symm
  have hI : ∀ R : ℝ, 0 < R →
      (∫ γ in Ioi (0 : ℝ),
          Real.meijerG 2 0 ![] ![L - k, 0] (Rs * γ / (4 * γBarB)) *
            Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ]
              (R ^ δ * γ / (4 * γBarE))) =
        (4 * γBarB / Rs) *
          Real.meijerG 2 3 ![0, -2 / δ, (k : ℝ) - L] ![L - 1, 0, -1 - 2 / δ]
            (R ^ δ * γBarB / (γBarE * Rs)) := by
    intro R hR_pos
    have hRδ : 0 < R ^ δ := Real.rpow_pos_of_pos hR_pos δ
    have hβ : 0 < R ^ δ / (4 * γBarE) := by positivity
    have hconv := Real.integral_meijerG_zero_two_mul_meijerG_one_three
      (α := 2 / δ) (b₀ := L - 1) (b₁ := 0) (c₀ := L - (k : ℝ)) (c₁ := 0)
      hstrip1 hstrip2 hstrip3 hα hβ
    rw [neg_zero, hneg, neg_sub, inv_div] at hconv
    have hlhs :
        (∫ γ in Ioi (0 : ℝ),
            Real.meijerG 2 0 ![] ![L - k, 0] (Rs * γ / (4 * γBarB)) *
              Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ]
                (R ^ δ * γ / (4 * γBarE))) =
          ∫ γ in Ioi (0 : ℝ),
            Real.meijerG 2 0 ![] ![L - (k : ℝ), 0] ((Rs / (4 * γBarB)) * γ) *
              Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ]
                ((R ^ δ / (4 * γBarE)) * γ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ ?_
      rw [mul_div_right_comm Rs, mul_div_right_comm (R ^ δ)]
    have harg : (R ^ δ / (4 * γBarE)) / (Rs / (4 * γBarB)) =
        R ^ δ * γBarB / (γBarE * Rs) := by
      field_simp [hB.ne', hE.ne', hRs.ne']
    rw [hlhs, hconv, harg]
  rw [hI R₂ hR₂, hI R₁ hR₁, sopCoherentTerm_def]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Failure of Mellin–Barnes pole separation for the $G_{3,3}^{2,3}$ summand in Eq. (12)
whenever $L + 1 \le k$. -/
theorem not_meijerGSeparated_sopCoherentTerm_of_add_one_le {δ L : ℝ} {k : ℕ}
    (hk : L + 1 ≤ (k : ℝ)) :
    ¬ Real.MeijerGSeparated 2 3 ![0, -2 / δ, (k : ℝ) - L] ![L - 1, 0, -1 - 2 / δ] := by
  have h := Real.not_meijerGSeparated_three_three_of_le (α := 2 / δ) (b₀ := L - 1) (b₁ := 0)
    (c₀ := L - (k : ℝ)) (c₁ := 0) (by linarith)
  simpa only [neg_zero, neg_sub, (neg_div δ 2).symm] using h

/-- Failure of Mellin–Barnes pole separation for the $G_{3,3}^{2,3}$ summand in Eq. (12)
whenever $L < k$ for natural $L$. -/
theorem not_meijerGSeparated_sopCoherentTerm_of_lt {δ : ℝ} {L k : ℕ} (hk : L < k) :
    ¬ Real.MeijerGSeparated 2 3 ![0, -2 / δ, (k : ℝ) - (L : ℝ)]
        ![(L : ℝ) - 1, 0, -1 - 2 / δ] := by
  apply not_meijerGSeparated_sopCoherentTerm_of_add_one_le
  exact_mod_cast Nat.succ_le_of_lt hk

/-- Non-integrability (divergence at $\gamma = 0^+$) of the $k$-th Appendix B termwise integrand
for every $k \ge L + 1$ when $L \ge 1$, independent of any Meijer-$G$ totalization convention. -/
theorem not_integrableOn_sopCoherent_term_of_add_one_le {δ L γBarB γBarE R Rs : ℝ} {k : ℕ}
    (hδ : 0 < δ) (hL : 1 ≤ L) (hk : L + 1 ≤ (k : ℝ))
    (hB : 0 < γBarB) (hE : 0 < γBarE) (hR : 0 < R) (hRs : 0 < Rs) :
    ¬ IntegrableOn
        (fun γ : ℝ ↦
          Real.meijerG 2 0 ![] ![L - (k : ℝ), 0] (Rs * γ / (4 * γBarB)) *
            Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ] (R ^ δ * γ / (4 * γBarE)))
        (Ioi (0 : ℝ)) := by
  have h2δ : 0 < 2 / δ := div_pos two_pos hδ
  have hRδ : 0 < R ^ δ := Real.rpow_pos_of_pos hR δ
  have hnot := Real.not_integrableOn_meijerG_zero_two_mul_meijerG_one_three
    (α := 2 / δ) (b₀ := L - 1) (c₀ := L - (k : ℝ))
    (lam := Rs / (4 * γBarB)) (μ := R ^ δ / (4 * γBarE))
    h2δ (by linarith) (by linarith) (by positivity) (by positivity)
  have hneg : -(2 / δ) = -2 / δ := (neg_div δ 2).symm
  rw [hneg] at hnot
  intro hint
  apply hnot
  refine hint.congr_fun (fun γ _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [mul_div_right_comm Rs, mul_div_right_comm (R ^ δ)]

/-- Non-integrability (divergence at $\gamma = 0^+$) of the $k$-th Appendix B termwise integrand
for every natural $k > L$ with $1 \le L$. -/
theorem not_integrableOn_sopCoherent_term_of_lt {δ γBarB γBarE R Rs : ℝ} {L k : ℕ}
    (hδ : 0 < δ) (hL : 1 ≤ L) (hk : L < k)
    (hB : 0 < γBarB) (hE : 0 < γBarE) (hR : 0 < R) (hRs : 0 < Rs) :
    ¬ IntegrableOn
        (fun γ : ℝ ↦
          Real.meijerG 2 0 ![] ![(L : ℝ) - (k : ℝ), 0] (Rs * γ / (4 * γBarB)) *
            Real.meijerG 2 1 ![-2 / δ] ![(L : ℝ) - 1, 0, -1 - 2 / δ]
              (R ^ δ * γ / (4 * γBarE)))
        (Ioi (0 : ℝ)) :=
  not_integrableOn_sopCoherent_term_of_add_one_le hδ (by exact_mod_cast hL)
    (by exact_mod_cast Nat.succ_le_of_lt hk) hB hE hR hRs

/-- Vanishing of the $k$-th summand `sopCoherentTerm` whenever $L + 1 \le k$. -/
theorem sopCoherentTerm_eq_zero_of_add_one_le {δ L γBarB γBarE R₁ R₂ Rs W : ℝ} {k : ℕ}
    (hk : L + 1 ≤ (k : ℝ)) :
    sopCoherentTerm δ L γBarB γBarE R₁ R₂ Rs W k = 0 := by
  have hsep := not_meijerGSeparated_sopCoherentTerm_of_add_one_le (δ := δ) hk
  simp [sopCoherentTerm_def, Real.meijerG_of_not_separated hsep]

/-- Vanishing of the $k$-th summand `sopCoherentTerm` whenever $L < k$ for natural $L$. -/
theorem sopCoherentTerm_eq_zero_of_lt {δ γBarB γBarE R₁ R₂ Rs W : ℝ} {L k : ℕ} (hk : L < k) :
    sopCoherentTerm δ (L : ℝ) γBarB γBarE R₁ R₂ Rs W k = 0 := by
  apply sopCoherentTerm_eq_zero_of_add_one_le
  exact_mod_cast Nat.succ_le_of_lt hk

/-- For natural $L \in \mathbb{N}$, the infinite series in Eq. (12) truncates to a finite sum
over $k \in \{0, \dots, L\}$. -/
theorem sopCoherentSeries_eq_sum_range (δ γBarB γBarE R₁ R₂ Rs W : ℝ) (L : ℕ) :
    sopCoherentSeries δ (L : ℝ) γBarB γBarE R₁ R₂ Rs W =
      1 - (2 * γBarB /
          (Rs * δ * γBarE * Real.Gamma (L : ℝ) * Real.Gamma (L : ℝ) * (R₂ ^ 2 - R₁ ^ 2))) *
        ∑ k ∈ Finset.range (L + 1),
          sopCoherentTerm δ (L : ℝ) γBarB γBarE R₁ R₂ Rs W k := by
  rw [sopCoherentSeries_def, tsum_eq_sum]
  intro k hk
  rw [Finset.mem_range, not_lt] at hk
  exact sopCoherentTerm_eq_zero_of_lt (Nat.lt_of_succ_le hk)

/-- Integrability of $F_B^C(R_s \gamma + W) f_E^C(\gamma)$ on $(0, \infty)$ for $R_s > 0$ and
$W \ge 0$. -/
theorem integrableOn_cdfBobCoherent_mul_pdfEveCoherent {δ L γBarB γBarE R₁ R₂ Rs W : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE)
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hRs : 0 < Rs) (hW : 0 ≤ W) :
    IntegrableOn
      (fun γ : ℝ ↦ cdfBobCoherent L γBarB (Rs * γ + W) * pdfEveCoherent δ L γBarE R₁ R₂ γ)
      (Ioi (0 : ℝ)) := by
  have hintE := integrableOn_pdfEveCoherent hδ hL hE hR₁ hR
  have hmono_ext :
      Monotone (fun γ : ℝ ↦ if 0 < γ then cdfBobCoherent L γBarB (Rs * γ + W) else 0) := by
    intro x y hxy
    dsimp only
    split_ifs with hx hy hy
    · exact monotoneOn_cdfBobCoherent hL hB
        (add_pos_of_pos_of_nonneg (mul_pos hRs hx) hW)
        (add_pos_of_pos_of_nonneg (mul_pos hRs hy) hW)
        (add_le_add_left (mul_le_mul_of_nonneg_left hxy hRs.le) W)
    · linarith
    · exact cdfBobCoherent_nonneg hL hB (add_pos_of_pos_of_nonneg (mul_pos hRs hy) hW)
    · exact le_rfl
  have haesm_cdf : AEStronglyMeasurable
      (fun γ : ℝ ↦ cdfBobCoherent L γBarB (Rs * γ + W)) (volume.restrict (Ioi (0 : ℝ))) := by
    refine hmono_ext.measurable.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ (hγ : 0 < γ)
    exact ite_eq_left_iff.mpr fun h ↦ absurd hγ h
  refine Integrable.mono' hintE (haesm_cdf.mul hintE.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ (hγ : 0 < γ)
  have harg : 0 < Rs * γ + W := add_pos_of_pos_of_nonneg (mul_pos hRs hγ) hW
  rw [Real.norm_of_nonneg (mul_nonneg (cdfBobCoherent_nonneg hL hB harg)
    (pdfEveCoherent_nonneg hδ hL hE hR₁ hR hγ))]
  exact mul_le_of_le_one_left (pdfEveCoherent_nonneg hδ hL hE hR₁ hR hγ)
    (cdfBobCoherent_le_one hL hB harg)

/-- The defining coherent SOP integral `sopIntegral` always lies in $[0, 1]$ for $R_s > 0$ and
$W \ge 0$. -/
private lemma sopIntegral_coherent_bounds {δ L γBarB γBarE R₁ R₂ Rs W : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE)
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hRs : 0 < Rs) (hW : 0 ≤ W) :
    0 ≤ sopIntegral (cdfBobCoherent L γBarB) (pdfEveCoherent δ L γBarE R₁ R₂) Rs W ∧
      sopIntegral (cdfBobCoherent L γBarB) (pdfEveCoherent δ L γBarE R₁ R₂) Rs W ≤ 1 := by
  have hint_prod := integrableOn_cdfBobCoherent_mul_pdfEveCoherent hδ hL hB hE hR₁ hR hRs hW
  refine ⟨?_, ?_⟩
  · rw [sopIntegral_def]
    refine setIntegral_nonneg measurableSet_Ioi fun γ (hγ : 0 < γ) ↦ ?_
    exact mul_nonneg (cdfBobCoherent_nonneg hL hB (add_pos_of_pos_of_nonneg (mul_pos hRs hγ) hW))
      (pdfEveCoherent_nonneg hδ hL hE hR₁ hR hγ)
  · rw [sopIntegral_def, ← integral_Ioi_pdfEveCoherent hδ hL hE hR₁ hR]
    refine setIntegral_mono_on hint_prod (integrableOn_pdfEveCoherent hδ hL hE hR₁ hR)
      measurableSet_Ioi fun γ (hγ : 0 < γ) ↦ ?_
    exact mul_le_of_le_one_left (pdfEveCoherent_nonneg hδ hL hE hR₁ hR hγ)
      (cdfBobCoherent_le_one hL hB (add_pos_of_pos_of_nonneg (mul_pos hRs hγ) hW))

/-- Annular $G_{3,3}^{2,3}$ difference appearing in the $k$-th summand of Eq. (12). -/
private def annularMeijerG33Diff (δ L γBarB γBarE R₁ R₂ Rs : ℝ) (k : ℕ) : ℝ :=
  R₂ ^ (2 + δ) *
      Real.meijerG 2 3 ![0, -2 / δ, (k : ℝ) - L] ![L - 1, 0, -1 - 2 / δ]
        (R₂ ^ δ * γBarB / (γBarE * Rs)) -
    R₁ ^ (2 + δ) *
      Real.meijerG 2 3 ![0, -2 / δ, (k : ℝ) - L] ![L - 1, 0, -1 - 2 / δ]
        (R₁ ^ δ * γBarB / (γBarE * Rs))

/-- Single-radius scaling identity converting $R^{2+\delta} G_{1,3}^{2,1}(R^\delta u)$ into an
integral over $(0, R^\delta)$. -/
private lemma rpow_mul_meijerG_one_three_eq_setIntegral {δ L R u : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hR : 0 < R) (hu : 0 < u) :
    R ^ (2 + δ) * Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ] (R ^ δ * u) =
      ∫ t in Ioo (0 : ℝ) (R ^ δ),
        t ^ (2 / δ) * Real.meijerG 2 0 ![] ![L - 1, 0] (u * t) := by
  have hRδ : 0 < R ^ δ := Real.rpow_pos_of_pos hR δ
  have hT : 0 < R ^ δ * u := mul_pos hRδ hu
  have h2δ : 0 < 2 / δ := div_pos two_pos hδ
  have hsep : max (-(L - 1)) (-(0 : ℝ)) < 1 + 2 / δ := max_lt (by linarith) (by linarith)
  have hneg : -(2 / δ) = -2 / δ := (neg_div δ 2).symm
  have hEK := Real.integral_Ioo_rpow_mul_meijerG_zero_two (α := 2 / δ) (b₀ := L - 1) (b₁ := 0)
    (T := R ^ δ * u) hsep hT
  have himg : (fun t : ℝ ↦ u * t) '' Ioo (0 : ℝ) (R ^ δ) = Ioo (0 : ℝ) (R ^ δ * u) := by
    ext y
    simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨t, ⟨ht0, htR⟩, hy⟩ ↦ hy ▸ ⟨mul_pos hu ht0, by nlinarith⟩,
      fun ⟨hy0, hyT⟩ ↦ ⟨y / u, ⟨div_pos hy0 hu, (div_lt_iff₀' hu).mpr (by linarith)⟩,
        mul_div_cancel₀ y hu.ne'⟩⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ ↦ ((hasDerivAt_id' t).const_mul u).congr_deriv (mul_one u) |>.hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hu.ne' h)] at hEK
  have hpull : (∫ t in Ioo (0 : ℝ) (R ^ δ),
        |u| • ((u * t) ^ (2 / δ) * Real.meijerG 2 0 ![] ![L - 1, 0] (u * t))) =
      u ^ (1 + 2 / δ) * ∫ t in Ioo (0 : ℝ) (R ^ δ),
        t ^ (2 / δ) * Real.meijerG 2 0 ![] ![L - 1, 0] (u * t) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [smul_eq_mul, abs_of_pos hu, Real.mul_rpow hu.le ht.1.le, Real.rpow_add hu, Real.rpow_one]
    ring
  rw [hpull] at hEK
  have hupow : u ^ (1 + 2 / δ) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
  have hTpow : (R ^ δ * u) ^ (1 + 2 / δ) = u ^ (1 + 2 / δ) * R ^ (2 + δ) := by
    rw [Real.mul_rpow hRδ.le hu.le, ← Real.rpow_mul hR.le, mul_comm (u ^ _)]
    congr 2
    have hδ' : δ ≠ 0 := hδ.ne'
    field_simp
    ring
  rw [hTpow, mul_assoc] at hEK
  have hcancel := mul_left_cancel₀ hupow hEK
  rw [hneg] at hcancel
  exact hcancel.symm

/-- Integrability on $(0, \infty)$ of $t \mapsto t^{2/\delta} G_{0,2}^{2,0}(u t \mid L - 1, 0)$ for
$\delta > 0$, $L > 0$, and $u > 0$. -/
private lemma integrableOn_Ioi_rpow_two_div_mul_meijerG_zero_two {δ L u : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hu : 0 < u) :
    IntegrableOn (fun t : ℝ ↦ t ^ (2 / δ) * Real.meijerG 2 0 ![] ![L - 1, 0] (u * t))
      (Ioi (0 : ℝ)) := by
  have h2δ : 0 < 2 / δ := div_pos two_pos hδ
  have hsep : max (-(L - 1)) (-(0 : ℝ)) < 1 + 2 / δ := max_lt (by linarith) (by linarith)
  have h0 := Real.integrableOn_rpow_mul_meijerG_zero_two (b₀ := L - 1) (b₁ := 0)
    (s := 1 + 2 / δ) hsep
  have h0_ind : Integrable
      ((Ioi (0 : ℝ)).indicator
        (fun x : ℝ ↦ x ^ (1 + 2 / δ - 1) * Real.meijerG 2 0 ![] ![L - 1, 0] x))
      volume :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mpr h0
  have hcomp_ind := h0_ind.comp_mul_left' hu.ne'
  have hcomp : IntegrableOn
      (fun t : ℝ ↦ (u * t) ^ (1 + 2 / δ - 1) * Real.meijerG 2 0 ![] ![L - 1, 0] (u * t))
      (Ioi (0 : ℝ)) := by
    rw [← MeasureTheory.integrable_indicator_iff measurableSet_Ioi]
    refine hcomp_ind.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : 0 < t
    · have hut : 0 < u * t := mul_pos hu ht
      simp [Set.indicator_of_mem, mem_Ioi, ht, hut]
    · have hut : ¬ 0 < u * t := fun h ↦ ht (pos_of_mul_pos_right h hu.le)
      simp [Set.indicator_of_notMem, mem_Ioi, ht, hut]
  refine IntegrableOn.congr_fun (hcomp.const_mul (u ^ (-(2 / δ))))
    (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  have hsub : 1 + 2 / δ - 1 = 2 / δ := by ring
  rw [hsub, Real.mul_rpow hu.le ht.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hu,
    neg_add_cancel, Real.rpow_zero, one_mul]

/-- Double-integral representation of `annularMeijerG33Diff` at $k = L$ over
$(x, t) \in (0, \infty) \times (R_1^\delta, R_2^\delta)$. -/
private lemma annularMeijerG33Diff_top_eq_integral {δ γBarB γBarE R₁ R₂ Rs : ℝ} {L : ℕ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE)
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hRs : 0 < Rs) :
    annularMeijerG33Diff δ (L : ℝ) γBarB γBarE R₁ R₂ Rs L =
      ∫ x in Ioi (0 : ℝ),
        Real.meijerG 2 0 ![] ![0, 0] x *
          ∫ t in Ioo (R₁ ^ δ) (R₂ ^ δ),
            t ^ (2 / δ) *
              Real.meijerG 2 0 ![] ![(L : ℝ) - 1, 0] ((γBarB / (γBarE * Rs)) * x * t) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hR₂ : 0 < R₂ := hR₁.trans hR
  have hR₁δ : 0 < R₁ ^ δ := Real.rpow_pos_of_pos hR₁ δ
  have hpow_le : R₁ ^ δ ≤ R₂ ^ δ := Real.rpow_le_rpow hR₁.le hR.le hδ.le
  have h2δ : 0 < 2 / δ := div_pos two_pos hδ
  have hstrip1 : max (-((L : ℝ) - 1)) (-(0 : ℝ)) < 1 + 2 / δ := max_lt (by linarith) (by linarith)
  have hstrip2 : max (-((L : ℝ) - 1)) (-(0 : ℝ)) < 1 + ((L : ℝ) - (L : ℝ)) :=
    max_lt (by linarith) (by linarith)
  have hstrip3 : max (-((L : ℝ) - 1)) (-(0 : ℝ)) < 1 + (0 : ℝ) := max_lt (by linarith) (by norm_num)
  have hneg : -(2 / δ) = -2 / δ := (neg_div δ 2).symm
  have hterm : ∀ R : ℝ, 0 < R →
      R ^ (2 + δ) *
          Real.meijerG 2 3 ![0, -2 / δ, (L : ℝ) - (L : ℝ)] ![(L : ℝ) - 1, 0, -1 - 2 / δ]
            (R ^ δ * γBarB / (γBarE * Rs)) =
        ∫ x in Ioi (0 : ℝ),
          Real.meijerG 2 0 ![] ![0, 0] x *
            ∫ t in Ioo (0 : ℝ) (R ^ δ),
              t ^ (2 / δ) *
                Real.meijerG 2 0 ![] ![(L : ℝ) - 1, 0] ((γBarB / (γBarE * Rs)) * x * t) := by
    intro R hR_pos
    have hRδ : 0 < R ^ δ := Real.rpow_pos_of_pos hR_pos δ
    have hG33 := Real.meijerG_three_three_eq_integral_meijerG_zero_two_mul_meijerG_one_three
      (α := 2 / δ) (b₀ := (L : ℝ) - 1) (b₁ := 0) (c₀ := (L : ℝ) - (L : ℝ)) (c₁ := 0)
      hstrip1 hstrip2 hstrip3 (by positivity : 0 < R ^ δ * γBarB / (γBarE * Rs))
    rw [neg_zero, hneg, neg_sub, sub_self] at hG33
    rw [sub_self, hG33, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have harg : (R ^ δ * γBarB / (γBarE * Rs)) * x = R ^ δ * ((γBarB / (γBarE * Rs)) * x) := by
      ring
    rw [← mul_assoc, mul_comm (R ^ (2 + δ)), mul_assoc, harg,
      rpow_mul_meijerG_one_three_eq_setIntegral hδ hL_pos hR_pos (by positivity)]
  have hint_term : ∀ R : ℝ, 0 < R →
      IntegrableOn
        (fun x : ℝ ↦ Real.meijerG 2 0 ![] ![0, 0] x *
          ∫ t in Ioo (0 : ℝ) (R ^ δ),
            t ^ (2 / δ) *
              Real.meijerG 2 0 ![] ![(L : ℝ) - 1, 0] ((γBarB / (γBarE * Rs)) * x * t))
        (Ioi (0 : ℝ)) := by
    intro R hR_pos
    have hRδ : 0 < R ^ δ := Real.rpow_pos_of_pos hR_pos δ
    have hbase := Real.integrableOn_meijerG_zero_two_mul_meijerG_one_three
      (α := 2 / δ) (b₀ := (L : ℝ) - 1) (b₁ := 0) (c₀ := (L : ℝ) - (L : ℝ)) (c₁ := 0)
      hstrip1 hstrip2 hstrip3 one_pos (by positivity : 0 < R ^ δ * γBarB / (γBarE * Rs))
    rw [hneg, sub_self] at hbase
    refine IntegrableOn.congr_fun (hbase.const_mul (R ^ (2 + δ)))
      (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    have harg : (R ^ δ * γBarB / (γBarE * Rs)) * x = R ^ δ * ((γBarB / (γBarE * Rs)) * x) := by
      ring
    rw [one_mul, ← mul_assoc, mul_comm (R ^ (2 + δ)), mul_assoc, harg,
      rpow_mul_meijerG_one_three_eq_setIntegral hδ hL_pos hR_pos (by positivity)]
  rw [annularMeijerG33Diff, hterm R₂ hR₂, hterm R₁ hR₁,
    ← MeasureTheory.integral_sub (hint_term R₂ hR₂) (hint_term R₁ hR₁)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [← mul_sub]; congr 1
  have hint_t := integrableOn_Ioi_rpow_two_div_mul_meijerG_zero_two hδ hL_pos
    (by positivity : 0 < (γBarB / (γBarE * Rs)) * x)
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hR₁δ.le).mpr
      (hint_t.mono_set Ioo_subset_Ioi_self))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hpow_le).mpr
      (hint_t.mono_set ((Ioo_subset_Ioo_left hR₁δ.le).trans Ioo_subset_Ioi_self)))
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (hR₁δ.le.trans hpow_le),
    ← intervalIntegral.integral_of_le hR₁δ.le,
    ← intervalIntegral.integral_of_le hpow_le, eq_sub_of_add_eq' hadj]

/-- Outer integrability on $(0, \infty)$ for `annularMeijerG33Diff_top_eq_integral`. -/
private lemma integrableOn_annularMeijerG33_top {δ L γBarB γBarE R₁ R₂ S : ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE)
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hS : 0 < S) :
    IntegrableOn
      (fun x : ℝ ↦ Real.meijerG 2 0 ![] ![0, 0] x *
        ∫ t in Ioo (R₁ ^ δ) (R₂ ^ δ),
          t ^ (2 / δ) * Real.meijerG 2 0 ![] ![L - 1, 0] ((γBarB / (γBarE * S)) * x * t))
      (Ioi (0 : ℝ)) := by
  have hR₂ : 0 < R₂ := hR₁.trans hR
  have hR₁δ : 0 < R₁ ^ δ := Real.rpow_pos_of_pos hR₁ δ
  have h2δ : 0 < 2 / δ := div_pos two_pos hδ
  have hstrip1 : max (-(L - 1)) (-(0 : ℝ)) < 1 + 2 / δ := max_lt (by linarith) (by linarith)
  have hstrip2 : max (-(L - 1)) (-(0 : ℝ)) < 1 + (0 : ℝ) := max_lt (by linarith) (by norm_num)
  have hneg : -(2 / δ) = -2 / δ := (neg_div δ 2).symm
  have hbase := Real.integrableOn_meijerG_zero_two_mul_meijerG_one_three
    (α := 2 / δ) (b₀ := L - 1) (b₁ := 0) (c₀ := 0) (c₁ := 0)
    hstrip1 hstrip2 hstrip2 one_pos (by positivity : 0 < R₂ ^ δ * γBarB / (γBarE * S))
  rw [hneg] at hbase
  have hcont_prod : ContinuousOn
      (fun p : ℝ × ℝ ↦ p.2 ^ (2 / δ) *
        Real.meijerG 2 0 ![] ![L - 1, 0] ((γBarB / (γBarE * S)) * p.1 * p.2))
      ((Ioi (0 : ℝ)) ×ˢ (Ioo (R₁ ^ δ) (R₂ ^ δ))) := by
    refine (continuous_snd.continuousOn.rpow_const
      (fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (R₁ ^ δ) (R₂ ^ δ)) ↦
        Or.inl (hR₁δ.trans hp.2.1).ne')).mul ?_
    refine (Real.continuousOn_meijerG_zero_two (L - 1) 0).comp ?_
      (fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (R₁ ^ δ) (R₂ ^ δ)) ↦
        mul_pos (mul_pos (by positivity) hp.1) (hR₁δ.trans hp.2.1))
    fun_prop
  have haesm_prod := hcont_prod.aestronglyMeasurable (μ := volume.prod volume)
    (measurableSet_Ioi.prod measurableSet_Ioo)
  rw [← MeasureTheory.Measure.prod_restrict] at haesm_prod
  have hmeas_inner := haesm_prod.integral_prod_right'
  refine Integrable.mono' (hbase.const_mul (R₂ ^ (2 + δ)))
    ((Real.continuousOn_meijerG_zero_two 0 0).aestronglyMeasurable
      measurableSet_Ioi |>.mul hmeas_inner) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have hu : 0 < (γBarB / (γBarE * S)) * x := by positivity
  have hint_t := integrableOn_Ioi_rpow_two_div_mul_meijerG_zero_two hδ hL hu
  have hinner_nn : 0 ≤ ∫ t in Ioo (R₁ ^ δ) (R₂ ^ δ),
      t ^ (2 / δ) * Real.meijerG 2 0 ![] ![L - 1, 0] ((γBarB / (γBarE * S)) * x * t) :=
    setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (hR₁δ.trans ht.1).le _)
        (Real.meijerG_zero_two_pos (L - 1) 0 (mul_pos hu (hR₁δ.trans ht.1))).le
  have hG0_nn : 0 ≤ Real.meijerG 2 0 ![] ![0, 0] x := (Real.meijerG_zero_two_pos 0 0 hx).le
  rw [Real.norm_of_nonneg (mul_nonneg hG0_nn hinner_nn)]
  have hinner_le : (∫ t in Ioo (R₁ ^ δ) (R₂ ^ δ),
        t ^ (2 / δ) * Real.meijerG 2 0 ![] ![L - 1, 0] ((γBarB / (γBarE * S)) * x * t)) ≤
      R₂ ^ (2 + δ) *
        Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ]
          ((R₂ ^ δ * γBarB / (γBarE * S)) * x) := by
    have harg : (R₂ ^ δ * γBarB / (γBarE * S)) * x = R₂ ^ δ * ((γBarB / (γBarE * S)) * x) := by
      ring
    rw [harg, rpow_mul_meijerG_one_three_eq_setIntegral hδ hL hR₂ hu]
    refine setIntegral_mono_set (hint_t.mono_set Ioo_subset_Ioi_self) ?_
      (Filter.Eventually.of_forall (Ioo_subset_Ioo_left hR₁δ.le))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _)
      (Real.meijerG_zero_two_pos (L - 1) 0 (mul_pos hu ht.1)).le
  refine (mul_le_mul_of_nonneg_left hinner_le hG0_nn).trans_eq ?_
  rw [one_mul]; ring

/-- Positivity at $R_s = 1$ and monotonicity in $R_s \ge 1$ of `annularMeijerG33Diff` at $k = L$. -/
private lemma annularMeijerG33Diff_top_pos_and_mono {δ γBarB γBarE R₁ R₂ : ℝ} {L : ℕ}
    (hδ : 0 < δ) (hL : 0 < L) (hB : 0 < γBarB) (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    0 < annularMeijerG33Diff δ (L : ℝ) γBarB γBarE R₁ R₂ 1 L ∧
      ∀ {Rs : ℝ}, 1 ≤ Rs →
        annularMeijerG33Diff δ (L : ℝ) γBarB γBarE R₁ R₂ 1 L ≤
          annularMeijerG33Diff δ (L : ℝ) γBarB γBarE R₁ R₂ Rs L := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hR₁δ : 0 < R₁ ^ δ := Real.rpow_pos_of_pos hR₁ δ
  have hpow_lt : R₁ ^ δ < R₂ ^ δ := Real.rpow_lt_rpow hR₁.le hR hδ
  refine ⟨?_, fun {Rs} hRs ↦ ?_⟩
  · rw [annularMeijerG33Diff_top_eq_integral hδ hL hB hE hR₁ hR zero_lt_one]
    refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae ?_
      (integrableOn_annularMeijerG33_top hδ hL_pos hB hE hR₁ hR zero_lt_one)).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      refine mul_nonneg (Real.meijerG_zero_two_pos 0 0 hx).le
        (setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_)
      exact mul_nonneg (Real.rpow_nonneg (hR₁δ.trans ht.1).le _)
        (Real.meijerG_zero_two_pos ((L : ℝ) - 1) 0
          (mul_pos (by positivity) (hR₁δ.trans ht.1))).le
    · have hsupp : Ioi (0 : ℝ) ⊆
          Function.support (fun x : ℝ ↦ Real.meijerG 2 0 ![] ![0, 0] x *
            ∫ t in Ioo (R₁ ^ δ) (R₂ ^ δ),
              t ^ (2 / δ) * Real.meijerG 2 0 ![] ![(L : ℝ) - 1, 0]
                ((γBarB / (γBarE * 1)) * x * t)) ∩ Ioi (0 : ℝ) := by
        intro x (hx : 0 < x)
        refine ⟨?_, hx⟩
        rw [Function.mem_support]
        have hu : 0 < (γBarB / (γBarE * 1)) * x := by positivity
        have hint_t := (integrableOn_Ioi_rpow_two_div_mul_meijerG_zero_two hδ hL_pos hu).mono_set
          ((Ioo_subset_Ioo_left (b := R₂ ^ δ) hR₁δ.le).trans Ioo_subset_Ioi_self)
        have hinner_pos : 0 < ∫ t in Ioo (R₁ ^ δ) (R₂ ^ δ),
            t ^ (2 / δ) * Real.meijerG 2 0 ![] ![(L : ℝ) - 1, 0]
              ((γBarB / (γBarE * 1)) * x * t) := by
          rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae _ hint_t]
          · have hsub : Ioo (R₁ ^ δ) (R₂ ^ δ) ⊆
                Function.support (fun t : ℝ ↦ t ^ (2 / δ) *
                  Real.meijerG 2 0 ![] ![(L : ℝ) - 1, 0] ((γBarB / (γBarE * 1)) * x * t)) ∩
                  Ioo (R₁ ^ δ) (R₂ ^ δ) := fun t ht ↦
              ⟨(mul_pos (Real.rpow_pos_of_pos (hR₁δ.trans ht.1) _)
                (Real.meijerG_zero_two_pos ((L : ℝ) - 1) 0
                  (mul_pos hu (hR₁δ.trans ht.1)))).ne', ht⟩
            refine lt_of_lt_of_le ?_ (measure_mono hsub)
            rw [Real.volume_Ioo]
            exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hpow_lt)
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            exact mul_nonneg (Real.rpow_nonneg (hR₁δ.trans ht.1).le _)
              (Real.meijerG_zero_two_pos ((L : ℝ) - 1) 0 (mul_pos hu (hR₁δ.trans ht.1))).le
        exact (mul_pos (Real.meijerG_zero_two_pos 0 0 hx) hinner_pos).ne'
      refine lt_of_lt_of_le ?_ (measure_mono hsupp)
      rw [Real.volume_Ioi]
      exact ENNReal.coe_lt_top
  · have hRs_pos : 0 < Rs := zero_lt_one.trans_le hRs
    rw [annularMeijerG33Diff_top_eq_integral hδ hL hB hE hR₁ hR zero_lt_one,
      annularMeijerG33Diff_top_eq_integral hδ hL hB hE hR₁ hR hRs_pos]
    refine setIntegral_mono_on
      (integrableOn_annularMeijerG33_top hδ hL_pos hB hE hR₁ hR zero_lt_one)
      (integrableOn_annularMeijerG33_top hδ hL_pos hB hE hR₁ hR hRs_pos)
      measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.meijerG_zero_two_pos 0 0 hx).le
    have hu1 : 0 < (γBarB / (γBarE * 1)) * x := by positivity
    have huS : 0 < (γBarB / (γBarE * Rs)) * x := by positivity
    refine setIntegral_mono_on
      ((integrableOn_Ioi_rpow_two_div_mul_meijerG_zero_two hδ hL_pos hu1).mono_set
        ((Ioo_subset_Ioo_left hR₁δ.le).trans Ioo_subset_Ioi_self))
      ((integrableOn_Ioi_rpow_two_div_mul_meijerG_zero_two hδ hL_pos huS).mono_set
        ((Ioo_subset_Ioo_left hR₁δ.le).trans Ioo_subset_Ioi_self))
      measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := hR₁δ.trans ht.1
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht0.le _)
    refine Real.antitoneOn_meijerG_zero_two_zero ((L : ℝ) - 1)
      (mul_pos huS ht0) (mul_pos hu1 ht0) ?_
    have hdiv : γBarB / (γBarE * Rs) ≤ γBarB / (γBarE * 1) :=
      div_le_div_of_nonneg_left hB.le (by positivity) (by nlinarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv hx.le) ht0.le

/-- Pointwise decay bound $G_{0,2}^{2,0}(u \mid L - 1, 0) \le C u^{-1/2}$ for $1 \le L$ and
$u > 0$. -/
private lemma meijerG_zero_two_le_rpow_neg_half {L u : ℝ} (hL : 1 ≤ L) (hu : 0 < u) :
    Real.meijerG 2 0 ![] ![L - 1, 0] u ≤
      (Real.Gamma (L - 1 + 1 / 2) * Real.Gamma (1 / 2)) * u ^ (-(1 / 2 : ℝ)) := by
  have hs : max (-(L - 1)) (-(0 : ℝ)) < (1 : ℝ) / 2 := max_lt (by linarith) (by norm_num)
  have hint := Real.integrableOn_rpow_mul_meijerG_zero_two (b₀ := L - 1) (b₁ := 0) (s := 1 / 2) hs
  have hmellin := Real.integral_rpow_mul_meijerG_zero_two (b₀ := L - 1) (b₁ := 0) (s := 1 / 2) hs
  rw [zero_add] at hmellin
  have hconst_int : IntegrableOn
      (fun _ : ℝ ↦ u ^ ((1 : ℝ) / 2 - 1) * Real.meijerG 2 0 ![] ![L - 1, 0] u)
      (Ioo (0 : ℝ) u) :=
    integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.coe_ne_top)
  have hle1 :
      (∫ _ in Ioo (0 : ℝ) u, u ^ ((1 : ℝ) / 2 - 1) * Real.meijerG 2 0 ![] ![L - 1, 0] u) ≤
        ∫ y in Ioo (0 : ℝ) u, y ^ ((1 : ℝ) / 2 - 1) * Real.meijerG 2 0 ![] ![L - 1, 0] y := by
    refine setIntegral_mono_on hconst_int (hint.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo
      fun y hy ↦ mul_le_mul (Real.rpow_le_rpow_of_nonpos hy.1 hy.2.le (by norm_num))
        (Real.antitoneOn_meijerG_zero_two_zero (L - 1) hy.1 hu hy.2.le)
        (Real.meijerG_zero_two_pos (L - 1) 0 hu).le (Real.rpow_nonneg hy.1.le _)
  have hle2 :
      (∫ y in Ioo (0 : ℝ) u, y ^ ((1 : ℝ) / 2 - 1) * Real.meijerG 2 0 ![] ![L - 1, 0] y) ≤
        ∫ y in Ioi (0 : ℝ), y ^ ((1 : ℝ) / 2 - 1) * Real.meijerG 2 0 ![] ![L - 1, 0] y := by
    refine setIntegral_mono_set hint ?_ (Filter.Eventually.of_forall Ioo_subset_Ioi_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    exact mul_nonneg (Real.rpow_nonneg hy.le _) (Real.meijerG_zero_two_pos (L - 1) 0 hy).le
  have hlhs :
      (∫ _ in Ioo (0 : ℝ) u, u ^ ((1 : ℝ) / 2 - 1) * Real.meijerG 2 0 ![] ![L - 1, 0] u) =
        u ^ ((1 : ℝ) / 2) * Real.meijerG 2 0 ![] ![L - 1, 0] u := by
    rw [MeasureTheory.setIntegral_const, Measure.real_def,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hu.le, smul_eq_mul, ← mul_assoc,
      ← Real.rpow_one_add' hu.le (by norm_num)]
    congr 2; norm_num
  have hcomb := (hlhs.symm.trans_le (hle1.trans hle2)).trans_eq hmellin
  have hmul := mul_le_mul_of_nonneg_left hcomb (Real.rpow_nonneg hu.le (-(1 / 2 : ℝ)))
  rw [← mul_assoc, ← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero, one_mul, mul_comm] at hmul
  exact hmul

/-- Upper bound `|annularMeijerG33Diff ... Rs k| ≤ C_k * Rs ^ (1 / 2)` for $1 \le L$,
$0 \le k \le L$, and $1 \le R_s$, proved directly from the 1D Mellin-convolution integral. -/
private lemma exists_abs_annularMeijerG33Diff_le_rpow_half {δ L γBarB γBarE R₁ R₂ : ℝ} {k : ℕ}
    (hδ : 0 < δ) (hL : 1 ≤ L) (hk : (k : ℝ) ≤ L)
    (hB : 0 < γBarB) (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Rs : ℝ}, 1 ≤ Rs →
      |annularMeijerG33Diff δ L γBarB γBarE R₁ R₂ Rs k| ≤ C * Rs ^ ((1 : ℝ) / 2) := by
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hR₂ : 0 < R₂ := hR₁.trans hR
  have h2δ : 0 < 2 / δ := div_pos two_pos hδ
  have hstrip1 : max (-(L - 1)) (-(0 : ℝ)) < 1 + 2 / δ := max_lt (by linarith) (by linarith)
  have hstrip2 : max (-(L - 1)) (-(0 : ℝ)) < 1 + (L - (k : ℝ)) :=
    max_lt (by linarith) (by linarith)
  have hstrip3 : max (-(L - 1)) (-(0 : ℝ)) < 1 + (0 : ℝ) := max_lt (by linarith) (by norm_num)
  have hneg : -(2 / δ) = -2 / δ := (neg_div δ 2).symm
  set M₁ : ℝ := Real.Gamma (L - 1 + 1 / 2) * Real.Gamma (1 / 2)
  have hM₁_nn : 0 ≤ M₁ := mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
    (Real.Gamma_pos_of_pos (by norm_num)).le
  have hsx : max (-(L - (k : ℝ))) (-(0 : ℝ)) < (1 : ℝ) / 2 := max_lt (by linarith) (by norm_num)
  have hint_x := Real.integrableOn_rpow_mul_meijerG_zero_two (b₀ := L - (k : ℝ)) (b₁ := 0)
    (s := 1 / 2) hsx
  have hmellin_x := Real.integral_rpow_mul_meijerG_zero_two (b₀ := L - (k : ℝ)) (b₁ := 0)
    (s := 1 / 2) hsx
  rw [zero_add] at hmellin_x
  set Mx : ℝ := Real.Gamma (L - (k : ℝ) + 1 / 2) * Real.Gamma (1 / 2)
  have hMx_nn : 0 ≤ Mx := mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
    (Real.Gamma_pos_of_pos (by norm_num)).le
  have hG33_bound : ∀ {R : ℝ}, 0 < R → ∀ {Rs : ℝ}, 1 ≤ Rs →
      0 ≤ R ^ (2 + δ) *
          Real.meijerG 2 3 ![0, -2 / δ, (k : ℝ) - L] ![L - 1, 0, -1 - 2 / δ]
            (R ^ δ * γBarB / (γBarE * Rs)) ∧
      R ^ (2 + δ) *
          Real.meijerG 2 3 ![0, -2 / δ, (k : ℝ) - L] ![L - 1, 0, -1 - 2 / δ]
            (R ^ δ * γBarB / (γBarE * Rs)) ≤
        R ^ (2 + δ) * (M₁ * (2 / δ + 1 / 2)⁻¹ * (γBarE / (R ^ δ * γBarB)) ^ ((1 : ℝ) / 2) * Mx) *
          Rs ^ ((1 : ℝ) / 2) := by
    intro R hR_pos Rs hRs
    have hRs_pos : 0 < Rs := zero_lt_one.trans_le hRs
    have hRδ : 0 < R ^ δ := Real.rpow_pos_of_pos hR_pos δ
    have hz : 0 < R ^ δ * γBarB / (γBarE * Rs) := by positivity
    have hG33_pos : 0 < Real.meijerG 2 3 ![0, -2 / δ, (k : ℝ) - L] ![L - 1, 0, -1 - 2 / δ]
        (R ^ δ * γBarB / (γBarE * Rs)) := by
      have h := Real.meijerG_three_three_pos (α := 2 / δ) (b₀ := L - 1) (b₁ := 0)
        (c₀ := L - (k : ℝ)) (c₁ := 0) hstrip1 hstrip2 hstrip3 hz
      rwa [neg_zero, hneg, neg_sub] at h
    refine ⟨mul_nonneg (Real.rpow_nonneg hR_pos.le (2 + δ)) hG33_pos.le, ?_⟩
    rw [mul_assoc (R ^ (2 + δ))]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hR_pos.le (2 + δ))
    have hG33_int := Real.meijerG_three_three_eq_integral_meijerG_zero_two_mul_meijerG_one_three
      (α := 2 / δ) (b₀ := L - 1) (b₁ := 0) (c₀ := L - (k : ℝ)) (c₁ := 0)
      hstrip1 hstrip2 hstrip3 hz
    have hbase := Real.integrableOn_meijerG_zero_two_mul_meijerG_one_three
      (α := 2 / δ) (b₀ := L - 1) (b₁ := 0) (c₀ := L - (k : ℝ)) (c₁ := 0)
      hstrip1 hstrip2 hstrip3 one_pos hz
    rw [neg_zero, hneg, neg_sub] at hG33_int
    rw [hneg] at hbase
    rw [hG33_int]
    set C₁ : ℝ := M₁ * (2 / δ + 1 / 2)⁻¹ * (γBarE / (R ^ δ * γBarB)) ^ ((1 : ℝ) / 2) *
      Rs ^ ((1 : ℝ) / 2)
    have hle_x :
        (∫ x in Ioi (0 : ℝ), Real.meijerG 2 0 ![] ![L - (k : ℝ), 0] x *
            Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ]
              ((R ^ δ * γBarB / (γBarE * Rs)) * x)) ≤
          ∫ x in Ioi (0 : ℝ),
            C₁ * (x ^ ((1 : ℝ) / 2 - 1) * Real.meijerG 2 0 ![] ![L - (k : ℝ), 0] x) := by
      refine setIntegral_mono_on (by simpa only [one_mul] using hbase) (hint_x.const_mul C₁)
        measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      have hu : 0 < (R ^ δ * γBarB / (γBarE * Rs)) * x := mul_pos hz hx
      have hG21_eq := Real.meijerG_one_three_eq_integral_meijerG_zero_two (α := 2 / δ)
        (b₀ := L - 1) (b₁ := 0) hstrip1 hu
      rw [hneg] at hG21_eq
      have hint_w : IntegrableOn
          (fun w : ℝ ↦ w ^ (2 / δ) * Real.meijerG 2 0 ![] ![L - 1, 0]
            ((R ^ δ * γBarB / (γBarE * Rs)) * x * w))
          (Ioo (0 : ℝ) 1) :=
        (integrableOn_Ioi_rpow_two_div_mul_meijerG_zero_two hδ hLpos hu).mono_set
          Ioo_subset_Ioi_self
      have hw_rpow_int : IntegrableOn
          (fun w : ℝ ↦ M₁ * ((R ^ δ * γBarB / (γBarE * Rs)) * x) ^ (-(1 / 2 : ℝ)) *
            w ^ (2 / δ - 1 / 2))
          (Ioo (0 : ℝ) 1) := by
        have h := intervalIntegral.intervalIntegrable_rpow'
          (show -1 < 2 / δ - 1 / 2 by linarith) (a := 0) (b := 1)
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
        exact (h.mono_set Ioo_subset_Ioc_self).const_mul _
      have hG21_le :
          Real.meijerG 2 1 ![-2 / δ] ![L - 1, 0, -1 - 2 / δ]
              ((R ^ δ * γBarB / (γBarE * Rs)) * x) ≤
            M₁ * (2 / δ + 1 / 2)⁻¹ * ((R ^ δ * γBarB / (γBarE * Rs)) * x) ^ (-(1 / 2 : ℝ)) := by
        rw [hG21_eq]
        have hw_val :
            (∫ w in Ioo (0 : ℝ) 1,
                M₁ * ((R ^ δ * γBarB / (γBarE * Rs)) * x) ^ (-(1 / 2 : ℝ)) *
                  w ^ (2 / δ - 1 / 2)) =
              M₁ * (2 / δ + 1 / 2)⁻¹ *
                ((R ^ δ * γBarB / (γBarE * Rs)) * x) ^ (-(1 / 2 : ℝ)) := by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_Ioc_eq_integral_Ioo.symm,
            ← intervalIntegral.integral_of_le zero_le_one,
            integral_rpow (Or.inl (show -1 < 2 / δ - 1 / 2 by linarith))]
          rw [Real.one_rpow, Real.zero_rpow (by linarith), sub_zero,
            show 2 / δ - 1 / 2 + 1 = 2 / δ + 1 / 2 by ring]
          ring
        rw [← hw_val]
        refine setIntegral_mono_on hint_w hw_rpow_int measurableSet_Ioo fun w hw ↦ ?_
        have hGw := meijerG_zero_two_le_rpow_neg_half hL (mul_pos hu hw.1)
        rw [Real.mul_rpow hu.le hw.1.le] at hGw
        refine (mul_le_mul_of_nonneg_left hGw (Real.rpow_nonneg hw.1.le (2 / δ))).trans_eq ?_
        have hwp : w ^ (2 / δ) * w ^ (-(1 / 2 : ℝ)) = w ^ (2 / δ - 1 / 2) := by
          rw [← Real.rpow_add hw.1]; rfl
        calc
          w ^ (2 / δ) * (M₁ * (((R ^ δ * γBarB / (γBarE * Rs)) * x) ^ (-(1 / 2 : ℝ)) *
              w ^ (-(1 / 2 : ℝ))))
            = M₁ * ((R ^ δ * γBarB / (γBarE * Rs)) * x) ^ (-(1 / 2 : ℝ)) *
                (w ^ (2 / δ) * w ^ (-(1 / 2 : ℝ))) := by ring
          _ = M₁ * ((R ^ δ * γBarB / (γBarE * Rs)) * x) ^ (-(1 / 2 : ℝ)) *
                w ^ (2 / δ - 1 / 2) := by rw [hwp]
      have hdecomp :
          ((R ^ δ * γBarB / (γBarE * Rs)) * x) ^ (-(1 / 2 : ℝ)) =
            (γBarE / (R ^ δ * γBarB)) ^ ((1 : ℝ) / 2) * Rs ^ ((1 : ℝ) / 2) *
              x ^ ((1 : ℝ) / 2 - 1) := by
        rw [Real.mul_rpow hz.le hx.le, Real.rpow_neg hz.le, ← Real.inv_rpow hz.le, inv_div,
          Real.div_rpow (mul_nonneg hE.le hRs_pos.le) (mul_nonneg hRδ.le hB.le),
          Real.div_rpow hE.le (mul_nonneg hRδ.le hB.le),
          Real.mul_rpow hE.le hRs_pos.le, show -(1 / 2 : ℝ) = (1 : ℝ) / 2 - 1 by norm_num]
        ring
      have hstep2 := mul_le_mul_of_nonneg_left hG21_le
        (Real.meijerG_zero_two_pos (L - (k : ℝ)) 0 hx).le
      rw [hdecomp] at hstep2
      refine hstep2.trans_eq ?_
      dsimp only [C₁]; ring
    refine hle_x.trans_eq ?_
    rw [MeasureTheory.integral_const_mul, hmellin_x]
    dsimp only [C₁, Mx]; ring
  refine ⟨R₂ ^ (2 + δ) *
      (M₁ * (2 / δ + 1 / 2)⁻¹ * (γBarE / (R₂ ^ δ * γBarB)) ^ ((1 : ℝ) / 2) * Mx) +
    R₁ ^ (2 + δ) *
      (M₁ * (2 / δ + 1 / 2)⁻¹ * (γBarE / (R₁ ^ δ * γBarB)) ^ ((1 : ℝ) / 2) * Mx),
    by positivity, fun {Rs} hRs ↦ ?_⟩
  have h1 := hG33_bound hR₁ hRs
  have h2 := hG33_bound hR₂ hRs
  rw [annularMeijerG33Diff, add_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg h2.1, abs_of_nonneg h1.1]
  exact add_le_add h2.2 h1.2

/-- **Case-2 Disproof of Eq. (12)**: under all standing channel positivity
hypotheses (`ch.Positive`, `0 < γBarB`, `0 < γBarE`), there exists a target secrecy rate $R_t > 0$
(with $R_s = 2^{R_t}$ and $W = 2^{R_t} - 1$) at which the series formula `sopCoherentSeries`
disagrees with the defining secrecy outage probability integral `sopIntegral`. -/
theorem exists_sopCoherentSeries_ne_sopIntegral {ch : RISWiretapChannel} (hch : ch.Positive)
    {γBarB γBarE : ℝ} (hB : 0 < γBarB) (hE : 0 < γBarE) :
    ∃ Rt : ℝ, 0 < Rt ∧
      let Rs := secrecyRateRatio Rt
      let W := secrecyRateShift Rt
      sopCoherentSeries ch.pathLossExp (ch.numElements : ℝ) γBarB γBarE
          ch.innerRadius ch.outerRadius Rs W ≠
        sopIntegral (cdfBobCoherent (ch.numElements : ℝ) γBarB)
          (pdfEveCoherent ch.pathLossExp (ch.numElements : ℝ) γBarE
            ch.innerRadius ch.outerRadius) Rs W := by
  rcases (RISWiretapChannel.positive_iff ch).mp hch with ⟨_, _, _, _, hδ, hR₁, hR, hL_nat⟩
  set L : ℕ := ch.numElements
  set δ : ℝ := ch.pathLossExp
  set R₁ : ℝ := ch.innerRadius
  set R₂ : ℝ := ch.outerRadius
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_nat
  have hL_pos : (0 : ℝ) < (L : ℝ) := zero_lt_one.trans_le hL_ge1
  have hR₂ : 0 < R₂ := hR₁.trans hR
  have hsq : R₁ ^ 2 < R₂ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hR₁, abs_of_pos hR₂])
  have hRsub : 0 < R₂ ^ 2 - R₁ ^ 2 := sub_pos.mpr hsq
  have hΓ : 0 < Real.Gamma (L : ℝ) := Real.Gamma_pos_of_pos hL_pos
  set prefac : ℝ :=
    2 * γBarB / (δ * γBarE * Real.Gamma (L : ℝ) * Real.Gamma (L : ℝ) * (R₂ ^ 2 - R₁ ^ 2))
  have hprefac : 0 < prefac := by positivity
  obtain ⟨hΔL_pos, hΔL_mono⟩ :=
    annularMeijerG33Diff_top_pos_and_mono hδ (Nat.zero_lt_one.trans_le hL_nat) hB hE hR₁ hR
  set A : ℝ :=
    (1 / (L.factorial : ℝ)) * (1 / (8 * γBarB)) ^ L *
      annularMeijerG33Diff δ (L : ℝ) γBarB γBarE R₁ R₂ 1 L
  have hA : 0 < A := by
    have hfac : 0 < (L.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos L)
    positivity
  have hbound_k : ∀ k : ℕ, ∃ D : ℝ, 0 ≤ D ∧
      ∀ {Rs : ℝ}, 2 ≤ Rs → (k : ℝ) ≤ (L : ℝ) - 1 →
        |sopCoherentTerm δ (L : ℝ) γBarB γBarE R₁ R₂ Rs (Rs - 1) k| / Rs ≤
          D * Rs ^ ((L : ℝ) - 3 / 2) := by
    intro k
    by_cases hk_le : (k : ℝ) ≤ (L : ℝ) - 1
    · obtain ⟨C, hC_nn, hC⟩ :=
        exists_abs_annularMeijerG33Diff_le_rpow_half hδ hL_ge1 (by linarith) hB hE hR₁ hR
      have hfac : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      refine ⟨(1 / (k.factorial : ℝ)) * (1 / (4 * γBarB)) ^ k * C, by positivity,
        fun {Rs} hRs hk_bound ↦ ?_⟩
      have hRs1 : 1 ≤ Rs := by linarith
      have hRs_pos : 0 < Rs := by linarith
      have hW_nn : 0 ≤ Rs - 1 := by linarith
      rw [sopCoherentTerm_def]
      change |(1 / (k.factorial : ℝ)) * (-(Rs - 1) / (4 * γBarB)) ^ k *
          annularMeijerG33Diff δ (L : ℝ) γBarB γBarE R₁ R₂ Rs k| / Rs ≤ _
      rw [abs_mul, abs_mul, abs_pow, neg_div, abs_neg, abs_div, abs_div,
        abs_one, abs_of_pos hfac, abs_of_nonneg hW_nn,
        abs_of_pos (show 0 < 4 * γBarB by positivity)]
      have hpow_le :
          ((Rs - 1) / (4 * γBarB)) ^ k ≤ (1 / (4 * γBarB)) ^ k * Rs ^ ((L : ℝ) - 1) := by
        have h1 : ((Rs - 1) / (4 * γBarB)) ^ k ≤ (Rs / (4 * γBarB)) ^ k :=
          pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right (by linarith) (by positivity)) k
        rw [div_pow, div_pow, div_eq_mul_inv, div_eq_mul_inv, mul_comm (Rs ^ k)] at h1
        rw [div_pow, one_div, inv_pow]
        have hinv_k_nn : (0 : ℝ) ≤ ((4 * γBarB) ^ k)⁻¹ := by positivity
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ hinv_k_nn)
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hRs1 hk_bound
      have hstep := mul_le_mul hpow_le (hC hRs1) (by positivity) (by positivity)
      have hinv_nn : (0 : ℝ) ≤ 1 / (k.factorial : ℝ) := by positivity
      rw [mul_assoc (1 / (k.factorial : ℝ))]
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hstep hinv_nn) hRs_pos.le).trans_eq ?_
      have hrpow_id : Rs ^ ((L : ℝ) - 1) * Rs ^ ((1 : ℝ) / 2) / Rs = Rs ^ ((L : ℝ) - 3 / 2) := by
        rw [← Real.rpow_add hRs_pos, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hRs_pos]
        congr 1; ring
      calc
        1 / (k.factorial : ℝ) * ((1 / (4 * γBarB)) ^ k * Rs ^ ((L : ℝ) - 1) *
            (C * Rs ^ ((1 : ℝ) / 2))) / Rs
          = (1 / (k.factorial : ℝ) * (1 / (4 * γBarB)) ^ k * C) *
              (Rs ^ ((L : ℝ) - 1) * Rs ^ ((1 : ℝ) / 2) / Rs) := by ring
        _ = (1 / (k.factorial : ℝ) * (1 / (4 * γBarB)) ^ k * C) * Rs ^ ((L : ℝ) - 3 / 2) := by
            rw [hrpow_id]
    · exact ⟨0, le_rfl, fun _ hbad ↦ False.elim (hk_le hbad)⟩
  choose D hD_nn hD using hbound_k
  have hlower_L : ∀ {Rs : ℝ}, 2 ≤ Rs →
      A * Rs ^ ((L : ℝ) - 1) ≤
        |sopCoherentTerm δ (L : ℝ) γBarB γBarE R₁ R₂ Rs (Rs - 1) L| / Rs := by
    intro Rs hRs
    have hRs1 : 1 ≤ Rs := by linarith
    have hRs_pos : 0 < Rs := by linarith
    have hW_nn : 0 ≤ Rs - 1 := by linarith
    have hfac : 0 < (L.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos L)
    rw [sopCoherentTerm_def]
    change A * Rs ^ ((L : ℝ) - 1) ≤
      |(1 / (L.factorial : ℝ)) * (-(Rs - 1) / (4 * γBarB)) ^ L *
          annularMeijerG33Diff δ (L : ℝ) γBarB γBarE R₁ R₂ Rs L| / Rs
    have hΔ_ge := hΔL_mono hRs1
    have hΔ_nn : 0 ≤ annularMeijerG33Diff δ (L : ℝ) γBarB γBarE R₁ R₂ Rs L :=
      hΔL_pos.le.trans hΔ_ge
    rw [abs_mul, abs_mul, abs_pow, neg_div, abs_neg, abs_div, abs_div,
      abs_one, abs_of_pos hfac, abs_of_nonneg hW_nn,
      abs_of_pos (show 0 < 4 * γBarB by positivity), abs_of_nonneg hΔ_nn]
    have hpow_ge : (1 / (8 * γBarB)) ^ L * Rs ^ ((L : ℝ) - 1) ≤
        ((Rs - 1) / (4 * γBarB)) ^ L / Rs := by
      have h1 : ((Rs / 2) / (4 * γBarB)) ^ L ≤ ((Rs - 1) / (4 * γBarB)) ^ L :=
        pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (by linarith) (by positivity)) L
      have h2 : ((Rs / 2) / (4 * γBarB)) ^ L / Rs =
          (1 / (8 * γBarB)) ^ L * Rs ^ ((L : ℝ) - 1) := by
        have hbase_eq : (Rs / 2) / (4 * γBarB) = (1 / (8 * γBarB)) * Rs := by ring
        rw [hbase_eq, mul_pow, ← Real.rpow_natCast Rs L, div_eq_mul_inv, mul_assoc,
          ← Real.rpow_neg_one, ← Real.rpow_add hRs_pos]
        rfl
      rw [← h2]
      exact div_le_div_of_nonneg_right h1 hRs_pos.le
    calc
      A * Rs ^ ((L : ℝ) - 1)
        = (1 / (L.factorial : ℝ)) * annularMeijerG33Diff δ (L : ℝ) γBarB γBarE R₁ R₂ 1 L *
            ((1 / (8 * γBarB)) ^ L * Rs ^ ((L : ℝ) - 1)) := by dsimp only [A]; ring
      _ ≤ (1 / (L.factorial : ℝ)) * annularMeijerG33Diff δ (L : ℝ) γBarB γBarE R₁ R₂ Rs L *
            (((Rs - 1) / (4 * γBarB)) ^ L / Rs) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hΔ_ge (div_pos one_pos hfac).le)
            hpow_ge (by positivity) (by positivity)
      _ = 1 / (L.factorial : ℝ) * ((Rs - 1) / (4 * γBarB)) ^ L *
            annularMeijerG33Diff δ (L : ℝ) γBarB γBarE R₁ R₂ Rs L / Rs := by ring
  set B : ℝ := ∑ k ∈ Finset.range L, D k
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ hD_nn k
  obtain ⟨M, hM⟩ := exists_nat_gt ((B + 2 / prefac) / A)
  set Rs : ℝ := ((M : ℝ) + 2) ^ 2
  have hRs_ge4 : 4 ≤ Rs := by dsimp only [Rs]; nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hRs_ge2 : 2 ≤ Rs := by linarith
  have hRs_ge1 : 1 ≤ Rs := by linarith
  have hRs_pos : 0 < Rs := by linarith
  have hsqrt : Rs ^ ((1 : ℝ) / 2) = (M : ℝ) + 2 := by
    dsimp only [Rs]
    rw [← Real.rpow_natCast ((M : ℝ) + 2) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  set Rt : ℝ := Real.logb 2 Rs
  have hRt_pos : 0 < Rt := by
    dsimp only [Rt]
    exact Real.logb_pos (by norm_num) (by linarith)
  have hRs_eq : secrecyRateRatio Rt = Rs := by
    rw [secrecyRateRatio_def]; exact Real.rpow_logb two_pos (by norm_num) hRs_pos
  have hW_eq : secrecyRateShift Rt = Rs - 1 := by
    rw [secrecyRateShift_eq_sub_one, hRs_eq]
  refine ⟨Rt, hRt_pos, ?_⟩
  dsimp only
  rw [hRs_eq, hW_eq]
  intro heq
  have hbounds :=
    sopIntegral_coherent_bounds hδ hL_pos hB hE hR₁ hR hRs_pos (sub_nonneg.mpr hRs_ge1)
  rcases Nat.eq_or_lt_of_le hL_nat with hL1 | hL2
  · have hL_rw : L = 1 := hL1.symm
    have hL_cast : (L : ℝ) = 1 := by exact_mod_cast hL_rw
    have hseries : sopCoherentSeries δ (L : ℝ) γBarB γBarE R₁ R₂ Rs (Rs - 1) =
        1 - prefac *
          ((sopCoherentTerm δ (L : ℝ) γBarB γBarE R₁ R₂ Rs (Rs - 1) 0 +
            sopCoherentTerm δ (L : ℝ) γBarB γBarE R₁ R₂ Rs (Rs - 1) 1) / Rs) := by
      rw [sopCoherentSeries_eq_sum_range]
      dsimp only [prefac]
      simp only [hL_rw, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        div_eq_mul_inv, mul_inv]
      ring
    have ht0 : sopCoherentTerm δ (L : ℝ) γBarB γBarE R₁ R₂ Rs (Rs - 1) 0 / Rs ≤
        D 0 * Rs ^ (-(1 / 2 : ℝ)) := by
      have h0 := hD 0 hRs_ge2 (by rw [hL_cast]; norm_num)
      have hexp : (L : ℝ) - 3 / 2 = -(1 / 2 : ℝ) := by rw [hL_cast]; norm_num
      calc
        sopCoherentTerm δ (L : ℝ) γBarB γBarE R₁ R₂ Rs (Rs - 1) 0 / Rs
          ≤ |sopCoherentTerm δ (L : ℝ) γBarB γBarE R₁ R₂ Rs (Rs - 1) 0 / Rs| := le_abs_self _
        _ = |sopCoherentTerm δ (L : ℝ) γBarB γBarE R₁ R₂ Rs (Rs - 1) 0| / Rs := by
            rw [abs_div, abs_of_pos hRs_pos]
        _ ≤ D 0 * Rs ^ (-(1 / 2 : ℝ)) := by rwa [hexp] at h0
    have ht1 : sopCoherentTerm δ (L : ℝ) γBarB γBarE R₁ R₂ Rs (Rs - 1) 1 / Rs ≤ -A := by
      have h1 := hlower_L hRs_ge2
      rw [hL_rw, Nat.cast_one, sub_self, Real.rpow_zero, mul_one] at h1
      have hneg1 : sopCoherentTerm δ 1 γBarB γBarE R₁ R₂ Rs (Rs - 1) 1 ≤ 0 := by
        rw [sopCoherentTerm_def]
        change (1 / ((1 : ℕ).factorial : ℝ)) * (-(Rs - 1) / (4 * γBarB)) ^ 1 *
          annularMeijerG33Diff δ 1 γBarB γBarE R₁ R₂ Rs 1 ≤ 0
        have hΔ1_nn : 0 ≤ annularMeijerG33Diff δ 1 γBarB γBarE R₁ R₂ Rs 1 := by
          have hstep := hΔL_pos.le.trans (hΔL_mono hRs_ge1)
          rwa [hL_rw, Nat.cast_one] at hstep
        have hfac1 : (1 / ((1 : ℕ).factorial : ℝ)) = 1 := by norm_num
        rw [hfac1, one_mul, pow_one]
        exact mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) hΔ1_nn
      rw [hL_rw, Nat.cast_one]
      rw [abs_of_nonpos hneg1, neg_div] at h1
      linarith
    have hB0 : D 0 ≤ B := by dsimp only [B]; rw [hL_rw, Finset.sum_range_one]
    have hD0_lt : D 0 * Rs ^ (-(1 / 2 : ℝ)) < A := by
      rw [Real.rpow_neg hRs_pos.le, hsqrt, ← div_eq_mul_inv,
        div_lt_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) + 2)]
      have h1 : B + 2 / prefac < A * (M : ℝ) := (div_lt_iff₀' hA).mp hM
      nlinarith [div_pos two_pos hprefac]
    have hgt_one : 1 < sopCoherentSeries δ (L : ℝ) γBarB γBarE R₁ R₂ Rs (Rs - 1) := by
      rw [hseries, add_div]; nlinarith
    linarith [hbounds.2]
  · have hlow_sum :
        |(∑ k ∈ Finset.range L, sopCoherentTerm δ (L : ℝ) γBarB γBarE R₁ R₂ Rs (Rs - 1) k) / Rs| ≤
          B * Rs ^ ((L : ℝ) - 3 / 2) := by
      rw [abs_div, abs_of_pos hRs_pos]
      refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hRs_pos.le).trans ?_
      rw [Finset.sum_div]
      refine (Finset.sum_le_sum fun k hk ↦ ?_).trans_eq (Finset.sum_mul _ _ _).symm
      have hk_lt : k < L := Finset.mem_range.mp hk
      have hk_le' : (k : ℝ) ≤ (L : ℝ) - 1 := by
        have hk_int : (k : ℤ) ≤ (L : ℤ) - 1 := by omega
        exact_mod_cast hk_int
      exact hD k hRs_ge2 hk_le'
    have hL_ge2_real : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
    have hpow_ge1 : 1 ≤ Rs ^ ((L : ℝ) - 3 / 2) := Real.one_le_rpow hRs_ge1 (by linarith)
    have hdom : 2 / prefac <
        |(∑ k ∈ Finset.range (L + 1),
            sopCoherentTerm δ (L : ℝ) γBarB γBarE R₁ R₂ Rs (Rs - 1) k) / Rs| := by
      rw [Finset.sum_range_succ, add_div]
      have htri := abs_sub_abs_le_abs_sub
        (sopCoherentTerm δ (L : ℝ) γBarB γBarE R₁ R₂ Rs (Rs - 1) L / Rs)
        (-((∑ k ∈ Finset.range L, sopCoherentTerm δ (L : ℝ) γBarB γBarE R₁ R₂ Rs (Rs - 1) k) / Rs))
      rw [sub_neg_eq_add, add_comm, abs_neg, abs_div, abs_of_pos hRs_pos] at htri
      have hsplit : A * Rs ^ ((L : ℝ) - 1) - B * Rs ^ ((L : ℝ) - 3 / 2) =
          Rs ^ ((L : ℝ) - 3 / 2) * (A * Rs ^ ((1 : ℝ) / 2) - B) := by
        rw [mul_sub, mul_left_comm (Rs ^ ((L : ℝ) - 3 / 2)) A (Rs ^ ((1 : ℝ) / 2)),
          ← Real.rpow_add hRs_pos]
        have hexp : (L : ℝ) - 3 / 2 + 1 / 2 = (L : ℝ) - 1 := by ring
        rw [hexp]; ring
      have hAB : 2 / prefac < A * Rs ^ ((1 : ℝ) / 2) - B := by
        rw [hsqrt]; have h1 : B + 2 / prefac < A * (M : ℝ) := (div_lt_iff₀' hA).mp hM; linarith
      have hAB_pos : 0 < A * Rs ^ ((1 : ℝ) / 2) - B := lt_trans (div_pos two_pos hprefac) hAB
      have hprod_gt : 2 / prefac < Rs ^ ((L : ℝ) - 3 / 2) * (A * Rs ^ ((1 : ℝ) / 2) - B) :=
        lt_of_lt_of_le hAB (le_mul_of_one_le_left hAB_pos.le hpow_ge1)
      linarith [hlower_L hRs_ge2]
    have hseries_abs : 2 < |sopCoherentSeries δ (L : ℝ) γBarB γBarE R₁ R₂ Rs (Rs - 1) - 1| := by
      rw [sopCoherentSeries_eq_sum_range]
      have hrew : 1 - (2 * γBarB /
            (Rs * δ * γBarE * Real.Gamma (L : ℝ) * Real.Gamma (L : ℝ) * (R₂ ^ 2 - R₁ ^ 2))) *
          (∑ k ∈ Finset.range (L + 1),
            sopCoherentTerm δ (L : ℝ) γBarB γBarE R₁ R₂ Rs (Rs - 1) k) - 1 =
          -(prefac * ((∑ k ∈ Finset.range (L + 1),
            sopCoherentTerm δ (L : ℝ) γBarB γBarE R₁ R₂ Rs (Rs - 1) k) / Rs)) := by
        dsimp only [prefac]; simp only [div_eq_mul_inv, mul_inv]; ring
      rw [hrew, abs_neg, abs_mul, abs_of_pos hprefac]
      exact (div_lt_iff₀' hprefac).mp hdom
    rw [heq, lt_abs] at hseries_abs
    rcases hseries_abs with hlt | hgt <;> linarith [hbounds.1, hbounds.2]

/-- Concrete witness of the Eq. (12) series discrepancy on the benchmark physical channel
`sectionIVChannel` with $\bar{\gamma}_B = \bar{\gamma}_E = 1$. -/
theorem sectionIV_exists_sopCoherentSeries_ne_sopIntegral :
    ∃ Rt : ℝ, 0 < Rt ∧
      let Rs := secrecyRateRatio Rt
      let W := secrecyRateShift Rt
      sopCoherentSeries sectionIVChannel.pathLossExp (sectionIVChannel.numElements : ℝ) 1 1
          sectionIVChannel.innerRadius sectionIVChannel.outerRadius Rs W ≠
        sopIntegral (cdfBobCoherent (sectionIVChannel.numElements : ℝ) 1)
          (pdfEveCoherent sectionIVChannel.pathLossExp (sectionIVChannel.numElements : ℝ) 1
            sectionIVChannel.innerRadius sectionIVChannel.outerRadius) Rs W :=
  exists_sopCoherentSeries_ne_sopIntegral sectionIVChannel_positive zero_lt_one zero_lt_one

/-- Standing-hypothesis non-vacuity witness confirming that the benchmark channel
`sectionIVChannel` satisfies `RISWiretapChannel.Positive`. -/
theorem sectionIVChannel_positive_witness : sectionIVChannel.Positive :=
  sectionIVChannel_positive


end Papers.arxiv_2202_05979

end
