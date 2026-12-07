module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A.C. Alvarez, J. Bruining, D. Marchesin,
   "Nonlinear wave interactions in geochemical modeling", arXiv:2207.05625 (arXiv:2207.05625v2),
   https://arxiv.org/abs/2207.05625, DOI: https://doi.org/10.1016/j.jde.2022.12.034. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05625.CompositionalFlow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv

/-!
# Characteristic Buckley–Leverett Shocks and Strict 3-Lax Entropy Inequalities

Formalization of backward Buckley–Leverett shock chord tangency, existence and uniqueness of the
post-inflection characteristic shock state $\sigma(C, R) = \lambda_s(C)$, sharpness at the
inflection boundary, unconditional strict $3$-Lax entropy inequalities along the perturbed right
state family $R^*$, compositional slice specialization, and an explicit cubic Buckley–Leverett
witness from Section 7.1.1 (`Surfacecomplexx1.tex`, lines 959–1003) of A. C. Alvarez,
J. Bruining, and D. Marchesin, *Nonlinear wave interactions in geochemical modeling*
(`arXiv:2207.05625v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_05625.shockChordResidual`,
  `Papers.arxiv_2207_05625.shockChordResidual_def`,
  `Papers.arxiv_2207_05625.shockChordResidual_self`,
  `Papers.arxiv_2207_05625.shockChordResidual_eq_zero_iff`,
  `Papers.arxiv_2207_05625.shockChordResidual_eq_zero_iff_deriv_eq_div`: Buckley–Leverett shock
  chord-tangency residual $(s - s_R) f'(s) - (f(s) - f(s_R))$ and Rankine–Hugoniot slope
  characterizations.
- `Papers.arxiv_2207_05625.existsUnique_characteristicShockPoint`,
  `Papers.arxiv_2207_05625.characteristicShockPoint`,
  `Papers.arxiv_2207_05625.characteristicShockPoint_mem`,
  `Papers.arxiv_2207_05625.characteristicShockPoint_spec`,
  `Papers.arxiv_2207_05625.characteristicShockPoint_div_eq`,
  `Papers.arxiv_2207_05625.characteristicShockPoint_unique`,
  `Papers.arxiv_2207_05625.not_exists_characteristicShockPoint_inflection`: unique
  post-inflection characteristic shock state $s_C \in (s^*, 1)$ for every $s_R \in [0, s^*)$ and
  non-existence at $s_R = s^*$.
- `Papers.arxiv_2207_05625.deriv_lt_deriv_characteristicShockPoint`,
  `Papers.arxiv_2207_05625.strictLaxThreeShock_of_lt_characteristicShockPoint`,
  `Papers.arxiv_2207_05625.IsParamSShapedFlow.existsUnique_characteristicShockPoint`,
  `Papers.arxiv_2207_05625.IsParamSShapedFlow.strictLaxThreeShock_of_lt_characteristicShockPoint`,
  `Papers.arxiv_2207_05625.characteristicShockPoint_cubicBuckleyLeverett_sixth`: strict
  characteristic slope comparison, open family of strict $3$-Lax shocks for $s \in (0, s_R)$,
  constant-composition slice lifting, and explicit cubic Buckley–Leverett witness at
  $s_R = 1 / 6$, $s_C = 2 / 3$, and $s = 1 / 12$.

## Source correspondence

- Backward Buckley–Leverett shock curve $\mathcal{H}_s(R)$ at constant composition, characteristic
  Buckley–Leverett shock condition $\sigma(C, R) = \lambda_s(C)$ / $\sigma(B, R) = \lambda_s(B)$,
  and open right-state perturbation family $R^* = (s, y_R)$ of strict $3$-Lax shocks from $C$ to
  $R^*$ (`Surfacecomplexx1.tex`, Section 7.1.1, lines 959–1003):
  `shockChordResidual`, `existsUnique_characteristicShockPoint`, `characteristicShockPoint`,
  `characteristicShockPoint_div_eq`, `deriv_lt_deriv_characteristicShockPoint`,
  `strictLaxThreeShock_of_lt_characteristicShockPoint`,
  `IsParamSShapedFlow.existsUnique_characteristicShockPoint`,
  `IsParamSShapedFlow.strictLaxThreeShock_of_lt_characteristicShockPoint`,
  `characteristicShockPoint_cubicBuckleyLeverett_sixth`.

## Formalization Notes

- In `Surfacecomplexx1.tex` line 976, $\lambda_{\Lambda_2}(C) = \sigma(C, R)$ is a subscript typo
  for the characteristic Buckley–Leverett shock tangency $\lambda_s(C) = \sigma(C, R)$ (cf. Figure
  4 caption on line 971 giving $\lambda_s(C) = 5.26 \times 10^{-5} = \sigma(C, R)$ vs.
  $\lambda_{\Lambda_2}(C) = 3.42 \times 10^{-5}$, and line 990 writing $\sigma(B, R) =
  \lambda_s(B)$ for the analogous characteristic Buckley–Leverett shock in Example 2).
-/

public noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2207_05625

/-! ### Shock Chord-Tangency Residual -/

section ShockChordResidual

/-- Buckley–Leverett shock chord-tangency residual $(s - s_R) f'(s) - (f(s) - f(s_R))$ measuring
the deviation between the saturation characteristic derivative $f'(s)$ and the Rankine–Hugoniot
chord slope $(f(s) - f(s_R)) / (s - s_R)$. -/
def shockChordResidual (f : ℝ → ℝ) (sR s : ℝ) : ℝ :=
  (s - sR) * deriv f s - (f s - f sR)

/-- Explicit formula for `shockChordResidual`. -/
theorem shockChordResidual_def (f : ℝ → ℝ) (sR s : ℝ) :
    shockChordResidual f sR s = (s - sR) * deriv f s - (f s - f sR) := by
  rfl

/-- At the base saturation $s = s_R$, `shockChordResidual` vanishes identically. -/
@[simp, grind =]
theorem shockChordResidual_self (f : ℝ → ℝ) (sR : ℝ) :
    shockChordResidual f sR sR = 0 := by
  simp [shockChordResidual_def]

/-- Vanishing of `shockChordResidual` is equivalent to the division-free chord-tangency identity
$(s - s_R) f'(s) = f(s) - f(s_R)$. -/
@[simp, grind =]
theorem shockChordResidual_eq_zero_iff (f : ℝ → ℝ) (sR s : ℝ) :
    shockChordResidual f sR s = 0 ↔ (s - sR) * deriv f s = f s - f sR := by
  rw [shockChordResidual_def, sub_eq_zero]

/-- Away from $s = s_R$, vanishing of `shockChordResidual` is equivalent to equality of the
characteristic derivative $f'(s)$ and the Rankine–Hugoniot chord slope
$(f(s) - f(s_R)) / (s - s_R)$. -/
theorem shockChordResidual_eq_zero_iff_deriv_eq_div {f : ℝ → ℝ} {sR s : ℝ} (hs : s ≠ sR) :
    shockChordResidual f sR s = 0 ↔ deriv f s = (f s - f sR) / (s - sR) := by
  rw [shockChordResidual_eq_zero_iff, mul_comm, eq_div_iff (sub_ne_zero.2 hs)]

end ShockChordResidual

/-! ### Characteristic Buckley–Leverett Shock Point and Strict 3-Lax Entropy Inequalities -/

section CharacteristicBLShock

variable {f : ℝ → ℝ} {sStar : ℝ}

private lemma hasDerivAt_shockChordResidual (hf : ConservationLaw.IsSShapedFlow f sStar)
    {sR s : ℝ} (hs : s ∈ Ioo 0 1) :
    HasDerivAt (shockChordResidual f sR) ((s - sR) * deriv (deriv f) s) s := by
  have h1 := ((hasDerivAt_id' s).sub_const sR).fun_mul (hf.differentiableAt_deriv hs).hasDerivAt
  have h2 := (hf.differentiableAt hs).hasDerivAt.sub_const (f sR)
  exact (h1.fun_sub h2).congr_deriv (by ring)

private lemma continuousOn_shockChordResidual (hf : ConservationLaw.IsSShapedFlow f sStar)
    (sR : ℝ) : ContinuousOn (shockChordResidual f sR) (Ioo 0 1) :=
  fun _ hs ↦ (hasDerivAt_shockChordResidual hf hs).continuousAt.continuousWithinAt

private lemma strictAntiOn_shockChordResidual_right (hf : ConservationLaw.IsSShapedFlow f sStar)
    {sR : ℝ} (hsR : sR ≤ sStar) : StrictAntiOn (shockChordResidual f sR) (Ico sStar 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico sStar 1)
    ((continuousOn_shockChordResidual hf sR).mono (Ico_subset_Ioo_left hf.pos)) fun s hs ↦ ?_
  rw [interior_Ico] at hs
  rw [(hasDerivAt_shockChordResidual hf ⟨hf.pos.trans hs.1, hs.2⟩).deriv]
  exact mul_neg_of_pos_of_neg (by linarith [hsR, hs.1]) (hf.deriv2_neg hs)

private lemma shockChordResidual_inflection_pos (hf : ConservationLaw.IsSShapedFlow f sStar)
    {sR : ℝ} (hsR : sR ∈ Ico 0 sStar) : 0 < shockChordResidual f sR sStar := by
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hsR.2
    (hf.continuousOn.mono (Icc_subset_Icc hsR.1 hf.lt_one.le)) fun x hx ↦
      (hf.differentiableAt ⟨hsR.1.trans_lt hx.1, hx.2.trans hf.lt_one⟩).differentiableWithinAt
  have hlt := hf.strictMonoOn_deriv ⟨hsR.1.trans_lt hc.1, hc.2.le⟩ ⟨hf.pos, le_rfl⟩ hc.2
  rw [hslope, div_lt_iff₀ (sub_pos.2 hsR.2)] at hlt
  rw [shockChordResidual_def]
  linarith

private lemma tendsto_shockChordResidual_one (hf : ConservationLaw.IsSShapedFlow f sStar)
    (sR : ℝ) : Tendsto (shockChordResidual f sR) (𝓝[<] 1) (𝓝 (f sR - 1)) := by
  have hf1 : Tendsto f (𝓝[<] 1) (𝓝 1) := by
    have hc := (hf.continuousOn 1 (right_mem_Icc.2 zero_le_one)).tendsto
    rw [hf.map_one] at hc
    exact hc.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one)
      fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩))
  have h1 : Tendsto (fun s ↦ s - sR) (𝓝[<] 1) (𝓝 (1 - sR)) :=
    ((continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
  have hlim := (h1.mul hf.tendsto_deriv_one).sub (hf1.sub (tendsto_const_nhds (x := f sR)))
  simp only [mul_zero, zero_sub, neg_sub] at hlim
  exact hlim

/-- Existence and uniqueness of the post-inflection characteristic Buckley–Leverett shock state
$s_C \in (s^*, 1)$ connecting to any pre-inflection right state $s_R \in [0, s^*)$ with matching
Rankine–Hugoniot chord and characteristic speeds $(s_C - s_R) f'(s_C) = f(s_C) - f(s_R)$. -/
theorem existsUnique_characteristicShockPoint (hf : ConservationLaw.IsSShapedFlow f sStar)
    {sR : ℝ} (hsR : sR ∈ Ico 0 sStar) :
    ∃! sC, sC ∈ Ioo sStar 1 ∧ (sC - sR) * deriv f sC = f sC - f sR := by
  have hcont := (continuousOn_shockChordResidual hf sR).mono (Ico_subset_Ioo_left hf.pos)
  have hanti := strictAntiOn_shockChordResidual_right hf hsR.2.le
  have ha : 0 < shockChordResidual f sR sStar := shockChordResidual_inflection_pos hf hsR
  have hL : f sR - 1 < 0 := by
    have hlt := hf.strictMonoOn ⟨hsR.1, (hsR.2.trans hf.lt_one).le⟩
      (right_mem_Icc.2 zero_le_one) (hsR.2.trans hf.lt_one)
    rw [hf.map_one] at hlt
    linarith
  obtain ⟨c, hc_mem, hc_neg⟩ := (eventually_and.2 ⟨Ioo_mem_nhdsLT hf.lt_one,
    (tendsto_shockChordResidual_one hf sR).eventually (gt_mem_nhds hL)⟩).exists
  obtain ⟨sC, hsC_mem, hsC0⟩ := intermediate_value_Icc' hc_mem.1.le
    (hcont.mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt hc_mem.2⟩) ⟨hc_neg.le, ha.le⟩
  have hasC : sStar < sC := lt_of_le_of_ne hsC_mem.1 fun h ↦ by subst h; linarith
  have hsCc : sC < c := lt_of_le_of_ne hsC_mem.2 fun h ↦ by subst h; linarith
  exact ⟨sC, ⟨⟨hasC, hsCc.trans hc_mem.2⟩, (shockChordResidual_eq_zero_iff f sR sC).1 hsC0⟩,
    fun y ⟨hy_mem, hy_eq⟩ ↦ hanti.injOn ⟨hy_mem.1.le, hy_mem.2⟩ ⟨hasC.le, hsCc.trans hc_mem.2⟩
      (((shockChordResidual_eq_zero_iff f sR y).2 hy_eq).trans hsC0.symm)⟩

/-- Sharpness of the pre-inflection bound $s_R < s^*$: at $s_R = s^*$, no post-inflection state
$s_C \in (s^*, 1)$ satisfies the chord-tangency identity $(s_C - s^*) f'(s_C) = f(s_C) - f(s^*)$. -/
theorem not_exists_characteristicShockPoint_inflection
    (hf : ConservationLaw.IsSShapedFlow f sStar) :
    ¬ ∃ sC ∈ Ioo sStar 1, (sC - sStar) * deriv f sC = f sC - f sStar := by
  rintro ⟨sC, hsC, heq⟩
  have hlt := strictAntiOn_shockChordResidual_right hf le_rfl
    (left_mem_Ico.2 hf.lt_one) ⟨hsC.1.le, hsC.2⟩ hsC.1
  rw [shockChordResidual_self, (shockChordResidual_eq_zero_iff f sStar sC).2 heq] at hlt
  exact lt_irrefl 0 hlt

/-- Unique post-inflection characteristic Buckley–Leverett shock state $s_C \in (s^*, 1)$
satisfying $(s_C - s_R) f'(s_C) = f(s_C) - f(s_R)$ for a pre-inflection state
$s_R \in [0, s^*)$. -/
def characteristicShockPoint (hf : ConservationLaw.IsSShapedFlow f sStar)
    {sR : ℝ} (hsR : sR ∈ Ico 0 sStar) : ℝ :=
  (existsUnique_characteristicShockPoint hf hsR).choose

/-- Explicit selection definition of `characteristicShockPoint`. -/
theorem characteristicShockPoint_def (hf : ConservationLaw.IsSShapedFlow f sStar)
    {sR : ℝ} (hsR : sR ∈ Ico 0 sStar) :
    characteristicShockPoint hf hsR =
      (existsUnique_characteristicShockPoint hf hsR).choose := by
  rfl

/-- Post-inflection open-interval membership `characteristicShockPoint hf hsR ∈ (s^*, 1)`. -/
theorem characteristicShockPoint_mem (hf : ConservationLaw.IsSShapedFlow f sStar)
    {sR : ℝ} (hsR : sR ∈ Ico 0 sStar) :
    characteristicShockPoint hf hsR ∈ Ioo sStar 1 := by
  exact (existsUnique_characteristicShockPoint hf hsR).choose_spec.1.1

/-- Open unit-interval membership `characteristicShockPoint hf hsR ∈ (0, 1)`. -/
theorem characteristicShockPoint_mem_Ioo (hf : ConservationLaw.IsSShapedFlow f sStar)
    {sR : ℝ} (hsR : sR ∈ Ico 0 sStar) :
    characteristicShockPoint hf hsR ∈ Ioo 0 1 :=
  ⟨hf.pos.trans (characteristicShockPoint_mem hf hsR).1,
    (characteristicShockPoint_mem hf hsR).2⟩

/-- Defining division-free chord-tangency identity at `characteristicShockPoint`. -/
@[simp, grind =]
theorem characteristicShockPoint_spec (hf : ConservationLaw.IsSShapedFlow f sStar)
    {sR : ℝ} (hsR : sR ∈ Ico 0 sStar) :
    (characteristicShockPoint hf hsR - sR) * deriv f (characteristicShockPoint hf hsR) =
      f (characteristicShockPoint hf hsR) - f sR := by
  exact (existsUnique_characteristicShockPoint hf hsR).choose_spec.1.2

/-- Rankine–Hugoniot chord-tangency slope identity at `characteristicShockPoint`:
$f'(s_C) = (f(s_C) - f(s_R)) / (s_C - s_R)$. -/
theorem characteristicShockPoint_div_eq (hf : ConservationLaw.IsSShapedFlow f sStar)
    {sR : ℝ} (hsR : sR ∈ Ico 0 sStar) :
    deriv f (characteristicShockPoint hf hsR) =
      (f (characteristicShockPoint hf hsR) - f sR) / (characteristicShockPoint hf hsR - sR) := by
  have hne : characteristicShockPoint hf hsR - sR ≠ 0 := by
    linarith [hsR.2, (characteristicShockPoint_mem hf hsR).1]
  rw [eq_div_iff hne, mul_comm]
  exact characteristicShockPoint_spec hf hsR

/-- Uniqueness of `characteristicShockPoint hf hsR` among post-inflection states
$s_C \in (s^*, 1)$ satisfying $(s_C - s_R) f'(s_C) = f(s_C) - f(s_R)$. -/
theorem characteristicShockPoint_unique (hf : ConservationLaw.IsSShapedFlow f sStar)
    {sR : ℝ} (hsR : sR ∈ Ico 0 sStar) {sC : ℝ} (hsC : sC ∈ Ioo sStar 1)
    (heq : (sC - sR) * deriv f sC = f sC - f sR) :
    sC = characteristicShockPoint hf hsR := by
  exact (existsUnique_characteristicShockPoint hf hsR).choose_spec.2 sC ⟨hsC, heq⟩

private lemma hasDerivAt_tangentLine (f : ℝ → ℝ) (sC x : ℝ) :
    HasDerivAt (fun t ↦ f sC + deriv f sC * (t - sC)) (deriv f sC) x := by
  have h := ((hasDerivAt_id' x).sub_const sC).const_mul (deriv f sC) |>.const_add (f sC)
  rwa [mul_one] at h

private lemma tangentResidual_neg_Ico_sStar_sC (hf : ConservationLaw.IsSShapedFlow f sStar)
    {sR : ℝ} (hsR : sR ∈ Ico 0 sStar) {s : ℝ}
    (hs : s ∈ Ico sStar (characteristicShockPoint hf hsR)) :
    f s - (f (characteristicShockPoint hf hsR) +
      deriv f (characteristicShockPoint hf hsR) * (s - characteristicShockPoint hf hsR)) < 0 := by
  set sC := characteristicShockPoint hf hsR
  have hsC_mem := characteristicShockPoint_mem hf hsR
  let h : ℝ → ℝ := fun t ↦ f t - (f sC + deriv f sC * (t - sC))
  have hmono : StrictMonoOn h (Icc sStar sC) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc sStar sC)
      (hf.continuousOn.mono (Icc_subset_Icc hf.pos.le hsC_mem.2.le) |>.sub
        (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))))
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hdt : HasDerivAt h (deriv f t - deriv f sC) t :=
      (hf.differentiableAt ⟨hf.pos.trans ht.1, ht.2.trans hsC_mem.2⟩).hasDerivAt.sub
        (hasDerivAt_tangentLine f sC t)
    rw [hdt.deriv]
    exact sub_pos.2 (hf.strictAntiOn_deriv ⟨ht.1.le, ht.2.trans hsC_mem.2⟩
      ⟨hsC_mem.1.le, hsC_mem.2⟩ ht.2)
  have hlt := hmono ⟨hs.1, hs.2.le⟩ (right_mem_Icc.2 (hs.1.trans_lt hs.2).le) hs.2
  dsimp only [h] at hlt
  linarith

/-- Strict characteristic slope inequality $f'(s_R) < f'(s_C)$ for every interior pre-inflection
state $s_R \in (0, s^*)$ and its characteristic shock partner $s_C \in (s^*, 1)$. -/
theorem deriv_lt_deriv_characteristicShockPoint (hf : ConservationLaw.IsSShapedFlow f sStar)
    {sR : ℝ} (hsR : sR ∈ Ioo 0 sStar) :
    deriv f sR < deriv f (characteristicShockPoint hf ⟨hsR.1.le, hsR.2⟩) := by
  set sC := characteristicShockPoint hf ⟨hsR.1.le, hsR.2⟩
  have hsC_mem := characteristicShockPoint_mem hf ⟨hsR.1.le, hsR.2⟩
  let h : ℝ → ℝ := fun t ↦ f t - (f sC + deriv f sC * (t - sC))
  have hcont : ContinuousOn h (Icc sR sStar) :=
    (hf.continuousOn.mono (Icc_subset_Icc hsR.1.le hf.lt_one.le)).sub
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
  have hdiff : DifferentiableOn ℝ h (Ioo sR sStar) := fun t ht ↦
    ((hf.differentiableAt ⟨hsR.1.trans ht.1, ht.2.trans hf.lt_one⟩).sub
      (differentiableAt_const _ |>.add ((differentiableAt_const _).mul
        (differentiableAt_id.sub (differentiableAt_const _))))).differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope h hsR.2 hcont hdiff
  have hs_star_neg : h sStar < 0 :=
    tangentResidual_neg_Ico_sStar_sC hf ⟨hsR.1.le, hsR.2⟩ ⟨le_rfl, hsC_mem.1⟩
  have hsR_zero : h sR = 0 := by
    have hspec := characteristicShockPoint_spec hf ⟨hsR.1.le, hsR.2⟩
    dsimp only [h]
    linarith
  have hderiv_c : deriv h c = deriv f c - deriv f sC :=
    ((hf.differentiableAt ⟨hsR.1.trans hc.1, hc.2.trans hf.lt_one⟩).hasDerivAt.sub
      (hasDerivAt_tangentLine f sC c)).deriv
  have hc_neg : deriv f c - deriv f sC < 0 := by
    rw [← hderiv_c, hslope, hsR_zero, sub_zero]
    exact div_neg_of_neg_of_pos hs_star_neg (sub_pos.2 hsR.2)
  have hc_mono := hf.strictMonoOn_deriv ⟨hsR.1, hsR.2.le⟩ ⟨hsR.1.trans hc.1, hc.2.le⟩ hc.1
  linarith

/-- Unconditional strict $3$-Lax Buckley–Leverett shock entropy inequalities below $s_R$: for
every $s_R \in [0, s^*)$ with characteristic partner $s_C$ given by
`characteristicShockPoint hf hsR` and every $s \in (0, s_R)$, both
$f'(s) < \frac{f(s_C) - f(s)}{s_C - s} < f'(s_C)$ hold simultaneously. -/
theorem strictLaxThreeShock_of_lt_characteristicShockPoint
    (hf : ConservationLaw.IsSShapedFlow f sStar) {sR : ℝ} (hsR : sR ∈ Ico 0 sStar)
    {s : ℝ} (hs : s ∈ Ioo 0 sR) :
    deriv f s < (f (characteristicShockPoint hf hsR) - f s) /
        (characteristicShockPoint hf hsR - s) ∧
      (f (characteristicShockPoint hf hsR) - f s) /
        (characteristicShockPoint hf hsR - s) <
        deriv f (characteristicShockPoint hf hsR) := by
  set sC := characteristicShockPoint hf hsR
  have hsC_mem := characteristicShockPoint_mem hf hsR
  have hssC : 0 < sC - s := by linarith [hs.2, hsR.2, hsC_mem.1]
  have hsR_gt0 : 0 < sR := hs.1.trans hs.2
  have hderiv_sR := deriv_lt_deriv_characteristicShockPoint hf ⟨hsR_gt0, hsR.2⟩
  have hderiv_s := hf.strictMonoOn_deriv ⟨hs.1, (hs.2.trans hsR.2).le⟩ ⟨hsR_gt0, hsR.2.le⟩ hs.2
  have hcont_s : ContinuousOn f (Icc s sR) :=
    hf.continuousOn.mono (Icc_subset_Icc hs.1.le (hsR.2.trans hf.lt_one).le)
  have hdiff_s : DifferentiableOn ℝ f (Ioo s sR) := fun x hx ↦
    (hf.differentiableAt
      ⟨hs.1.trans hx.1, hx.2.trans (hsR.2.trans hf.lt_one)⟩).differentiableWithinAt
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_deriv_eq_slope f hs.2 hcont_s hdiff_s
  have hlt_c₁ := hf.strictMonoOn_deriv ⟨hs.1, (hs.2.trans hsR.2).le⟩
    ⟨hs.1.trans hc₁.1, (hc₁.2.trans hsR.2).le⟩ hc₁.1
  have hsec_left : deriv f s * (sR - s) < f sR - f s := by
    rwa [hslope₁, lt_div_iff₀ (sub_pos.2 hs.2)] at hlt_c₁
  have hsec_right : deriv f s * (sC - sR) < f sC - f sR := by
    have hmul := mul_lt_mul_of_pos_right (hderiv_s.trans hderiv_sR)
      (sub_pos.2 (hsR.2.trans hsC_mem.1))
    rwa [mul_comm (deriv f sC) _, characteristicShockPoint_spec hf hsR] at hmul
  have hlow : deriv f s < (f sC - f s) / (sC - s) := by
    rw [lt_div_iff₀ hssC]
    linarith
  let h : ℝ → ℝ := fun t ↦ f t - (f sC + deriv f sC * (t - sC))
  have hcont_h : ContinuousOn h (Icc s sR) := hcont_s.sub
    (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
  have hdiff_h : DifferentiableOn ℝ h (Ioo s sR) := fun t ht ↦
    ((hf.differentiableAt ⟨hs.1.trans ht.1, ht.2.trans (hsR.2.trans hf.lt_one)⟩).sub
      (differentiableAt_const _ |>.add ((differentiableAt_const _).mul
        (differentiableAt_id.sub (differentiableAt_const _))))).differentiableWithinAt
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_deriv_eq_slope h hs.2 hcont_h hdiff_h
  have hderiv_c₂ : deriv h c₂ = deriv f c₂ - deriv f sC :=
    ((hf.differentiableAt
      ⟨hs.1.trans hc₂.1, hc₂.2.trans (hsR.2.trans hf.lt_one)⟩).hasDerivAt.sub
      (hasDerivAt_tangentLine f sC c₂)).deriv
  have hc₂_lt := hf.strictMonoOn_deriv ⟨hs.1.trans hc₂.1, (hc₂.2.trans hsR.2).le⟩
    ⟨hsR_gt0, hsR.2.le⟩ hc₂.2
  have hsR_zero : h sR = 0 := by
    have hspec := characteristicShockPoint_spec hf hsR
    dsimp only [h]
    linarith
  have hslope₂_neg : (h sR - h s) / (sR - s) < 0 := by
    rw [← hslope₂, hderiv_c₂]
    linarith
  have hs_pos : 0 < h s := by
    rw [hsR_zero, zero_sub, div_neg_iff] at hslope₂_neg
    rcases hslope₂_neg with ⟨_, hden⟩ | ⟨_, hden⟩
    · exact False.elim (hden.not_ge (sub_pos.2 hs.2).le)
    · linarith
  have hhigh : (f sC - f s) / (sC - s) < deriv f sC := by
    rw [div_lt_iff₀ hssC]
    dsimp only [h] at hs_pos
    linarith
  exact ⟨hlow, hhigh⟩

end CharacteristicBLShock

/-! ### Compositional Slice Lifting and Cubic Buckley–Leverett Witness -/

section CompositionalAndWitness

/-- Constant-composition lifting of `existsUnique_characteristicShockPoint`: for any compositional
S-shaped fractional flow `IsParamSShapedFlow f sStar`, composition $y \in \mathbb{R}^m$, and
pre-inflection saturation $s_R \in [0, s^*(y))$, there exists a unique post-inflection state
$s_C \in (s^*(y), 1)$ satisfying $(s_C - s_R) \partial_s f(s_C, y) = f(s_C, y) - f(s_R, y)$. -/
theorem IsParamSShapedFlow.existsUnique_characteristicShockPoint {m : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {sStar : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m))
    {sR : ℝ} (hsR : sR ∈ Ico 0 (sStar y)) :
    ∃! sC, sC ∈ Ioo (sStar y) 1 ∧
      (sC - sR) * deriv (fun t ↦ f t y) sC = f sC y - f sR y :=
  Papers.arxiv_2207_05625.existsUnique_characteristicShockPoint (hf.apply y) hsR

/-- Constant-composition lifting of `strictLaxThreeShock_of_lt_characteristicShockPoint` along a
fixed chemical composition $y \in \mathbb{R}^m$ for every $s \in (0, s_R)$. -/
theorem IsParamSShapedFlow.strictLaxThreeShock_of_lt_characteristicShockPoint {m : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {sStar : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsParamSShapedFlow f sStar) (y : EuclideanSpace ℝ (Fin m))
    {sR : ℝ} (hsR : sR ∈ Ico 0 (sStar y)) {s : ℝ} (hs : s ∈ Ioo 0 sR) :
    deriv (fun t ↦ f t y) s <
        (f (characteristicShockPoint (hf.apply y) hsR) y - f s y) /
          (characteristicShockPoint (hf.apply y) hsR - s) ∧
      (f (characteristicShockPoint (hf.apply y) hsR) y - f s y) /
          (characteristicShockPoint (hf.apply y) hsR - s) <
        deriv (fun t ↦ f t y) (characteristicShockPoint (hf.apply y) hsR) :=
  Papers.arxiv_2207_05625.strictLaxThreeShock_of_lt_characteristicShockPoint (hf.apply y) hsR hs

/-- Concrete analytical witness on `ConservationLaw.cubicBuckleyLeverett`: at the pre-inflection
right saturation $s_R = 1 / 6 \in [0, 1 / 2)$, the unique post-inflection characteristic shock
point is $s_C = 2 / 3 \in (1 / 2, 1)$, and at the perturbed state $s = 1 / 12 \in (0, 1 / 6)$ the
strict $3$-Lax entropy inequalities hold. -/
theorem characteristicShockPoint_cubicBuckleyLeverett_sixth :
    ∃ hsR : (1 / 6 : ℝ) ∈ Ico 0 (1 / 2),
      characteristicShockPoint ConservationLaw.isSShapedFlow_cubicBuckleyLeverett hsR = 2 / 3 ∧
        deriv ConservationLaw.cubicBuckleyLeverett (1 / 12) <
          (ConservationLaw.cubicBuckleyLeverett (2 / 3) -
              ConservationLaw.cubicBuckleyLeverett (1 / 12)) /
            (2 / 3 - 1 / 12) ∧
        (ConservationLaw.cubicBuckleyLeverett (2 / 3) -
            ConservationLaw.cubicBuckleyLeverett (1 / 12)) /
          (2 / 3 - 1 / 12) <
          deriv ConservationLaw.cubicBuckleyLeverett (2 / 3) := by
  have hsR : (1 / 6 : ℝ) ∈ Ico 0 (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hchar :
      characteristicShockPoint ConservationLaw.isSShapedFlow_cubicBuckleyLeverett hsR = 2 / 3 := by
    refine (characteristicShockPoint_unique ConservationLaw.isSShapedFlow_cubicBuckleyLeverett hsR
      ⟨by norm_num, by norm_num⟩ ?_).symm
    rw [ConservationLaw.deriv_cubicBuckleyLeverett, ConservationLaw.cubicBuckleyLeverett_def,
      ConservationLaw.cubicBuckleyLeverett_def]
    norm_num
  have h3lax := strictLaxThreeShock_of_lt_characteristicShockPoint
    ConservationLaw.isSShapedFlow_cubicBuckleyLeverett hsR
    (⟨by norm_num, by norm_num⟩ : (1 / 12 : ℝ) ∈ Ioo 0 (1 / 6))
  rw [hchar] at h3lax
  exact ⟨hsR, hchar, h3lax⟩

end CompositionalAndWitness

end Papers.arxiv_2207_05625
