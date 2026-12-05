module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xh. Z. Krasniqi, P. Kórus, B. Szal,
   "Approximation by double second type delayed arithmetic mean of periodic functions in
   $H_{p}^{(\omega, \omega)}$ space", arXiv:2203.01989, https://arxiv.org/abs/2203.01989.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01989.ShiftApproxBounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Main Approximation Theorems, Repaired Corollaries, and Non-Vacuity Witnesses

This module completes the sound mathematical results of `arXiv:2203.01989`:

1. **Section 2 Inclusions and Regularity**: generalized Hölder space inclusions
   `memGeneralizedHolder_mono_of_ratio_bdd` and `memGeneralizedHolder_mono_of_ratio_bdd_Ioc`,
   `Lip(α, β, p) ⊆ L^p(T2)` (`inLipExp_subset_memLp`), and regularity of the general double
   delayed arithmetic mean (`seqDelayedMean_regular`).
2. **Theorem 1**: sharp norm estimate `holderModulusNorm_approxErr_le` and
   asymptotic bound `the01` for `σ_{m, 2m; n, 2n}(f) - f` in `H_p^{(v, v)}`.
3. **Repaired Corollaries 1 & 2**: isotropic smoothness versions (`0 < γ ≤ α ≤ 1`)
   `corollary1_repaired` (in `Lip(α, α, p)`) and `corollary2_repaired` (in `H_{(α, α)}`).
4. **Repaired Theorem 2 & Remark**: unweighted (`β₁ = β₂ = 0`) double even-type
   delayed arithmetic mean approximation bounds `the05_unweighted_uniform` and
   `the05_unweighted`, together with the specialization `remark_the05_eq_the01` to Theorem 1.
5. **Joint Non-Vacuity Witnesses**: explicit non-constant witnesses `the01_nonvacuous` and
   `the05_standing_hypotheses_nonvacuous`.

## Source correspondence

Corresponds to Section 2 (`main.tex:134-146`, `176-178`, `257-266`), Section 4 (,
`main.tex:623-637`, and repaired Corollaries 1 & 2, `main.tex:1859-1889`), and Section 5 unweighted
Theorem 2 and Remark (, `main.tex:1938-1959`) of `arXiv:2203.01989`.

## Formalization Notes

Stated anisotropic Corollaries 1 & 2 (`0 ≤ β < α ≤ 1`) and weighted Theorem 2 (`β₁ > 0` or
`β₂ > 0`) are refuted in `LacunaryCounterexamples.lean` / `ErrataCounterexamples.lean`; this
module formalizes the sharp repaired isotropic Corollaries 1 & 2 and unweighted Theorem 2.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2203_01989

open scoped Papers.arxiv_2203_01989

/-! ### 1. Section 2 Inclusions and Delayed Mean Regularity -/

/-- Generalized Hölder space inclusion `H_p^{(ω₁, ω₂)} ⊆ H_p^{(v₁, v₂)} ⊆ L^p(T2)` and norm
comparison under a global bounded modulus ratio. -/
theorem memGeneralizedHolder_mono_of_ratio_bdd {f : T2 → ℝ} {p : ℝ≥0∞}
    {ω₁ ω₂ v₁ v₂ : ModulusOfContinuity} {M : ℝ}
    (hM : ∀ t₁ t₂ : ℝ, t₁ ≠ 0 → t₂ ≠ 0 →
      (ω₁ |t₁| + ω₂ |t₂|) / (v₁ |t₁| + v₂ |t₂|) ≤ M)
    (hf : MemGeneralizedHolder f p ω₁ ω₂) :
    MemGeneralizedHolder f p v₁ v₂ ∧ MemLp f p haarT2 ∧
      holderModulusNorm f p v₁ v₂ ≤ max 1 M * holderModulusNorm f p ω₁ ω₂ := by
  have h := holderModulusNorm_le_of_ratio_bdd hM hf
  exact ⟨h.1, (memGeneralizedHolder_def f p ω₁ ω₂).mp hf |>.1, h.2⟩

/-- Generalized Hölder space inclusion `H_p^{(ω₁, ω₂)} ⊆ H_p^{(v₁, v₂)} ⊆ L^p(T2)` from a
bounded modulus ratio on `(0, 2π)²` (`T²` in `main.tex:103, 134–146`) for `1 ≤ p`, with the
sharp comparison constant `max 1 M`. -/
theorem memGeneralizedHolder_mono_of_ratio_bdd_Ioc {f : T2 → ℝ} {p : ℝ≥0∞}
    {ω₁ ω₂ v₁ v₂ : ModulusOfContinuity} {M : ℝ} (hp : 1 ≤ p)
    (hM : ∀ t₁ t₂ : ℝ, t₁ ∈ Ioo 0 (2 * Real.pi) → t₂ ∈ Ioo 0 (2 * Real.pi) →
      (ω₁ t₁ + ω₂ t₂) / (v₁ t₁ + v₂ t₂) ≤ M)
    (hf : MemGeneralizedHolder f p ω₁ ω₂) :
    MemGeneralizedHolder f p v₁ v₂ ∧ MemLp f p haarT2 ∧
      holderModulusNorm f p v₁ v₂ ≤
        max 1 M * holderModulusNorm f p ω₁ ω₂ := by
  have hfLp : MemLp f p haarT2 := (memGeneralizedHolder_def f p ω₁ ω₂).mp hf |>.1
  have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hM_pos : 0 < M := by
    have h1_mem : (1 : ℝ) ∈ Ioo 0 (2 * Real.pi) :=
      ⟨zero_lt_one, by linarith [Real.two_le_pi]⟩
    have hnum : 0 < ω₁ 1 + ω₂ 1 :=
      add_pos (ω₁.pos_of_pos zero_lt_one) (ω₂.pos_of_pos zero_lt_one)
    have hden : 0 < v₁ 1 + v₂ 1 :=
      add_pos (v₁.pos_of_pos zero_lt_one) (v₂.pos_of_pos zero_lt_one)
    exact lt_of_lt_of_le (div_pos hnum hden) (hM 1 1 h1_mem h1_mem)
  have hM_icc : ∀ t₁ t₂ : ℝ, t₁ ∈ Icc 0 (2 * Real.pi) → t₂ ∈ Icc 0 (2 * Real.pi) →
      ω₁ t₁ + ω₂ t₂ ≤ M * (v₁ t₁ + v₂ t₂) := by
    intro t₁ t₂ ht₁ ht₂
    let u : ℝ → ℕ → ℝ := fun t n ↦ (1 - 1 / ((n : ℝ) + 2)) * t + (1 / ((n : ℝ) + 2)) * Real.pi
    have hu_mem : ∀ {t : ℝ}, t ∈ Icc 0 (2 * Real.pi) → ∀ n : ℕ, u t n ∈ Ioo 0 (2 * Real.pi) := by
      intro t ht n
      have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hε0 : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn_pos
      have hε1 : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one hn_pos]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have h1ε : 0 < 1 - 1 / ((n : ℝ) + 2) := sub_pos.mpr hε1
      refine ⟨?_, ?_⟩
      · have hlow : 0 ≤ (1 - 1 / ((n : ℝ) + 2)) * t := mul_nonneg h1ε.le ht.1
        have hpi : 0 < (1 / ((n : ℝ) + 2)) * Real.pi := mul_pos hε0 Real.pi_pos
        dsimp only [u]; linarith
      · have h1 : (1 - 1 / ((n : ℝ) + 2)) * t ≤ (1 - 1 / ((n : ℝ) + 2)) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_left ht.2 h1ε.le
        have h2 : (1 / ((n : ℝ) + 2)) * Real.pi < (1 / ((n : ℝ) + 2)) * (2 * Real.pi) :=
          mul_lt_mul_of_pos_left (by linarith [Real.pi_pos]) hε0
        dsimp only [u]; linarith
    have hu_tendsto : ∀ t : ℝ, Tendsto (u t) atTop (𝓝 t) := by
      intro t
      have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim : (1 - (0 : ℝ)) * t + (0 : ℝ) * Real.pi = t := by ring
      simpa only [u, hlim] using
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const t).add
          (hinv.mul_const Real.pi)
    have hu_within : ∀ {t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi)),
        Tendsto (u t) atTop (𝓝[Ici 0] t) := fun {t} ht ↦
      tendsto_nhdsWithin_iff.mpr ⟨hu_tendsto t, Eventually.of_forall fun n ↦ (hu_mem ht n).1.le⟩
    have hω_lim : Tendsto (fun n : ℕ ↦ ω₁ (u t₁ n) + ω₂ (u t₂ n)) atTop
        (𝓝 (ω₁ t₁ + ω₂ t₂)) :=
      ((ω₁.continuousOn t₁ ht₁.1).tendsto.comp (hu_within ht₁)).add
        ((ω₂.continuousOn t₂ ht₂.1).tendsto.comp (hu_within ht₂))
    have hv_lim : Tendsto (fun n : ℕ ↦ M * (v₁ (u t₁ n) + v₂ (u t₂ n))) atTop
        (𝓝 (M * (v₁ t₁ + v₂ t₂))) :=
      (((v₁.continuousOn t₁ ht₁.1).tendsto.comp (hu_within ht₁)).add
        ((v₂.continuousOn t₂ ht₂.1).tendsto.comp (hu_within ht₂))).const_mul M
    have hpt : ∀ n : ℕ, ω₁ (u t₁ n) + ω₂ (u t₂ n) ≤ M * (v₁ (u t₁ n) + v₂ (u t₂ n)) := by
      intro n
      have h1 := hu_mem ht₁ n
      have h2 := hu_mem ht₂ n
      have hv_pos : 0 < v₁ (u t₁ n) + v₂ (u t₂ n) :=
        add_pos (v₁.pos_of_pos h1.1) (v₂.pos_of_pos h2.1)
      exact (div_le_iff₀ hv_pos).mp (hM (u t₁ n) (u t₂ n) h1 h2)
    exact le_of_tendsto_of_tendsto' hω_lim hv_lim hpt
  have hquot : ∀ t₁ t₂ : ℝ, t₁ ≠ 0 → t₂ ≠ 0 →
      lpNorm2D (shiftDiff2D t₁ t₂ f) p / (v₁ |t₁| + v₂ |t₂|) ≤
        M * holderModulusSeminorm f p ω₁ ω₂ := by
    intro t₁ t₂ ht₁ ht₂
    have hv_pos : 0 < v₁ |t₁| + v₂ |t₂| :=
      add_pos (v₁.pos_of_pos (abs_pos.mpr ht₁)) (v₂.pos_of_pos (abs_pos.mpr ht₂))
    let s₁ : ℝ :=
      (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (t₁ : AddCircle (2 * Real.pi))).1
    let s₂ : ℝ :=
      (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (t₂ : AddCircle (2 * Real.pi))).1
    have hs₁_mem : s₁ ∈ Ioc (-Real.pi) Real.pi := by
      simpa only [hpi] using
        (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (t₁ : AddCircle (2 * Real.pi))).2
    have hs₂_mem : s₂ ∈ Ioc (-Real.pi) Real.pi := by
      simpa only [hpi] using
        (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (t₂ : AddCircle (2 * Real.pi))).2
    have hs₁_coe : (s₁ : AddCircle (2 * Real.pi)) = (t₁ : AddCircle (2 * Real.pi)) :=
      AddCircle.coe_equivIoc
    have hs₂_coe : (s₂ : AddCircle (2 * Real.pi)) = (t₂ : AddCircle (2 * Real.pi)) :=
      AddCircle.coe_equivIoc
    have hshift_eq : shiftDiff2D t₁ t₂ f = shiftDiff2D s₁ s₂ f := by
      ext z
      simp only [shiftDiff2D_apply, mkT2_def, hs₁_coe, hs₂_coe]
    have hs₁_abs_le : |s₁| ≤ Real.pi := abs_le.mpr ⟨hs₁_mem.1.le, hs₁_mem.2⟩
    have hs₂_abs_le : |s₂| ≤ Real.pi := abs_le.mpr ⟨hs₂_mem.1.le, hs₂_mem.2⟩
    have hs₁_le_t₁ : |s₁| ≤ |t₁| := by
      by_cases ht₁_pi : |t₁| ≤ Real.pi
      · rcases (abs_le.mp ht₁_pi).1.eq_or_lt with h1 | h1
        · exact hs₁_abs_le.trans (by rw [← h1, abs_neg, abs_of_pos Real.pi_pos])
        · have hmem' : t₁ ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
            rw [hpi]; exact ⟨h1, (abs_le.mp ht₁_pi).2⟩
          have hs₁_eq : s₁ = t₁ := congrArg Subtype.val (AddCircle.equivIoc_coe_eq hmem')
          rw [hs₁_eq]
      · push Not at ht₁_pi
        exact hs₁_abs_le.trans ht₁_pi.le
    have hs₂_le_t₂ : |s₂| ≤ |t₂| := by
      by_cases ht₂_pi : |t₂| ≤ Real.pi
      · rcases (abs_le.mp ht₂_pi).1.eq_or_lt with h2 | h2
        · exact hs₂_abs_le.trans (by rw [← h2, abs_neg, abs_of_pos Real.pi_pos])
        · have hmem' : t₂ ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
            rw [hpi]; exact ⟨h2, (abs_le.mp ht₂_pi).2⟩
          have hs₂_eq : s₂ = t₂ := congrArg Subtype.val (AddCircle.equivIoc_coe_eq hmem')
          rw [hs₂_eq]
      · push Not at ht₂_pi
        exact hs₂_abs_le.trans ht₂_pi.le
    rw [div_le_iff₀ hv_pos, hshift_eq]
    have hs₁_icc : |s₁| ∈ Icc 0 (2 * Real.pi) :=
      ⟨abs_nonneg s₁, hs₁_abs_le.trans (by linarith [Real.pi_pos])⟩
    have hs₂_icc : |s₂| ∈ Icc 0 (2 * Real.pi) :=
      ⟨abs_nonneg s₂, hs₂_abs_le.trans (by linarith [Real.pi_pos])⟩
    have hratio : ω₁ |s₁| + ω₂ |s₂| ≤ M * (v₁ |s₁| + v₂ |s₂|) := hM_icc |s₁| |s₂| hs₁_icc hs₂_icc
    have hv_mono : v₁ |s₁| + v₂ |s₂| ≤ v₁ |t₁| + v₂ |t₂| :=
      add_le_add (v₁.le_of_le (abs_nonneg s₁) hs₁_le_t₁)
        (v₂.le_of_le (abs_nonneg s₂) hs₂_le_t₂)
    have hlp := lpNorm2D_shiftDiff2D_le_of_mem_all hp hf s₁ s₂
    have hA_nn := holderModulusSeminorm_nonneg f p ω₁ ω₂
    calc
      lpNorm2D (shiftDiff2D s₁ s₂ f) p ≤
          holderModulusSeminorm f p ω₁ ω₂ * (ω₁ |s₁| + ω₂ |s₂|) := hlp
      _ ≤ holderModulusSeminorm f p ω₁ ω₂ * (M * (v₁ |s₁| + v₂ |s₂|)) := by gcongr
      _ ≤ holderModulusSeminorm f p ω₁ ω₂ * (M * (v₁ |t₁| + v₂ |t₂|)) := by gcongr
      _ = M * holderModulusSeminorm f p ω₁ ω₂ * (v₁ |t₁| + v₂ |t₂|) := by ring
  have hbdd : BddAbove (holderQuotientSet f p v₁ v₂) := by
    refine ⟨M * holderModulusSeminorm f p ω₁ ω₂, ?_⟩
    intro r hr
    rw [holderQuotientSet_def] at hr
    rcases hr with ⟨t₁, t₂, ht₁, ht₂, rfl⟩
    exact hquot t₁ t₂ ht₁ ht₂
  have hmem : MemGeneralizedHolder f p v₁ v₂ :=
    (memGeneralizedHolder_def f p v₁ v₂).mpr ⟨hfLp, hbdd⟩
  have hne : (holderQuotientSet f p v₁ v₂).Nonempty := by
    refine ⟨lpNorm2D (shiftDiff2D 1 1 f) p / (v₁ |1| + v₂ |1|), ?_⟩
    rw [holderQuotientSet_def]
    exact ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩
  have hsemi : holderModulusSeminorm f p v₁ v₂ ≤
      M * holderModulusSeminorm f p ω₁ ω₂ := by
    rw [holderModulusSeminorm_def]
    refine csSup_le hne fun r hr ↦ ?_
    rw [holderQuotientSet_def] at hr
    rcases hr with ⟨t₁, t₂, ht₁, ht₂, rfl⟩
    exact hquot t₁ t₂ ht₁ ht₂
  refine ⟨hmem, hfLp, ?_⟩
  rw [holderModulusNorm_def, holderModulusNorm_def]
  have h1 : lpNorm2D f p ≤ max 1 M * lpNorm2D f p :=
    le_mul_of_one_le_left (lpNorm2D_nonneg f p) (le_max_left 1 M)
  have h2 : M * holderModulusSeminorm f p ω₁ ω₂ ≤
      max 1 M * holderModulusSeminorm f p ω₁ ω₂ :=
    mul_le_mul_of_nonneg_right (le_max_right 1 M) (holderModulusSeminorm_nonneg f p ω₁ ω₂)
  linarith

/-- Every function in `Lip(α, β, p)` belongs to `L^p(T2)`. -/
theorem inLipExp_subset_memLp {f : T2 → ℝ} {p : ℝ≥0∞} {α β : ℝ}
    (hf : InLipExp f p α β) : MemLp f p haarT2 :=
  (inLipExp_def f p α β).mp hf |>.1

private lemma tendsto_bdd_mul_zero {c t : ℕ → ℝ} {M : ℝ}
    (hc : ∀ j, |c j| ≤ M) (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun j ↦ c j * t j) atTop (𝓝 0) := by
  have hle : ∀ j, ‖c j * t j‖ ≤ M * ‖t j‖ := fun j ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hc j) (abs_nonneg (t j))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hle ?_)
  have hlim : M * ‖(0 : ℝ)‖ = 0 := by simp
  rw [← hlim]
  exact ht.norm.const_mul M

private lemma tendsto_nat_add_sub_one {a b : ℕ → ℕ}
    (hb : Tendsto b atTop atTop) : Tendsto (fun j ↦ a j + b j - 1) atTop atTop :=
  (tendsto_sub_atTop_nat 1).comp (tendsto_atTop_mono (fun j ↦ Nat.le_add_left (b j) (a j)) hb)

/-- Regularity of the general double delayed arithmetic mean `σ_{m, k; n, ℓ}`: if the double
Cesàro means `σ_{p, q}(U)` converge to `μ` and `m, k, n, ℓ → ∞` with `m / k ≤ B` and `n / ℓ ≤ B`,
then `σ_{m, k; n, ℓ}(U) → μ`. -/
theorem seqDelayedMean_regular {U : ℕ → ℕ → ℝ} {μ : ℝ}
    {m k n l : ℕ → ℕ} {B : ℝ}
    (hces : Tendsto (fun p : ℕ × ℕ ↦ seqCesaroMean U p.1 p.2) (atTop ×ˢ atTop) (𝓝 μ))
    (hk : ∀ j, 0 < k j) (hl : ∀ j, 0 < l j)
    (hm_tend : Tendsto m atTop atTop) (hk_tend : Tendsto k atTop atTop)
    (hn_tend : Tendsto n atTop atTop) (hl_tend : Tendsto l atTop atTop)
    (hmB : ∀ j, (m j : ℝ) / k j ≤ B) (hnB : ∀ j, (n j : ℝ) / l j ≤ B) :
    Tendsto (fun j ↦ seqDelayedMean U (m j) (k j) (n j) (l j)) atTop (𝓝 μ) := by
  have hB : 0 ≤ B := le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hmB 0)
  let M : ℝ := (1 + B) ^ 2
  let ξ : ℕ → ℕ → ℝ := fun a b ↦ seqCesaroMean U a b - μ
  have hξ : Tendsto (fun p : ℕ × ℕ ↦ ξ p.1 p.2) (atTop ×ˢ atTop) (𝓝 0) := by
    simpa [ξ] using hces.sub_const μ
  have hm1_tend : Tendsto (fun j ↦ m j - 1) atTop atTop := (tendsto_sub_atTop_nat 1).comp hm_tend
  have hn1_tend : Tendsto (fun j ↦ n j - 1) atTop atTop := (tendsto_sub_atTop_nat 1).comp hn_tend
  have hmk_tend : Tendsto (fun j ↦ m j + k j - 1) atTop atTop := tendsto_nat_add_sub_one hk_tend
  have hnl_tend : Tendsto (fun j ↦ n j + l j - 1) atTop atTop := tendsto_nat_add_sub_one hl_tend
  have ht₁₁ : Tendsto (fun j ↦ ξ (m j + k j - 1) (n j + l j - 1)) atTop (𝓝 0) :=
    hξ.comp (hmk_tend.prodMk hnl_tend)
  have ht₁₀ : Tendsto (fun j ↦ ξ (m j + k j - 1) (n j - 1)) atTop (𝓝 0) :=
    hξ.comp (hmk_tend.prodMk hn1_tend)
  have ht₀₁ : Tendsto (fun j ↦ ξ (m j - 1) (n j + l j - 1)) atTop (𝓝 0) :=
    hξ.comp (hm1_tend.prodMk hnl_tend)
  have ht₀₀ : Tendsto (fun j ↦ ξ (m j - 1) (n j - 1)) atTop (𝓝 0) :=
    hξ.comp (hm1_tend.prodMk hn1_tend)
  have ha₁_bdd : ∀ j, 0 ≤ (m j : ℝ) / k j ∧ (m j : ℝ) / k j ≤ B := fun j ↦
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), hmB j⟩
  have ha₂_bdd : ∀ j, 0 ≤ (n j : ℝ) / l j ∧ (n j : ℝ) / l j ≤ B := fun j ↦
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), hnB j⟩
  have hc₁₁ : ∀ j, |(1 + (m j : ℝ) / k j) * (1 + (n j : ℝ) / l j)| ≤ M := fun j ↦ by
    have h1 := ha₁_bdd j
    have h2 := ha₂_bdd j
    rw [abs_of_nonneg (by positivity)]
    have hmul : (1 + (m j : ℝ) / k j) * (1 + (n j : ℝ) / l j) ≤ (1 + B) * (1 + B) :=
      mul_le_mul (by linarith [h1.2]) (by linarith [h2.2]) (by positivity) (by positivity)
    exact hmul.trans_eq (by ring)
  have hc₁₀ : ∀ j, |(1 + (m j : ℝ) / k j) * ((n j : ℝ) / l j)| ≤ M := fun j ↦ by
    have h1 := ha₁_bdd j
    have h2 := ha₂_bdd j
    rw [abs_of_nonneg (by positivity)]
    have hmul : (1 + (m j : ℝ) / k j) * ((n j : ℝ) / l j) ≤ (1 + B) * (1 + B) :=
      mul_le_mul (by linarith [h1.2]) (by linarith [h2.2]) (by positivity) (by positivity)
    exact hmul.trans_eq (by ring)
  have hc₀₁ : ∀ j, |((m j : ℝ) / k j) * (1 + (n j : ℝ) / l j)| ≤ M := fun j ↦ by
    have h1 := ha₁_bdd j
    have h2 := ha₂_bdd j
    rw [abs_of_nonneg (by positivity)]
    have hmul : ((m j : ℝ) / k j) * (1 + (n j : ℝ) / l j) ≤ (1 + B) * (1 + B) :=
      mul_le_mul (by linarith [h1.2]) (by linarith [h2.2]) (by positivity) (by positivity)
    exact hmul.trans_eq (by ring)
  have hc₀₀ : ∀ j, |((m j : ℝ) / k j) * ((n j : ℝ) / l j)| ≤ M := fun j ↦ by
    have h1 := ha₁_bdd j
    have h2 := ha₂_bdd j
    rw [abs_of_nonneg (by positivity)]
    have hmul : ((m j : ℝ) / k j) * ((n j : ℝ) / l j) ≤ (1 + B) * (1 + B) :=
      mul_le_mul (by linarith [h1.2]) (by linarith [h2.2]) (by positivity) (by positivity)
    exact hmul.trans_eq (by ring)
  have hcomb : Tendsto (fun j ↦
      (1 + (m j : ℝ) / k j) * (1 + (n j : ℝ) / l j) * ξ (m j + k j - 1) (n j + l j - 1) -
      (1 + (m j : ℝ) / k j) * ((n j : ℝ) / l j) * ξ (m j + k j - 1) (n j - 1) -
      ((m j : ℝ) / k j) * (1 + (n j : ℝ) / l j) * ξ (m j - 1) (n j + l j - 1) +
      ((m j : ℝ) / k j) * ((n j : ℝ) / l j) * ξ (m j - 1) (n j - 1)) atTop (𝓝 0) := by
    have hp₁₁ := tendsto_bdd_mul_zero hc₁₁ ht₁₁
    have hp₁₀ := tendsto_bdd_mul_zero hc₁₀ ht₁₀
    have hp₀₁ := tendsto_bdd_mul_zero hc₀₁ ht₀₁
    have hp₀₀ := tendsto_bdd_mul_zero hc₀₀ ht₀₀
    simpa using ((hp₁₁.sub hp₁₀).sub hp₀₁).add hp₀₀
  have hev : ∀ᶠ j in atTop,
      (1 + (m j : ℝ) / k j) * (1 + (n j : ℝ) / l j) * ξ (m j + k j - 1) (n j + l j - 1) -
      (1 + (m j : ℝ) / k j) * ((n j : ℝ) / l j) * ξ (m j + k j - 1) (n j - 1) -
      ((m j : ℝ) / k j) * (1 + (n j : ℝ) / l j) * ξ (m j - 1) (n j + l j - 1) +
      ((m j : ℝ) / k j) * ((n j : ℝ) / l j) * ξ (m j - 1) (n j - 1) =
      seqDelayedMean U (m j) (k j) (n j) (l j) - μ := by
    filter_upwards [hm_tend (eventually_ge_atTop 1), hn_tend (eventually_ge_atTop 1)] with j hm1 hn1
    have hkj : 1 ≤ k j := hk j
    have hlj : 1 ≤ l j := hl j
    have hi₁ : ((m j : ℤ) + (k j : ℤ) - 1) = ((m j + k j - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have hi₂ : ((n j : ℤ) + (l j : ℤ) - 1) = ((n j + l j - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have hi₃ : ((m j : ℤ) - 1) = ((m j - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hm1, Nat.cast_one]
    have hi₄ : ((n j : ℤ) - 1) = ((n j - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
    rw [seqDelayedMean_def, hi₁, hi₂, hi₃, hi₄]
    dsimp only [ξ]
    ring
  have hsub : Tendsto (fun j ↦ seqDelayedMean U (m j) (k j) (n j) (l j) - μ) atTop (𝓝 0) :=
    hcomb.congr' hev
  simpa using hsub.add_const μ

/-! ### 2. Theorem 1 -/

/-- Explicit-constant `H_p^{(v, v)}` error estimate for the second-type double delayed arithmetic
mean `σ_{m, 2m; n, 2n}(f) - f`. -/
theorem holderModulusNorm_approxErr_le {f : T2 → ℝ} {p : ℝ≥0∞}
    {ω v : ModulusOfContinuity}
    (hmono : MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)))
    (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω ω)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    MemGeneralizedHolder (approxErr f m n) p v v ∧
    holderModulusNorm (approxErr f m n) p v v ≤
      (evenApproxConst * v Real.pi + evenShiftApproxConst) *
        holderModulusSeminorm f p ω ω *
        (ω (Real.pi / m) / v (Real.pi / m) + ω (Real.pi / n) / v (Real.pi / n)) := by
  have heq : approxErr f m n = evenApproxErr f m (2 * 1) n (2 * 1) := by
    ext z
    rw [approxErr_def, evenApproxErr_def]
  rw [heq]
  exact ⟨memGeneralizedHolder_evenApproxErr hmono hp hf hm one_pos hn one_pos,
    holderModulusNorm_evenApproxErr_le hmono hp hf hm one_pos hn one_pos⟩

/-- Theorem 1: If `ω / v` is non-decreasing and `f ∈ H_p^{(ω, ω)}` (`p ≥ 1`),
then `‖σ_{m, 2m; n, 2n}(f) - f‖_p^{(v, v)} = O(ω(π/m)/v(π/m) + ω(π/n)/v(π/n))`. -/
theorem the01 {f : T2 → ℝ} {p : ℝ≥0∞} {ω v : ModulusOfContinuity}
    (hmono : MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)))
    (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω ω) :
    ∃ C > 0, ∀ m n : ℕ, 0 < m → 0 < n →
      MemGeneralizedHolder (approxErr f m n) p v v ∧
      holderModulusNorm (approxErr f m n) p v v ≤
        C * (ω (Real.pi / m) / v (Real.pi / m) + ω (Real.pi / n) / v (Real.pi / n)) := by
  let C : ℝ := (evenApproxConst * v Real.pi + evenShiftApproxConst) *
    (holderModulusSeminorm f p ω ω + 1)
  have hC_pos : 0 < C := by
    have h1 := evenApproxConst_pos
    have h2 := v.pos_of_pos Real.pi_pos
    have h3 := evenShiftApproxConst_pos
    have h4 := holderModulusSeminorm_nonneg f p ω ω
    positivity
  refine ⟨C, hC_pos, fun m n hm hn ↦ ?_⟩
  obtain ⟨hmem, hbound⟩ := holderModulusNorm_approxErr_le hmono hp hf hm hn
  refine ⟨hmem, hbound.trans ?_⟩
  have hrate_nn : 0 ≤ ω (Real.pi / m) / v (Real.pi / m) + ω (Real.pi / n) / v (Real.pi / n) :=
    add_nonneg
      (div_nonneg (ω.nonneg (div_pos Real.pi_pos (Nat.cast_pos.mpr hm)).le)
        (v.nonneg (div_pos Real.pi_pos (Nat.cast_pos.mpr hm)).le))
      (div_nonneg (ω.nonneg (div_pos Real.pi_pos (Nat.cast_pos.mpr hn)).le)
        (v.nonneg (div_pos Real.pi_pos (Nat.cast_pos.mpr hn)).le))
  have hK_nn : 0 ≤ evenApproxConst * v Real.pi + evenShiftApproxConst := by
    have h1 := evenApproxConst_pos
    have h2 := v.pos_of_pos Real.pi_pos
    have h3 := evenShiftApproxConst_pos
    positivity
  have hsem : holderModulusSeminorm f p ω ω ≤ holderModulusSeminorm f p ω ω + 1 := by linarith
  dsimp only [C]
  gcongr

/-! ### 3. Repaired Corollaries 1 & 2 (Isotropic Smoothness `0 < γ ≤ α ≤ 1`) -/

private lemma monotoneOn_pow_ratio {α γ : ℝ} (hγ0 : 0 < γ) (hγα : γ ≤ α) (hα1 : α ≤ 1) :
    MonotoneOn (fun t ↦
      ModulusOfContinuity.pow α (hγ0.trans_le hγα) hα1 t /
        ModulusOfContinuity.pow γ hγ0 (hγα.trans hα1) t) (Ioc 0 (2 * Real.pi)) := by
  intro a ha b hb hab
  simp only [ModulusOfContinuity.pow_apply, ← Real.rpow_sub ha.1, ← Real.rpow_sub hb.1]
  exact Real.rpow_le_rpow ha.1.le hab (sub_nonneg.mpr hγα)

private lemma approxErr_pow_of_memGeneralizedHolder {f : T2 → ℝ} {p : ℝ≥0∞} {α γ : ℝ}
    (hγ0 : 0 < γ) (hγα : γ ≤ α) (hα1 : α ≤ 1) (hp : 1 ≤ p)
    (hf : MemGeneralizedHolder f p
      (ModulusOfContinuity.pow α (hγ0.trans_le hγα) hα1)
      (ModulusOfContinuity.pow α (hγ0.trans_le hγα) hα1)) :
    ∃ C > 0, ∀ m n : ℕ, 0 < m → 0 < n →
      MemGeneralizedHolder (approxErr f m n) p
        (ModulusOfContinuity.pow γ hγ0 (hγα.trans hα1))
        (ModulusOfContinuity.pow γ hγ0 (hγα.trans hα1)) ∧
      holderModulusNorm (approxErr f m n) p
        (ModulusOfContinuity.pow γ hγ0 (hγα.trans hα1))
        (ModulusOfContinuity.pow γ hγ0 (hγα.trans hα1)) ≤
        C * ((m : ℝ) ^ (-(α - γ)) + (n : ℝ) ^ (-(α - γ))) := by
  let ω := ModulusOfContinuity.pow α (hγ0.trans_le hγα) hα1
  let v := ModulusOfContinuity.pow γ hγ0 (hγα.trans hα1)
  obtain ⟨C₀, hC₀_pos, hbound⟩ := the01 (monotoneOn_pow_ratio hγ0 hγα hα1) hp hf
  refine ⟨C₀ * Real.pi ^ (α - γ), mul_pos hC₀_pos (Real.rpow_pos_of_pos Real.pi_pos _), ?_⟩
  intro m n hm hn
  obtain ⟨hmem, hle⟩ := hbound m n hm hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi_m : 0 < Real.pi / m := div_pos Real.pi_pos hm_pos
  have hpi_n : 0 < Real.pi / n := div_pos Real.pi_pos hn_pos
  have hr_m : ω (Real.pi / m) / v (Real.pi / m) =
      Real.pi ^ (α - γ) * (m : ℝ) ^ (-(α - γ)) := by
    simp only [ω, v, ModulusOfContinuity.pow_apply, ← Real.rpow_sub hpi_m]
    rw [Real.div_rpow Real.pi_pos.le hm_pos.le, Real.rpow_neg hm_pos.le, div_eq_mul_inv]
  have hr_n : ω (Real.pi / n) / v (Real.pi / n) =
      Real.pi ^ (α - γ) * (n : ℝ) ^ (-(α - γ)) := by
    simp only [ω, v, ModulusOfContinuity.pow_apply, ← Real.rpow_sub hpi_n]
    rw [Real.div_rpow Real.pi_pos.le hn_pos.le, Real.rpow_neg hn_pos.le, div_eq_mul_inv]
  refine ⟨hmem, hle.trans_eq ?_⟩
  rw [hr_m, hr_n]
  ring

/-- Repaired Corollary 1 (isotropic `Lip(α, α, p)`, `0 < γ ≤ α ≤ 1`):
if `f ∈ Lip(α, α, p)` (`1 ≤ p`), then `‖σ_{m, 2m; n, 2n}(f) - f‖_p^{(t^γ, t^γ)} =
O(m^{-(α - γ)} + n^{-(α - γ)})`. -/
theorem corollary1_repaired {f : T2 → ℝ} {p : ℝ≥0∞} {α γ : ℝ}
    (hγ0 : 0 < γ) (hγα : γ ≤ α) (hα1 : α ≤ 1)
    (hp : 1 ≤ p) (hf : InLipExp f p α α) :
    ∃ C > 0, ∀ m n : ℕ, 0 < m → 0 < n →
      MemGeneralizedHolder (approxErr f m n) p
        (ModulusOfContinuity.pow γ hγ0 (hγα.trans hα1))
        (ModulusOfContinuity.pow γ hγ0 (hγα.trans hα1)) ∧
      holderModulusNorm (approxErr f m n) p
        (ModulusOfContinuity.pow γ hγ0 (hγα.trans hα1))
        (ModulusOfContinuity.pow γ hγ0 (hγα.trans hα1)) ≤
        C * ((m : ℝ) ^ (-(α - γ)) + (n : ℝ) ^ (-(α - γ))) := by
  have hα0 : 0 < α := hγ0.trans_le hγα
  rw [inLipExp_def] at hf
  rcases hf with ⟨hfLp, K, hK, hbound⟩
  have hfMem : MemGeneralizedHolder f p
      (ModulusOfContinuity.pow α hα0 hα1)
      (ModulusOfContinuity.pow α hα0 hα1) := by
    rw [memGeneralizedHolder_iff_exists_bound]
    refine ⟨hfLp, K, hK.le, fun t₁ t₂ _ _ ↦ ?_⟩
    simpa only [ModulusOfContinuity.pow_apply] using hbound t₁ t₂
  exact approxErr_pow_of_memGeneralizedHolder hγ0 hγα hα1 hp hfMem

/-- Repaired Corollary 2 (isotropic Hölder class `H_{(α, α)}`, `0 < γ ≤ α ≤ 1`):
if `f ∈ H_{(α, α)}`, then `σ_{m, 2m; n, 2n}(f) - f ∈ H_{(γ, γ)}` and
`‖σ_{m, 2m; n, 2n}(f) - f‖_{γ, γ} = O(m^{-(α - γ)} + n^{-(α - γ)})`. -/
theorem corollary2_repaired {f : T2 → ℝ} {α γ : ℝ}
    (hγ0 : 0 < γ) (hγα : γ ≤ α) (hα1 : α ≤ 1)
    (hf : InHolderClass f α α) :
    ∃ C > 0, ∀ m n : ℕ, 0 < m → 0 < n →
      InHolderClass (approxErr f m n) γ γ ∧
      holderClassNorm (approxErr f m n) γ γ ≤
        C * ((m : ℝ) ^ (-(α - γ)) + (n : ℝ) ^ (-(α - γ))) := by
  have hα0 : 0 < α := hγ0.trans_le hγα
  have hf_cont : Continuous f := (inHolderClass_def f α α).mp hf |>.1
  have hfMem : MemGeneralizedHolder f ⊤
      (ModulusOfContinuity.pow α hα0 hα1)
      (ModulusOfContinuity.pow α hα0 hα1) :=
    (inHolderClass_iff_memGeneralizedHolder_top hα0 hα1 hα0 hα1 hf_cont).mp hf
  obtain ⟨C, hC_pos, hbound⟩ := approxErr_pow_of_memGeneralizedHolder hγ0 hγα hα1 le_top hfMem
  refine ⟨C, hC_pos, fun m n hm hn ↦ ?_⟩
  obtain ⟨hmem, hle⟩ := hbound m n hm hn
  have herr_cont : Continuous (approxErr f m n) := continuous_approxErr hf_cont m n
  refine ⟨(inHolderClass_iff_memGeneralizedHolder_top hγ0 (hγα.trans hα1) hγ0 (hγα.trans hα1)
    herr_cont).mpr hmem, ?_⟩
  rwa [holderClassNorm_eq_holderModulusNorm_top hγ0 (hγα.trans hα1) hγ0 (hγα.trans hα1) herr_cont]

/-! ### 4. Repaired Theorem 2 (, Unweighted `β₁ = β₂ = 0`) and Remark -/

private lemma memWeightedGeneralizedHolder_zero_zero_iff {g : T2 → ℝ} {p : ℝ≥0∞}
    {ω₁ ω₂ : ModulusOfContinuity} (hp : 1 ≤ p) :
    MemWeightedGeneralizedHolder g p ω₁ ω₂ 0 0 ↔ MemGeneralizedHolder g p ω₁ ω₂ := by
  rw [memWeightedGeneralizedHolder_def, memGeneralizedHolder_def]
  have hw_id : (fun z ↦ weight2D 0 0 z * g z) = g := by
    ext z
    simp [weight2D_zero_zero]
  have hq_eq : weightedHolderQuotientSet g p ω₁ ω₂ 0 0 = holderQuotientSet g p ω₁ ω₂ := by
    ext r
    simp [weightedHolderQuotientSet_def, holderQuotientSet_def]
  rw [hw_id, hq_eq]
  exact ⟨fun ⟨_, hLp, hbdd⟩ ↦ ⟨hLp, hbdd⟩, fun ⟨hLp, hbdd⟩ ↦ ⟨hLp.integrable hp, hLp, hbdd⟩⟩

/-- Uniform unweighted (`β₁ = β₂ = 0`) Theorem 2: for `f ∈ H_{p; 0, 0}^{(ω, ω)}`
(`p ≥ 1`) with `ω / v` non-decreasing, the `H_{p; 0, 0}^{(v, v)}` error of the even-type
delayed mean `σ_{m, rm; n, qn}(f)` is `O(ω(π/m)/v(π/m) + ω(π/n)/v(π/n))` uniformly over all
positive even integers `r, q ∈ {2, 4, 6, ...}`. -/
theorem the05_unweighted_uniform {f : T2 → ℝ} {p : ℝ≥0∞} {ω v : ModulusOfContinuity}
    (hmono : MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)))
    (hp : 1 ≤ p) (hf : MemWeightedGeneralizedHolder f p ω ω 0 0) :
    ∃ C > 0, ∀ r q m n : ℕ, 0 < r → Even r → 0 < q → Even q → 0 < m → 0 < n →
      MemWeightedGeneralizedHolder (evenApproxErr f m r n q) p v v 0 0 ∧
      weightedHolderNorm (evenApproxErr f m r n q) p v v 0 0 ≤
        C * (ω (Real.pi / m) / v (Real.pi / m) + ω (Real.pi / n) / v (Real.pi / n)) := by
  have hf' : MemGeneralizedHolder f p ω ω :=
    (memWeightedGeneralizedHolder_zero_zero_iff hp).mp hf
  let C : ℝ := (evenApproxConst * v Real.pi + evenShiftApproxConst) *
    (holderModulusSeminorm f p ω ω + 1)
  have hC_pos : 0 < C := by
    have h1 := evenApproxConst_pos
    have h2 := v.pos_of_pos Real.pi_pos
    have h3 := evenShiftApproxConst_pos
    have h4 := holderModulusSeminorm_nonneg f p ω ω
    positivity
  refine ⟨C, hC_pos, fun r q m n hr_pos hr_even hq_pos hq_even hm hn ↦ ?_⟩
  rcases hr_even with ⟨a, rfl⟩
  rcases hq_even with ⟨b, rfl⟩
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have ha2 : a + a = 2 * a := by omega
  have hb2 : b + b = 2 * b := by omega
  rw [ha2, hb2]
  have hmem := memGeneralizedHolder_evenApproxErr hmono hp hf' hm ha hn hb
  have hle := holderModulusNorm_evenApproxErr_le hmono hp hf' hm ha hn hb
  refine ⟨(memWeightedGeneralizedHolder_zero_zero_iff hp).mpr hmem, ?_⟩
  rw [weightedHolderNorm_zero_zero]
  refine hle.trans ?_
  have hrate_nn : 0 ≤ ω (Real.pi / m) / v (Real.pi / m) + ω (Real.pi / n) / v (Real.pi / n) :=
    add_nonneg
      (div_nonneg (ω.nonneg (div_pos Real.pi_pos (Nat.cast_pos.mpr hm)).le)
        (v.nonneg (div_pos Real.pi_pos (Nat.cast_pos.mpr hm)).le))
      (div_nonneg (ω.nonneg (div_pos Real.pi_pos (Nat.cast_pos.mpr hn)).le)
        (v.nonneg (div_pos Real.pi_pos (Nat.cast_pos.mpr hn)).le))
  have hK_nn : 0 ≤ evenApproxConst * v Real.pi + evenShiftApproxConst := by
    have h1 := evenApproxConst_pos
    have h2 := v.pos_of_pos Real.pi_pos
    have h3 := evenShiftApproxConst_pos
    positivity
  have hsem : holderModulusSeminorm f p ω ω ≤ holderModulusSeminorm f p ω ω + 1 := by linarith
  dsimp only [C]
  gcongr

/-- Unweighted (`β₁ = β₂ = 0`) Theorem 2 in the paper's `O(r · ω/v + q · ω/v)`
form for positive even integers `r, q ∈ {2, 4, 6, ...}`. -/
theorem the05_unweighted {f : T2 → ℝ} {p : ℝ≥0∞} {ω v : ModulusOfContinuity}
    (hmono : MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)))
    (hp : 1 ≤ p) (hf : MemWeightedGeneralizedHolder f p ω ω 0 0)
    {r q : ℕ} (hr_pos : 0 < r) (hr_even : Even r) (hq_pos : 0 < q) (hq_even : Even q) :
    ∃ C > 0, ∀ m n : ℕ, 0 < m → 0 < n →
      MemWeightedGeneralizedHolder (evenApproxErr f m r n q) p v v 0 0 ∧
      weightedHolderNorm (evenApproxErr f m r n q) p v v 0 0 ≤
        C * ((r : ℝ) * (ω (Real.pi / m) / v (Real.pi / m)) +
             (q : ℝ) * (ω (Real.pi / n) / v (Real.pi / n))) := by
  obtain ⟨C, hC_pos, hbound⟩ := the05_unweighted_uniform hmono hp hf
  refine ⟨C, hC_pos, fun m n hm hn ↦ ?_⟩
  obtain ⟨hmem, hle⟩ := hbound r q m n hr_pos hr_even hq_pos hq_even hm hn
  refine ⟨hmem, hle.trans ?_⟩
  have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr_pos
  have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq_pos
  have h1_nn : 0 ≤ ω (Real.pi / m) / v (Real.pi / m) :=
    div_nonneg (ω.nonneg (div_pos Real.pi_pos (Nat.cast_pos.mpr hm)).le)
      (v.nonneg (div_pos Real.pi_pos (Nat.cast_pos.mpr hm)).le)
  have h2_nn : 0 ≤ ω (Real.pi / n) / v (Real.pi / n) :=
    div_nonneg (ω.nonneg (div_pos Real.pi_pos (Nat.cast_pos.mpr hn)).le)
      (v.nonneg (div_pos Real.pi_pos (Nat.cast_pos.mpr hn)).le)
  gcongr
  · exact le_mul_of_one_le_left h1_nn hr1
  · exact le_mul_of_one_le_left h2_nn hq1

/-- Remark (`main.tex:1957-1959`): for `β₁ = 0, β₂ = 0, r = 2, q = 2`, the unweighted case of
Theorem 2 reduces identically to Theorem 1 (`the01`). -/
theorem remark_the05_eq_the01 {f : T2 → ℝ} {p : ℝ≥0∞} {ω v : ModulusOfContinuity}
    (hp : 1 ≤ p) (m n : ℕ) :
    evenApproxErr f m 2 n 2 = approxErr f m n ∧
    (MemWeightedGeneralizedHolder f p ω ω 0 0 ↔ MemGeneralizedHolder f p ω ω) ∧
    (MemWeightedGeneralizedHolder (evenApproxErr f m 2 n 2) p v v 0 0 ↔
      MemGeneralizedHolder (approxErr f m n) p v v) ∧
    weightedHolderNorm (evenApproxErr f m 2 n 2) p v v 0 0 =
      holderModulusNorm (approxErr f m n) p v v ∧
    ((2 : ℝ) * (ω (Real.pi / m) / v (Real.pi / m)) +
      (2 : ℝ) * (ω (Real.pi / n) / v (Real.pi / n)) =
      2 * (ω (Real.pi / m) / v (Real.pi / m) + ω (Real.pi / n) / v (Real.pi / n))) := by
  have herr : evenApproxErr f m 2 n 2 = approxErr f m n := by
    ext z
    rw [evenApproxErr_def, approxErr_def]
  refine ⟨herr, memWeightedGeneralizedHolder_zero_zero_iff hp, ?_, ?_, by ring⟩
  · rw [herr]
    exact memWeightedGeneralizedHolder_zero_zero_iff hp
  · rw [herr, weightedHolderNorm_zero_zero]

/-! ### 5. Joint Non-Vacuity Witnesses -/

private def cosSum (x y : ℝ) : ℝ := Real.cos x + Real.cos y

private lemma cosSum_periodic_x (x y : ℝ) : cosSum (x + 2 * Real.pi) y = cosSum x y := by
  simp only [cosSum, Real.cos_add_two_pi]

private lemma cosSum_periodic_y (x y : ℝ) : cosSum x (y + 2 * Real.pi) = cosSum x y := by
  simp only [cosSum, Real.cos_add_two_pi]

private def cosSumT2 : T2 → ℝ :=
  periodicLift2D cosSum cosSum_periodic_x cosSum_periodic_y

private lemma cosSumT2_continuous : Continuous cosSumT2 :=
  continuous_periodicLift2D (by dsimp only [cosSum]; fun_prop)
    cosSum_periodic_x cosSum_periodic_y

private lemma cosSumT2_nonconst : ∃ z₁ z₂ : T2, cosSumT2 z₁ ≠ cosSumT2 z₂ := by
  refine ⟨mkT2 0 0, mkT2 Real.pi 0, ?_⟩
  simp only [cosSumT2, periodicLift2D_mkT2, cosSum, Real.cos_zero, Real.cos_pi]
  norm_num

private lemma abs_cos_sub_cos_le_self (x t : ℝ) : |Real.cos (x + t) - Real.cos x| ≤ |t| := by
  rw [Real.cos_sub_cos]
  have h1 : (x + t + x) / 2 = x + t / 2 := by ring
  have h2 : (x + t - x) / 2 = t / 2 := by ring
  rw [h1, h2, abs_mul, abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have hsin1 : |Real.sin (x + t / 2)| ≤ 1 := Real.abs_sin_le_one _
  have hsin2 : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  have hhalf : |t / 2| = |t| / 2 := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  calc
    2 * |Real.sin (x + t / 2)| * |Real.sin (t / 2)| ≤ 2 * 1 * (|t| / 2) := by
      gcongr; linarith [hhalf]
    _ = |t| := by ring

private lemma abs_shiftDiff2D_cosSumT2_le (z : T2) (t₁ t₂ : ℝ) :
    |shiftDiff2D t₁ t₂ cosSumT2 z| ≤ |t₁| + |t₂| := by
  rcases z with ⟨x0, y0⟩
  induction x0 using QuotientAddGroup.induction_on with
  | _ x =>
    induction y0 using QuotientAddGroup.induction_on with
    | _ y =>
      have hz : ((x : AddCircle (2 * Real.pi)), (y : AddCircle (2 * Real.pi))) = mkT2 x y :=
        (mkT2_def x y).symm
      rw [hz, shiftDiff2D_apply, ← mkT2_add]
      simp only [cosSumT2, periodicLift2D_mkT2, cosSum]
      have hre : Real.cos (x + t₁) + Real.cos (y + t₂) - (Real.cos x + Real.cos y) =
          (Real.cos (x + t₁) - Real.cos x) + (Real.cos (y + t₂) - Real.cos y) := by ring
      rw [hre]
      exact (abs_add_le _ _).trans (add_le_add (abs_cos_sub_cos_le_self x t₁)
        (abs_cos_sub_cos_le_self y t₂))

private lemma lpNorm2D_le_of_forall_abs_le {g : T2 → ℝ} (hg : AEStronglyMeasurable g haarT2)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ z : T2, |g z| ≤ C) (p : ℝ≥0∞) :
    lpNorm2D g p ≤ C := by
  have h1 : eLpNorm g p haarT2 ≤ haarT2 univ ^ p.toReal⁻¹ * ENNReal.ofReal C :=
    eLpNorm_le_of_ae_bound hg (Eventually.of_forall fun z ↦ by
      simpa only [Real.norm_eq_abs] using hbound z)
  rw [measure_univ, ENNReal.one_rpow, one_mul] at h1
  rw [lpNorm2D_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq (ENNReal.toReal_ofReal hC)

private lemma memLp_cosSumT2 (p : ℝ≥0∞) : MemLp cosSumT2 p haarT2 := by
  refine MemLp.of_bound cosSumT2_continuous.aestronglyMeasurable 2
    (Eventually.of_forall fun z ↦ ?_)
  rcases z with ⟨x0, y0⟩
  induction x0 using QuotientAddGroup.induction_on with
  | _ x =>
    induction y0 using QuotientAddGroup.induction_on with
    | _ y =>
      have hz : ((x : AddCircle (2 * Real.pi)), (y : AddCircle (2 * Real.pi))) = mkT2 x y :=
        (mkT2_def x y).symm
      rw [hz, Real.norm_eq_abs]
      simp only [cosSumT2, periodicLift2D_mkT2, cosSum]
      have h1 : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
      have h2 : |Real.cos y| ≤ 1 := Real.abs_cos_le_one y
      exact (abs_add_le _ _).trans (by linarith)

private lemma continuous_absSinHalf : Continuous absSinHalf := by
  have hq := QuotientAddGroup.isOpenQuotientMap_mk (G := ℝ)
    (N := AddSubgroup.zmultiples (2 * Real.pi))
  rw [← hq.continuous_comp_iff]
  have hcomp : absSinHalf ∘ QuotientAddGroup.mk = fun t : ℝ ↦ |Real.sin (t / 2)| := by
    ext t
    exact absSinHalf_coe t
  rw [hcomp]
  fun_prop

private lemma continuous_weight2D {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) :
    Continuous (weight2D β₁ β₂) := by
  have heq : weight2D β₁ β₂ = fun z : T2 ↦ absSinHalf z.1 ^ β₁ * absSinHalf z.2 ^ β₂ := by
    ext z
    exact weight2D_def β₁ β₂ z
  rw [heq]
  exact ((continuous_absSinHalf.comp continuous_fst).rpow_const fun _ ↦ Or.inr hβ₁).mul
    ((continuous_absSinHalf.comp continuous_snd).rpow_const fun _ ↦ Or.inr hβ₂)

/-- Joint non-vacuity of Theorem 1 (`the01`): for every `1 ≤ p ≤ ∞`, the non-constant
function `(x, y) ↦ cos x + cos y` on `T2` with `ω(t) = t` and `v(t) = t^(1/2)` satisfies all
hypotheses and the conclusion of `the01`. -/
theorem the01_nonvacuous {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ (f : T2 → ℝ) (ω v : ModulusOfContinuity),
      (∃ z₁ z₂ : T2, f z₁ ≠ f z₂) ∧
      MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)) ∧
      MemGeneralizedHolder f p ω ω ∧
      ∃ C > 0, ∀ m n : ℕ, 0 < m → 0 < n →
        MemGeneralizedHolder (approxErr f m n) p v v ∧
        holderModulusNorm (approxErr f m n) p v v ≤
          C * (ω (Real.pi / m) / v (Real.pi / m) + ω (Real.pi / n) / v (Real.pi / n)) := by
  let ω := ModulusOfContinuity.pow 1 zero_lt_one le_rfl
  let v := ModulusOfContinuity.pow (1 / 2) (by norm_num) (by norm_num)
  have hmono : MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)) :=
    monotoneOn_pow_ratio (by norm_num) (by norm_num) le_rfl
  have hfMem : MemGeneralizedHolder cosSumT2 p ω ω := by
    rw [memGeneralizedHolder_iff_exists_bound]
    refine ⟨memLp_cosSumT2 p, 1, zero_le_one, fun t₁ t₂ _ _ ↦ ?_⟩
    have hcont : Continuous (shiftDiff2D t₁ t₂ cosSumT2) := by
      have heq : shiftDiff2D t₁ t₂ cosSumT2 = fun z ↦ cosSumT2 (z + mkT2 t₁ t₂) - cosSumT2 z := by
        ext z; exact shiftDiff2D_apply t₁ t₂ cosSumT2 z
      rw [heq]
      exact (cosSumT2_continuous.comp (continuous_id.add continuous_const)).sub cosSumT2_continuous
    have hle := lpNorm2D_le_of_forall_abs_le hcont.aestronglyMeasurable
      (add_nonneg (abs_nonneg t₁) (abs_nonneg t₂))
      (fun z ↦ abs_shiftDiff2D_cosSumT2_le z t₁ t₂) p
    simpa only [ω, ModulusOfContinuity.pow_apply, Real.rpow_one, one_mul] using hle
  exact ⟨cosSumT2, ω, v, cosSumT2_nonconst, hmono, hfMem, the01 hmono hp hfMem⟩

/-- Joint non-vacuity of the standing weighted Theorem 2 hypotheses with
strictly positive weights `0 < β₁`, `0 < β₂` and positive even `r, q`. -/
theorem the05_standing_hypotheses_nonvacuous :
    ∃ (f : T2 → ℝ) (p : ℝ≥0∞) (ω v : ModulusOfContinuity) (β₁ β₂ : ℝ) (r q : ℕ),
      (∃ z₁ z₂ : T2, f z₁ ≠ f z₂) ∧
      1 ≤ p ∧ 0 < β₁ ∧ 0 < β₂ ∧ 0 < r ∧ Even r ∧ 0 < q ∧ Even q ∧
      MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)) ∧
      MemWeightedGeneralizedHolder f p ω ω β₁ β₂ := by
  let ω := ModulusOfContinuity.pow 1 zero_lt_one le_rfl
  let v := ModulusOfContinuity.pow (1 / 2) (by norm_num) (by norm_num)
  have hmono : MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi)) :=
    monotoneOn_pow_ratio (by norm_num) (by norm_num) le_rfl
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hLp2 : MemLp cosSumT2 2 haarT2 := memLp_cosSumT2 2
  have hInt : Integrable cosSumT2 haarT2 := hLp2.integrable hp
  have hw_cont : Continuous (weight2D 1 1) := continuous_weight2D zero_le_one zero_le_one
  have hw_meas : AEStronglyMeasurable (fun z ↦ weight2D 1 1 z * cosSumT2 z) haarT2 :=
    (hw_cont.mul cosSumT2_continuous).aestronglyMeasurable
  have hwLp : MemLp (fun z ↦ weight2D 1 1 z * cosSumT2 z) 2 haarT2 := by
    refine MemLp.of_bound hw_meas 2 (Eventually.of_forall fun z ↦ ?_)
    have hw_nn : 0 ≤ weight2D 1 1 z := weight2D_nonneg 1 1 z
    have hw_le : weight2D 1 1 z ≤ 1 := weight2D_le_one zero_le_one zero_le_one z
    have hf_le : |cosSumT2 z| ≤ 2 := by
      rcases z with ⟨x0, y0⟩
      induction x0 using QuotientAddGroup.induction_on with
      | _ x =>
        induction y0 using QuotientAddGroup.induction_on with
        | _ y =>
          have hz : ((x : AddCircle (2 * Real.pi)), (y : AddCircle (2 * Real.pi))) =
              mkT2 x y := (mkT2_def x y).symm
          rw [hz]
          simp only [cosSumT2, periodicLift2D_mkT2, cosSum]
          exact (abs_add_le _ _).trans (by linarith [Real.abs_cos_le_one x, Real.abs_cos_le_one y])
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]
    calc
      weight2D 1 1 z * |cosSumT2 z| ≤ 1 * 2 := mul_le_mul hw_le hf_le (abs_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  have hbdd : BddAbove (weightedHolderQuotientSet cosSumT2 2 ω ω 1 1) := by
    refine ⟨1, ?_⟩
    rintro _ hr
    rw [weightedHolderQuotientSet_def] at hr
    rcases hr with ⟨t₁, t₂, ht₁, ht₂, rfl⟩
    have hden : 0 < ω |t₁| + ω |t₂| :=
      add_pos (ω.pos_of_pos (abs_pos.mpr ht₁)) (ω.pos_of_pos (abs_pos.mpr ht₂))
    rw [div_le_one hden]
    have hdiff_cont : Continuous (shiftDiff2D t₁ t₂ cosSumT2) := by
      have heq : shiftDiff2D t₁ t₂ cosSumT2 = fun z ↦ cosSumT2 (z + mkT2 t₁ t₂) - cosSumT2 z := by
        ext z; exact shiftDiff2D_apply t₁ t₂ cosSumT2 z
      rw [heq]
      exact (cosSumT2_continuous.comp (continuous_id.add continuous_const)).sub cosSumT2_continuous
    have hprod_meas : AEStronglyMeasurable
        (fun z ↦ weight2D 1 1 z * shiftDiff2D t₁ t₂ cosSumT2 z) haarT2 :=
      (hw_cont.mul hdiff_cont).aestronglyMeasurable
    rw [weightedLpNorm2D_def]
    have hle := lpNorm2D_le_of_forall_abs_le hprod_meas hden.le (fun z ↦ ?_) 2
    · exact hle
    · have hw_nn : 0 ≤ weight2D 1 1 z := weight2D_nonneg 1 1 z
      have hw_le : weight2D 1 1 z ≤ 1 := weight2D_le_one zero_le_one zero_le_one z
      have hdiff_le := abs_shiftDiff2D_cosSumT2_le z t₁ t₂
      rw [abs_mul, abs_of_nonneg hw_nn]
      calc
        weight2D 1 1 z * |shiftDiff2D t₁ t₂ cosSumT2 z| ≤ 1 * (|t₁| + |t₂|) :=
          mul_le_mul hw_le hdiff_le (abs_nonneg _) zero_le_one
        _ = ω |t₁| + ω |t₂| := by
          simp only [ω, ModulusOfContinuity.pow_apply, Real.rpow_one, one_mul]
  exact ⟨cosSumT2, 2, ω, v, 1, 1, 4, 6, cosSumT2_nonconst, hp, zero_lt_one, zero_lt_one,
    by norm_num, ⟨2, rfl⟩, by norm_num, ⟨3, rfl⟩, hmono,
    (memWeightedGeneralizedHolder_def _ _ _ _ _ _).mpr ⟨hInt, hwLp, hbdd⟩⟩

end Papers.arxiv_2203_01989
