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

public import Papers.arxiv_2202_10791.ModulationDensity
public import PaperLib.MeasureTheory.Function.Lp.Dual
public import TauCeti.Analysis.Convolution.Young

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Monomial

/-!
# Properties, Inclusions, Duality, and Convolution on $M^p(\mathbb{Z}^n)$

This module completes Section 3 of `arXiv:2202.10791` (`main.tex:233-257`):
1. The minimality property of $M^1(\mathbb{Z}^n)$ among shift-invariant Banach spaces of
   tempered distributions (`main.tex:233`).
2. Continuous and strict inclusions
   $\mathcal{S}(\mathbb{Z}^n) \subset M^1(\mathbb{Z}^n) \subset M^2(\mathbb{Z}^n) =
   \ell^2(\mathbb{Z}^n) \subset M^\infty(\mathbb{Z}^n) \subset \mathcal{S}'(\mathbb{Z}^n)$
   and the monotone embeddings $M^p \hookrightarrow M^q$, $M^p \hookrightarrow \ell^p$
   ($1 \le p \le 2$), and $\ell^p \hookrightarrow M^p$ ($2 \le p \le \infty$) (`main.tex:234-236`).
3. Duality $(M^p(\mathbb{Z}^n))' \simeq M^{p'}(\mathbb{Z}^n)$ for $1 \le p < \infty$
   (`main.tex:236`) and Hölder pairing bounds.
4. Proposition 3.1 (`pro6`, `eq01`, `main.tex:237-257`): Young's convolution inequality
   $\|F * G\|_{L^p(\mathbb{Z}^n \times \mathbb{T}^n)} \le
   \|F\|_{L^1(\mathbb{Z}^n \times \mathbb{T}^n)} \|G\|_{L^p(\mathbb{Z}^n \times \mathbb{T}^n)}$.

## Main declarations

* `Papers.arxiv_2202_10791.transDual`, `Papers.arxiv_2202_10791.modDual`:
  time-frequency shifts on $\mathcal{S}'(\mathbb{Z}^n)$.
* `Papers.arxiv_2202_10791.ModSpace.embed_into_shiftInvariant_banach`:
  $M^1(\mathbb{Z}^n)$ minimality (`main.tex:233`).
* `Papers.arxiv_2202_10791.SchwartzSeq.toModSpace`,
  `Papers.arxiv_2202_10791.ModSpace.mono`,
  `Papers.arxiv_2202_10791.modSpace_strict_inclusions`:
  inclusions and strictness (`main.tex:234-236`).
* `Papers.arxiv_2202_10791.ellPEquivLpCount`,
  `Papers.arxiv_2202_10791.ModSpace.toDualEquiv`:
  duality $(M^p(\mathbb{Z}^n))' \simeq M^{p'}(\mathbb{Z}^n)$ for $1 \le p < \infty$.
* `Papers.arxiv_2202_10791.phaseConv`, `Papers.arxiv_2202_10791.prop3_1_young`:
  phase-space convolution and Proposition 3.1 (`pro6`, `eq01`).

## Source correspondence

* `main.tex` (`arXiv:2202.10791`):
  * Section 3 (`main.tex:233-236`): $M^1$ minimality, inclusions, and duality.
  * Proposition 3.1 (`main.tex:237-257`, labels `pro6`, `eq01`): Young's inequality on
    $\mathbb{Z}^n \times \mathbb{T}^n$.

## Formalization Notes

None (beyond the global $M^p(\mathbb{Z}^n) \simeq \ell^p(\mathbb{Z}^n)$ clarification already
recorded in `ModulationSpaces.lean` for `main.tex:226`).
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace Topology lp

namespace Papers.arxiv_2202_10791

/-! ### 1. Time-Frequency Shifts on $\mathcal{S}'(\mathbb{Z}^n)$ and $M^1$ Minimality -/

/-- Translation operator $T_m$ on tempered distributions $\mathcal{S}'(\mathbb{Z}^n)$, defined via
$(T_m T)(\varphi) = T(T_{-m} \varphi)$. -/
def transDual {n : ℕ} (m : Lat n) : SchwartzDual n →ₗ[ℂ] SchwartzDual n where
  toFun T := T.comp (SchwartzSeq.transCLM (-m))
  map_add' _ _ := by ext φ; simp
  map_smul' _ _ := by ext φ; simp

@[simp]
theorem transDual_apply {n : ℕ} (m : Lat n) (T : SchwartzDual n) (φ : SchwartzSeq n) :
    transDual m T φ = T (SchwartzSeq.transCLM (-m) φ) := by
  rw [transDual]; rfl

/-- Modulation operator $M_w$ on tempered distributions $\mathcal{S}'(\mathbb{Z}^n)$, defined via
$(M_w T)(\varphi) = T(M_w \varphi)$. -/
def modDual {n : ℕ} (w : Torus n) : SchwartzDual n →ₗ[ℂ] SchwartzDual n where
  toFun T := T.comp (SchwartzSeq.modCLM w)
  map_add' _ _ := by ext φ; simp
  map_smul' _ _ := by ext φ; simp

@[simp]
theorem modDual_apply {n : ℕ} (w : Torus n) (T : SchwartzDual n) (φ : SchwartzSeq n) :
    modDual w T φ = T (SchwartzSeq.modCLM w φ) := by
  rw [modDual]; rfl

@[simp]
theorem modDual_zero {n : ℕ} (T : SchwartzDual n) : modDual (0 : Torus n) T = T := by
  ext φ
  rw [modDual_apply]
  congr 1
  ext k
  rw [SchwartzSeq.modCLM_apply]
  simpa [modFun_apply] using congrFun (modFun_zero (⇑φ)) k

theorem transDual_ofEllP {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : Lat n) (f : ellP n p) :
    transDual m (SchwartzDual.ofEllP f) = SchwartzDual.ofEllP (transOp m f) := by
  ext φ
  rw [transDual_apply, SchwartzDual.ofEllP_apply, SchwartzDual.ofEllP_apply]
  refine (Equiv.subRight m).tsum_eq (fun k ↦ f k * SchwartzSeq.transCLM (-m) φ k) |>.symm.trans ?_
  refine tsum_congr fun k ↦ ?_
  simp [SchwartzSeq.transCLM_apply, transOp_apply, sub_neg_eq_add, sub_add_cancel]

theorem modDual_ofEllP {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (w : Torus n) (f : ellP n p) :
    modDual w (SchwartzDual.ofEllP f) = SchwartzDual.ofEllP (modOp w f) := by
  ext φ
  rw [modDual_apply, SchwartzDual.ofEllP_apply, SchwartzDual.ofEllP_apply]
  refine tsum_congr fun k ↦ ?_
  simp only [SchwartzSeq.modCLM_apply, modOp_apply]
  ring

@[simp]
theorem ModSpace.toDual_transOp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : Lat n)
    (T : ModSpace n p) : (ModSpace.transOp n m T).toDual = transDual m T.toDual := by
  have h1 := (ModSpace.toEllP n p).symm_apply_apply (ModSpace.transOp n m T)
  have h2 := (ModSpace.toEllP n p).symm_apply_apply T
  have hd1 : (ModSpace.transOp n m T).toDual =
      SchwartzDual.ofEllP (ModSpace.toEllP n p (ModSpace.transOp n m T)) :=
    (congrArg ModSpace.toDual h1).symm.trans (ModSpace.toEllP_symm_toDual _)
  have hd2 : T.toDual = SchwartzDual.ofEllP (ModSpace.toEllP n p T) :=
    (congrArg ModSpace.toDual h2).symm.trans (ModSpace.toEllP_symm_toDual _)
  rw [hd1, hd2, ModSpace.toEllP_transOp, transDual_ofEllP]

@[simp]
theorem ModSpace.toDual_modOp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (w : Torus n)
    (T : ModSpace n p) : (ModSpace.modOp n w T).toDual = modDual w T.toDual := by
  have h1 := (ModSpace.toEllP n p).symm_apply_apply (ModSpace.modOp n w T)
  have h2 := (ModSpace.toEllP n p).symm_apply_apply T
  have hd1 : (ModSpace.modOp n w T).toDual =
      SchwartzDual.ofEllP (ModSpace.toEllP n p (ModSpace.modOp n w T)) :=
    (congrArg ModSpace.toDual h1).symm.trans (ModSpace.toEllP_symm_toDual _)
  have hd2 : T.toDual = SchwartzDual.ofEllP (ModSpace.toEllP n p T) :=
    (congrArg ModSpace.toDual h2).symm.trans (ModSpace.toEllP_symm_toDual _)
  rw [hd1, hd2, ModSpace.toEllP_modOp, modDual_ofEllP]

theorem integral_mFourier_eq_ite {n : ℕ} (k : Lat n) :
    (∫ w : Torus n, UnitAddTorus.mFourier k w) = if k = 0 then 1 else 0 := by
  let F : Lat n → ℂ := fun j ↦ if j = -k then 1 else 0
  have hF : Summable fun j : Lat n ↦ ‖F j‖ :=
    summable_of_ne_finset_zero (s := {-k}) fun j hj ↦ by
      have hne : j ≠ -k := by simpa using hj
      simp [F, hne]
  have hfz : fourierZn F = fun w : Torus n ↦ UnitAddTorus.mFourier k w := by
    ext w
    rw [fourierZn_apply, tsum_eq_single (-k)]
    · simp [F]
    · intro j hj; simp [F, hj]
  have htn := fourierTn_fourierZn hF 0
  rw [hfz, fourierTn_eq_integral] at htn
  have h0 : UnitAddTorus.mFourier (0 : Lat n) = fun _ : Torus n ↦ (1 : ℂ) := by
    ext w; simp [UnitAddTorus.mFourier]
  simp only [h0, one_mul, F] at htn
  by_cases hk : k = 0
  · subst hk; simpa using htn
  · have hne : (0 : Lat n) ≠ -k := fun h ↦ hk (neg_eq_zero.mp h.symm)
    simpa [hk, hne] using htn

private lemma transCLM_single {n : ℕ} (m j : Lat n) :
    SchwartzSeq.transCLM m (SchwartzSeq.single j 1) = SchwartzSeq.single (j + m) 1 := by
  ext k
  rw [SchwartzSeq.transCLM_apply, SchwartzSeq.single_apply, SchwartzSeq.single_apply]
  by_cases hkj : k = j + m
  · have hm : k - m = j := by rw [hkj]; abel
    simp [hkj]
  · have hm : k - m ≠ j := fun h ↦ hkj (by rw [← h]; abel)
    simp [hkj, hm]

private lemma modCLM_single {n : ℕ} (w : Torus n) (j : Lat n) :
    SchwartzSeq.modCLM w (SchwartzSeq.single j 1) =
      UnitAddTorus.mFourier j w • SchwartzSeq.single j 1 := by
  ext k
  rw [SchwartzSeq.modCLM_apply, SchwartzSeq.smul_apply]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj]

/-- **Minimality of $M^1(\mathbb{Z}^n)$** (`main.tex:233`, Gröchenig Theorem 12.1.9):
let $B$ be a Banach space continuously embedded in $\mathcal{S}'(\mathbb{Z}^n)$ via
$\iota : B \to \mathcal{S}'(\mathbb{Z}^n)$ which is invariant under time-frequency shifts
$\Vert T_m M_w b \Vert_B \le C \Vert b \Vert_B$ and satisfies $M^1(\mathbb{Z}^n) \cap B \ne \{0\}$.
Then $M^1(\mathbb{Z}^n)$ embeds continuously into $B$. -/
theorem ModSpace.embed_into_shiftInvariant_banach {n : ℕ} {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    (ι : B →ₗ[ℂ] SchwartzDual n) (hι_inj : Function.Injective ι)
    (hι_cont : ∀ φ : SchwartzSeq n, Continuous fun b : B ↦ ι b φ)
    (transB : Lat n → B →L[ℂ] B) (modB : Torus n → B →L[ℂ] B)
    (hT : ∀ (m : Lat n) (b : B), ι (transB m b) = transDual m (ι b))
    (hM : ∀ (w : Torus n) (b : B), ι (modB w b) = modDual w (ι b))
    (C : ℝ) (hC : ∀ (m : Lat n) (w : Torus n) (b : B), ‖transB m (modB w b)‖ ≤ C * ‖b‖)
    (b₀ : B) (hb₀_ne : b₀ ≠ 0) (g₀ : ModSpace n 1) (hb₀_eq : ι b₀ = g₀.toDual)
    (hb₀_meas : AEStronglyMeasurable (fun w : Torus n ↦ modB w b₀) volume) :
    ∃ Φ : ModSpace n 1 →L[ℂ] B,
      Function.Injective Φ ∧ ∀ f : ModSpace n 1, ι (Φ f) = f.toDual := by
  have hg₀_ne : g₀ ≠ 0 := by
    intro h
    apply hb₀_ne
    apply hι_inj
    rw [hb₀_eq, h, ModSpace.toDual_zero, map_zero]
  have hnz : ∃ k₀ : Lat n, g₀.toDual (SchwartzSeq.single k₀ 1) ≠ 0 := by
    by_contra h
    push Not at h
    apply hg₀_ne
    apply (ModSpace.toEllP n 1).injective
    ext k
    rw [ModSpace.toEllP_apply, h k]
    simp
  obtain ⟨k₀, hk₀⟩ := hnz
  let c : ℂ := g₀.toDual (SchwartzSeq.single k₀ 1)
  have hmod0 : ∀ b : B, modB 0 b = b := fun b ↦
    hι_inj (by rw [hM 0 b, modDual_zero])
  have htrans0 : ∀ b : B, transB 0 b = b := fun b ↦
    hι_inj (by
      rw [hT 0 b]
      ext φ
      rw [transDual_apply]
      congr 1
      ext k
      simp [SchwartzSeq.transCLM_apply])
  have hC0 : 0 ≤ C := by
    have hbpos : 0 < ‖b₀‖ := norm_pos_iff.mpr hb₀_ne
    have h0 := hC 0 0 b₀
    rw [hmod0, htrans0] at h0
    have h00 : 0 ≤ C * ‖b₀‖ := (norm_nonneg b₀).trans h0
    exact nonneg_of_mul_nonneg_left h00 hbpos
  let fInt : Torus n → B := fun w ↦ UnitAddTorus.mFourier (-k₀) w • modB w b₀
  have hfInt_int : Integrable fInt (volume : Measure (Torus n)) := by
    refine Integrable.of_bound
      ((UnitAddTorus.mFourier (-k₀)).continuous.aestronglyMeasurable.smul hb₀_meas)
      (C * ‖b₀‖) (Eventually.of_forall fun w ↦ ?_)
    dsimp only [fInt]
    rw [norm_smul, UnitAddTorus.norm_mFourier_apply, one_mul, ← htrans0 (modB w b₀)]
    exact hC 0 w b₀
  let d₀ : B := c⁻¹ • transB (-k₀) (∫ w : Torus n, fInt w)
  let evalCLM : SchwartzSeq n → B →L[ℂ] ℂ := fun φ ↦
    { toFun := fun b ↦ ι b φ
      map_add' := fun b₁ b₂ ↦ by simp
      map_smul' := fun r b ↦ by simp
      cont := hι_cont φ }
  have hd₀_single : ∀ j : Lat n,
      ι d₀ (SchwartzSeq.single j 1) = if j = 0 then (1 : ℂ) else 0 := by
    intro j
    dsimp only [d₀]
    rw [map_smul, smul_apply, smul_eq_mul, hT, transDual_apply, neg_neg, transCLM_single]
    change c⁻¹ * evalCLM (SchwartzSeq.single (j + k₀) 1) (∫ w : Torus n, fInt w) = _
    have hic := ((evalCLM (SchwartzSeq.single (j + k₀) 1)).restrictScalars ℝ).integral_comp_comm
      hfInt_int
    rw [ContinuousLinearMap.coe_restrictScalars'] at hic
    rw [← hic]
    have heval : (fun w : Torus n ↦ evalCLM (SchwartzSeq.single (j + k₀) 1) (fInt w)) =
        fun w : Torus n ↦
          g₀.toDual (SchwartzSeq.single (j + k₀) 1) * UnitAddTorus.mFourier j w := by
      funext w
      dsimp only [evalCLM, fInt]
      change ι (UnitAddTorus.mFourier (-k₀) w • modB w b₀) (SchwartzSeq.single (j + k₀) 1) = _
      rw [map_smul, smul_apply, smul_eq_mul, hM, modDual_apply, hb₀_eq, modCLM_single, map_smul,
        smul_eq_mul]
      have hmf : UnitAddTorus.mFourier (-k₀) w * UnitAddTorus.mFourier (j + k₀) w =
          UnitAddTorus.mFourier j w := by
        rw [← UnitAddTorus.mFourier_add]
        congr 1
        abel_nf
      calc UnitAddTorus.mFourier (-k₀) w *
              (UnitAddTorus.mFourier (j + k₀) w * g₀.toDual (SchwartzSeq.single (j + k₀) 1))
          = (UnitAddTorus.mFourier (-k₀) w * UnitAddTorus.mFourier (j + k₀) w) *
              g₀.toDual (SchwartzSeq.single (j + k₀) 1) := by ring
        _ = g₀.toDual (SchwartzSeq.single (j + k₀) 1) * UnitAddTorus.mFourier j w := by
            rw [hmf, mul_comm]
    rw [heval, integral_const_mul, integral_mFourier_eq_ite]
    by_cases hj : j = 0
    · subst hj
      simp only [zero_add, ↓reduceIte, mul_one]
      exact inv_mul_cancel₀ hk₀
    · simp [hj]
  have hsum_trans : ∀ f : ModSpace n 1,
      Summable fun k : Lat n ↦ ‖ModSpace.toEllP n 1 f k • transB k d₀‖ := by
    intro f
    have h1 : Summable fun k : Lat n ↦ ‖ModSpace.toEllP n 1 f k‖ := by
      simpa [one_div] using (lp.memℓp (ModSpace.toEllP n 1 f)).summable (by norm_num)
    refine (h1.mul_right (C * ‖d₀‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖transB k d₀‖ = ‖transB k (modB 0 d₀)‖ := by rw [hmod0]
      _ ≤ C * ‖d₀‖ := hC k 0 d₀
  let L_Φ : ModSpace n 1 →ₗ[ℂ] B :=
    { toFun := fun f ↦ ∑' k : Lat n, ModSpace.toEllP n 1 f k • transB k d₀
      map_add' := fun f₁ f₂ ↦ by
        simp only [map_add, lp.coeFn_add, Pi.add_apply, add_smul]
        exact (hsum_trans f₁).of_norm.tsum_add (hsum_trans f₂).of_norm
      map_smul' := fun r f ↦ by
        simp only [RingHom.id_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          ← smul_smul]
        exact ((hsum_trans f).of_norm.hasSum.const_smul r).tsum_eq }
  let Φ : ModSpace n 1 →L[ℂ] B :=
    L_Φ.mkContinuous (C * ‖d₀‖) fun f ↦ by
      calc ‖L_Φ f‖
          ≤ ∑' k : Lat n, ‖ModSpace.toEllP n 1 f k • transB k d₀‖ :=
            norm_tsum_le_tsum_norm (hsum_trans f)
        _ ≤ ∑' k : Lat n, ‖ModSpace.toEllP n 1 f k‖ * (C * ‖d₀‖) := by
            refine Summable.tsum_le_tsum (fun k ↦ ?_) (hsum_trans f) ?_
            · rw [norm_smul]
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              calc ‖transB k d₀‖ = ‖transB k (modB 0 d₀)‖ := by rw [hmod0]
                _ ≤ C * ‖d₀‖ := hC k 0 d₀
            · have h1 : Summable fun k : Lat n ↦ ‖ModSpace.toEllP n 1 f k‖ := by
                simpa [one_div] using (lp.memℓp (ModSpace.toEllP n 1 f)).summable (by norm_num)
              exact h1.mul_right _
        _ = (∑' k : Lat n, ‖ModSpace.toEllP n 1 f k‖) * (C * ‖d₀‖) := tsum_mul_right
        _ = ‖f‖ * (C * ‖d₀‖) := by
            congr 1
            rw [← (ModSpace.toEllP n 1).norm_map]
            have hpr : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
            have hlp := lp.norm_eq_tsum_rpow hpr (ModSpace.toEllP n 1 f)
            simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one] at hlp
            exact hlp.symm
        _ = (C * ‖d₀‖) * ‖f‖ := mul_comm _ _
  have hΦ_eq : ∀ f : ModSpace n 1, ι (Φ f) = f.toDual := by
    intro f
    ext φ
    have hsingle : ∀ j : Lat n, ι (Φ f) (SchwartzSeq.single j 1) =
        f.toDual (SchwartzSeq.single j 1) := by
      intro j
      change evalCLM (SchwartzSeq.single j 1) (L_Φ f) = _
      dsimp only [L_Φ]
      rw [LinearMap.coe_mk, AddHom.coe_mk,
        (evalCLM (SchwartzSeq.single j 1)).map_tsum (hsum_trans f).of_norm]
      have hterm : ∀ k : Lat n,
          evalCLM (SchwartzSeq.single j 1) (ModSpace.toEllP n 1 f k • transB k d₀) =
            if k = j then f.toDual (SchwartzSeq.single j 1) else 0 := fun k ↦ by
        rw [map_smul, smul_eq_mul]
        change ModSpace.toEllP n 1 f k * ι (transB k d₀) (SchwartzSeq.single j 1) = _
        rw [hT, transDual_apply, transCLM_single]
        have hsub : j + -k = j - k := (sub_eq_add_neg j k).symm
        rw [hsub, hd₀_single (j - k), ModSpace.toEllP_apply]
        by_cases hkj : k = j
        · subst hkj; simp
        · have hne : j - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hkj)
          simp [hkj, hne]
      simp_rw [hterm]
      rw [tsum_eq_single j]
      · simp
      · intro k hk; simp [hk]
    have h1 := SchwartzDual.eq_tsum_single (ι (Φ f)) φ
    have h2 := SchwartzDual.eq_tsum_single f.toDual φ
    simp_rw [hsingle] at h1
    exact h1.unique h2
  refine ⟨Φ, fun f₁ f₂ h ↦ ?_, hΦ_eq⟩
  apply ModSpace.ext
  rw [← hΦ_eq f₁, ← hΦ_eq f₂, h]

/-! ### 2. Continuous Inclusions, Strictness, and Embeddings (`main.tex:234-236`) -/

/-- Continuous injective embedding $\mathcal{S}(\mathbb{Z}^n) \hookrightarrow M^p(\mathbb{Z}^n)$
for $1 \le p \le \infty$. -/
def SchwartzSeq.toModSpace (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SchwartzSeq n →L[ℂ] ModSpace n p :=
  (ModSpace.toEllP n p).symm.toLinearIsometry.toContinuousLinearMap.comp (SchwartzSeq.toEllP n)

@[simp]
theorem SchwartzSeq.toModSpace_toEllP {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (g : SchwartzSeq n) :
    ModSpace.toEllP n p (SchwartzSeq.toModSpace n p g) = SchwartzSeq.toEllP n g := by
  rw [SchwartzSeq.toModSpace, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.apply_symm_apply]

@[simp]
theorem SchwartzSeq.toModSpace_toDual {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (g : SchwartzSeq n) :
    (SchwartzSeq.toModSpace n p g).toDual = SchwartzDual.ofEllP (SchwartzSeq.toEllP n (p := p) g) :=
  by
    rw [SchwartzSeq.toModSpace, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      ModSpace.toEllP_symm_toDual]

theorem SchwartzSeq.toModSpace_injective (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (SchwartzSeq.toModSpace n p) := by
  intro g₁ g₂ h
  ext k
  have h1 := congrArg (fun T : ModSpace n p ↦ ModSpace.toEllP n p T k) h
  simpa using h1

private lemma norm_lp_le_of_le {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 ≤ p) (hpq : p ≤ q) (f : ellP n p) :
    ‖(⟨⇑f, (lp.memℓp f).of_exponent_ge hpq⟩ : ellP n q)‖ ≤ ‖f‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  rcases eq_or_ne f 0 with rfl | hf_ne
  · have hg0 :
        (⟨⇑(0 : ellP n p), (lp.memℓp (0 : ellP n p)).of_exponent_ge hpq⟩ : ellP n q) = 0 := by
      ext k; rfl
    rw [hg0, norm_zero, norm_zero]
  have hf_pos : 0 < ‖f‖ :=
    lt_of_le_of_ne (norm_nonneg f) (fun h ↦ hf_ne (norm_eq_zero.mp h.symm))
  have hpt : ∀ k : Lat n, ‖f k‖ ≤ ‖f‖ := lp.norm_apply_le_norm hp0 f
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [lp.norm_eq_ciSup]
    exact ciSup_le fun k ↦ hpt k
  have hp_top : p ≠ ∞ := (hpq.trans_lt (lt_top_iff_ne_top.mpr hq_top)).ne
  have hq1 : 1 ≤ q := hp1.trans hpq
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hpqr : p.toReal ≤ q.toReal := (ENNReal.toReal_le_toReal hp_top hq_top).mpr hpq
  rw [lp.norm_eq_tsum_rpow hqr]
  have hsum_q : Summable fun k : Lat n ↦ ‖f k‖ ^ q.toReal :=
    ((lp.memℓp f).of_exponent_ge hpq).summable hqr
  have hsum_p : Summable fun k : Lat n ↦ ‖f k‖ ^ p.toReal := (lp.memℓp f).summable hpr
  have hle_sum : ∑' k : Lat n, ‖f k‖ ^ q.toReal ≤ ‖f‖ ^ (q.toReal - p.toReal) * ‖f‖ ^ p.toReal := by
    calc ∑' k : Lat n, ‖f k‖ ^ q.toReal
        ≤ ∑' k : Lat n, ‖f‖ ^ (q.toReal - p.toReal) * ‖f k‖ ^ p.toReal := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_) hsum_q (hsum_p.mul_left _)
          have hdiv : ‖f k‖ / ‖f‖ ≤ 1 := (div_le_one hf_pos).mpr (hpt k)
          have hrpow : (‖f k‖ / ‖f‖) ^ q.toReal ≤ (‖f k‖ / ‖f‖) ^ p.toReal :=
            Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (norm_nonneg _) hf_pos.le) hdiv hpr.le
              hpqr
          rw [Real.div_rpow (norm_nonneg _) hf_pos.le,
            Real.div_rpow (norm_nonneg _) hf_pos.le,
            div_le_div_iff₀ (by positivity) (by positivity)] at hrpow
          have hsub : ‖f‖ ^ q.toReal = ‖f‖ ^ (q.toReal - p.toReal) * ‖f‖ ^ p.toReal := by
            rw [← Real.rpow_add hf_pos, sub_add_cancel]
          rw [hsub, mul_comm (‖f k‖ ^ p.toReal)] at hrpow
          rw [mul_right_comm (‖f‖ ^ (q.toReal - p.toReal)) (‖f‖ ^ p.toReal)] at hrpow
          exact (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hf_pos p.toReal)).mp hrpow
      _ = ‖f‖ ^ (q.toReal - p.toReal) * ∑' k : Lat n, ‖f k‖ ^ p.toReal := tsum_mul_left
      _ = ‖f‖ ^ (q.toReal - p.toReal) * ‖f‖ ^ p.toReal := by
          congr 1
          have hp := congrArg (· ^ p.toReal) (lp.norm_eq_tsum_rpow hpr f)
          rw [one_div, Real.rpow_inv_rpow (tsum_nonneg fun _ ↦ by positivity) hpr.ne'] at hp
          exact hp.symm
  have hprod : ‖f‖ ^ (q.toReal - p.toReal) * ‖f‖ ^ p.toReal = ‖f‖ ^ q.toReal := by
    rw [← Real.rpow_add hf_pos, sub_add_cancel]
  rw [hprod] at hle_sum
  calc (∑' k : Lat n, ‖f k‖ ^ q.toReal) ^ (1 / q.toReal)
      ≤ (‖f‖ ^ q.toReal) ^ (1 / q.toReal) :=
        Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) hle_sum (by positivity)
    _ = ‖f‖ := by rw [← Real.rpow_mul hf_pos.le, mul_one_div_cancel hqr.ne', Real.rpow_one]

/-- Monotone continuous inclusion $M^p(\mathbb{Z}^n) \hookrightarrow M^q(\mathbb{Z}^n)$ for
$1 \le p \le q \le \infty$, preserving the underlying tempered distribution. -/
def ModSpace.mono {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    ModSpace n p →L[ℂ] ModSpace n q :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ (ModSpace.toEllP n q).symm
        ⟨⇑(ModSpace.toEllP n p T), (lp.memℓp (ModSpace.toEllP n p T)).of_exponent_ge hpq⟩
      map_add' := fun _ _ ↦ by
        apply (ModSpace.toEllP n q).injective
        ext k
        simp [LinearIsometryEquiv.apply_symm_apply]
      map_smul' := fun _ _ ↦ by
        apply (ModSpace.toEllP n q).injective
        ext k
        simp [LinearIsometryEquiv.apply_symm_apply] }
    1 fun T ↦ by
      rw [one_mul]
      change ‖(ModSpace.toEllP n q).symm
        ⟨⇑(ModSpace.toEllP n p T), (lp.memℓp (ModSpace.toEllP n p T)).of_exponent_ge hpq⟩‖ ≤ ‖T‖
      rw [(ModSpace.toEllP n q).symm.norm_map, ← (ModSpace.toEllP n p).norm_map T]
      exact norm_lp_le_of_le Fact.out hpq (ModSpace.toEllP n p T)

@[simp]
theorem ModSpace.mono_toDual {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (T : ModSpace n p) : (ModSpace.mono hpq T).toDual = T.toDual := by
  have h1 : (ModSpace.mono hpq T).toDual = SchwartzDual.ofEllP
      ⟨⇑(ModSpace.toEllP n p T), (lp.memℓp (ModSpace.toEllP n p T)).of_exponent_ge hpq⟩ := by
    rw [ModSpace.mono, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact ModSpace.toEllP_symm_toDual _
  have h2 : T.toDual = SchwartzDual.ofEllP (ModSpace.toEllP n p T) :=
    (congrArg ModSpace.toDual ((ModSpace.toEllP n p).symm_apply_apply T)).symm.trans
      (ModSpace.toEllP_symm_toDual _)
  rw [h1, h2]
  ext φ
  rw [SchwartzDual.ofEllP_apply, SchwartzDual.ofEllP_apply]

theorem ModSpace.mono_injective {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) : Function.Injective (ModSpace.mono (n := n) hpq) := by
  intro T₁ T₂ h
  apply ModSpace.ext
  rw [← ModSpace.mono_toDual hpq T₁, ← ModSpace.mono_toDual hpq T₂, h]

theorem ModSpace.norm_mono_le {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (T : ModSpace n p) : ‖ModSpace.mono hpq T‖ ≤ ‖T‖ := by
  have hop : ‖ModSpace.mono (n := n) hpq‖ ≤ 1 := by
    rw [ModSpace.mono]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖ModSpace.mono hpq T‖ ≤ ‖ModSpace.mono (n := n) hpq‖ * ‖T‖ :=
        (ModSpace.mono (n := n) hpq).le_opNorm T
    _ ≤ 1 * ‖T‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg T)
    _ = ‖T‖ := one_mul _

/-- Injective linear embedding $M^p(\mathbb{Z}^n) \hookrightarrow \mathcal{S}'(\mathbb{Z}^n)$,
continuous in the weak-* sense at every test function $\varphi \in \mathcal{S}(\mathbb{Z}^n)$. -/
def ModSpace.toSchwartzDual (n : ℕ) (p : ℝ≥0∞) :
    ModSpace n p →ₗ[ℂ] SchwartzDual n where
  toFun T := T.toDual
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ModSpace.toSchwartzDual_injective (n : ℕ) (p : ℝ≥0∞) :
    Function.Injective (ModSpace.toSchwartzDual n p) :=
  fun _ _ h ↦ ModSpace.ext h

theorem ModSpace.continuous_toDual_apply (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (φ : SchwartzSeq n) : Continuous fun T : ModSpace n p ↦ T.toDual φ := by
  let L : ModSpace n p →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun T ↦ T.toDual φ
        map_add' := fun T₁ T₂ ↦ by simp
        map_smul' := fun c T ↦ by simp }
      (∑' k : Lat n, ‖φ k‖) fun T ↦ by
        have hd : T.toDual = SchwartzDual.ofEllP (ModSpace.toEllP n p T) :=
          (congrArg ModSpace.toDual ((ModSpace.toEllP n p).symm_apply_apply T)).symm.trans
            (ModSpace.toEllP_symm_toDual _)
        change ‖T.toDual φ‖ ≤ _
        rw [hd, SchwartzDual.ofEllP_apply]
        have hs : Summable fun k : Lat n ↦ ‖ModSpace.toEllP n p T k * φ k‖ := by
          refine (φ.summable_norm.mul_left ‖ModSpace.toEllP n p T‖).of_nonneg_of_le
            (fun _ ↦ norm_nonneg _) fun k ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            (lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' _ k) (norm_nonneg _)
        calc ‖∑' k : Lat n, ModSpace.toEllP n p T k * φ k‖
            ≤ ∑' k : Lat n, ‖ModSpace.toEllP n p T k * φ k‖ := norm_tsum_le_tsum_norm hs
          _ ≤ ∑' k : Lat n, ‖ModSpace.toEllP n p T‖ * ‖φ k‖ := by
              refine Summable.tsum_le_tsum (fun k ↦ ?_) hs (φ.summable_norm.mul_left _)
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right
                (lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' _ k) (norm_nonneg _)
          _ = ‖ModSpace.toEllP n p T‖ * ∑' k : Lat n, ‖φ k‖ := tsum_mul_left
          _ = (∑' k : Lat n, ‖φ k‖) * ‖T‖ := by rw [(ModSpace.toEllP n p).norm_map, mul_comm]
  exact L.continuous

/-- Explicit identification $M^2(\mathbb{Z}^n) \simeq \ell^2(\mathbb{Z}^n)$ (`main.tex:235`). -/
def ModSpace.m2EquivEll2 (n : ℕ) : ModSpace n 2 ≃ₗᵢ[ℂ] ell2 n :=
  ModSpace.toEllP n 2

/-- Continuous isometric embedding $M^p(\mathbb{Z}^n) \hookrightarrow \ell^p(\mathbb{Z}^n)$ for
$1 \le p \le 2$ (`main.tex:236`). -/
def ModSpace.toEllPOfLeTwo (n : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (_hp : p ≤ 2) :
    ModSpace n p ≃ₗᵢ[ℂ] ellP n p :=
  ModSpace.toEllP n p

/-- Continuous isometric embedding $\ell^p(\mathbb{Z}^n) \hookrightarrow M^p(\mathbb{Z}^n)$ for
$2 \le p \le \infty$ (`main.tex:236`). -/
def ModSpace.ofEllPOfTwoLe (n : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (_hp : 2 ≤ p) :
    ellP n p ≃ₗᵢ[ℂ] ModSpace n p :=
  (ModSpace.toEllP n p).symm

/-- **Strict inclusions** (`main.tex:235`): for $n \ge 1$, every inclusion in
$\mathcal{S}(\mathbb{Z}^n) \subset M^1(\mathbb{Z}^n) \subset M^2(\mathbb{Z}^n) =
\ell^2(\mathbb{Z}^n) \subset M^\infty(\mathbb{Z}^n) \subset \mathcal{S}'(\mathbb{Z}^n)$
is strict. -/
theorem modSpace_strict_inclusions {n : ℕ} (hn : 1 ≤ n) :
    (∃ T₁ : ModSpace n 1, ∀ g : SchwartzSeq n, T₁.toDual ≠ (SchwartzSeq.toModSpace n 1 g).toDual) ∧
    (∃ T₂ : ModSpace n 2, ∀ T₁ : ModSpace n 1, T₂.toDual ≠ T₁.toDual) ∧
    (∃ Tinf : ModSpace n ∞, ∀ T₂ : ModSpace n 2, Tinf.toDual ≠ T₂.toDual) ∧
    (∃ T : SchwartzDual n, ∀ Tinf : ModSpace n ∞, T ≠ Tinf.toDual) := by
  let axis : ℤ → Lat n := fun j i ↦ if i.val = 0 then j else 0
  have haxis_inj : Function.Injective axis := fun j₁ j₂ h ↦ by
    have := congrFun h ⟨0, hn⟩
    simpa [axis] using this
  have haxis_eval : ∀ (j : ℤ), axis j ⟨0, hn⟩ = j := fun j ↦ by simp [axis]
  let axisPred (k : Lat n) : Prop := ∀ i : Fin n, i.val ≠ 0 → k i = 0
  have : DecidablePred axisPred := fun k ↦ Fintype.decidableForallFintype
  have haxis_iff : ∀ k : Lat n, axisPred k ↔ k = axis (k ⟨0, hn⟩) := fun k ↦ by
    constructor
    · intro hk
      ext i
      by_cases hi : i.val = 0
      · have hieq : i = ⟨0, hn⟩ := Fin.ext hi
        subst hieq; simp [axis]
      · simp [axis, hi, hk i hi]
    · intro hk i hi
      rw [hk]
      simp [axis, hi]
  have hnat_sq : Summable fun m : ℕ ↦ (1 + (m : ℝ) ^ 2)⁻¹ := by
    refine (summable_nat_add_iff 1).mp ?_
    refine ((summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr one_lt_two)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun m ↦ ?_
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hle : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 + ((m + 1 : ℕ) : ℝ) ^ 2 := by linarith
    simpa [one_div] using inv_anti₀ hm1 hle
  -- 1. f₁ ∈ M¹ \ S
  let f₁Fun : Lat n → ℂ := fun k ↦
    if axisPred k then ((1 + ((k ⟨0, hn⟩).natAbs : ℝ) ^ 2 : ℝ)⁻¹ : ℂ) else 0
  have hf₁_sum : Summable fun k : Lat n ↦ ‖f₁Fun k‖ := by
    have hint : Summable fun j : ℤ ↦ (1 + (j.natAbs : ℝ) ^ 2)⁻¹ := by
      refine summable_int_iff_summable_nat_and_neg.mpr ⟨hnat_sq, ?_⟩
      simpa [Int.natAbs_neg, Int.natAbs_natCast] using hnat_sq
    refine (haxis_inj.summable_iff (f := fun k : Lat n ↦ ‖f₁Fun k‖) fun k hk ↦ by
      by_contra h0
      have hpred : axisPred k := by
        by_contra hp
        apply h0
        simp [f₁Fun, hp]
      exact hk ⟨k ⟨0, hn⟩, ((haxis_iff k).mp hpred).symm⟩).mp ?_
    refine hint.congr fun j ↦ ?_
    have hax : axisPred (axis j) := fun i hi ↦ by simp [axis, hi]
    simp only [Function.comp_apply, f₁Fun, hax, ↓reduceIte, haxis_eval, norm_inv,
      Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity)]
  have hf₁_mem : Memℓp f₁Fun 1 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa using hf₁_sum
  let f₁ : ellP n 1 := ⟨f₁Fun, hf₁_mem⟩
  let T₁ : ModSpace n 1 := (ModSpace.toEllP n 1).symm f₁
  -- 2. f₂ ∈ M² \ M¹
  let f₂Fun : Lat n → ℂ := fun k ↦
    if axisPred k then ((1 + ((k ⟨0, hn⟩).natAbs : ℝ) : ℝ)⁻¹ : ℂ) else 0
  have hf₂_sum : Summable fun k : Lat n ↦ ‖f₂Fun k‖ ^ (2 : ℝ) := by
    have hnat2 : Summable fun m : ℕ ↦ ((1 + (m : ℝ))⁻¹) ^ (2 : ℝ) := by
      refine hnat_sq.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      exact inv_anti₀ (by positivity) (by nlinarith)
    have hint : Summable fun j : ℤ ↦ ((1 + (j.natAbs : ℝ))⁻¹) ^ (2 : ℝ) := by
      refine summable_int_iff_summable_nat_and_neg.mpr ⟨hnat2, ?_⟩
      simpa [Int.natAbs_neg, Int.natAbs_natCast] using hnat2
    refine (haxis_inj.summable_iff (f := fun k : Lat n ↦ ‖f₂Fun k‖ ^ (2 : ℝ)) fun k hk ↦ by
      by_contra h0
      have hpred : axisPred k := by
        by_contra hp
        apply h0
        simp [f₂Fun, hp]
      exact hk ⟨k ⟨0, hn⟩, ((haxis_iff k).mp hpred).symm⟩).mp ?_
    refine hint.congr fun j ↦ ?_
    have hax : axisPred (axis j) := fun i hi ↦ by simp [axis, hi]
    simp only [Function.comp_apply, f₂Fun, hax, ↓reduceIte, haxis_eval, norm_inv,
      Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity)]
  have hf₂_mem : Memℓp f₂Fun 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa using hf₂_sum
  let f₂ : ellP n 2 := ⟨f₂Fun, hf₂_mem⟩
  let T₂ : ModSpace n 2 := (ModSpace.toEllP n 2).symm f₂
  -- 3. f_inf ∈ M^∞ \ M²
  let finf : ellP n ∞ := ⟨fun _ ↦ 1, memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩
  let Tinf : ModSpace n ∞ := (ModSpace.toEllP n ∞).symm finf
  -- 4. T ∈ S' \ M^∞
  have hT_norm_sum : ∀ φ : SchwartzSeq n, Summable fun k : Lat n ↦ ‖(k ⟨0, hn⟩ : ℂ) * φ k‖ := by
    intro φ
    refine ((summable_inv_one_add_l1NormReal_pow n).mul_right
      (schwartzSeminorm n (n + 2) φ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hk_le : ‖(k ⟨0, hn⟩ : ℂ)‖ ≤ 1 + l1NormReal k := by
      rw [Complex.norm_intCast, l1NormReal_def]
      have h1 : |(k ⟨0, hn⟩ : ℝ)| ≤ ∑ i : Fin n, |(k i : ℝ)| :=
        Finset.single_le_sum (f := fun i : Fin n ↦ |(k i : ℝ)|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ (⟨0, hn⟩ : Fin n))
      linarith
    have hpos : 0 < 1 + l1NormReal k := by linarith [l1NormReal_nonneg k]
    calc ‖(k ⟨0, hn⟩ : ℂ) * φ k‖ = ‖(k ⟨0, hn⟩ : ℂ)‖ * ‖φ k‖ := norm_mul _ _
      _ ≤ (1 + l1NormReal k) * ‖φ k‖ := mul_le_mul_of_nonneg_right hk_le (norm_nonneg _)
      _ = ((1 + l1NormReal k) ^ (n + 2) * ‖φ k‖) * ((1 + l1NormReal k) ^ (n + 1))⁻¹ := by
          rw [pow_succ']; field_simp [hpos.ne']
      _ ≤ schwartzSeminorm n (n + 2) φ * ((1 + l1NormReal k) ^ (n + 1))⁻¹ :=
          mul_le_mul_of_nonneg_right (le_schwartzSeminorm (n + 2) φ k) (by positivity)
      _ = ((1 + l1NormReal k) ^ (n + 1))⁻¹ * schwartzSeminorm n (n + 2) φ := mul_comm _ _
  have hT_sum : ∀ φ : SchwartzSeq n, Summable fun k : Lat n ↦ (k ⟨0, hn⟩ : ℂ) * φ k :=
    fun φ ↦ (hT_norm_sum φ).of_norm
  let T_dist : SchwartzDual n :=
    { toFun := fun φ ↦ ∑' k : Lat n, (k ⟨0, hn⟩ : ℂ) * φ k
      map_add' := fun φ₁ φ₂ ↦ by
        simp_rw [SchwartzSeq.add_apply, mul_add]
        exact (hT_sum φ₁).tsum_add (hT_sum φ₂)
      map_smul' := fun c φ ↦ by
        simp_rw [SchwartzSeq.smul_apply, RingHom.id_apply, smul_eq_mul, mul_left_comm _ c]
        exact tsum_mul_left
      cont := by
        let L : SchwartzSeq n →ₗ[ℂ] ℂ :=
          { toFun := fun φ ↦ ∑' k : Lat n, (k ⟨0, hn⟩ : ℂ) * φ k
            map_add' := fun φ₁ φ₂ ↦ by
              simp_rw [SchwartzSeq.add_apply, mul_add]
              exact (hT_sum φ₁).tsum_add (hT_sum φ₂)
            map_smul' := fun c φ ↦ by
              simp_rw [SchwartzSeq.smul_apply, RingHom.id_apply, smul_eq_mul, mul_left_comm _ c]
              exact tsum_mul_left }
        change Continuous L
        let C0 : ℝ := ∑' k : Lat n, ((1 + l1NormReal k) ^ (n + 1))⁻¹
        have hC0 : 0 ≤ C0 := tsum_nonneg fun k ↦ by
          have hk : 0 < 1 + l1NormReal k := by linarith [l1NormReal_nonneg k]
          positivity
        refine (withSeminorms_schwartzSeq n).continuous_normedSpace_rng ℂ L
          ⟨{n + 2}, ⟨C0, hC0⟩, fun φ ↦ ?_⟩
        calc ‖L φ‖ ≤ ∑' k : Lat n, ‖(k ⟨0, hn⟩ : ℂ) * φ k‖ :=
              norm_tsum_le_tsum_norm (hT_norm_sum φ)
          _ ≤ ∑' k : Lat n, ((1 + l1NormReal k) ^ (n + 1))⁻¹ * schwartzSeminorm n (n + 2) φ := by
              refine Summable.tsum_le_tsum (fun k ↦ ?_) (hT_norm_sum φ)
                ((summable_inv_one_add_l1NormReal_pow n).mul_right _)
              have hk_le : ‖(k ⟨0, hn⟩ : ℂ)‖ ≤ 1 + l1NormReal k := by
                rw [Complex.norm_intCast, l1NormReal_def]
                have h1 : |(k ⟨0, hn⟩ : ℝ)| ≤ ∑ i : Fin n, |(k i : ℝ)| :=
                  Finset.single_le_sum (f := fun i : Fin n ↦ |(k i : ℝ)|) (fun _ _ ↦ abs_nonneg _)
                    (Finset.mem_univ (⟨0, hn⟩ : Fin n))
                linarith
              have hpos : 0 < 1 + l1NormReal k := by linarith [l1NormReal_nonneg k]
              calc ‖(k ⟨0, hn⟩ : ℂ) * φ k‖ = ‖(k ⟨0, hn⟩ : ℂ)‖ * ‖φ k‖ := norm_mul _ _
                _ ≤ (1 + l1NormReal k) * ‖φ k‖ := mul_le_mul_of_nonneg_right hk_le (norm_nonneg _)
                _ = ((1 + l1NormReal k) ^ (n + 2) * ‖φ k‖) *
                      ((1 + l1NormReal k) ^ (n + 1))⁻¹ := by
                    rw [pow_succ']; field_simp [hpos.ne']
                _ ≤ schwartzSeminorm n (n + 2) φ * ((1 + l1NormReal k) ^ (n + 1))⁻¹ :=
                    mul_le_mul_of_nonneg_right (le_schwartzSeminorm (n + 2) φ k) (by positivity)
                _ = ((1 + l1NormReal k) ^ (n + 1))⁻¹ * schwartzSeminorm n (n + 2) φ :=
                    mul_comm _ _
          _ = C0 * schwartzSeminorm n (n + 2) φ := tsum_mul_right
          _ = (⟨C0, hC0⟩ : ℝ≥0) • ({n + 2} : Finset ℕ).sup (schwartzSeminormFamily n) φ := by
              simp [C0, schwartzSeminormFamily_apply] }
  refine ⟨⟨T₁, fun g h ↦ ?_⟩, ⟨T₂, fun S h ↦ ?_⟩, ⟨Tinf, fun S h ↦ ?_⟩, ⟨T_dist, fun S h ↦ ?_⟩⟩
  · obtain ⟨C, hC⟩ := g.decay 3
    let m : ℕ := Nat.ceil C + 2
    have hm_eval : T₁.toDual (SchwartzSeq.single (axis m) 1) =
        (SchwartzSeq.toModSpace n 1 g).toDual (SchwartzSeq.single (axis m) 1) :=
      congrArg (fun D : SchwartzDual n ↦ D (SchwartzSeq.single (axis m) 1)) h
    have hlhs : T₁.toDual (SchwartzSeq.single (axis m) 1) =
        ((1 + (m : ℝ) ^ 2 : ℝ)⁻¹ : ℂ) := by
      have hax : axisPred (axis (m : ℤ)) := fun i hi ↦ by simp [axis, hi]
      rw [ModSpace.toEllP_symm_apply f₁]
      simp [f₁, f₁Fun, hax, haxis_eval]
    have hrhs : (SchwartzSeq.toModSpace n 1 g).toDual (SchwartzSeq.single (axis m) 1) =
        g (axis m) := by
      rw [SchwartzSeq.toModSpace_toDual, SchwartzDual.ofEllP_apply, tsum_eq_single (axis m)]
      · simp
      · intro k hk; simp [hk]
    have heq_norm : (1 + (m : ℝ) ^ 2)⁻¹ = ‖g (axis m)‖ := by
      have hn := congrArg norm (hlhs.symm.trans (hm_eval.trans hrhs))
      rwa [norm_inv, norm_real, Real.norm_of_nonneg (by positivity)] at hn
    have hl1 : l1NormReal (axis (m : ℤ)) = (m : ℝ) := by
      rw [l1NormReal_def, Finset.sum_eq_single ⟨0, hn⟩]
      · simp [axis]
      · intro i _ hi
        have hi0 : i.val ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
        simp [axis, hi0]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hdec := hC (axis (m : ℤ))
    rw [hl1, ← heq_norm] at hdec
    have h1m : (1 + (m : ℝ)) ^ 3 / (1 + (m : ℝ) ^ 2) ≤ C := by
      simpa [div_eq_mul_inv] using hdec
    have hm1 : (1 : ℝ) ≤ m := by
      have : 2 ≤ m := Nat.le_add_left 2 (Nat.ceil C)
      exact_mod_cast (by omega : 1 ≤ m)
    have hbig : (m : ℝ) < (1 + (m : ℝ)) ^ 3 / (1 + (m : ℝ) ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    have hmC : C < (m : ℝ) := lt_of_le_of_lt (Nat.le_ceil C) (by simp [m])
    linarith
  · have hsum_S : Summable fun k : Lat n ↦ ‖ModSpace.toEllP n 1 S k‖ := by
      simpa [one_div] using (lp.memℓp (ModSpace.toEllP n 1 S)).summable (by norm_num)
    have hcomp : Summable fun m : ℕ ↦ ‖ModSpace.toEllP n 1 S (axis (m : ℤ))‖ :=
      hsum_S.comp_injective fun m₁ m₂ hm ↦ by exact_mod_cast haxis_inj hm
    have hval : ∀ m : ℕ, ‖ModSpace.toEllP n 1 S (axis (m : ℤ))‖ = (1 + (m : ℝ))⁻¹ := fun m ↦ by
      have hev : T₂.toDual (SchwartzSeq.single (axis (m : ℤ)) 1) =
          S.toDual (SchwartzSeq.single (axis (m : ℤ)) 1) :=
        congrArg (fun D : SchwartzDual n ↦ D (SchwartzSeq.single (axis (m : ℤ)) 1)) h
      have hl : T₂.toDual (SchwartzSeq.single (axis (m : ℤ)) 1) =
          (((1 + (m : ℝ))⁻¹ : ℝ) : ℂ) := by
        have hax : axisPred (axis (m : ℤ)) := fun i hi ↦ by simp [axis, hi]
        rw [ModSpace.toEllP_symm_apply f₂]
        change f₂Fun (axis (m : ℤ)) = _
        simp [f₂Fun, hax, haxis_eval]
      rw [← ModSpace.toEllP_apply (n := n) (p := 1) S (axis (m : ℤ))] at hev
      have hn := congrArg norm (hl.symm.trans hev)
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hn
      exact hn.symm
    have hharm : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹ := by
      refine hcomp.congr fun m ↦ ?_
      rw [hval m]
      push_cast
      rw [add_comm]
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hharm)
  · have hsum_S : Summable fun k : Lat n ↦ ‖ModSpace.toEllP n 2 S k‖ ^ (2 : ℝ) :=
      (lp.memℓp (ModSpace.toEllP n 2 S)).summable (by norm_num)
    have hval : ∀ k : Lat n, ‖ModSpace.toEllP n 2 S k‖ ^ (2 : ℝ) = 1 := fun k ↦ by
      have hev : Tinf.toDual (SchwartzSeq.single k 1) = S.toDual (SchwartzSeq.single k 1) :=
        congrArg (fun D : SchwartzDual n ↦ D (SchwartzSeq.single k 1)) h
      rw [ModSpace.toEllP_symm_apply finf] at hev
      have h1 : (finf k : ℂ) = 1 := rfl
      rw [h1, ← ModSpace.toEllP_apply (n := n) (p := 2) S k] at hev
      have hn := congrArg norm hev
      simp only [norm_one] at hn
      rw [← hn]
      norm_num
    have hcomp : Summable fun m : ℕ ↦ ‖ModSpace.toEllP n 2 S (axis (m : ℤ))‖ ^ (2 : ℝ) :=
      hsum_S.comp_injective fun m₁ m₂ hm ↦ by exact_mod_cast haxis_inj hm
    simp_rw [hval] at hcomp
    have ht0 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
      simpa [Nat.cofinite_eq_atTop] using hcomp.tendsto_cofinite_zero
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht0)
  · obtain ⟨B, hB⟩ := (lp.memℓp (ModSpace.toEllP n ∞ S)).bddAbove
    let m : ℤ := Nat.ceil (max B 0) + 1
    have hev : T_dist (SchwartzSeq.single (axis m) 1) =
        S.toDual (SchwartzSeq.single (axis m) 1) :=
      congrArg (fun D : SchwartzDual n ↦ D (SchwartzSeq.single (axis m) 1)) h
    have hl : T_dist (SchwartzSeq.single (axis m) 1) = (m : ℂ) := by
      change (∑' k : Lat n, (k ⟨0, hn⟩ : ℂ) * SchwartzSeq.single (axis m) 1 k) = m
      rw [tsum_eq_single (axis m)]
      · simp [haxis_eval]
      · intro k hk; simp [hk]
    rw [hl, ← ModSpace.toEllP_apply (n := n) (p := ∞) S (axis m)] at hev
    have hm_le : |(m : ℝ)| ≤ B := by
      have hn := congrArg norm hev
      rw [Complex.norm_intCast] at hn
      rw [hn]
      exact hB ⟨axis m, rfl⟩
    have hm_gt : B < (m : ℝ) := by
      have h1 : B ≤ (Nat.ceil (max B 0) : ℝ) := (le_max_left B 0).trans (Nat.le_ceil _)
      simp only [m, Int.cast_add, Int.cast_natCast, Int.cast_one]
      linarith
    have hle := le_trans (le_abs_self (m : ℝ)) hm_le
    linarith

/-! ### 3. Duality $(M^p(\mathbb{Z}^n))' \simeq M^{p'}(\mathbb{Z}^n)$ for $1 \le p < \infty$ -/

/-- Canonical linear isometry equivalence
$\ell^p(\mathbb{Z}^n) \simeq L^p(\mathbb{Z}^n, \mathrm{count})$ for $1 \le p \le \infty$. -/
def ellPEquivLpCount (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ellP n p ≃ₗᵢ[ℂ] Lp ℂ p (Measure.count : Measure (Lat n)) where
  toFun f := ((memLp_count_iff_memℓp (⇑f) Fact.out).mpr (lp.memℓp f)).toLp (⇑f)
  invFun u := ⟨⇑u, (memLp_count_iff_memℓp (⇑u) Fact.out).mp (Lp.memLp u)⟩
  map_add' f₁ f₂ := by
    apply Lp.ext
    have ha := ((memLp_count_iff_memℓp (⇑(f₁ + f₂)) Fact.out).mpr (lp.memℓp (f₁ + f₂))).coeFn_toLp
    have h1 := ((memLp_count_iff_memℓp (⇑f₁) Fact.out).mpr (lp.memℓp f₁)).coeFn_toLp
    have h2 := ((memLp_count_iff_memℓp (⇑f₂) Fact.out).mpr (lp.memℓp f₂)).coeFn_toLp
    let u₁ := ((memLp_count_iff_memℓp (⇑f₁) Fact.out).mpr (lp.memℓp f₁)).toLp (⇑f₁)
    let u₂ := ((memLp_count_iff_memℓp (⇑f₂) Fact.out).mpr (lp.memℓp f₂)).toLp (⇑f₂)
    have hadd := Lp.coeFn_add u₁ u₂
    filter_upwards [ha, h1, h2, hadd] with k hka hk1 hk2 hkadd
    calc (MemLp.toLp (⇑(f₁ + f₂)) _ : Lat n → ℂ) k
        = (f₁ + f₂) k := hka
      _ = f₁ k + f₂ k := by simp
      _ = (u₁ : Lat n → ℂ) k + (u₂ : Lat n → ℂ) k := by rw [← hk1, ← hk2]
      _ = ((u₁ + u₂ : Lp ℂ p (Measure.count : Measure (Lat n))) : Lat n → ℂ) k := hkadd.symm
  map_smul' c f := by
    apply Lp.ext
    have hs := ((memLp_count_iff_memℓp (⇑(c • f)) Fact.out).mpr (lp.memℓp (c • f))).coeFn_toLp
    have h1 := ((memLp_count_iff_memℓp (⇑f) Fact.out).mpr (lp.memℓp f)).coeFn_toLp
    let u := ((memLp_count_iff_memℓp (⇑f) Fact.out).mpr (lp.memℓp f)).toLp (⇑f)
    have hsmul := Lp.coeFn_smul c u
    filter_upwards [hs, h1, hsmul] with k hks hk1 hksmul
    calc (MemLp.toLp (⇑(c • f)) _ : Lat n → ℂ) k
        = (c • f) k := hks
      _ = c * f k := by simp
      _ = c * (u : Lat n → ℂ) k := by rw [← hk1]
      _ = ((c • u : Lp ℂ p (Measure.count : Measure (Lat n))) : Lat n → ℂ) k := by
          rw [hksmul]; rfl
  left_inv f := by
    ext k
    have hae := ((memLp_count_iff_memℓp (⇑f) Fact.out).mpr (lp.memℓp f)).coeFn_toLp
    exact (Measure.ae_count_iff.mp hae) k
  right_inv u := by
    apply Lp.ext
    have hae := ((memLp_count_iff_memℓp (⇑u) Fact.out).mpr ((memLp_count_iff_memℓp (⇑u) Fact.out).mp
      (Lp.memLp u))).coeFn_toLp
    filter_upwards [hae] with k hk
    exact hk
  norm_map' f := by
    have hmem := (memLp_count_iff_memℓp (⇑f) Fact.out).mpr (lp.memℓp f)
    change ‖hmem.toLp (⇑f)‖ = ‖f‖
    rw [Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp, eLpNorm_count_eq_ofReal_norm f,
      ENNReal.toReal_ofReal (norm_nonneg f)]

@[simp]
theorem ellPEquivLpCount_apply {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : ellP n p) (k : Lat n) :
    (ellPEquivLpCount n p f : Lat n → ℂ) k = f k := by
  have hae := ((memLp_count_iff_memℓp (⇑f) Fact.out).mpr (lp.memℓp f)).coeFn_toLp
  exact (Measure.ae_count_iff.mp hae) k

@[simp]
theorem ellPEquivLpCount_symm_apply {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Lp ℂ p (Measure.count : Measure (Lat n))) (k : Lat n) :
    (ellPEquivLpCount n p).symm u k = (u : Lat n → ℂ) k := by
  rw [ellPEquivLpCount]; rfl

private def strongDualCongr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) :
    StrongDual ℂ E ≃ₗᵢ[ℂ] StrongDual ℂ F where
  toFun φ := φ.comp e.symm.toLinearIsometry.toContinuousLinearMap
  invFun ψ := ψ.comp e.toLinearIsometry.toContinuousLinearMap
  map_add' φ₁ φ₂ := by ext x; simp
  map_smul' c φ := by ext x; simp
  left_inv φ := by ext x; simp
  right_inv ψ := by ext y; simp
  norm_map' φ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
      have h := φ.le_opNorm (e.symm y)
      simpa [e.symm.norm_map y] using h
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      have h := (φ.comp e.symm.toLinearIsometry.toContinuousLinearMap).le_opNorm (e x)
      simpa [e.norm_map x] using h

/-- **Duality of discrete modulation spaces** (`main.tex:236`):
for $1 \le p < \infty$ with Hölder conjugate $p'$ ($q$), there is a canonical linear isometry
equivalence $M^{p'}(\mathbb{Z}^n) \simeq (M^p(\mathbb{Z}^n))'$. -/
def ModSpace.toDualEquiv (n : ℕ) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (hp_top : p ≠ ∞) :
    ModSpace n q ≃ₗᵢ[ℂ] StrongDual ℂ (ModSpace n p) :=
  have : q.HolderConjugate p := hpq.symm
  ((ModSpace.toEllP n q).trans (ellPEquivLpCount n q)).trans
    ((MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ (Measure.count : Measure (Lat n)) q p
      hp_top).trans (strongDualCongr ((ModSpace.toEllP n p).trans (ellPEquivLpCount n p)).symm))

@[simp]
theorem ModSpace.toDualEquiv_apply {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (hp_top : p ≠ ∞) (G : ModSpace n q) (F : ModSpace n p) :
    ModSpace.toDualEquiv n hp_top G F =
      ∑' k : Lat n, ModSpace.toEllP n q G k * ModSpace.toEllP n p F k := by
  have : q.HolderConjugate p := hpq.symm
  rw [ModSpace.toDualEquiv, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply]
  change (MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ (Measure.count : Measure (Lat n)) q p
      hp_top (ellPEquivLpCount n q (ModSpace.toEllP n q G))).comp _ F = _
  rw [ContinuousLinearMap.comp_apply]
  have harg : (((ModSpace.toEllP n p).trans (ellPEquivLpCount n p)).symm.symm
      : ModSpace n p ≃ₗᵢ[ℂ] Lp ℂ p Measure.count).toLinearIsometry.toContinuousLinearMap F =
      ellPEquivLpCount n p (ModSpace.toEllP n p F) := by
    change ((ModSpace.toEllP n p).trans (ellPEquivLpCount n p)) F = _
    rfl
  change MeasureTheory.Lp.dualEquivOfHolderConjugate ℂ (Measure.count : Measure (Lat n)) q p
      hp_top (ellPEquivLpCount n q (ModSpace.toEllP n q G)) _ = _
  have harg' :
      strongDualCongr ((ModSpace.toEllP n p).trans (ellPEquivLpCount n p)).symm = _ := rfl
  simp only [LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.trans_apply]
  rw [MeasureTheory.Lp.dualEquivOfHolderConjugate_apply]
  have hint : Integrable (fun k : Lat n ↦
      (ellPEquivLpCount n q (ModSpace.toEllP n q G) : Lat n → ℂ) k *
        (ellPEquivLpCount n p (ModSpace.toEllP n p F) : Lat n → ℂ) k)
      (Measure.count : Measure (Lat n)) :=
    MeasureTheory.MemLp.integrable_mul (Lp.memLp _) (Lp.memLp _)
  rw [integral_countable hint]
  refine tsum_congr fun k ↦ ?_
  rw [MeasureTheory.count_real_singleton k, one_smul, ellPEquivLpCount_apply,
    ellPEquivLpCount_apply]

/-- Canonical sesquilinear $M^p$–$M^{p'}$ duality pairing
$\langle F, H \rangle = \sum_{k \in \mathbb{Z}^n} F(k) \overline{H(k)}$ for all
$1 \le p \le \infty$ and Hölder conjugate $p'$. -/
def ModSpace.pairing {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (F : ModSpace n p) (H : ModSpace n q) : ℂ :=
  ∑' k : Lat n, ModSpace.toEllP n p F k * conj (ModSpace.toEllP n q H k)

theorem ModSpace.pairing_def {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (F : ModSpace n p) (H : ModSpace n q) :
    ModSpace.pairing F H = ∑' k : Lat n, ModSpace.toEllP n p F k * conj (ModSpace.toEllP n q H k) :=
  by rw [ModSpace.pairing]

theorem ModSpace.norm_pairing_le {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [hpq : p.HolderConjugate q] (F : ModSpace n p) (H : ModSpace n q) :
    ‖ModSpace.pairing F H‖ ≤ ‖F‖ * ‖H‖ := by
  let hConjMem : Memℓp (fun k : Lat n ↦ conj (ModSpace.toEllP n q H k)) q := by
    have hmem := lp.memℓp (ModSpace.toEllP n q H)
    obtain rfl | rfl | hq := q.trichotomy
    · exact False.elim (not_lt.mpr (Fact.out : 1 ≤ (0 : ℝ≥0∞)) zero_lt_one)
    · refine memℓp_infty ?_
      obtain ⟨C, hC⟩ := hmem.bddAbove
      exact ⟨C, by rintro _ ⟨k, rfl⟩; simpa using hC ⟨k, rfl⟩⟩
    · refine memℓp_gen ?_
      simpa using hmem.summable hq
  let Hbar : ellP n q := ⟨fun k ↦ conj (ModSpace.toEllP n q H k), hConjMem⟩
  have hHbar_norm : ‖Hbar‖ = ‖H‖ := by
    rw [← (ModSpace.toEllP n q).norm_map H]
    have h1 : 1 ≤ q := Fact.out
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le h1).ne'
    rcases eq_or_ne q ∞ with rfl | hq_top
    · rw [lp.norm_eq_ciSup, lp.norm_eq_ciSup]
      congr 1; ext k; simp [Hbar]
    · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
      rw [lp.norm_eq_tsum_rpow hqr, lp.norm_eq_tsum_rpow hqr]
      have hts : (∑' k : Lat n, ‖Hbar k‖ ^ q.toReal) =
          ∑' k : Lat n, ‖ModSpace.toEllP n q H k‖ ^ q.toReal :=
        tsum_congr fun k ↦ by simp [Hbar]
      rw [hts]
  let u := ellPEquivLpCount n p (ModSpace.toEllP n p F)
  let v := ellPEquivLpCount n q Hbar
  have hint : Integrable (fun k : Lat n ↦ (u : Lat n → ℂ) k * (v : Lat n → ℂ) k)
      (Measure.count : Measure (Lat n)) :=
    MeasureTheory.MemLp.integrable_mul (Lp.memLp u) (Lp.memLp v)
  have hpair : ModSpace.pairing F H = MeasureTheory.Lp.toDual ℂ Measure.count p q u v := by
    rw [MeasureTheory.Lp.toDual_apply, integral_countable hint, ModSpace.pairing_def]
    refine tsum_congr fun k ↦ ?_
    rw [MeasureTheory.count_real_singleton k, one_smul, ellPEquivLpCount_apply,
      ellPEquivLpCount_apply]
  rw [hpair]
  calc ‖MeasureTheory.Lp.toDual ℂ (Measure.count : Measure (Lat n)) p q u v‖
      ≤ ‖MeasureTheory.Lp.toDual ℂ (Measure.count : Measure (Lat n)) p q u‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖u‖ * ‖v‖ := by rw [(MeasureTheory.Lp.toDual ℂ _ p q).norm_map]
    _ = ‖F‖ * ‖H‖ := by
        rw [(ellPEquivLpCount n p).norm_map, (ModSpace.toEllP n p).norm_map,
          (ellPEquivLpCount n q).norm_map, hHbar_norm]

/-! ### 4. Proposition 3.1 (`pro6`, `eq01`): Young's Convolution Inequality -/

/-- Phase space $\mathbb{Z}^n \times \mathbb{T}^n$ with `phaseMeas` is invariant under right
translation. -/
instance instIsAddRightInvariant_phaseMeas (n : ℕ) : (phaseMeas n).IsAddRightInvariant where
  map_add_right_eq_self a := by
    have hm_add : Measurable fun z : Lat n × Torus n ↦ z + a :=
      (measurable_fst.add measurable_const).prodMk (measurable_snd.add measurable_const)
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hm_add hs]
    have h1 : phaseMeas n ((fun z : Lat n × Torus n ↦ z + a) ⁻¹' s) =
        ∫⁻ z, ((fun z : Lat n × Torus n ↦ z + a) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) z
          ∂phaseMeas n := by
      rw [lintegral_indicator (hs.preimage hm_add)]; simp
    have h2 : phaseMeas n s =
        ∫⁻ z, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂phaseMeas n := by
      rw [lintegral_indicator hs]; simp
    rw [h1, h2]
    have hm1 : Measurable fun z : Lat n × Torus n ↦
        ((fun z : Lat n × Torus n ↦ z + a) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) z :=
      measurable_const.indicator (hs.preimage hm_add)
    have hm2 : Measurable fun z : Lat n × Torus n ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) z :=
      measurable_const.indicator hs
    rw [lintegral_phaseMeas hm1, lintegral_phaseMeas hm2]
    calc ∑' m : Lat n, ∫⁻ w : Torus n,
            ((fun z : Lat n × Torus n ↦ z + a) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) (m, w)
        = ∑' m : Lat n, ∫⁻ w : Torus n,
            s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (m + a.1, w + a.2) := by
          refine tsum_congr fun m ↦ lintegral_congr fun w ↦ ?_
          have hpt : (m, w) + a = (m + a.1, w + a.2) := rfl
          by_cases h : (m + a.1, w + a.2) ∈ s <;> simp [Set.indicator, hpt, h]
      _ = ∑' m : Lat n, ∫⁻ w : Torus n, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (m + a.1, w) := by
          refine tsum_congr fun m ↦ ?_
          exact lintegral_add_right_eq_self (fun w ↦ s.indicator (fun _ ↦ 1) (m + a.1, w)) a.2
      _ = ∑' m : Lat n, ∫⁻ w : Torus n, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (m, w) := by
          exact (Equiv.addRight a.1).tsum_eq fun m ↦ ∫⁻ w : Torus n, s.indicator (fun _ ↦ 1) (m, w)

private lemma measurableAdd₂_phase (n : ℕ) : MeasurableAdd₂ (Lat n × Torus n) where
  measurable_add := by
    change Measurable fun p : (Lat n × Torus n) × (Lat n × Torus n) ↦ (p.1.1 + p.2.1, p.1.2 + p.2.2)
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_of_countable (fun q : Lat n × Lat n ↦ q.1 + q.2)).comp
        (measurable_fst.fst.prodMk measurable_snd.fst)
    · exact (measurable_add : Measurable fun q : Torus n × Torus n ↦ q.1 + q.2).comp
        (measurable_fst.snd.prodMk measurable_snd.snd)

private lemma measurableNeg_phase (n : ℕ) : MeasurableNeg (Lat n × Torus n) where
  measurable_neg := by
    change Measurable fun p : Lat n × Torus n ↦ (-p.1, -p.2)
    exact ((measurable_of_countable (fun k : Lat n ↦ -k)).comp measurable_fst).prodMk
      continuous_snd.neg.measurable

/-- Phase-space convolution $(F * G)(m, w) = \sum_{l \in \mathbb{Z}^n} \int_{\mathbb{T}^n}
F(l, x) G(m - l, w - x)\,dx$ on $\mathbb{Z}^n \times \mathbb{T}^n$ (`main.tex:238-241`). -/
def phaseConv {n : ℕ} (F G : Lat n × Torus n → ℂ) : Lat n × Torus n → ℂ :=
  MeasureTheory.convolution F G (ContinuousLinearMap.mul ℂ ℂ) (phaseMeas n)

theorem phaseConv_apply_of_integrable {n : ℕ} {F G : Lat n × Torus n → ℂ} {m : Lat n}
    {w : Torus n} (h : Integrable (fun t : Lat n × Torus n ↦ F t * G ((m, w) - t)) (phaseMeas n)) :
    phaseConv F G (m, w) = ∑' l : Lat n, ∫ x : Torus n, F (l, x) * G (m - l, w - x) := by
  rw [phaseConv, MeasureTheory.convolution_def]
  exact integral_phaseMeas h

/-- **Proposition 3.1** (`pro6`, `eq01`, `main.tex:237-257`): for $F \in L^1(\mathbb{Z}^n \times
\mathbb{T}^n)$ and $G \in L^p(\mathbb{Z}^n \times \mathbb{T}^n)$ ($1 \le p \le \infty$),
$\|F * G\|_{L^p(\mathbb{Z}^n \times \mathbb{T}^n)} \le
\|F\|_{L^1(\mathbb{Z}^n \times \mathbb{T}^n)} \|G\|_{L^p(\mathbb{Z}^n \times \mathbb{T}^n)}$. -/
theorem prop3_1_young {n : ℕ} {F G : Lat n × Torus n → ℂ}
    (hF : AEStronglyMeasurable F (phaseMeas n)) (hG : AEStronglyMeasurable G (phaseMeas n))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (phaseConv F G) p (phaseMeas n) ≤
      eLpNorm F 1 (phaseMeas n) * eLpNorm G p (phaseMeas n) := by
  have : MeasurableAdd₂ (Lat n × Torus n) := measurableAdd₂_phase n
  have : MeasurableNeg (Lat n × Torus n) := measurableNeg_phase n
  have h := MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.mul ℂ ℂ) hF hG hp
  have hL : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_one.mpr ?_
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ ?_
    simp
  calc eLpNorm (phaseConv F G) p (phaseMeas n)
      = eLpNorm (MeasureTheory.convolution F G (ContinuousLinearMap.mul ℂ ℂ) (phaseMeas n)) p
          (phaseMeas n) := by rw [phaseConv]
    _ ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm F 1 (phaseMeas n) *
          eLpNorm G p (phaseMeas n) := h
    _ ≤ 1 * eLpNorm F 1 (phaseMeas n) * eLpNorm G p (phaseMeas n) := by gcongr
    _ = eLpNorm F 1 (phaseMeas n) * eLpNorm G p (phaseMeas n) := by rw [one_mul]

theorem phaseConv_memLp {n : ℕ} {F G : Lat n × Torus n → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hF : MemLp F 1 (phaseMeas n)) (hG : MemLp G p (phaseMeas n)) :
    MemLp (phaseConv F G) p (phaseMeas n) :=
  (prop3_1_young hF.aestronglyMeasurable hG.aestronglyMeasurable hp).trans_lt
    (ENNReal.mul_lt_top hF.eLpNorm_lt_top hG.eLpNorm_lt_top)

theorem prop3_1_young_norm {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (F : PhaseLp n 1) (G : PhaseLp n p) :
    (eLpNorm (phaseConv (⇑F) (⇑G)) p (phaseMeas n)).toReal ≤ ‖F‖ * ‖G‖ := by
  have hle := prop3_1_young (Lp.aestronglyMeasurable F) (Lp.aestronglyMeasurable G)
    (Fact.out : 1 ≤ p)
  have hF : eLpNorm (⇑F) 1 (phaseMeas n) = ENNReal.ofReal ‖F‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp F).eLpNorm_lt_top.ne]
  have hG : eLpNorm (⇑G) p (phaseMeas n) = ENNReal.ofReal ‖G‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp G).eLpNorm_lt_top.ne]
  rw [hF, hG, ← ENNReal.ofReal_mul (norm_nonneg F)] at hle
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg F) (norm_nonneg G)))

end Papers.arxiv_2202_10791

end
