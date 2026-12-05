module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Doust, Michael Leinert, Alan Stoneham,
   "The Banach algebras $AC(\sigma)$ and $BV(\sigma)$", arXiv:2206.00986,
   https://arxiv.org/abs/2206.00986, DOI: https://doi.org/10.1007/s00025-022-01788-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00986.BanachAlgebra
public import Papers.arxiv_2206_00986.ConvexJoin
public import Papers.arxiv_2206_00986.Subalgebras
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Papers.arxiv_2206_00986.ConstantOnLines
import Papers.arxiv_2206_00986.VariationFactor

/-!
# Planar and Berkson--Gillespie `BV` Algebras on the Unit Circle `𝕋`

Two-sided variation inequalities and reparametrization invariance relating `BV(𝕋)` and the
Berkson--Gillespie algebra `BV_{BG}(𝕋)` on the complex unit circle `𝕋` (`arXiv:2206.00986v1`),
under standard Lean axioms.

## Main declarations

* `oneUnitCircle`, `iUnitCircle`, `isCompact_unitCircle`, `isBounded_unitCircle`,
  `nonempty_unitCircle`, `CircleBVBG.instCompleteSpace`: geometry of `𝕋` and Banach completeness
  of `CircleBVBG`.
* `eCircleBGVar_le_two_mul_ePlanarVar`, `PlanarBV.toCircleBVBG`,
  `variation_charSingleton_oneUnitCircle`, `variation_toCircleBVBG_charSingleton_oneUnitCircle`,
  `variation_toCircleBVBG_charSingleton_eq_two_mul`: `var_𝕋(f) ≤ 2 var(f, 𝕋)`, bounded inclusion
  `BV(𝕋) →ₐ[ℂ] BV_{BG}(𝕋)`, and sharpness on `χ_{1}`.
* `IsCircleReparam.symm`, `eCircleBGVar_comp_circleReparam`, `vf_map_circleReparam`,
  `cvar_div_vf_comp_symm_map_circleReparam`, `ePlanarVar_comp_circleReparam`, `circleRotI`,
  `isCircleReparam_circleRotI`, `circleRotI_cvar_div_vf_ne`: reparametrization invariance and
  quarter-turn counterexample.
* `ePlanarVar_le_eCircleBGVar`, `MemCircleBVBG.memPlanarBV`, `memPlanarBV_unitCircle_iff`,
  `CircleBVBG.toPlanarBV`, `CircleBVBG.norm_toPlanarBV_le`: `var(f, 𝕋) ≤ var_𝕋(f)` and contractive
  inclusion `BV_{BG}(𝕋) →ₐ[ℂ] BV(𝕋)`.

## Source correspondence

* `acbv-sigma-arxiv_A.tex` (`arXiv:2206.00986v1`), Section 2.6
  (`bv-T1`, sharpness remark, `var-reparam`, `bv-T2`).

## Formalization Notes

* `var-reparam` (`acbv-sigma-arxiv_A.tex`, lines 646--654): part (3) writes
  $\mathrm{var}(f, S) = \mathrm{var}(f_\tau, S_\tau)$ with $f_\tau = f \circ \tau$ and
  $S_\tau = \tau(S)$, evaluating $f \circ \tau^2$ rather than $f$ (`circleRotI_cvar_div_vf_ne`
  gives $0 \ne 1$ for $f = \chi_{\{1\}}$, $S = [1, i]$, $\tau(z) = iz$). The repaired identity is
  $\mathrm{var}(f, S) = \mathrm{var}(f \circ \tau^{-1}, \tau(S))$
  (`cvar_div_vf_comp_symm_map_circleReparam`), yielding `ePlanarVar_comp_circleReparam`.
-/

public section

namespace Papers.arxiv_2206_00986

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### Basic geometry of `unitCircle` and completeness of `CircleBVBG` -/

/-- The basepoint `1 ∈ 𝕋` on the complex unit circle. -/
def oneUnitCircle : unitCircle := ⟨1, by simp⟩

@[simp, grind =] theorem coe_oneUnitCircle : (oneUnitCircle : ℂ) = 1 := by rfl

/-- The point `i ∈ 𝕋` on the complex unit circle. -/
def iUnitCircle : unitCircle := ⟨Complex.I, by simp⟩

@[simp, grind =] theorem coe_iUnitCircle : (iUnitCircle : ℂ) = Complex.I := by rfl

/-- The complex unit circle `𝕋` is compact. -/
theorem isCompact_unitCircle : IsCompact unitCircle := by
  rw [unitCircle_def]; exact isCompact_sphere (0 : ℂ) 1

/-- The complex unit circle `𝕋` is bounded. -/
theorem isBounded_unitCircle : Bornology.IsBounded unitCircle := isCompact_unitCircle.isBounded

/-- The complex unit circle `𝕋` is nonempty. -/
theorem nonempty_unitCircle : unitCircle.Nonempty := ⟨1, by simp⟩

private lemma continuous_circleExp : Continuous circleExp :=
  Continuous.subtype_mk (Complex.continuous_exp.comp
    (Complex.continuous_ofReal.mul continuous_const)) _

@[simp] private lemma circleExp_zero : circleExp 0 = oneUnitCircle :=
  Subtype.ext (by simp [coe_circleExp])

@[simp] private lemma circleExp_two_pi : circleExp (2 * Real.pi) = oneUnitCircle :=
  Subtype.ext (by simp [coe_circleExp])

private lemma circleExp_add_two_pi (θ : ℝ) : circleExp (θ + 2 * Real.pi) = circleExp θ :=
  Subtype.ext (by simp [coe_circleExp, add_mul, Complex.exp_add])

private lemma circleExp_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    circleExp (θ + k * (2 * Real.pi)) = circleExp θ :=
  Subtype.ext (by rw [coe_circleExp, coe_circleExp, Complex.exp_eq_exp_iff_exists_int]
                  exact ⟨k, by push_cast; ring⟩)

private lemma circleExp_eq_iff (x y : ℝ) :
    circleExp x = circleExp y ↔ ∃ k : ℤ, x = y + k * (2 * Real.pi) := by
  rw [Subtype.ext_iff, coe_circleExp, coe_circleExp, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by simpa [mul_assoc] using congrArg Complex.im hk⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk]; push_cast; ring⟩⟩

private lemma circleExp_injOn_of_sub_lt {s : Set ℝ}
    (hs : ∀ x ∈ s, ∀ y ∈ s, |x - y| < 2 * Real.pi) : Set.InjOn circleExp s := fun x hx y hy h ↦ by
  obtain ⟨k, hk⟩ := (circleExp_eq_iff x y).mp h
  have habs := hs x hx y hy
  rw [show x - y = (k : ℝ) * (2 * Real.pi) by linarith, abs_mul,
    abs_of_pos Real.two_pi_pos] at habs
  have hkb := abs_lt.mp (show |(k : ℝ)| < 1 by nlinarith [Real.two_pi_pos])
  have hk1 : (-1 : ℤ) < k := by exact_mod_cast hkb.1
  have hk2 : k < (1 : ℤ) := by exact_mod_cast hkb.2
  simp [hk, show k = 0 by omega]

private lemma exists_angle_mem_Ico (a : ℝ) (z : unitCircle) :
    ∃ θ ∈ Set.Ico a (a + 2 * Real.pi), circleExp θ = z := by
  obtain ⟨θ₀, hθ₀⟩ := (Complex.norm_eq_one_iff z.1).mp (mem_unitCircle.mp z.2)
  let k : ℤ := ⌊(θ₀ - a) / (2 * Real.pi)⌋
  have hk_le := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((θ₀ - a) / (2 * Real.pi)))
  have hk_lt := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one ((θ₀ - a) / (2 * Real.pi)))
  exact ⟨θ₀ - k * (2 * Real.pi), ⟨by linarith, by linarith⟩,
    (show circleExp (θ₀ - k * (2 * Real.pi)) = circleExp θ₀ by
      simpa [sub_eq_add_neg] using circleExp_add_int_mul_two_pi θ₀ (-k)).trans (Subtype.ext hθ₀)⟩

private lemma line_inter_unitCircle_le_two (ℓ : PlanarLine) {z₁ z₂ z₃ : ℂ}
    (h₁ : z₁ ∈ (ℓ : Set ℂ) ∧ z₁ ∈ unitCircle) (h₂ : z₂ ∈ (ℓ : Set ℂ) ∧ z₂ ∈ unitCircle)
    (h₃ : z₃ ∈ (ℓ : Set ℂ) ∧ z₃ ∈ unitCircle) : z₁ = z₂ ∨ z₂ = z₃ ∨ z₁ = z₃ := by
  obtain ⟨p, v, _, hv, hmem⟩ := ℓ.exists_mem_and_dir
  obtain ⟨t₁, rfl⟩ := (hmem z₁).mp h₁.1; obtain ⟨t₂, rfl⟩ := (hmem z₂).mp h₂.1
  obtain ⟨t₃, rfl⟩ := (hmem z₃).mp h₃.1
  have hv_sq : 0 < v.re ^ 2 + v.im ^ 2 := by
    have hns := Complex.normSq_eq_norm_sq v; rw [Complex.normSq_apply] at hns
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hv)]
  let a : ℝ := v.re ^ 2 + v.im ^ 2; let b : ℝ := 2 * (p.re * v.re + p.im * v.im)
  let d : ℝ := p.re ^ 2 + p.im ^ 2 - 1
  have hq : ∀ t : ℝ, p + t • v ∈ unitCircle → a * t ^ 2 + b * t + d = 0 := fun t ht ↦ by
    have hns := Complex.normSq_eq_norm_sq (p + t • v)
    rw [mem_unitCircle.mp ht, one_pow, Complex.normSq_apply] at hns
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im] at hns; dsimp [a, b, d]; nlinarith
  have hvand : (t₁ - t₂) * (t₂ - t₃) * (t₃ - t₁) * a =
      -((t₂ - t₃) * (a * t₁ ^ 2 + b * t₁ + d) + (t₃ - t₁) * (a * t₂ ^ 2 + b * t₂ + d) +
        (t₁ - t₂) * (a * t₃ ^ 2 + b * t₃ + d)) := by ring
  rw [hq t₁ h₁.2, hq t₂ h₂.2, hq t₃ h₃.2] at hvand
  rcases mul_eq_zero.mp ((mul_eq_zero.mp (by linarith :
      (t₁ - t₂) * (t₂ - t₃) * (t₃ - t₁) * a = 0)).resolve_right hv_sq.ne') with h1223 | h31
  · rcases mul_eq_zero.mp h1223 with h12 | h23
    · exact Or.inl (by rw [sub_eq_zero.mp h12])
    · exact Or.inr (Or.inl (by rw [sub_eq_zero.mp h23]))
  · exact Or.inr (Or.inr (by rw [sub_eq_zero.mp h31]))

namespace CircleBVBG

@[simp, grind =] theorem ofReal_supNorm (f : CircleBVBG) :
    ENNReal.ofReal f.supNorm = eSupNorm (σ := unitCircle) f :=
  ENNReal.ofReal_toReal f.eSupNorm_ne_top

@[simp, grind =] theorem ofReal_variation (f : CircleBVBG) :
    ENNReal.ofReal f.variation = eCircleBGVar f := ENNReal.ofReal_toReal f.eCircleBGVar_ne_top

theorem supNorm_le_norm (f : CircleBVBG) : f.supNorm ≤ ‖f‖ := by
  rw [norm_def]; linarith [f.variation_nonneg]

theorem variation_le_norm (f : CircleBVBG) : f.variation ≤ ‖f‖ := by
  rw [norm_def]; linarith [f.supNorm_nonneg]

theorem norm_apply_le_norm (f : CircleBVBG) (z : unitCircle) : ‖f z‖ ≤ ‖f‖ :=
  (f.norm_apply_le_supNorm z).trans f.supNorm_le_norm

private lemma eSupNorm_and_eCircleBGVar_sub_le_of_cauchy_tail {u : ℕ → CircleBVBG}
    {f : unitCircle → ℂ} (hpt : ∀ z : unitCircle, Tendsto (fun j ↦ u j z) atTop (𝓝 (f z)))
    {k N : ℕ} {M : ℝ} (hM : ∀ j ≥ N, ‖u j - u k‖ ≤ M) :
    eSupNorm (σ := unitCircle) (f - ⇑(u k)) ≤ ENNReal.ofReal M ∧
      eCircleBGVar (f - ⇑(u k)) ≤ ENNReal.ofReal M := by
  refine ⟨eSupNorm_le_iff.mpr fun z ↦ ?_, ?_⟩
  · have hle : ‖(f - ⇑(u k)) z‖ ≤ M := by
      refine le_of_tendsto (((hpt z).sub tendsto_const_nhds).norm) ?_
      filter_upwards [eventually_ge_atTop N] with j hj
      exact ((u j - u k).norm_apply_le_norm z).trans (hM j hj)
    rw [show (‖(f - ⇑(u k)) z‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖(f - ⇑(u k)) z‖ from
      (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)).symm]
    exact ENNReal.ofReal_le_ofReal hle
  · rw [eCircleBGVar_def]; refine iSup_le fun ⟨n, w, hw, hws⟩ ↦ ?_
    have htend : ∀ s : Finset ℕ, Tendsto
        (fun j ↦ ∑ i ∈ s, ‖(u j - u k) (circleExp (w (i + 1))) - (u j - u k) (circleExp (w i))‖)
        atTop (𝓝 (∑ i ∈ s,
          ‖(f - ⇑(u k)) (circleExp (w (i + 1))) - (f - ⇑(u k)) (circleExp (w i))‖)) := fun s ↦ by
      classical
      refine Finset.induction_on s (by simp) fun i s hi ih ↦ ?_
      simp only [Finset.sum_insert hi]
      exact ((((hpt _).sub tendsto_const_nhds).sub
        ((hpt _).sub tendsto_const_nhds)).norm).add ih
    have hsum_real : (∑ i ∈ Finset.range n,
        ‖(f - ⇑(u k)) (circleExp (w (i + 1))) - (f - ⇑(u k)) (circleExp (w i))‖) ≤ M := by
      refine le_of_tendsto (htend (Finset.range n)) ?_
      filter_upwards [eventually_ge_atTop N] with j hj
      have hvar_le : ENNReal.ofReal (∑ i ∈ Finset.range n,
          ‖(u j - u k) (circleExp (w (i + 1))) - (u j - u k) (circleExp (w i))‖) ≤
          eCircleBGVar ⇑(u j - u k) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _, eCircleBGVar_def]
        exact (Finset.sum_congr rfl fun i _ ↦ by rw [edist_dist, dist_eq_norm]).le.trans
          (eVariationOn.sum_le (f := fun θ ↦ (u j - u k) (circleExp θ)) hw hws)
      rw [← (u j - u k).ofReal_variation] at hvar_le
      exact ((ENNReal.ofReal_le_ofReal_iff (u j - u k).variation_nonneg).mp hvar_le).trans
        ((u j - u k).variation_le_norm.trans (hM j hj))
    rw [show (∑ i ∈ Finset.range n,
        edist ((f - ⇑(u k)) (circleExp (w (i + 1)))) ((f - ⇑(u k)) (circleExp (w i)))) =
        ENNReal.ofReal (∑ i ∈ Finset.range n,
          ‖(f - ⇑(u k)) (circleExp (w (i + 1))) - (f - ⇑(u k)) (circleExp (w i))‖) by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [edist_dist, dist_eq_norm]]
    exact ENNReal.ofReal_le_ofReal hsum_real

/-- `CircleBVBG` is complete, hence a commutative Banach `ℂ`-algebra. -/
instance instCompleteSpace : CompleteSpace CircleBVBG := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt : ∀ z : unitCircle, CauchySeq (fun k ↦ u k z) := fun z ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      refine ⟨N, fun j hj k hk ↦ ?_⟩; rw [dist_eq_norm]
      exact ((u j - u k).norm_apply_le_norm z).trans_lt (by simpa [dist_eq_norm] using hN j hj k hk)
  choose f hf_pt using fun z : unitCircle ↦ cauchySeq_tendsto_of_complete (hpt z)
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  obtain ⟨hsup₁, hvar₁⟩ := eSupNorm_and_eCircleBGVar_sub_le_of_cauchy_tail hf_pt
    (k := N₀) (N := N₀) (M := 1) fun j hj ↦ by rw [← dist_eq_norm]; exact (hN₀ j hj N₀ le_rfl).le
  let F : CircleBVBG := ⟨f - ⇑(u N₀),
    ⟨hsup₁.trans_lt ENNReal.ofReal_lt_top, hvar₁.trans_lt ENNReal.ofReal_lt_top⟩⟩ + u N₀
  have hF_coe : (F : unitCircle → ℂ) = f := funext fun z ↦ sub_add_cancel (f z) (u N₀ z)
  refine ⟨F, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 3) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨hsup, hvar⟩ := eSupNorm_and_eCircleBGVar_sub_le_of_cauchy_tail hf_pt
    (k := k) (N := N) (M := ε / 3) fun j hj ↦ by rw [← dist_eq_norm]; exact (hN j hj k hk).le
  have hsub_coe : (⇑(F - u k) : unitCircle → ℂ) = f - ⇑(u k) :=
    funext fun z ↦ by change F z - u k z = f z - u k z; rw [← hF_coe]
  have hsup_real : (F - u k).supNorm ≤ ε / 3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((F - u k).ofReal_supNorm.trans_le (hsub_coe ▸ hsup))
  have hvar_real : (F - u k).variation ≤ ε / 3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((F - u k).ofReal_variation.trans_le (hsub_coe ▸ hvar))
  rw [dist_comm, dist_eq_norm, norm_def]; linarith

end CircleBVBG

/-! ### `BV(𝕋) ⊆ BV_{BG}(𝕋)` and sharpness on `χ_{1}` -/

private lemma exists_root_in_Ioc_of_sOppSide {ℓ : PlanarLine} {a b : ℝ} (hab : a < b)
    (hopp : ℓ.SOppSide (circleExp a) (circleExp b)) :
    ∃ ρ ∈ Set.Ioc a b, (circleExp ρ : ℂ) ∈ ℓ := by
  obtain ⟨u, _, c, hmem, hopp_iff⟩ := ℓ.exists_unit_normal
  let g : ℝ → ℝ := fun θ ↦ inner ℝ u (circleExp θ : ℂ) - c
  have hg_cont : Continuous g := ((innerSL ℝ u).continuous.comp
    (continuous_subtype_val.comp continuous_circleExp)).sub continuous_const
  have hprod : g a * g b < 0 := (hopp_iff _ _).mp hopp
  have hga_ne : g a ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hprod; exact lt_irrefl 0 hprod
  have hroot : (0 : ℝ) ∈ g '' Set.Icc a b := by
    rcases lt_or_gt_of_ne hga_ne with hga | hga
    · exact intermediate_value_Icc hab.le hg_cont.continuousOn ⟨hga.le, by nlinarith⟩
    · exact intermediate_value_Icc' hab.le hg_cont.continuousOn ⟨by nlinarith, hga.le⟩
  obtain ⟨ρ, hρ_Icc, hρ0⟩ := hroot
  exact ⟨ρ, ⟨lt_of_le_of_ne hρ_Icc.1 fun h ↦ hga_ne (h ▸ hρ0), hρ_Icc.2⟩,
    (hmem _).mpr (sub_eq_zero.mp hρ0)⟩

private lemma vfLine_circleExp_strictMono_le {M N : ℕ} (hM : 1 ≤ M)
    {Θ : Fin (M + 1) → ℝ} (hΘ : StrictMono Θ) (hΘ0 : Θ 0 = 0)
    (hΘlast : Θ (Fin.last M) = 2 * Real.pi * N) (ℓ : PlanarLine) :
    vfLine (List.ofFn fun k : Fin (M + 1) ↦ (circleExp (Θ k) : ℂ)) ℓ ≤ 2 * N + 1 := by
  classical
  set L : List ℂ := List.ofFn fun k : Fin (M + 1) ↦ (circleExp (Θ k) : ℂ)
  have hL_len : L.length = M + 1 := List.length_ofFn
  rw [vfLine_eq_card_filter (by omega) ℓ]
  let C : Finset (Fin M) := Finset.univ.filter fun j : Fin M ↦
    IsCrossingSegment L ℓ j.val ∧ ¬ (j.val = 0 ∧ L[0]'(by omega) ∈ ℓ)
  have hcard_le : (Finset.univ.filter fun j : Fin (L.length - 1) ↦
      IsCrossingSegment L ℓ j.val).card ≤ C.card + 1 := by
    let cb : Fin (L.length - 1) ↪ Fin M := ⟨fun j ↦ ⟨j.val, by omega⟩, fun _ _ h ↦
      Fin.ext (Fin.mk.inj h)⟩
    have hsub : (Finset.univ.filter fun j : Fin (L.length - 1) ↦
        IsCrossingSegment L ℓ j.val).map cb ⊆ insert ⟨0, hM⟩ C := fun k hk ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
      rw [Finset.mem_filter] at hj; rw [Finset.mem_insert]
      by_cases h0 : j.val = 0 ∧ L[0]'(by omega) ∈ ℓ
      · exact Or.inl (Fin.ext h0.1)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2, h0⟩)
    exact (Finset.card_map cb).symm.trans_le
      ((Finset.card_le_card hsub).trans (Finset.card_insert_le _ _))
  have hex_root : ∀ j ∈ C, ∃ ρ ∈ Set.Ioc (Θ j.castSucc) (Θ j.succ), (circleExp ρ : ℂ) ∈ ℓ := by
    intro j hj; obtain ⟨_, hj_cross, hj_not0⟩ := Finset.mem_filter.mp hj
    obtain ⟨_, hopp | ⟨hj0, hm0⟩ | ⟨_, hm1⟩⟩ := (isCrossingSegment_iff L ℓ j.val).mp hj_cross
    · simp only [L, List.getElem_ofFn] at hopp
      exact exists_root_in_Ioc_of_sOppSide (hΘ Fin.castSucc_lt_succ) hopp
    · exact absurd ⟨hj0, by simpa [hj0] using hm0⟩ hj_not0
    · simp only [L, List.getElem_ofFn] at hm1
      exact ⟨Θ j.succ, ⟨hΘ Fin.castSucc_lt_succ, le_rfl⟩, hm1⟩
  choose ρ hρ_mem hρ_line using fun j : C ↦ hex_root j.1 j.2
  have hρ_bounds : ∀ j : C, 0 < ρ j ∧ ρ j ≤ 2 * Real.pi * N := fun j ↦
    ⟨(hΘ0 ▸ hΘ.monotone (Fin.zero_le j.1.castSucc)).trans_lt (hρ_mem j).1,
      (hρ_mem j).2.trans (hΘlast ▸ hΘ.monotone (Fin.le_last j.1.succ))⟩
  have hρ_inj : Function.Injective ρ := fun a b hab ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (Subtype.val_injective.ne hne) with hlt | hgt
    · linarith [hΘ.monotone (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hlt) :
        a.1.succ ≤ b.1.castSucc), (hρ_mem a).2, (hρ_mem b).1]
    · linarith [hΘ.monotone (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hgt) :
        b.1.succ ≤ a.1.castSucc), (hρ_mem b).2, (hρ_mem a).1]
  let period : C → Fin N := fun j ↦
    let q : ℤ := ⌈ρ j / (2 * Real.pi)⌉ - 1
    have : (1 : ℤ) ≤ ⌈ρ j / (2 * Real.pi)⌉ :=
      Int.one_le_ceil_iff.mpr (div_pos (hρ_bounds j).1 Real.two_pi_pos)
    have : ⌈ρ j / (2 * Real.pi)⌉ ≤ (N : ℤ) := Int.ceil_le.mpr
      ((div_le_iff₀ Real.two_pi_pos).mpr (by push_cast; linarith [(hρ_bounds j).2]))
    ⟨q.toNat, by omega⟩
  have hρ_per : ∀ j : C,
      ρ j ∈ Set.Ioc (2 * Real.pi * (period j).val) (2 * Real.pi * ((period j).val + 1)) := by
    intro j; set ci : ℤ := ⌈ρ j / (2 * Real.pi)⌉
    have hc1 : 1 ≤ ci := Int.one_le_ceil_iff.mpr (div_pos (hρ_bounds j).1 Real.two_pi_pos)
    have hp_cast : ((period j).val : ℝ) = (ci : ℝ) - 1 := by
      exact_mod_cast Int.toNat_of_nonneg (a := ci - 1) (by omega)
    have hlt_div : (ci : ℝ) - 1 < ρ j / (2 * Real.pi) := by
      linarith [Int.ceil_lt_add_one (ρ j / (2 * Real.pi))]
    rw [hp_cast]
    exact ⟨by nlinarith [(lt_div_iff₀ Real.two_pi_pos).mp hlt_div, Real.two_pi_pos],
      by nlinarith [(div_le_iff₀ Real.two_pi_pos).mp (Int.le_ceil (ρ j / (2 * Real.pi))),
        Real.two_pi_pos]⟩
  have hfiber : ∀ q : Fin N, (Finset.univ.filter fun j : C ↦ period j = q).card ≤ 2 := fun q ↦ by
    by_contra! hgt2
    obtain ⟨a, ha, b, hb, c, hc, hab_ne, hac_ne, hbc_ne⟩ := Finset.two_lt_card.mp hgt2
    rw [Finset.mem_filter] at ha hb hc
    let Iq := Set.Ioc (2 * Real.pi * (q.val : ℝ)) (2 * Real.pi * ((q.val : ℝ) + 1))
    have hIq : Set.InjOn circleExp Iq := circleExp_injOn_of_sub_lt fun x hx y hy ↦
      abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    have ha_I : ρ a ∈ Iq := by simpa only [Iq, ha.2] using hρ_per a
    have hb_I : ρ b ∈ Iq := by simpa only [Iq, hb.2] using hρ_per b
    have hc_I : ρ c ∈ Iq := by simpa only [Iq, hc.2] using hρ_per c
    rcases line_inter_unitCircle_le_two ℓ ⟨hρ_line a, (circleExp (ρ a)).2⟩
      ⟨hρ_line b, (circleExp (ρ b)).2⟩ ⟨hρ_line c, (circleExp (ρ c)).2⟩ with hab | hbc | hac
    · exact hab_ne (hρ_inj (hIq ha_I hb_I (Subtype.ext hab)))
    · exact hbc_ne (hρ_inj (hIq hb_I hc_I (Subtype.ext hbc)))
    · exact hac_ne (hρ_inj (hIq ha_I hc_I (Subtype.ext hac)))
  have hC_card : C.card ≤ 2 * N := by
    rw [← Fintype.card_coe C, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := period) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    exact (Finset.sum_le_sum fun q _ ↦ hfiber q).trans_eq (by simp [mul_comm])
  omega

private lemma cvar_ofFn_unitCircle (f : unitCircle → ℂ) {n : ℕ} (v : Fin (n + 1) → unitCircle) :
    cvar f (List.ofFn v) = ∑ i : Fin n, ‖f (v i.succ) - f (v i.castSucc)‖ := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, cvar_cons_cons, ← List.ofFn_succ (f := fun i ↦ v i.succ),
      ih (fun i ↦ v i.succ), Fin.sum_univ_succ]; rfl

private lemma sum_strictMono_le_two_mul (f : unitCircle → ℂ) {V : ℝ} (hV0 : 0 ≤ V)
    (hV : ∀ S : List unitCircle, S ≠ [] → cvar f S / (vf (S.map Subtype.val) : ℝ) ≤ V)
    {m : ℕ} (hm : 1 ≤ m) {P : Fin (m + 1) → ℝ} (hP : StrictMono P)
    (hP0 : P 0 = 0) (hPm : P (Fin.last m) = 2 * Real.pi) :
    (∑ r : Fin m, ‖f (circleExp (P r.succ)) - f (circleExp (P r.castSucc))‖) ≤ 2 * V := by
  set C_P : ℝ := ∑ r : Fin m, ‖f (circleExp (P r.succ)) - f (circleExp (P r.castSucc))‖
  have hN_bound : ∀ N : ℕ, 1 ≤ N → (N : ℝ) * C_P ≤ (2 * (N : ℝ) + 1) * V := fun N hN ↦ by
    let Θ : Fin (N * m + 1) → ℝ := fun k ↦ if k.val < N * m then
      2 * Real.pi * ((k.val / m : ℕ) : ℝ) + P (⟨k.val % m, Nat.mod_lt k.val hm⟩ : Fin m).castSucc
      else 2 * Real.pi * (N : ℝ)
    have hstep : ∀ j : Fin (N * m), Θ j.castSucc < Θ j.succ ∧
        circleExp (Θ j.castSucc) =
          circleExp (P (⟨j.val % m, Nat.mod_lt j.val hm⟩ : Fin m).castSucc) ∧
        circleExp (Θ j.succ) =
          circleExp (P (⟨j.val % m, Nat.mod_lt j.val hm⟩ : Fin m).succ) := fun j ↦ by
      set q : ℕ := j.val / m; set r : ℕ := j.val % m
      have hj_eq : m * q + r = j.val := Nat.div_add_mod j.val m
      let rf : Fin m := ⟨r, Nat.mod_lt j.val hm⟩
      have hΘ_lo : Θ j.castSucc = 2 * Real.pi * (q : ℝ) + P rf.castSucc := by
        simp [Θ, j.isLt, q, rf, r]
      have hexp_lo : circleExp (Θ j.castSucc) = circleExp (P rf.castSucc) := by
        rw [hΘ_lo, show 2 * Real.pi * (q : ℝ) + P rf.castSucc = P rf.castSucc +
          (q : ℤ) * (2 * Real.pi) by push_cast; ring, circleExp_add_int_mul_two_pi]
      by_cases hr1 : r + 1 < m
      · have hq_lt : q < N := by
          by_contra! hge; linarith [j.isLt, hj_eq, show N * m ≤ m * q + r by nlinarith]
        have hj1_lt : j.val + 1 < N * m := by nlinarith [hj_eq]
        have hΘ_hi : Θ j.succ = 2 * Real.pi * (q : ℝ) + P rf.succ := by
          dsimp [Θ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj1_lt h]; congr 2
          · exact_mod_cast (show (j.val + 1) / m = q by
              rw [show j.val + 1 = r + 1 + m * q by linarith,
                Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hr1, zero_add])
          · refine Fin.ext ?_; dsimp
            rw [show j.val + 1 = r + 1 + m * q by linarith,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1]
        refine ⟨by linarith [hΘ_lo, hΘ_hi, hP (Fin.castSucc_lt_succ (i := rf))], hexp_lo, ?_⟩
        rw [hΘ_hi, show 2 * Real.pi * (q : ℝ) + P rf.succ =
          P rf.succ + (q : ℤ) * (2 * Real.pi) by push_cast; ring, circleExp_add_int_mul_two_pi]
      · have hr_lt : r < m := Nat.mod_lt j.val hm
        have hr_eq : r + 1 = m := by omega
        have hj1_eq : j.val + 1 = m * (q + 1) := by nlinarith
        have hΘ_hi : Θ j.succ = 2 * Real.pi * ((q + 1 : ℕ) : ℝ) := by
          dsimp [Θ]; split_ifs with hj1_lt
          · have hq1 : (j.val + 1) / m = q + 1 := by rw [hj1_eq, Nat.mul_div_right _ hm]
            have hm0 : (j.val + 1) % m = 0 := by rw [hj1_eq, Nat.mul_mod_right]
            have hfc : (⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m).castSucc = 0 :=
              Fin.ext (by dsimp; rw [hm0])
            change 2 * Real.pi * (((j.val + 1) / m : ℕ) : ℝ) +
              P (⟨(j.val + 1) % m, Nat.mod_lt _ hm⟩ : Fin m).castSucc =
              2 * Real.pi * ((q + 1 : ℕ) : ℝ)
            rw [hq1, hfc, hP0, add_zero]
          · rw [show q + 1 = N by nlinarith [j.isLt]]
        have hrf_succ : rf.succ = Fin.last m := Fin.ext hr_eq
        refine ⟨by rw [hΘ_lo, hΘ_hi]; push_cast
                   linarith [hPm ▸ hrf_succ ▸ hP (Fin.castSucc_lt_succ (i := rf))], hexp_lo, ?_⟩
        rw [hΘ_hi, hrf_succ, hPm, show 2 * Real.pi * ((q + 1 : ℕ) : ℝ) =
          0 + ((q + 1 : ℕ) : ℤ) * (2 * Real.pi) by push_cast; ring,
          circleExp_add_int_mul_two_pi, circleExp_zero, circleExp_two_pi]
    let S_N : List unitCircle := List.ofFn fun k : Fin (N * m + 1) ↦ circleExp (Θ k)
    have hS_ne : S_N ≠ [] := by simp [S_N]
    have hvf_le : vf (S_N.map Subtype.val) ≤ 2 * N + 1 := by
      rw [show S_N.map Subtype.val = List.ofFn fun k : Fin (N * m + 1) ↦ (circleExp (Θ k) : ℂ) by
        simp [S_N, List.map_ofFn, Function.comp_def]]
      refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨ℓ, rfl⟩
      exact vfLine_circleExp_strictMono_le (Nat.mul_pos hN hm)
        (Fin.strictMono_iff_lt_succ.mpr fun j ↦ (hstep j).1)
        (by simp [Θ, Nat.mul_pos hN hm, hP0]) (by simp [Θ]) ℓ
    have hcvar_eq : cvar f S_N = (N : ℝ) * C_P := by
      rw [cvar_ofFn_unitCircle, ← Equiv.sum_comp finProdFinEquiv]
      have hterm : ∀ p : Fin N × Fin m,
          ‖f (circleExp (Θ (finProdFinEquiv p).succ)) -
            f (circleExp (Θ (finProdFinEquiv p).castSucc))‖ =
          ‖f (circleExp (P p.2.succ)) - f (circleExp (P p.2.castSucc))‖ := fun ⟨q, r⟩ ↦ by
        rw [(hstep (finProdFinEquiv (q, r))).2.1, (hstep (finProdFinEquiv (q, r))).2.2,
          show (⟨(finProdFinEquiv (q, r)).val % m, Nat.mod_lt _ hm⟩ : Fin m) = r from
            Fin.ext (by dsimp [finProdFinEquiv]; rw [add_comm, Nat.mul_add_mod,
              Nat.mod_eq_of_lt r.isLt])]
      simp_rw [hterm, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; rfl
    have hvf_pos : (0 : ℝ) < (vf (S_N.map Subtype.val) : ℝ) := by
      exact_mod_cast vf_pos_of_ne_nil (fun h ↦ hS_ne (List.map_eq_nil_iff.mp h))
    have hvf_cast : (vf (S_N.map Subtype.val) : ℝ) ≤ 2 * (N : ℝ) + 1 := by exact_mod_cast hvf_le
    nlinarith [(div_le_iff₀ hvf_pos).mp (hV S_N hS_ne)]
  by_contra! hgt
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (V / (C_P - 2 * V))
  have hN_cast : V / (C_P - 2 * V) < ((max N 1 : ℕ) : ℝ) :=
    hN_gt.trans_le (by exact_mod_cast le_max_left N 1)
  nlinarith [hN_bound (max N 1) (le_max_right N 1),
    (div_lt_iff₀ (show 0 < C_P - 2 * V by linarith)).mp hN_cast]

/-- Berkson--Gillespie circle variation is at most twice planar variation on `𝕋`:
`var_𝕋(f) ≤ 2 var(f, 𝕋)`. -/
theorem eCircleBGVar_le_two_mul_ePlanarVar (f : unitCircle → ℂ) :
    eCircleBGVar f ≤ 2 * ePlanarVar f := by
  by_cases htop : ePlanarVar f = ⊤
  · rw [htop, ENNReal.mul_top (by norm_num)]; exact le_top
  · set V : ℝ := (ePlanarVar f).toReal
    have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
    have hV : ∀ S : List unitCircle, S ≠ [] → cvar f S / (vf (S.map Subtype.val) : ℝ) ≤ V :=
      fun S hS ↦ (ENNReal.ofReal_le_ofReal_iff hV0).mp
        ((ofReal_cvar_div_vf_le_ePlanarVar f hS).trans_eq (ENNReal.ofReal_toReal htop).symm)
    rw [eCircleBGVar_def, eVariationOn.eVariationOn_eq_strictMonoOn]
    refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · set g : ℝ → ℂ := fun θ ↦ f (circleExp θ)
      have hsum_real : (∑ i ∈ Finset.range n, ‖g (u (i + 1)) - g (u i)‖) ≤ 2 * V := by
        have hstep0 : ∃ (n₁ : ℕ) (u₁ : ℕ → ℝ), 1 ≤ n₁ ∧ u₁ 0 = 0 ∧ u₁ n₁ ≤ 2 * Real.pi ∧
            StrictMonoOn u₁ (Set.Iic n₁) ∧ (∑ i ∈ Finset.range n, ‖g (u (i + 1)) - g (u i)‖) ≤
              ∑ i ∈ Finset.range n₁, ‖g (u₁ (i + 1)) - g (u₁ i)‖ := by
          rcases eq_or_lt_of_le (hus 0 (by simp)).1 with h0 | h0
          · exact ⟨n, u, hn_pos, h0.symm, (hus n (by simp)).2, hu, le_rfl⟩
          · let u₁ : ℕ → ℝ := fun k ↦ if k = 0 then 0 else u (k - 1)
            refine ⟨n + 1, u₁, by omega, rfl, by simpa [u₁] using (hus n (by simp)).2,
              fun i hi j hj hij ↦ ?_, ?_⟩
            · rcases Nat.eq_zero_or_pos i with rfl | hi_pos
              · simp only [u₁, ↓reduceIte, hij.ne']
                exact h0.trans_le (hu.monotoneOn (by simp) (by rw [mem_Iic] at hj ⊢; omega)
                  (Nat.zero_le _))
              · simp only [u₁, hi_pos.ne', (hi_pos.trans hij).ne', ↓reduceIte]
                exact hu (by rw [mem_Iic] at hi ⊢; omega) (by rw [mem_Iic] at hj ⊢; omega)
                  (by omega)
            · rw [Finset.sum_range_succ', Finset.sum_congr rfl fun k _ ↦
                show ‖g (u₁ (k + 1 + 1)) - g (u₁ (k + 1))‖ = ‖g (u (k + 1)) - g (u k)‖ by
                  simp [u₁]]
              linarith [norm_nonneg (g (u₁ 1) - g (u₁ 0))]
        obtain ⟨n₁, u₁, hn₁, hu₁0, hu₁_hi, hu₁_mono, hsum₁⟩ := hstep0
        rcases eq_or_lt_of_le hu₁_hi with hlast | hlast
        · exact hsum₁.trans ((Fin.sum_univ_eq_sum_range _ n₁).symm.trans_le
            (sum_strictMono_le_two_mul f hV0 hV hn₁ (fun i j hij ↦ hu₁_mono i.is_le j.is_le hij)
              hu₁0 hlast))
        · let P : Fin (n₁ + 2) → ℝ := Fin.snoc (fun i : Fin (n₁ + 1) ↦ u₁ i.val) (2 * Real.pi)
          have hP : StrictMono P := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
            by_cases hj : j.val < n₁
            · change P (⟨j.val, by omega⟩ : Fin (n₁ + 1)).castSucc <
                P (⟨j.val + 1, by omega⟩ : Fin (n₁ + 1)).castSucc
              simp only [P, Fin.snoc_castSucc]
              exact hu₁_mono (by rw [mem_Iic]; omega) (by rw [mem_Iic]; omega) (Nat.lt_succ_self _)
            · have hj_eq : j.val = n₁ := by omega
              rw [show j.castSucc = (⟨n₁, by omega⟩ : Fin (n₁ + 1)).castSucc from Fin.ext hj_eq,
                show j.succ = Fin.last (n₁ + 1) from Fin.ext (by simp [hj_eq])]
              dsimp only [P]; rw [Fin.snoc_castSucc, Fin.snoc_last]; exact hlast
          have hsum₂ : (∑ i ∈ Finset.range n₁, ‖g (u₁ (i + 1)) - g (u₁ i)‖) ≤
              ∑ r : Fin (n₁ + 1), ‖f (circleExp (P r.succ)) - f (circleExp (P r.castSucc))‖ := by
            have hinit : (∑ r : Fin n₁, ‖g (u₁ (r.val + 1)) - g (u₁ r.val)‖) =
                ∑ r : Fin n₁,
                  ‖f (circleExp (P r.castSucc.succ)) - f (circleExp (P r.castSucc.castSucc))‖ :=
              Finset.sum_congr rfl fun r _ ↦ by
                rw [show P r.castSucc.castSucc = u₁ r.val from
                    Fin.snoc_castSucc _ _ (⟨r.val, by omega⟩ : Fin (n₁ + 1)),
                  show P r.castSucc.succ = u₁ (r.val + 1) from
                    Fin.snoc_castSucc _ _ (⟨r.val + 1, by omega⟩ : Fin (n₁ + 1))]
            rw [Fin.sum_univ_castSucc, ← Fin.sum_univ_eq_sum_range, hinit]
            exact le_add_of_nonneg_right (norm_nonneg _)
          exact (hsum₁.trans hsum₂).trans
            (sum_strictMono_le_two_mul f hV0 hV (by omega) hP (by simp [P, hu₁0]) (by simp [P]))
      calc ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))
          = ENNReal.ofReal (∑ i ∈ Finset.range n, ‖g (u (i + 1)) - g (u i)‖) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
            exact Finset.sum_congr rfl fun _ _ ↦ by rw [edist_dist, dist_eq_norm]
        _ ≤ ENNReal.ofReal (2 * V) := ENNReal.ofReal_le_ofReal hsum_real
        _ = 2 * ePlanarVar f := by
            rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal htop]

/-- Every function in `BV(𝕋)` belongs to `BV_{BG}(𝕋)`. -/
theorem MemPlanarBV.memCircleBVBG {f : unitCircle → ℂ}
    (hf : MemPlanarBV f) : MemCircleBVBG f := by
  obtain ⟨hsup, hvar⟩ := memPlanarBV_iff_lt_top.mp hf
  exact ⟨hsup, (eCircleBGVar_le_two_mul_ePlanarVar f).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hvar)⟩

namespace PlanarBV

/-- Canonical unital `ℂ`-algebra inclusion `BV(𝕋) →ₐ[ℂ] BV_{BG}(𝕋)`. -/
def toCircleBVBG : PlanarBV unitCircle →ₐ[ℂ] CircleBVBG where
  toFun f := ⟨f, f.memPlanarBV.memCircleBVBG⟩
  map_one' := CircleBVBG.ext fun _ ↦ rfl; map_mul' _ _ := CircleBVBG.ext fun _ ↦ rfl
  map_zero' := CircleBVBG.ext fun _ ↦ rfl; map_add' _ _ := CircleBVBG.ext fun _ ↦ rfl
  commutes' _ := CircleBVBG.ext fun _ ↦ rfl

@[simp, grind =] theorem toCircleBVBG_apply (f : PlanarBV unitCircle) (z : unitCircle) :
    f.toCircleBVBG z = f z := by rfl

@[simp, grind =] theorem supNorm_toCircleBVBG (f : PlanarBV unitCircle) :
    f.toCircleBVBG.supNorm = f.supNorm := by rw [CircleBVBG.supNorm_def, PlanarBV.supNorm_def]; rfl

/-- Berkson--Gillespie circle variation of `f.toCircleBVBG` is at most `2 * f.variation`. -/
theorem variation_toCircleBVBG_le (f : PlanarBV unitCircle) :
    f.toCircleBVBG.variation ≤ 2 * f.variation := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top f.ePlanarVar_ne_top)
    (eCircleBGVar_le_two_mul_ePlanarVar (f : unitCircle → ℂ))
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h

/-- Norm bound `‖f.toCircleBVBG‖ ≤ 2 * ‖f‖` for `BV(𝕋) →ₐ[ℂ] BV_{BG}(𝕋)`. -/
theorem norm_toCircleBVBG_le (f : PlanarBV unitCircle) : ‖f.toCircleBVBG‖ ≤ 2 * ‖f‖ := by
  rw [CircleBVBG.norm_def, PlanarBV.norm_def, supNorm_toCircleBVBG]
  linarith [variation_toCircleBVBG_le f, f.supNorm_nonneg]

end PlanarBV

private lemma re_lt_one_of_mem_unitCircle_ne_one {z : unitCircle} (hz : z ≠ oneUnitCircle) :
    (z : ℂ).re < 1 := by
  refine lt_of_le_of_ne ((Complex.re_le_norm (z : ℂ)).trans_eq (mem_unitCircle.mp z.2))
    fun hre ↦ hz (Subtype.ext ?_)
  have hns := Complex.normSq_eq_norm_sq (z : ℂ)
  rw [mem_unitCircle.mp z.2, one_pow, Complex.normSq_apply, hre] at hns
  apply Complex.ext <;> simp [hre, sq_eq_zero_iff.mp (show (z : ℂ).im ^ 2 = 0 by nlinarith)]

private lemma le_foldr_max_zero_real {r : ℝ} {L : List ℝ} (hr : r ∈ L) : r ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at hr
  | cons a bs ih =>
    rcases List.mem_cons.mp hr with rfl | hbs
    · exact le_max_left r (bs.foldr max 0)
    · exact (ih hbs).trans (le_max_right a (bs.foldr max 0))

private lemma foldr_max_lt_one {L : List ℝ} (hL : ∀ r ∈ L, r < 1) : L.foldr max 0 < 1 := by
  induction L with
  | nil => norm_num
  | cons a bs ih =>
    exact max_lt (hL a List.mem_cons_self) (ih fun r hr ↦ hL r (List.mem_cons_of_mem a hr))

/-- Extended planar total variation of `χ_{1}` on `𝕋` equals `1`. -/
theorem ePlanarVar_charSingleton_oneUnitCircle :
    ePlanarVar ⇑(PlanarBV.charSingleton oneUnitCircle) = 1 := by
  classical
  set f : unitCircle → ℂ := ⇑(PlanarBV.charSingleton oneUnitCircle)
  apply le_antisymm
  · refine ePlanarVar_le_iff.mpr fun S hS ↦ ?_
    rcases S with _ | ⟨x₀, _ | ⟨x₁, rest⟩⟩
    · exact absurd rfl hS
    · simp
    · set S' : List unitCircle := x₀ :: x₁ :: rest
      let reOthers : List ℝ := S'.map fun z ↦ if z = oneUnitCircle then 0 else (z : ℂ).re
      have hmax_lt : reOthers.foldr max 0 < 1 := foldr_max_lt_one fun r hr ↦ by
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hr
        split_ifs with hz; · norm_num
        · exact re_lt_one_of_mem_unitCircle_ne_one hz
      let r₀ : ℝ := (reOthers.foldr max 0 + 1) / 2
      let ℓ : PlanarLine := PlanarLine.vertical r₀
      have hr₀_lt_one : r₀ < 1 := by dsimp [r₀]; linarith
      have hz_re_lt : ∀ z ∈ S', z ≠ oneUnitCircle → (z : ℂ).re < r₀ := fun z hz hne ↦ by
        dsimp [r₀]; linarith [le_foldr_max_zero_real
          (List.mem_map.mpr ⟨z, hz, by simp [hne]⟩ : (z : ℂ).re ∈ reOthers)]
      let L : List ℂ := S'.map Subtype.val
      have hcvar_eq : cvar f S' = (vfLine L ℓ : ℝ) := by
        rw [cvar_def, vfLine_eq_card_filter (by simp [L, S']) ℓ]
        have hterm : ∀ i : Fin (S'.length - 1),
            ‖f S'[i.val + 1] - f S'[i.val]‖ = if IsCrossingSegment L ℓ i.val then 1 else 0 := by
          intro i
          have hi0 : S'[i.val] ∈ S' := List.getElem_mem _
          have hi1 : S'[i.val + 1] ∈ S' := List.getElem_mem _
          have hnot_mem : ∀ z ∈ S', (z : ℂ) ∉ ℓ := fun z hz hmem ↦ by
            rw [PlanarLine.mem_vertical] at hmem
            by_cases hz1 : z = oneUnitCircle
            · subst hz1; linarith [show (oneUnitCircle : ℂ).re = 1 by simp]
            · linarith [hz_re_lt z hz hz1]
          have hcross_iff : IsCrossingSegment L ℓ i.val ↔
              ℓ.SOppSide (S'[i.val] : ℂ) (S'[i.val + 1] : ℂ) := by
            rw [isCrossingSegment_iff]; simp only [L, List.length_map, List.getElem_map]
            exact ⟨fun ⟨_, h⟩ ↦ h.elim id fun h' ↦ h'.elim
              (fun ⟨_, hm⟩ ↦ absurd hm (hnot_mem _ hi0))
              (fun ⟨_, hm⟩ ↦ absurd hm (hnot_mem _ hi1)), fun h ↦ ⟨by omega, Or.inl h⟩⟩
          rw [hcross_iff, PlanarLine.vertical_sOppSide_iff]
          by_cases h0 : S'[i.val] = oneUnitCircle <;> by_cases h1 : S'[i.val + 1] = oneUnitCircle
          · have hp : 0 < ((S'[i.val] : ℂ).re - r₀) * ((S'[i.val + 1] : ℂ).re - r₀) := by
              rw [h0, h1, coe_oneUnitCircle, Complex.one_re]
              exact mul_pos (by linarith) (by linarith)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hp)]; simp [f, h0, h1]
          · have hn : ((S'[i.val] : ℂ).re - r₀) * ((S'[i.val + 1] : ℂ).re - r₀) < 0 := by
              rw [h0, coe_oneUnitCircle, Complex.one_re]
              exact mul_neg_of_pos_of_neg (by linarith) (by linarith [hz_re_lt _ hi1 h1])
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]; simp [f, h0, h1]
          · have hn : ((S'[i.val] : ℂ).re - r₀) * ((S'[i.val + 1] : ℂ).re - r₀) < 0 := by
              rw [h1, coe_oneUnitCircle, Complex.one_re]
              exact mul_neg_of_neg_of_pos (by linarith [hz_re_lt _ hi0 h0]) (by linarith)
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]; simp [f, h0, h1]
          · have hp := mul_pos_of_neg_of_neg (sub_neg.mpr (hz_re_lt _ hi0 h0))
              (sub_neg.mpr (hz_re_lt _ hi1 h1))
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hp)]; simp [f, h0, h1]
        simp_rw [hterm]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_one]
        congr 1; have : L.length = S'.length := List.length_map _
        exact Finset.card_bij (fun i _ ↦ ⟨i.val, by have := i.isLt; omega⟩)
          (fun i hi ↦ by simpa using hi) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun j hj ↦ ⟨⟨j.val, by have := j.isLt; omega⟩, by simpa using hj, Fin.ext rfl⟩)
      have hvf_pos : (0 : ℝ) < (vf L : ℝ) := by exact_mod_cast vf_pos_of_ne_nil (by simp [L, S'])
      exact (ENNReal.ofReal_le_ofReal ((hcvar_eq ▸ (div_le_one hvf_pos).mpr
        (by exact_mod_cast vfLine_le_vf L ℓ)))).trans_eq ENNReal.ofReal_one
  · have hne : iUnitCircle ≠ oneUnitCircle :=
      fun h ↦ by simpa using congrArg (Complex.im ∘ Subtype.val) h
    simpa [f, PlanarBV.charSingleton_apply_self, PlanarBV.charSingleton_apply_of_ne hne] using
      ofReal_cvar_div_vf_le_ePlanarVar f (S := [oneUnitCircle, iUnitCircle]) (by simp)

/-- The singleton characteristic function `χ_{1} ∈ BV(𝕋)` has planar total variation `1`. -/
@[simp, grind =] theorem variation_charSingleton_oneUnitCircle :
    (PlanarBV.charSingleton oneUnitCircle).variation = 1 := by
  rw [PlanarBV.variation_def, ePlanarVar_charSingleton_oneUnitCircle, ENNReal.toReal_one]

/-- Berkson--Gillespie circle variation of `χ_{1}` on `𝕋` equals `2`. -/
theorem eCircleBGVar_charSingleton_oneUnitCircle :
    eCircleBGVar ⇑(PlanarBV.charSingleton oneUnitCircle) = 2 := by
  set f : unitCircle → ℂ := ⇑(PlanarBV.charSingleton oneUnitCircle)
  refine le_antisymm (by
    have h := eCircleBGVar_le_two_mul_ePlanarVar f
    rwa [show ePlanarVar f = 1 from ePlanarVar_charSingleton_oneUnitCircle, mul_one] at h) ?_
  rw [eCircleBGVar_def]
  let u : ℕ → ℝ := fun k ↦ if k = 0 then 0 else if k = 1 then Real.pi else 2 * Real.pi
  have hu : Monotone u := fun i j hij ↦ by
    dsimp [u]; split_ifs <;> first | linarith [Real.pi_pos] | omega
  have hus : ∀ i, u i ∈ Set.Icc 0 (2 * Real.pi) := fun i ↦ by
    dsimp [u]; split_ifs <;> constructor <;> linarith [Real.pi_pos]
  have hpi_ne : circleExp Real.pi ≠ oneUnitCircle := fun h ↦ by
    have hre := congrArg (Complex.re ∘ Subtype.val) h
    simp [coe_circleExp, Complex.exp_pi_mul_I] at hre; norm_num at hre
  have hsum := eVariationOn.sum_le (f := fun θ ↦ f (circleExp θ)) (n := 2) hu hus
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
  simpa [u, f, circleExp_zero, circleExp_two_pi, hpi_ne, edist_dist, dist_eq_norm,
    one_add_one_eq_two] using hsum

/-- Berkson--Gillespie circle variation of `(χ_{1}).toCircleBVBG` equals `2`. -/
@[simp, grind =] theorem variation_toCircleBVBG_charSingleton_oneUnitCircle :
    (PlanarBV.charSingleton oneUnitCircle).toCircleBVBG.variation = 2 := by
  rw [CircleBVBG.variation_def]
  change (eCircleBGVar ⇑(PlanarBV.charSingleton oneUnitCircle)).toReal = 2
  rw [eCircleBGVar_charSingleton_oneUnitCircle, ENNReal.toReal_ofNat]

/-- Sharpness identity `var_𝕋(χ_{1}) = 2 var(χ_{1}, 𝕋)` on `𝕋`. -/
theorem variation_toCircleBVBG_charSingleton_eq_two_mul :
    (PlanarBV.charSingleton oneUnitCircle).toCircleBVBG.variation =
      2 * (PlanarBV.charSingleton oneUnitCircle).variation := by
  rw [variation_toCircleBVBG_charSingleton_oneUnitCircle, variation_charSingleton_oneUnitCircle,
    mul_one]

/-! ### Circle reparametrizations and errata counterexample -/

private lemma lift_add_int_mul_two_pi {ψ : ℝ → ℝ}
    (hper : ∀ t, ψ (t + 2 * Real.pi) = ψ t + 2 * Real.pi) (t : ℝ) (k : ℤ) :
    ψ (t + k * (2 * Real.pi)) = ψ t + k * (2 * Real.pi) := by
  have hnat : ∀ (s : ℝ) (n : ℕ), ψ (s + n * (2 * Real.pi)) = ψ s + n * (2 * Real.pi) :=
    fun s n ↦ by
      induction n with
      | zero => simp
      | succ m ih =>
        rw [show s + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (s + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring, hper, ih]
        push_cast; ring
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using hnat t n
  · have hback := hnat (t - (n : ℝ) * (2 * Real.pi)) n; rw [sub_add_cancel] at hback; push_cast
    rw [show t + -(n : ℝ) * (2 * Real.pi) = t - (n : ℝ) * (2 * Real.pi) by ring]; linarith

/-- The inverse of an orientation-preserving circle reparametrization is an orientation-preserving
circle reparametrization. -/
theorem IsCircleReparam.symm {τ : unitCircle ≃ₜ unitCircle} (hτ : IsCircleReparam τ) :
    IsCircleReparam τ.symm := by
  obtain ⟨ψ, hψ_mono, hψ_cont, hψ_per, hψ_eq⟩ := hτ
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    let m : ℕ := ⌈|y - ψ 0| / (2 * Real.pi)⌉₊ + 1
    let km : ℤ := -(m : ℤ)
    have hm_gt : |y - ψ 0| < (m : ℝ) * (2 * Real.pi) := (div_lt_iff₀ Real.two_pi_pos).mp
      ((Nat.le_ceil _).trans_lt (by dsimp [m]; push_cast; linarith))
    have hlo : ψ (0 + (km : ℝ) * (2 * Real.pi)) ≤ y := by
      rw [lift_add_int_mul_two_pi hψ_per 0 km]; dsimp [km]; push_cast
      linarith [(abs_lt.mp hm_gt).1]
    have hhi : y ≤ ψ (0 + ((m : ℤ) : ℝ) * (2 * Real.pi)) := by
      rw [lift_add_int_mul_two_pi hψ_per 0 (m : ℤ)]; push_cast; linarith [(abs_lt.mp hm_gt).2]
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc
      (show 0 + (km : ℝ) * (2 * Real.pi) ≤ 0 + ((m : ℤ) : ℝ) * (2 * Real.pi) by
        dsimp [km]; push_cast; nlinarith [Real.two_pi_pos]) hψ_cont.continuousOn ⟨hlo, hhi⟩
    exact ⟨x, hx⟩
  let e : ℝ ≃o ℝ :=
    { Equiv.ofBijective ψ ⟨hψ_mono.injective, hψ_surj⟩ with map_rel_iff' := hψ_mono.le_iff_le }
  have he_apply : ∀ t, e t = ψ t := fun _ ↦ rfl
  refine ⟨e.symm, e.symm.strictMono, e.toHomeomorph.symm.continuous,
    fun s ↦ e.injective (by rw [e.apply_symm_apply, he_apply, hψ_per, ← he_apply,
      e.apply_symm_apply]),
    fun s ↦ τ.injective (by rw [τ.apply_symm_apply, hψ_eq, ← he_apply, e.apply_symm_apply])⟩

/-- Berkson--Gillespie circle variation is invariant under orientation-preserving circle
reparametrizations. -/
theorem eCircleBGVar_comp_circleReparam {τ : unitCircle ≃ₜ unitCircle} (hτ : IsCircleReparam τ)
    (f : unitCircle → ℂ) : eCircleBGVar (f ∘ τ) = eCircleBGVar f := by
  obtain ⟨ψ, hψ_mono, hψ_cont, hψ_per, hψ_eq⟩ := hτ
  set g : ℝ → ℂ := fun θ ↦ f (circleExp θ)
  have hshift : ∀ (b c : ℝ) (k : ℤ),
      eVariationOn g (Set.Icc (b + k * (2 * Real.pi)) (c + k * (2 * Real.pi))) =
        eVariationOn g (Set.Icc b c) := fun b c k ↦ by
    let φ : ℝ → ℝ := fun t ↦ t + k * (2 * Real.pi)
    have himg : φ '' Set.Icc b c = Set.Icc (b + k * (2 * Real.pi)) (c + k * (2 * Real.pi)) := by
      ext y; simp only [Set.mem_image, Set.mem_Icc, φ]
      exact ⟨fun ⟨t, ht, hy⟩ ↦ ⟨by linarith, by linarith⟩,
        fun hy ↦ ⟨y - k * (2 * Real.pi), ⟨by linarith, by linarith⟩, by ring⟩⟩
    rw [← himg, ← eVariationOn.comp_eq_of_monotoneOn g φ (fun _ _ _ _ h ↦ by dsimp [φ]; linarith)]
    exact eVariationOn.eq_of_eqOn fun t _ ↦ by dsimp [g, φ]; rw [circleExp_add_int_mul_two_pi]
  have himg : ψ '' Set.Icc 0 (2 * Real.pi) = Set.Icc (ψ 0) (ψ 0 + 2 * Real.pi) := by
    have h2pi : ψ (2 * Real.pi) = ψ 0 + 2 * Real.pi := by simpa using hψ_per 0
    ext y; refine ⟨fun ⟨t, ht, hy⟩ ↦ hy ▸ ⟨hψ_mono.monotone ht.1,
      (hψ_mono.monotone ht.2).trans_eq h2pi⟩,
      fun hy ↦ intermediate_value_Icc Real.two_pi_pos.le hψ_cont.continuousOn (h2pi.symm ▸ hy)⟩
  rw [eCircleBGVar_def, eCircleBGVar_def, show (fun θ : ℝ ↦ (f ∘ τ) (circleExp θ)) = g ∘ ψ from
    funext fun θ ↦ by simp [g, hψ_eq],
    eVariationOn.comp_eq_of_monotoneOn g ψ (hψ_mono.monotone.monotoneOn _), himg]
  let k : ℤ := ⌊ψ 0 / (2 * Real.pi)⌋; let r : ℝ := ψ 0 - k * (2 * Real.pi)
  have hr0 : 0 ≤ r := by
    dsimp [r]; linarith [(le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (ψ 0 / (2 * Real.pi)))]
  have hr2 : r ≤ 2 * Real.pi := by
    dsimp [r]; linarith [(div_lt_iff₀ Real.two_pi_pos).mp
      (Int.lt_floor_add_one (ψ 0 / (2 * Real.pi)))]
  rw [show Set.Icc (ψ 0) (ψ 0 + 2 * Real.pi) =
      Set.Icc (r + k * (2 * Real.pi)) ((r + 2 * Real.pi) + k * (2 * Real.pi)) by
      congr 1 <;> dsimp [r] <;> ring, hshift r (r + 2 * Real.pi) k]
  have hs₁ := eVariationOn.Icc_add_Icc g (s := Set.univ) hr0 hr2 (Set.mem_univ r)
  have hs₂ := eVariationOn.Icc_add_Icc g (s := Set.univ) hr2
    (show 2 * Real.pi ≤ r + 2 * Real.pi by linarith) (Set.mem_univ (2 * Real.pi))
  simp only [Set.univ_inter] at hs₁ hs₂
  rw [← hs₁, ← hs₂, show eVariationOn g (Set.Icc (2 * Real.pi) (r + 2 * Real.pi)) =
    eVariationOn g (Set.Icc 0 r) by simpa using hshift 0 r 1, add_comm]

private lemma inner_circleExp (μ θ : ℝ) :
    inner ℝ (circleExp μ : ℂ) (circleExp θ : ℂ) = Real.cos (θ - μ) := by
  simp only [coe_circleExp, Complex.exp_mul_I, Complex.inner, Complex.add_re, Complex.mul_re,
    Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
    Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Real.cos_sub]; ring

private lemma secant_sOppSide_iff {ℓ : PlanarLine} {α β : ℝ} (hαβ : α < β)
    (hβ2 : β < α + 2 * Real.pi) (hα : (circleExp α : ℂ) ∈ ℓ) (hβ : (circleExp β : ℂ) ∈ ℓ)
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ∈ Set.Ico α (α + 2 * Real.pi))
    (hθ₂ : θ₂ ∈ Set.Ico α (α + 2 * Real.pi)) :
    ℓ.SOppSide (circleExp θ₁ : ℂ) (circleExp θ₂ : ℂ) ↔
      (θ₁ ∈ Set.Ioo α β ∧ θ₂ ∈ Set.Ioo β (α + 2 * Real.pi)) ∨
        (θ₁ ∈ Set.Ioo β (α + 2 * Real.pi) ∧ θ₂ ∈ Set.Ioo α β) := by
  obtain ⟨u, hu, c, hmem, hopp⟩ := ℓ.exists_unit_normal
  let μ : ℝ := (α + β) / 2; let δ : ℝ := (β - α) / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδpi : δ < Real.pi := by dsimp [δ]; linarith
  have hdiff : (circleExp β : ℂ) - (circleExp α : ℂ) =
      (2 * Real.sin δ) • (Complex.I * (circleExp μ : ℂ)) := by
    rw [show β = μ + δ by dsimp [μ, δ]; ring, show α = μ + (-δ) by dsimp [μ, δ]; ring]
    simp only [coe_circleExp, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_mul_I,
      Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_sin]; ring
  have horth : inner ℝ u (Complex.I * (circleExp μ : ℂ)) = 0 := by
    have hsub : inner ℝ u ((circleExp β : ℂ) - (circleExp α : ℂ)) = 0 := by
      rw [inner_sub_right, (hmem _).mp hβ, (hmem _).mp hα, sub_self]
    rw [hdiff, real_inner_smul_right] at hsub
    exact (mul_eq_zero.mp hsub).resolve_left (by linarith [Real.sin_pos_of_pos_of_lt_pi hδ0 hδpi])
  let w : ℂ := u * starRingEnd ℂ (circleExp μ : ℂ)
  have hw_im : w.im = 0 :=
    (show w.im = inner ℝ u (Complex.I * (circleExp μ : ℂ)) by simp [w, Complex.inner]; ring).trans
      horth
  have hw_sq : w.re ^ 2 = 1 := by
    have hns := Complex.normSq_eq_norm_sq w
    rw [show ‖w‖ = 1 by simp [w, hu], one_pow, Complex.normSq_apply, hw_im] at hns; nlinarith
  have hu_eq : u = w.re • (circleExp μ : ℂ) := by
    have he_mul : starRingEnd ℂ (circleExp μ : ℂ) * (circleExp μ : ℂ) = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        mem_unitCircle.mp (circleExp μ).2, one_pow, Complex.ofReal_one]
    rw [show u = w * (circleExp μ : ℂ) by simp only [w, mul_assoc, he_mul, mul_one],
      Complex.real_smul]
    exact congrArg (· * _) (Complex.ext rfl (by simp [hw_im]))
  have hc_val : c = w.re * Real.cos δ := by
    have hcα := ((hmem _).mp hα).symm
    rwa [hu_eq, real_inner_smul_left, inner_circleExp,
      show α - μ = -δ by dsimp [μ, δ]; ring, Real.cos_neg] at hcα
  have hsign : ∀ θ ∈ Set.Ico α (α + 2 * Real.pi),
      (0 < Real.cos (θ - μ) - Real.cos δ ↔ θ ∈ Set.Ioo α β) ∧
      (Real.cos (θ - μ) - Real.cos δ < 0 ↔ θ ∈ Set.Ioo β (α + 2 * Real.pi)) := fun θ hθ ↦ by
    rcases eq_or_lt_of_le hθ.1 with rfl | hgtα
    · rw [show α - μ = -δ by dsimp [μ, δ]; ring, Real.cos_neg, sub_self]
      exact ⟨⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h.1 (lt_irrefl _)⟩,
        ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ by linarith [h.1]⟩⟩
    · rcases lt_trichotomy θ β with hltβ | hθβ | hgtβ
      · have habs : |θ - μ| < δ := by
          dsimp [μ, δ]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
        have hgt_cos : Real.cos δ < Real.cos (θ - μ) := Real.cos_abs (θ - μ) ▸
          Real.strictAntiOn_cos ⟨abs_nonneg _, habs.le.trans hδpi.le⟩ ⟨hδ0.le, hδpi.le⟩ habs
        exact ⟨⟨fun _ ↦ ⟨hgtα, hltβ⟩, fun _ ↦ sub_pos.mpr hgt_cos⟩,
          ⟨fun h ↦ by linarith, fun h ↦ by linarith [h.1]⟩⟩
      · rw [hθβ, show β - μ = δ by dsimp [μ, δ]; ring, sub_self]
        exact ⟨⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h.2 (lt_irrefl _)⟩,
          ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h.1 (lt_irrefl _)⟩⟩
      · have habs : |θ - μ - Real.pi| < Real.pi - δ :=
          abs_lt.mpr ⟨by dsimp [μ, δ]; linarith, by dsimp [μ, δ]; linarith [hθ.2]⟩
        have hgt := Real.strictAntiOn_cos ⟨abs_nonneg _, habs.le.trans (by linarith)⟩
          ⟨by linarith, by linarith⟩ habs
        rw [Real.cos_abs, Real.cos_sub_pi, Real.cos_pi_sub] at hgt
        exact ⟨⟨fun h ↦ by linarith, fun h ↦ by linarith [h.2]⟩,
          ⟨fun _ ↦ ⟨hgtβ, hθ.2⟩, fun _ ↦ by linarith⟩⟩
  rw [hopp, hu_eq, real_inner_smul_left, real_inner_smul_left, hc_val, inner_circleExp,
    inner_circleExp, show (w.re * Real.cos (θ₁ - μ) - w.re * Real.cos δ) *
      (w.re * Real.cos (θ₂ - μ) - w.re * Real.cos δ) =
      w.re ^ 2 * ((Real.cos (θ₁ - μ) - Real.cos δ) * (Real.cos (θ₂ - μ) - Real.cos δ)) by ring,
    hw_sq, one_mul, mul_neg_iff,
    (hsign θ₁ hθ₁).1, (hsign θ₁ hθ₁).2, (hsign θ₂ hθ₂).1, (hsign θ₂ hθ₂).2]

private lemma not_sOppSide_self (ℓ : PlanarLine) (z : ℂ) : ¬ ℓ.SOppSide z z := fun h ↦ by
  obtain ⟨u, _, c, _, hopp⟩ := ℓ.exists_unit_normal
  nlinarith [(hopp z z).mp h, mul_self_nonneg (inner ℝ u z - c)]

private lemma exists_two_inter_of_sOppSide {ℓ : PlanarLine} {z w : unitCircle}
    (hopp : ℓ.SOppSide (z : ℂ) (w : ℂ)) :
    ∃ x₁ x₂ : unitCircle, x₂ ≠ x₁ ∧ (x₁ : ℂ) ∈ ℓ ∧ (x₂ : ℂ) ∈ ℓ := by
  obtain ⟨a, _, rfl⟩ := exists_angle_mem_Ico 0 z; obtain ⟨b, hb, rfl⟩ := exists_angle_mem_Ico a w
  have hab : a < b := lt_of_le_of_ne hb.1 fun h ↦ not_sOppSide_self ℓ _ (h ▸ hopp)
  obtain ⟨ρ₁, hρ₁, hm₁⟩ := exists_root_in_Ioc_of_sOppSide hab hopp
  have hopp₂ : ℓ.SOppSide (circleExp b : ℂ) (circleExp (a + 2 * Real.pi) : ℂ) := by
    rw [circleExp_add_two_pi]; exact hopp.symm
  obtain ⟨ρ₂, hρ₂, hm₂⟩ := exists_root_in_Ioc_of_sOppSide hb.2 hopp₂
  have hρ₁_lt : ρ₁ < b := lt_of_le_of_ne hρ₁.2 fun h ↦ hopp.right_notMem (h ▸ hm₁)
  have hρ₂_lt : ρ₂ < a + 2 * Real.pi := lt_of_le_of_ne hρ₂.2 fun h ↦
    hopp.left_notMem (by rwa [h, circleExp_add_two_pi] at hm₂)
  refine ⟨circleExp ρ₁, circleExp ρ₂, fun heq ↦ (hρ₁_lt.trans hρ₂.1).ne ?_, hm₁, hm₂⟩
  exact circleExp_injOn_of_sub_lt (s := Set.Ico a (a + 2 * Real.pi))
    (fun x hx y hy ↦ abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩)
    ⟨hρ₁.1.le, hρ₁_lt.trans hb.2⟩ ⟨(hab.trans hρ₂.1).le, hρ₂_lt⟩ heq.symm

private lemma vfLine_map_le_of_mem_and_imp {τ : unitCircle ≃ₜ unitCircle} {S : List unitCircle}
    (hS : 2 ≤ S.length) {ℓ ℓτ : PlanarLine}
    (hmem : ∀ z : unitCircle, (z : ℂ) ∈ ℓ ↔ (τ z : ℂ) ∈ ℓτ)
    (hopp : ∀ z w : unitCircle, ℓ.SOppSide (z : ℂ) (w : ℂ) → ℓτ.SOppSide (τ z : ℂ) (τ w : ℂ)) :
    vfLine (S.map Subtype.val) ℓ ≤ vfLine ((S.map τ).map Subtype.val) ℓτ := by
  classical
  set L := S.map Subtype.val; set Lτ := (S.map τ).map Subtype.val
  rw [vfLine_eq_card_filter (by simp [L]; omega) ℓ,
    vfLine_eq_card_filter (by simp [Lτ]; omega) ℓτ]
  refine Finset.card_le_card_of_injOn
    (fun j ↦ ⟨j.val, by have := j.isLt; simp [L, Lτ] at *; omega⟩)
    ?_ (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
  intro j hj; rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
  refine ⟨Finset.mem_univ _, (isCrossingSegment_iff Lτ ℓτ j.val).mpr ?_⟩
  obtain ⟨hj_lt, h1 | ⟨hj0, h2⟩ | ⟨h3, h4⟩⟩ := (isCrossingSegment_iff L ℓ j.val).mp hj.2
  · simp only [L, Lτ, List.length_map, List.getElem_map] at hj_lt h1 ⊢
    exact ⟨hj_lt, Or.inl (hopp _ _ h1)⟩
  · simp only [L, Lτ, List.length_map, List.getElem_map] at hj_lt h2 ⊢
    exact ⟨hj_lt, Or.inr (Or.inl ⟨hj0, (hmem _).mp h2⟩)⟩
  · simp only [L, Lτ, List.length_map, List.getElem_map] at hj_lt h3 h4 ⊢
    exact ⟨hj_lt, Or.inr (Or.inr ⟨(hmem _).not.mp h3, (hmem _).mp h4⟩)⟩

private lemma vf_le_vf_map_circleReparam {τ : unitCircle ≃ₜ unitCircle} (hτ : IsCircleReparam τ)
    (S : List unitCircle) : vf (S.map Subtype.val) ≤ vf ((S.map τ).map Subtype.val) := by
  classical
  rcases S with _ | ⟨z₀, _ | ⟨z₁, rest⟩⟩
  · simp
  · simp
  · set S' : List unitCircle := z₀ :: z₁ :: rest
    have hS'_len : 2 ≤ S'.length := by simp [S']
    refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨ℓ, rfl⟩
    by_cases hex1 : ∃ x₁ : unitCircle, (x₁ : ℂ) ∈ ℓ
    · obtain ⟨x₁, hx₁⟩ := hex1
      by_cases hex2 : ∃ x₂ : unitCircle, x₂ ≠ x₁ ∧ (x₂ : ℂ) ∈ ℓ
      · obtain ⟨x₂, hx₂_ne, hx₂⟩ := hex2
        obtain ⟨ψ, hψ_mono, _, hψ_per, hψ_eq⟩ := hτ
        obtain ⟨α, _, rfl⟩ := exists_angle_mem_Ico 0 x₁
        obtain ⟨β, hβ_Ico, rfl⟩ := exists_angle_mem_Ico α x₂
        have hαβ : α < β := lt_of_le_of_ne hβ_Ico.1 fun h ↦ hx₂_ne (h ▸ rfl)
        have hne_y : (τ (circleExp α) : ℂ) ≠ (τ (circleExp β) : ℂ) := fun h ↦
          hx₂_ne.symm (τ.injective (Subtype.ext h))
        let ℓτ : PlanarLine := PlanarLine.throughPair hne_y
        have hmem_iff : ∀ z : unitCircle, (z : ℂ) ∈ ℓ ↔ (τ z : ℂ) ∈ ℓτ := fun z ↦ by
          have hℓ_iff : (z : ℂ) ∈ ℓ ↔ z = circleExp α ∨ z = circleExp β :=
            ⟨fun hz ↦ by
              rcases line_inter_unitCircle_le_two ℓ ⟨hz, z.2⟩ ⟨hx₁, (circleExp α).2⟩
                ⟨hx₂, (circleExp β).2⟩ with h1 | h2 | h3
              · exact Or.inl (Subtype.ext h1)
              · exact absurd (Subtype.ext h2.symm) hx₂_ne
              · exact Or.inr (Subtype.ext h3), by rintro (rfl | rfl) <;> assumption⟩
          have hℓτ_iff : (τ z : ℂ) ∈ ℓτ ↔ τ z = τ (circleExp α) ∨ τ z = τ (circleExp β) :=
            ⟨fun hz ↦ by
              rcases line_inter_unitCircle_le_two ℓτ ⟨hz, (τ z).2⟩
                ⟨PlanarLine.left_mem_throughPair hne_y, (τ (circleExp α)).2⟩
                ⟨PlanarLine.right_mem_throughPair hne_y, (τ (circleExp β)).2⟩ with h1 | h2 | h3
              · exact Or.inl (Subtype.ext h1)
              · exact absurd h2 hne_y
              · exact Or.inr (Subtype.ext h3),
             by rintro (h | h) <;> rw [h]
                · exact PlanarLine.left_mem_throughPair hne_y
                · exact PlanarLine.right_mem_throughPair hne_y⟩
          rw [hℓ_iff, hℓτ_iff, τ.injective.eq_iff, τ.injective.eq_iff]
        have hopp_imp : ∀ z w : unitCircle,
            ℓ.SOppSide (z : ℂ) (w : ℂ) → ℓτ.SOppSide (τ z : ℂ) (τ w : ℂ) := fun z w hopp ↦ by
          obtain ⟨θ₁, hθ₁, rfl⟩ := exists_angle_mem_Ico α z
          obtain ⟨θ₂, hθ₂, rfl⟩ := exists_angle_mem_Ico α w
          have hψ_α2 : ψ (α + 2 * Real.pi) = ψ α + 2 * Real.pi := hψ_per α
          rw [hψ_eq, hψ_eq, secant_sOppSide_iff (hψ_mono hαβ) (hψ_α2 ▸ hψ_mono hβ_Ico.2)
            (hψ_eq α ▸ PlanarLine.left_mem_throughPair hne_y)
            (hψ_eq β ▸ PlanarLine.right_mem_throughPair hne_y)
            ⟨hψ_mono.monotone hθ₁.1, hψ_α2 ▸ hψ_mono hθ₁.2⟩
            ⟨hψ_mono.monotone hθ₂.1, hψ_α2 ▸ hψ_mono hθ₂.2⟩]
          rcases (secant_sOppSide_iff hαβ hβ_Ico.2 hx₁ hx₂ hθ₁ hθ₂).mp hopp with
            ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
          · exact Or.inl ⟨⟨hψ_mono h1, hψ_mono h2⟩, ⟨hψ_mono h3, hψ_α2 ▸ hψ_mono h4⟩⟩
          · exact Or.inr ⟨⟨hψ_mono h1, hψ_α2 ▸ hψ_mono h2⟩, ⟨hψ_mono h3, hψ_mono h4⟩⟩
        exact (vfLine_map_le_of_mem_and_imp hS'_len hmem_iff hopp_imp).trans (vfLine_le_vf _ ℓτ)
      · push Not at hex2; let y₁ : unitCircle := τ x₁
        have hy₁_ne : Complex.I * (y₁ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero
          (norm_ne_zero_iff.mp (by rw [mem_unitCircle.mp y₁.2]; exact one_ne_zero))
        let ℓτ : PlanarLine := PlanarLine.mkOfPointDir (y₁ : ℂ) hy₁_ne
        have hmem_iff : ∀ z : unitCircle, (z : ℂ) ∈ ℓ ↔ (τ z : ℂ) ∈ ℓτ := fun z ↦ by
          have hℓ_iff : (z : ℂ) ∈ ℓ ↔ z = x₁ :=
            ⟨fun hz ↦ by_contra fun hne ↦ hex2 z hne hz, fun h ↦ h ▸ hx₁⟩
          have hℓτ_iff : (τ z : ℂ) ∈ ℓτ ↔ τ z = y₁ := by
            rw [PlanarLine.mem_mkOfPointDir]
            refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun h ↦ ⟨0, by rw [h]; simp⟩⟩
            have hns : ‖(y₁ : ℂ) + t • (Complex.I * (y₁ : ℂ))‖ ^ 2 = 1 + t ^ 2 := by
              rw [show (y₁ : ℂ) + t • (Complex.I * (y₁ : ℂ)) =
                (y₁ : ℂ) * (1 + (t : ℂ) * Complex.I) by rw [Complex.real_smul]; ring,
                norm_mul, mem_unitCircle.mp y₁.2, one_mul, ← Complex.normSq_eq_norm_sq,
                Complex.normSq_apply]; simp [sq]
            have h1 : ‖(τ z : ℂ)‖ ^ 2 = 1 := by rw [mem_unitCircle.mp (τ z).2, one_pow]
            rw [ht] at h1
            exact Subtype.ext (by simpa [sq_eq_zero_iff.mp (show t ^ 2 = 0 by linarith)] using ht)
          rw [hℓ_iff, hℓτ_iff, τ.injective.eq_iff]
        refine (vfLine_map_le_of_mem_and_imp hS'_len hmem_iff fun z w hopp ↦ False.elim ?_).trans
          (vfLine_le_vf _ ℓτ)
        obtain ⟨u₁, u₂, hu_ne, hu₁, hu₂⟩ := exists_two_inter_of_sOppSide hopp
        by_cases hu : u₁ = x₁
        · exact hex2 u₂ (hu ▸ hu_ne) hu₂
        · exact hex2 u₁ hu hu₁
    · push Not at hex1
      have hzero : vfLine (S'.map Subtype.val) ℓ = 0 := by
        rw [vfLine_eq_card_filter (by simp [S']) ℓ,
          Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ hj
        obtain ⟨hj_lt, hopp | ⟨_, hm0⟩ | ⟨_, hm1⟩⟩ := (isCrossingSegment_iff _ ℓ j.val).mp hj
        · simp only [List.length_map, List.getElem_map] at hj_lt hopp
          obtain ⟨u₁, _, _, hu₁, _⟩ := exists_two_inter_of_sOppSide hopp; exact hex1 u₁ hu₁
        · simp only [List.getElem_map] at hm0; exact hex1 _ hm0
        · simp only [List.getElem_map] at hm1; exact hex1 _ hm1
      rw [hzero]; exact Nat.zero_le _

/-- Variation factors of point lists in `𝕋` are invariant under orientation-preserving circle
reparametrizations. -/
theorem vf_map_circleReparam {τ : unitCircle ≃ₜ unitCircle} (hτ : IsCircleReparam τ)
    (S : List unitCircle) : vf ((S.map τ).map Subtype.val) = vf (S.map Subtype.val) := by
  refine le_antisymm ?_ (vf_le_vf_map_circleReparam hτ S)
  have h := vf_le_vf_map_circleReparam hτ.symm (S.map τ)
  have hmap : (S.map τ).map τ.symm = S := by
    rw [List.map_map, show (⇑τ.symm ∘ ⇑τ : unitCircle → unitCircle) = id from
      funext τ.symm_apply_apply, List.map_id]
  rwa [hmap] at h

private lemma cvar_comp_circle {σ₁ σ₂ : Set ℂ} (π : σ₁ → σ₂) (f : σ₂ → ℂ) (S : List σ₁) :
    cvar (f ∘ π) S = cvar f (S.map π) := by
  induction S with
  | nil => simp
  | cons x xs ih =>
    rcases xs with _ | ⟨y, rest⟩
    · simp
    · simp only [List.map_cons, cvar_cons_cons] at ih ⊢; rw [ih]; rfl

/-- List-level reparametrization identity:
`cvar(f ∘ τ⁻¹, τ(S)) / vf(τ(S)) = cvar(f, S) / vf(S)`. -/
theorem cvar_div_vf_comp_symm_map_circleReparam {τ : unitCircle ≃ₜ unitCircle}
    (hτ : IsCircleReparam τ) (f : unitCircle → ℂ) (S : List unitCircle) :
    cvar (f ∘ τ.symm) (S.map τ) / (vf ((S.map τ).map Subtype.val) : ℝ) =
      cvar f S / (vf (S.map Subtype.val) : ℝ) := by
  have hmap : (S.map τ).map τ.symm = S := by
    rw [List.map_map, show (⇑τ.symm ∘ ⇑τ : unitCircle → unitCircle) = id from
      funext τ.symm_apply_apply, List.map_id]
  rw [cvar_comp_circle τ.symm f (S.map τ), hmap, vf_map_circleReparam hτ S]

/-- Symmetric list-level reparametrization identity:
`cvar(f ∘ τ, τ⁻¹(S)) / vf(τ⁻¹(S)) = cvar(f, S) / vf(S)`. -/
theorem cvar_div_vf_comp_map_symm_circleReparam {τ : unitCircle ≃ₜ unitCircle}
    (hτ : IsCircleReparam τ) (f : unitCircle → ℂ) (S : List unitCircle) :
    cvar (f ∘ τ) (S.map τ.symm) / (vf ((S.map τ.symm).map Subtype.val) : ℝ) =
      cvar f S / (vf (S.map Subtype.val) : ℝ) :=
  cvar_div_vf_comp_symm_map_circleReparam hτ.symm f S

/-- Extended planar total variation on `𝕋` is invariant under circle reparametrizations. -/
theorem ePlanarVar_comp_circleReparam {τ : unitCircle ≃ₜ unitCircle} (hτ : IsCircleReparam τ)
    (f : unitCircle → ℂ) : ePlanarVar (f ∘ τ) = ePlanarVar f := by
  have hle : ∀ {σ : unitCircle ≃ₜ unitCircle}, IsCircleReparam σ → ∀ g : unitCircle → ℂ,
      ePlanarVar (g ∘ σ) ≤ ePlanarVar g := fun hσ g ↦
    ePlanarVar_le_iff.mpr fun S hS ↦ by
      rw [cvar_comp_circle _ g S, ← vf_map_circleReparam hσ S]
      exact ofReal_cvar_div_vf_le_ePlanarVar g fun h ↦ hS (List.map_eq_nil_iff.mp h)
  exact le_antisymm (hle hτ f) (by simpa [Function.comp_def] using hle hτ.symm (f ∘ τ))

/-- Quarter-turn counterclockwise rotation `z ↦ i z` as a homeomorphism of `𝕋`. -/
def circleRotI : unitCircle ≃ₜ unitCircle where
  toFun z := ⟨Complex.I * z.1, by simp [mem_unitCircle.mp z.2]⟩
  invFun z := ⟨-Complex.I * z.1, by simp [mem_unitCircle.mp z.2]⟩
  left_inv z := Subtype.ext (by simp [← mul_assoc])
  right_inv z := Subtype.ext (by simp [← mul_assoc])
  continuous_toFun := Continuous.subtype_mk (continuous_const.mul continuous_subtype_val)
    fun z ↦ by simp [mem_unitCircle.mp z.2]
  continuous_invFun := Continuous.subtype_mk (continuous_const.mul continuous_subtype_val)
    fun z ↦ by simp [mem_unitCircle.mp z.2]

@[simp, grind =] theorem coe_circleRotI (z : unitCircle) :
    (circleRotI z : ℂ) = Complex.I * z.1 := by simp [circleRotI]

@[simp, grind =] theorem coe_circleRotI_symm (z : unitCircle) :
    (circleRotI.symm z : ℂ) = -Complex.I * z.1 := by simp [circleRotI]

/-- Quarter-turn rotation `circleRotI` is an orientation-preserving circle reparametrization. -/
theorem isCircleReparam_circleRotI : IsCircleReparam circleRotI := by
  refine ⟨fun t ↦ t + Real.pi / 2, strictMono_id.add_const _, by fun_prop,
    fun t ↦ by ring, fun t ↦ Subtype.ext ?_⟩
  rw [coe_circleRotI, coe_circleExp, coe_circleExp, Complex.ofReal_add, add_mul, Complex.exp_add,
    mul_comm (Complex.exp _)]
  have hI : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
    simpa [div_mul_eq_mul_div] using Complex.exp_pi_div_two_mul_I
  rw [Complex.ofReal_div, Complex.ofReal_ofNat] at hI ⊢; rw [hI]

/-- Counterexample to the uninverted formula `cvar(f, S) / vf(S) = cvar(f ∘ τ, τ(S)) / vf(τ(S))`:
for `f = χ_{1}`, `S = [1, i]`, and `τ = circleRotI`,
`cvar(f ∘ τ, τ(S)) / vf(τ(S)) = 0` whereas `cvar(f, S) / vf(S) = 1`. -/
theorem circleRotI_cvar_div_vf_ne :
    cvar (⇑(PlanarBV.charSingleton oneUnitCircle) ∘ circleRotI)
        ([oneUnitCircle, iUnitCircle].map circleRotI) /
      (vf ((([oneUnitCircle, iUnitCircle].map circleRotI)).map Subtype.val) : ℝ) = 0 ∧
    cvar ⇑(PlanarBV.charSingleton oneUnitCircle) [oneUnitCircle, iUnitCircle] /
      (vf ([oneUnitCircle, iUnitCircle].map Subtype.val) : ℝ) = 1 ∧
    cvar (⇑(PlanarBV.charSingleton oneUnitCircle) ∘ circleRotI)
        ([oneUnitCircle, iUnitCircle].map circleRotI) /
      (vf ((([oneUnitCircle, iUnitCircle].map circleRotI)).map Subtype.val) : ℝ) ≠
    cvar ⇑(PlanarBV.charSingleton oneUnitCircle) [oneUnitCircle, iUnitCircle] /
      (vf ([oneUnitCircle, iUnitCircle].map Subtype.val) : ℝ) := by
  set f : unitCircle → ℂ := ⇑(PlanarBV.charSingleton oneUnitCircle)
  have hne_i : iUnitCircle ≠ oneUnitCircle := fun h ↦ by
    simpa using congrArg (Complex.im ∘ Subtype.val) h
  have hne_neg1 : circleRotI (circleRotI oneUnitCircle) ≠ oneUnitCircle := fun h ↦ by
    have hre := congrArg (Complex.re ∘ Subtype.val) h
    simp [coe_circleRotI] at hre; norm_num at hre
  have hne_negi : circleRotI (circleRotI iUnitCircle) ≠ oneUnitCircle := fun h ↦ by
    have him := congrArg (Complex.im ∘ Subtype.val) h; simp [coe_circleRotI] at him
  have hlhs : cvar (f ∘ circleRotI) ([oneUnitCircle, iUnitCircle].map circleRotI) /
      (vf ((([oneUnitCircle, iUnitCircle].map circleRotI)).map Subtype.val) : ℝ) = 0 := by
    simp [f, Function.comp_apply, PlanarBV.charSingleton_apply_of_ne hne_neg1,
      PlanarBV.charSingleton_apply_of_ne hne_negi]
  have hrhs : cvar f [oneUnitCircle, iUnitCircle] /
      (vf ([oneUnitCircle, iUnitCircle].map Subtype.val) : ℝ) = 1 := by
    simp [f, PlanarBV.charSingleton_apply_self, PlanarBV.charSingleton_apply_of_ne hne_i]
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; exact zero_ne_one⟩

/-! ### Reverse inequality `BV_{BG}(𝕋) ⊆ BV(𝕋)` and Banach algebra isomorphisms -/

private lemma circleHomeomorphOfLift (e : ℝ ≃o ℝ)
    (hper : ∀ t, e (t + 2 * Real.pi) = e t + 2 * Real.pi) :
    ∃ τ : unitCircle ≃ₜ unitCircle, IsCircleReparam τ ∧
      ∀ t, τ (circleExp t) = circleExp (e t) := by
  let ang : unitCircle → ℝ := fun z ↦ Classical.choose (exists_angle_mem_Ico 0 z)
  have hang : ∀ z : unitCircle, ang z ∈ Set.Ico 0 (2 * Real.pi) ∧ circleExp (ang z) = z :=
    fun z ↦ by
      have h := Classical.choose_spec (exists_angle_mem_Ico 0 z)
      exact ⟨⟨h.1.1, by linarith [h.1.2]⟩, h.2⟩
  let q : Set.Icc (0 : ℝ) (2 * Real.pi) → unitCircle := fun x ↦ circleExp x.1
  have hq_cont : Continuous q := continuous_circleExp.comp continuous_subtype_val
  have hq_quot : Topology.IsQuotientMap q := hq_cont.isClosedMap.isQuotientMap hq_cont
    fun z ↦ ⟨⟨ang z, Set.Ico_subset_Icc_self (hang z).1⟩, (hang z).2⟩
  have mkMap : ∀ (φ : ℝ ≃o ℝ), (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) →
      ∃ F : unitCircle → unitCircle, Continuous F ∧ ∀ t, F (circleExp t) = circleExp (φ t) := by
    intro φ hφ_per
    have hF_eq : ∀ t : ℝ, circleExp (φ (ang (circleExp t))) = circleExp (φ t) := fun t ↦ by
      set a₀ : ℝ := ang (circleExp t)
      obtain ⟨k, hk⟩ := (circleExp_eq_iff t a₀).mp (hang (circleExp t)).2.symm
      rw [hk, lift_add_int_mul_two_pi hφ_per, circleExp_add_int_mul_two_pi]
    refine ⟨fun z ↦ circleExp (φ (ang z)), hq_quot.continuous_iff.mpr ?_, hF_eq⟩
    rw [show (fun z ↦ circleExp (φ (ang z))) ∘ q =
      fun x : Set.Icc (0 : ℝ) (2 * Real.pi) ↦ circleExp (φ x.1) from funext fun x ↦ hF_eq x.1]
    exact continuous_circleExp.comp (φ.toHomeomorph.continuous.comp continuous_subtype_val)
  obtain ⟨F, hF_cont, hF_eq⟩ := mkMap e hper
  obtain ⟨G, hG_cont, hG_eq⟩ := mkMap e.symm fun t ↦
    e.injective (by rw [e.apply_symm_apply, hper, e.apply_symm_apply])
  exact ⟨{ toFun := F, invFun := G
           left_inv := fun z ↦ by rw [← (hang z).2, hF_eq, hG_eq, e.symm_apply_apply]
           right_inv := fun z ↦ by rw [← (hang z).2, hG_eq, hF_eq, e.apply_symm_apply]
           continuous_toFun := hF_cont, continuous_invFun := hG_cont },
    ⟨e, e.strictMono, e.toHomeomorph.continuous, hper, hF_eq⟩, hF_eq⟩

private lemma exists_circleReparam_map_im_pos (S : List unitCircle) :
    ∃ τ : unitCircle ≃ₜ unitCircle, IsCircleReparam τ ∧ ∀ z ∈ S, 0 < (τ z : ℂ).im := by
  classical
  let m : ℕ := S.length + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp [m]; positivity
  let cand : Fin m → unitCircle := fun k ↦ circleExp ((k.val : ℝ) / (m : ℝ) * (2 * Real.pi))
  have hcand_Ico : ∀ k : Fin m, (k.val : ℝ) / (m : ℝ) * (2 * Real.pi) ∈ Set.Ico 0 (2 * Real.pi) :=
    fun k ↦ ⟨by positivity, mul_lt_of_lt_one_left Real.two_pi_pos
      ((div_lt_one hm_pos).mpr (by exact_mod_cast k.isLt))⟩
  have hcand_inj : Function.Injective cand := fun i j hij ↦ Fin.ext (by
    have hinj := circleExp_injOn_of_sub_lt (s := Set.Ico 0 (2 * Real.pi))
      (fun a ha b hb ↦ abs_lt.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩)
      (hcand_Ico i) (hcand_Ico j) hij
    exact_mod_cast (div_left_inj₀ hm_pos.ne').mp (mul_right_cancel₀ Real.two_pi_pos.ne' hinj))
  obtain ⟨w₀, hw₀_mem, hw₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S.toFinset)
    (t := Finset.univ.map ⟨cand, hcand_inj⟩) ((List.toFinset_card_le S).trans_lt (by simp [m]))
  obtain ⟨k₀, _, rfl⟩ := Finset.mem_map.mp hw₀_mem
  set θ₀ : ℝ := (k₀.val : ℝ) / (m : ℝ) * (2 * Real.pi)
  have hθ₀_not : circleExp θ₀ ∉ S := fun h ↦ hw₀_not (List.mem_toFinset.mpr h)
  let α : unitCircle → ℝ := fun z ↦ Classical.choose (exists_angle_mem_Ico θ₀ z)
  have hα : ∀ z : unitCircle, α z ∈ Set.Ico θ₀ (θ₀ + 2 * Real.pi) ∧ circleExp (α z) = z :=
    fun z ↦ Classical.choose_spec (exists_angle_mem_Ico θ₀ z)
  let gaps : List ℝ := S.map fun z ↦ min (α z - θ₀) (θ₀ + 2 * Real.pi - α z)
  have hfold_min : ∀ L : List ℝ, (∀ r ∈ L, 0 < r) → 0 < L.foldr min (Real.pi / 4) ∧
      L.foldr min (Real.pi / 4) ≤ Real.pi / 4 ∧ ∀ r ∈ L, L.foldr min (Real.pi / 4) ≤ r := fun L ↦ by
    induction L with
    | nil => exact fun _ ↦ ⟨by simp; linarith [Real.pi_pos], le_rfl, fun _ h ↦ by simp at h⟩
    | cons a bs ih =>
      intro hpos; obtain ⟨ih1, ih2, ih3⟩ := ih fun r hr ↦ hpos r (List.mem_cons_of_mem a hr)
      refine ⟨lt_min (hpos a List.mem_cons_self) ih1, (min_le_right _ _).trans ih2, fun r hr ↦ ?_⟩
      rcases List.mem_cons.mp hr with rfl | hbs
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih3 r hbs)
  set δ : ℝ := gaps.foldr min (Real.pi / 4)
  obtain ⟨hδ0, hδ_pi4, hδ_le⟩ := hfold_min gaps fun r hr ↦ by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
    have hgt : θ₀ < α z := lt_of_le_of_ne (hα z).1.1 fun h ↦
      hθ₀_not (by rw [h, (hα z).2]; exact hz)
    exact lt_min (by linarith) (by linarith [(hα z).1.2])
  have hratio_lt : (2 * Real.pi - δ) / (2 * Real.pi) < 1 :=
    (div_lt_one Real.two_pi_pos).mpr (by linarith)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) hratio_lt
  let g : ℝ → ℝ := fun t ↦ (2 * Real.pi) * (t / (2 * Real.pi)) ^ (n + 1)
  have hg_cont : Continuous g := by fun_prop
  have hg0 : g 0 = 0 := by simp [g]
  have hg2 : g (2 * Real.pi) = 2 * Real.pi := by
    dsimp [g]; rw [div_self Real.two_pi_pos.ne', one_pow, mul_one]
  have hg_mono : StrictMonoOn g (Set.Ici 0) := fun a ha b hb hab ↦
    mul_lt_mul_of_pos_left (pow_left_strictMonoOn₀ (Nat.succ_ne_zero n)
      (div_nonneg ha Real.two_pi_pos.le) (div_nonneg hb Real.two_pi_pos.le)
      ((div_lt_div_iff_of_pos_right Real.two_pi_pos).mpr hab)) Real.two_pi_pos
  have hg_hi : g (2 * Real.pi - δ) < Real.pi := by
    have hpow : ((2 * Real.pi - δ) / (2 * Real.pi)) ^ (n + 1) < 1 / 2 := (pow_le_pow_of_le_one
      (div_nonneg (by linarith [Real.pi_pos]) Real.two_pi_pos.le) hratio_lt.le
      (Nat.le_succ n)).trans_lt hn
    dsimp [g]; nlinarith [Real.two_pi_pos]
  let qf : ℝ → ℤ := fun t ↦ ⌊(t - θ₀) / (2 * Real.pi)⌋
  let rf : ℝ → ℝ := fun t ↦ (t - θ₀) - qf t * (2 * Real.pi)
  let ψ : ℝ → ℝ := fun t ↦ g (rf t) + qf t * (2 * Real.pi)
  have hrf_bounds : ∀ t : ℝ, 0 ≤ rf t ∧ rf t < 2 * Real.pi := fun t ↦
    ⟨by dsimp [rf, qf]; linarith [(le_div_iff₀ Real.two_pi_pos).mp
          (Int.floor_le ((t - θ₀) / (2 * Real.pi)))],
     by dsimp [rf, qf]; linarith [(div_lt_iff₀ Real.two_pi_pos).mp
          (Int.lt_floor_add_one ((t - θ₀) / (2 * Real.pi)))]⟩
  have hψ_per : ∀ t : ℝ, ψ (t + 2 * Real.pi) = ψ t + 2 * Real.pi := fun t ↦ by
    have hq : qf (t + 2 * Real.pi) = qf t + 1 := by
      dsimp [qf]; rw [show (t + 2 * Real.pi - θ₀) / (2 * Real.pi) =
        (t - θ₀) / (2 * Real.pi) + 1 by field_simp; ring, Int.floor_add_one]
    have hr : rf (t + 2 * Real.pi) = rf t := by dsimp [rf]; rw [hq]; push_cast; ring
    dsimp [ψ]; rw [hr, hq]; push_cast; ring
  have hψ_mono : StrictMono ψ := fun x y hxy ↦ by
    have hq_le : qf x ≤ qf y :=
      Int.floor_mono ((div_le_div_iff_of_pos_right Real.two_pi_pos).mpr (by linarith))
    rcases eq_or_lt_of_le hq_le with hq_eq | hq_lt
    · have hg_lt := hg_mono (hrf_bounds x).1 (hrf_bounds y).1 (by dsimp [rf]; rw [hq_eq]; linarith)
      dsimp [ψ]; rw [hq_eq]; linarith
    · have hq1 : (qf x : ℝ) + 1 ≤ (qf y : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hq_lt
      have hgx : g (rf x) < 2 * Real.pi :=
        hg2 ▸ hg_mono (hrf_bounds x).1 Real.two_pi_pos.le (hrf_bounds x).2
      have hgy : 0 ≤ g (rf y) := by dsimp [g]; have := (hrf_bounds y).1; positivity
      dsimp [ψ]; nlinarith [Real.two_pi_pos]
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    let k : ℤ := ⌊y / (2 * Real.pi)⌋; let y₀ : ℝ := y - k * (2 * Real.pi)
    have hy₀0 : 0 ≤ y₀ := by
      dsimp [y₀, k]
      linarith [(le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (y / (2 * Real.pi)))]
    have hy₀2 : y₀ < 2 * Real.pi := by
      dsimp [y₀, k]
      linarith [(div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (y / (2 * Real.pi)))]
    obtain ⟨s, hs_Icc, hgs⟩ := intermediate_value_Icc Real.two_pi_pos.le hg_cont.continuousOn
      (by rw [hg0, hg2]; exact ⟨hy₀0, hy₀2.le⟩)
    have hs_lt : s < 2 * Real.pi := lt_of_le_of_ne hs_Icc.2 fun hs2 ↦
      hy₀2.ne ((hs2 ▸ hgs).symm.trans hg2)
    have hs_floor : ⌊s / (2 * Real.pi)⌋ = 0 := Int.floor_eq_iff.mpr (by
      push_cast; exact ⟨div_nonneg hs_Icc.1 Real.two_pi_pos.le,
        by linarith [(div_lt_one Real.two_pi_pos).mpr hs_lt]⟩)
    let x : ℝ := θ₀ + s + k * (2 * Real.pi)
    have hqx : qf x = k := by
      dsimp [qf, x]; rw [show (θ₀ + s + k * (2 * Real.pi) - θ₀) / (2 * Real.pi) =
        s / (2 * Real.pi) + k by field_simp; ring, Int.floor_add_intCast, hs_floor, zero_add]
    exact ⟨x, by dsimp [ψ, rf, x, y₀] at hqx ⊢; rw [hqx, show θ₀ + s + ↑k * (2 * Real.pi) - θ₀ -
      ↑k * (2 * Real.pi) = s by ring, hgs]; ring⟩
  let e : ℝ ≃o ℝ :=
    { Equiv.ofBijective ψ ⟨hψ_mono.injective, hψ_surj⟩ with map_rel_iff' := hψ_mono.le_iff_le }
  obtain ⟨τ, hτ, hτ_eq⟩ := circleHomeomorphOfLift e hψ_per
  refine ⟨τ, hτ, fun z hz ↦ ?_⟩
  have hδ_z := hδ_le _ (List.mem_map.mpr ⟨z, hz, rfl⟩)
  have hα_lo : δ ≤ α z - θ₀ := hδ_z.trans (min_le_left _ _)
  have hα_hi : α z - θ₀ ≤ 2 * Real.pi - δ := by
    linarith [hδ_z.trans (min_le_right (α z - θ₀) (θ₀ + 2 * Real.pi - α z))]
  have hq0 : qf (α z) = 0 := Int.floor_eq_iff.mpr (by
    push_cast; exact ⟨div_nonneg (by linarith) Real.two_pi_pos.le,
      by linarith [(div_lt_one Real.two_pi_pos).mpr (show α z - θ₀ < 2 * Real.pi by linarith)]⟩)
  have he_α : e (α z) = g (α z - θ₀) := by change ψ (α z) = _; dsimp [ψ, rf]; rw [hq0]; simp
  have hg_pos : 0 < g (α z - θ₀) := by
    have hpos : 0 < α z - θ₀ := by linarith
    exact mul_pos Real.two_pi_pos (pow_pos (div_pos hpos Real.two_pi_pos) (n + 1))
  have hg_lt_pi : g (α z - θ₀) < Real.pi :=
    (hg_mono.monotoneOn (show 0 ≤ α z - θ₀ by linarith)
      (show 0 ≤ 2 * Real.pi - δ by linarith) hα_hi).trans_lt hg_hi
  rw [← (hα z).2, hτ_eq, he_α, coe_circleExp, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi hg_pos hg_lt_pi

private lemma cvar_congr_on {σ : Set ℂ} {f₁ f₂ : σ → ℂ} {L : List σ}
    (h : ∀ z ∈ L, f₁ z = f₂ z) : cvar f₁ L = cvar f₂ L := by
  induction L with
  | nil => simp
  | cons a bs ih =>
    rcases bs with _ | ⟨b, cs⟩
    · simp
    · simp only [cvar_cons_cons, h a List.mem_cons_self,
        h b (List.mem_cons_of_mem a List.mem_cons_self),
        ih fun w hw ↦ h w (List.mem_cons_of_mem a hw)]

/-- Planar variation on `𝕋` is bounded above by Berkson--Gillespie circle variation:
`var(f, 𝕋) ≤ var_𝕋(f)`. -/
theorem ePlanarVar_le_eCircleBGVar (f : unitCircle → ℂ) : ePlanarVar f ≤ eCircleBGVar f := by
  classical
  refine ePlanarVar_le_iff.mpr fun S hS ↦ ?_
  obtain ⟨τ, hτ, hS_im⟩ := exists_circleReparam_map_im_pos S
  rw [← cvar_div_vf_comp_symm_map_circleReparam hτ f S]
  set f₁ : unitCircle → ℂ := f ∘ τ.symm
  let σ_pos : Set ℂ := {z ∈ unitCircle | 0 ≤ z.im}
  let clamp : ℝ → ℝ := fun x ↦ max (-1) (min 1 x)
  have hclamp_sq : ∀ x : ℝ, (clamp x) ^ 2 ≤ 1 := fun x ↦ by
    nlinarith [show -1 ≤ clamp x from le_max_left _ _,
      show clamp x ≤ 1 from max_le (by norm_num) (min_le_left _ _)]
  let upperLift : ℝ → unitCircle := fun x ↦
    ⟨(clamp x : ℂ) + Complex.I * (Real.sqrt (1 - (clamp x) ^ 2) : ℂ), by
      rw [mem_unitCircle]
      have hsq : ‖(clamp x : ℂ) + Complex.I * (Real.sqrt (1 - (clamp x) ^ 2) : ℂ)‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero,
          sub_zero, zero_add, add_zero]
        rw [← sq, ← sq, Real.sq_sqrt (by linarith [hclamp_sq x])]; ring
      nlinarith [norm_nonneg ((clamp x : ℂ) + Complex.I * (Real.sqrt (1 - (clamp x) ^ 2) : ℂ))]⟩
  let g : ℝ → ℂ := fun x ↦ f₁ (upperLift x)
  have hupper_eq : ∀ z : σ_pos, upperLift (z : ℂ).re = ⟨(z : ℂ), z.2.1⟩ := fun z ↦ by
    have hns := Complex.normSq_eq_norm_sq (z : ℂ)
    rw [mem_unitCircle.mp z.2.1, one_pow, Complex.normSq_apply] at hns
    have hre := abs_le.mp ((Complex.abs_re_le_norm (z : ℂ)).trans_eq (mem_unitCircle.mp z.2.1))
    have hcl : clamp (z : ℂ).re = (z : ℂ).re := by
      dsimp [clamp]; rw [min_eq_right hre.2, max_eq_right hre.1]
    have him : Real.sqrt (1 - (z : ℂ).re ^ 2) = (z : ℂ).im := by
      rw [show 1 - (z : ℂ).re ^ 2 = (z : ℂ).im ^ 2 by nlinarith, Real.sqrt_sq z.2.2]
    apply Subtype.ext; apply Complex.ext <;> simp [upperLift, hcl, him]
  let toPos : unitCircle → σ_pos := fun w ↦
    if hw : 0 ≤ (w : ℂ).im then ⟨w.1, w.2, hw⟩ else ⟨1, by simp, by simp⟩
  let S_pos : List σ_pos := (S.map τ).map toPos
  have hS_pos_val : S_pos.map Subtype.val = (S.map τ).map Subtype.val := by
    rw [List.map_map, List.map_eq_map_iff]; intro w hw
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw; simp [toPos, (hS_im z hz).le]
  let u : realProjSet σ_pos → ℂ := fun w ↦ g (w : ℂ).re
  have hext_eq : ∀ z : σ_pos, extRealAxis u z = f₁ ⟨(z : ℂ), z.2.1⟩ := fun z ↦ by
    rw [extRealAxis_apply]; change g (z : ℂ).re = _; dsimp [g]; rw [hupper_eq z]
  have hcvar_eq : cvar (extRealAxis u) S_pos = cvar f₁ (S.map τ) := by
    change cvar (extRealAxis u) ((S.map τ).map toPos) = cvar f₁ (S.map τ)
    rw [← cvar_comp_circle toPos (extRealAxis u) (S.map τ)]
    refine cvar_congr_on fun w hw ↦ ?_
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
    have him : 0 ≤ (τ z : ℂ).im := (hS_im z hz).le; dsimp [toPos]; split_ifs; exact hext_eq _
  have hcos_img : Real.cos '' Set.Icc 0 Real.pi = Set.Icc (-1 : ℝ) 1 := by
    ext x; refine ⟨fun ⟨θ, _, h⟩ ↦ h ▸ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩,
      fun hx ↦ intermediate_value_Icc' Real.pi_pos.le Real.continuous_cos.continuousOn
        (by simpa using hx)⟩
  have hre_sub : Complex.re '' σ_pos ⊆ Set.Icc (-1 : ℝ) 1 := by
    rintro _ ⟨z, ⟨hz1, _⟩, rfl⟩
    exact abs_le.mp ((Complex.abs_re_le_norm z).trans_eq (mem_unitCircle.mp hz1))
  have hcos_comp : Set.EqOn (g ∘ Real.cos) (fun θ ↦ f₁ (circleExp θ)) (Set.Icc 0 Real.pi) := by
    intro θ hθ; dsimp [g, Function.comp_def]; congr 1; apply Subtype.ext
    have hcl : clamp (Real.cos θ) = Real.cos θ := by
      dsimp [clamp]; rw [min_eq_right (Real.cos_le_one θ), max_eq_right (Real.neg_one_le_cos θ)]
    have hsin : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
      rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
        Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc hθ)]
    change ((clamp (Real.cos θ) : ℂ) +
      Complex.I * (Real.sqrt (1 - (clamp (Real.cos θ)) ^ 2) : ℂ)) = (circleExp θ : ℂ)
    rw [hcl, hsin, coe_circleExp, Complex.exp_mul_I]; simp [mul_comm Complex.I]
  calc ENNReal.ofReal (cvar f₁ (S.map τ) / (vf ((S.map τ).map Subtype.val) : ℝ))
      = ENNReal.ofReal (cvar (extRealAxis u) S_pos / (vf (S_pos.map Subtype.val) : ℝ)) := by
          rw [hcvar_eq, hS_pos_val]
    _ ≤ ePlanarVar (extRealAxis u) := ofReal_cvar_div_vf_le_ePlanarVar (extRealAxis u)
          fun h ↦ hS (List.map_eq_nil_iff.mp (List.map_eq_nil_iff.mp h))
    _ ≤ eVariationOn g (Complex.re '' σ_pos) := (ePlanarVar_extRealAxis_le u).trans_eq
          (ePlanarVar_ofReal_image_re_eq_eVariationOn (Complex.re '' σ_pos) g)
    _ ≤ eVariationOn g (Set.Icc (-1 : ℝ) 1) := eVariationOn.mono g hre_sub
    _ = eVariationOn (fun θ ↦ f₁ (circleExp θ)) (Set.Icc 0 Real.pi) := by
          rw [← hcos_img,
            ← eVariationOn.comp_eq_of_antitoneOn g Real.cos Real.strictAntiOn_cos.antitoneOn]
          exact eVariationOn.eq_of_eqOn hcos_comp
    _ ≤ eCircleBGVar f :=
          (eVariationOn.mono _ (Set.Icc_subset_Icc_right (by linarith [Real.pi_pos]))).trans_eq
            ((eCircleBGVar_def f₁).symm.trans (eCircleBGVar_comp_circleReparam hτ.symm f))

/-- Every function in `BV_{BG}(𝕋)` belongs to `BV(𝕋)`. -/
theorem MemCircleBVBG.memPlanarBV {f : unitCircle → ℂ} (hf : MemCircleBVBG f) : MemPlanarBV f :=
  memPlanarBV_iff_lt_top.mpr ⟨hf.1, (ePlanarVar_le_eCircleBGVar f).trans_lt hf.2⟩

/-- Membership equivalence `f ∈ BV(𝕋) ↔ f ∈ BV_{BG}(𝕋)` on the unit circle. -/
theorem memPlanarBV_unitCircle_iff {f : unitCircle → ℂ} : MemPlanarBV f ↔ MemCircleBVBG f :=
  ⟨MemPlanarBV.memCircleBVBG, MemCircleBVBG.memPlanarBV⟩

namespace CircleBVBG

/-- Canonical unital `ℂ`-algebra inclusion `BV_{BG}(𝕋) →ₐ[ℂ] BV(𝕋)`. -/
def toPlanarBV : CircleBVBG →ₐ[ℂ] PlanarBV unitCircle where
  toFun g := ⟨g, g.memCircleBVBG.memPlanarBV⟩
  map_one' := PlanarBV.ext fun _ ↦ rfl; map_mul' _ _ := PlanarBV.ext fun _ ↦ rfl
  map_zero' := PlanarBV.ext fun _ ↦ rfl; map_add' _ _ := PlanarBV.ext fun _ ↦ rfl
  commutes' _ := PlanarBV.ext fun _ ↦ rfl

@[simp, grind =] theorem toPlanarBV_apply (g : CircleBVBG) (z : unitCircle) :
    g.toPlanarBV z = g z := by rfl

@[simp, grind =] theorem supNorm_toPlanarBV (g : CircleBVBG) :
    g.toPlanarBV.supNorm = g.supNorm := by rw [PlanarBV.supNorm_def, CircleBVBG.supNorm_def]; rfl

/-- Planar variation of `g.toPlanarBV` is at most `g.variation`. -/
theorem variation_toPlanarBV_le (g : CircleBVBG) : g.toPlanarBV.variation ≤ g.variation :=
  ENNReal.toReal_mono g.eCircleBGVar_ne_top (ePlanarVar_le_eCircleBGVar (g : unitCircle → ℂ))

/-- Contractive norm bound `‖g.toPlanarBV‖ ≤ ‖g‖` for `BV_{BG}(𝕋) →ₐ[ℂ] BV(𝕋)`. -/
theorem norm_toPlanarBV_le (g : CircleBVBG) : ‖g.toPlanarBV‖ ≤ ‖g‖ := by
  rw [PlanarBV.norm_def, CircleBVBG.norm_def, supNorm_toPlanarBV]
  linarith [variation_toPlanarBV_le g]

end CircleBVBG

end

end Papers.arxiv_2206_00986
