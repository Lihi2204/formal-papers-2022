module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syed Husain, Friedrich Littmann,
   "Concentration inequalities for Paley-Wiener spaces", arXiv:2210.10029,
   https://arxiv.org/abs/2210.10029. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PaleyWienerConvex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Paley–Wiener Spaces, Nyquist Density, Logan's Phenomenon, and Discrete Convolution Inverses

Foundational definitions and general operator estimates from Sections 1–3 of
Husain and Littmann, *Concentration inequalities for Paley–Wiener spaces* (`arXiv:2210.10029`):

* Frequency intervals `freqInterval τ = [-τ, τ]` and frequency hypercubes
  `freqCube d lam = [-lam, lam]^d`, paired with the integrable Paley–Wiener space `PW¹(Ω)`
  (`MeasureTheory.IsPaleyWienerOne`).
* Maximum Nyquist density `nyquistDensity N K = |K|⁻¹ sup_u |N ∩ (u + K)|`.
* Logan's `L¹` recovery theorem (`logan_recovery_uniqueness`): if `‖G χ_N‖₁ < (1 / 2) ‖G‖₁`
  for every nonzero `G ∈ PW¹(Ω)`, then any `F ∈ PW¹(Ω)` is the unique best `L¹`-approximation
  in `PW¹(Ω)` to `F + n` for every `n ∈ L¹` supported in `N`.
* General kernel-inversion concentration bound (`concentration_of_convolution_inverse`) and
  discrete atomic measure convolution (`discreteConv`) with `L¹` norm bound, Fourier multiplier
  identity, and inversion on `PW¹(Ω)`.

## Main declarations

* `Papers.«arxiv-2210.10029».freqInterval`, `Papers.«arxiv-2210.10029».freqCube`
* `Papers.«arxiv-2210.10029».nyquistDensity`, `Papers.«arxiv-2210.10029».logan_recovery_uniqueness`
* `Papers.«arxiv-2210.10029».concentration_of_convolution_inverse`
* `Papers.«arxiv-2210.10029».discreteConv`, `Papers.«arxiv-2210.10029».integrable_discreteConv`,
  `Papers.«arxiv-2210.10029».integral_norm_discreteConv_le`,
  `Papers.«arxiv-2210.10029».fourier_discreteConv`,
  `Papers.«arxiv-2210.10029».isPaleyWienerOne_discreteConv`,
  `Papers.«arxiv-2210.10029».discreteConv_convolution_ae_eq_self`

## Source correspondence (`Reconstruction_theorems_v4.tex`)

* Section 1 (`\label{intro-mass}`, `\label{logan-phenom}`): `freqInterval`, `freqCube`,
  `logan_recovery_uniqueness`, `recovery_of_concentration_bound`.
* Section 2 (lines 117–120): `nyquistDensity`, `volume_real_inter_vadd_le_nyquistDensity_mul`.
* Section 3 (lines 176–189, 321–335) & Section 4 (lines 422–444):
  `concentration_of_convolution_inverse`, `discreteConv`, `discreteConv_convolution_ae_eq_self`.
-/

public section
noncomputable section

open MeasureTheory Set Filter ContinuousLinearMap
open scoped ContDiff Convolution ENNReal FourierTransform InnerProductSpace Pointwise
  RealInnerProductSpace

namespace Papers.arxiv_2210_10029

/-! ### 1. Frequency Domains and Nyquist Density -/

/-- The symmetric frequency interval `[-τ, τ] ⊆ ℝ` for one-dimensional Paley–Wiener spaces. -/
@[expose] def freqInterval (τ : ℝ) : Set ℝ :=
  Icc (-τ) τ

lemma freqInterval_def (τ : ℝ) : freqInterval τ = Icc (-τ) τ := rfl

@[simp]
lemma mem_freqInterval_iff {τ t : ℝ} : t ∈ freqInterval τ ↔ -τ ≤ t ∧ t ≤ τ := Iff.rfl

theorem convex_freqInterval (τ : ℝ) : Convex ℝ (freqInterval τ) :=
  convex_Icc (-τ) τ

theorem measurableSet_freqInterval (τ : ℝ) : MeasurableSet (freqInterval τ) :=
  measurableSet_Icc

/-- The symmetric frequency hypercube `[-lam, lam]^d ⊆ EuclideanSpace ℝ (Fin d)`. -/
@[expose] def freqCube (d : ℕ) (lam : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | ∀ i : Fin d, ξ i ∈ Icc (-lam) lam}

lemma freqCube_def (d : ℕ) (lam : ℝ) :
    freqCube d lam = {ξ | ∀ i : Fin d, ξ i ∈ Icc (-lam) lam} := rfl

@[simp]
lemma mem_freqCube_iff {d : ℕ} {lam : ℝ} {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ freqCube d lam ↔ ∀ i : Fin d, -lam ≤ ξ i ∧ ξ i ≤ lam := Iff.rfl

theorem convex_freqCube (d : ℕ) (lam : ℝ) : Convex ℝ (freqCube d lam) := by
  intro x hx y hy a b ha hb hab i
  exact convex_Icc (-lam) lam (hx i) (hy i) ha hb hab

theorem measurableSet_freqCube (d : ℕ) (lam : ℝ) : MeasurableSet (freqCube d lam) := by
  have heq : freqCube d lam =
      ⋂ i : Fin d, {ξ : EuclideanSpace ℝ (Fin d) | ξ i ∈ Icc (-lam) lam} := by
    ext ξ; simp [freqCube]
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ measurableSet_Icc.preimage ?_
  exact (EuclideanSpace.proj i).continuous.measurable

/-- Euclidean norm bound `‖ξ‖ ≤ √d * lam` on `freqCube d lam` for `0 ≤ lam`. -/
theorem norm_le_sqrt_mul_of_mem_freqCube {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ freqCube d lam) :
    ‖ξ‖ ≤ √(d : ℝ) * lam := by
  have hsq : ‖ξ‖ ^ 2 ≤ (√(d : ℝ) * lam) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖ξ i‖ ^ 2
        ≤ ∑ _i : Fin d, lam ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
          have h1 : |ξ.ofLp i| ≤ lam := abs_le.mpr (hξ i)
          have h2 : |ξ.ofLp i| ^ 2 ≤ lam ^ 2 := by nlinarith [abs_nonneg (ξ.ofLp i)]
          simpa [sq_abs] using h2
      _ = (d : ℝ) * lam ^ 2 := by simp
  have h1 : |‖ξ‖| ≤ |√(d : ℝ) * lam| := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg ξ), abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hlam)] at h1

section NyquistAndLogan

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma volume_vadd (u : E) (K : Set E) : volume (u +ᵥ K) = volume K := by
  have heq : u +ᵥ K = (fun x : E ↦ (-u) + x) ⁻¹' K := by
    ext x
    simp [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  rw [heq, measure_preimage_add volume (-u) K]

/-- Maximum Nyquist density `ρ(N, K) = |K|⁻¹ sup_{u ∈ E} |N ∩ (u + K)|` of `N` relative to `K`. -/
@[expose] def nyquistDensity (N K : Set E) : ℝ :=
  (volume.real K)⁻¹ * ⨆ u : E, volume.real (N ∩ (u +ᵥ K))

theorem nyquistDensity_def (N K : Set E) :
    nyquistDensity N K = (volume.real K)⁻¹ * ⨆ u : E, volume.real (N ∩ (u +ᵥ K)) := rfl

theorem bddAbove_volume_real_inter_vadd (N : Set E) {K : Set E} (hK : volume K ≠ ⊤) :
    BddAbove (range fun u : E ↦ volume.real (N ∩ (u +ᵥ K))) := by
  refine ⟨volume.real K, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hvu : volume (u +ᵥ K) = volume K := volume_vadd u K
  have hfin : volume (u +ᵥ K) ≠ ⊤ := hvu ▸ hK
  calc volume.real (N ∩ (u +ᵥ K))
      ≤ volume.real (u +ᵥ K) := measureReal_mono inter_subset_right hfin
    _ = volume.real K := by simp [Measure.real, hvu]

theorem nyquistDensity_nonneg (N K : Set E) : 0 ≤ nyquistDensity N K := by
  rw [nyquistDensity_def]
  exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
    (Real.iSup_nonneg fun _ ↦ measureReal_nonneg)

theorem volume_real_inter_vadd_le_nyquistDensity_mul (N : Set E) {K : Set E}
    (hK_pos : 0 < volume.real K) (hK_fin : volume K ≠ ⊤) (u : E) :
    volume.real (N ∩ (u +ᵥ K)) ≤ nyquistDensity N K * volume.real K := by
  rw [nyquistDensity_def]
  have hle : volume.real (N ∩ (u +ᵥ K)) ≤ ⨆ v : E, volume.real (N ∩ (v +ᵥ K)) :=
    le_ciSup (bddAbove_volume_real_inter_vadd N hK_fin) u
  calc volume.real (N ∩ (u +ᵥ K))
      ≤ ⨆ v : E, volume.real (N ∩ (v +ᵥ K)) := hle
    _ = ((volume.real K)⁻¹ * ⨆ v : E, volume.real (N ∩ (v +ᵥ K))) * volume.real K := by
        rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul]

/-! ### 2. Logan's Phenomenon (`L¹` Exact Signal Recovery) -/

/-- **Logan's phenomenon**: if `‖G χ_N‖₁ < (1 / 2) ‖G‖₁` for every nonzero `G ∈ PW¹(Ω)`, then for
any `F ∈ PW¹(Ω)` and any `n ∈ L¹` vanishing a.e. outside `N`, `F` is the unique best
`L¹`-approximation to `F + n` in `PW¹(Ω)`. -/
theorem logan_recovery_uniqueness {Ω : Set E} {N : Set E} (hN : MeasurableSet N)
    (hconc : ∀ G : E → ℂ, IsPaleyWienerOne Ω G → (∫ x, ‖G x‖) ≠ 0 →
      ∫ x in N, ‖G x‖ < (1 / 2 : ℝ) * ∫ x, ‖G x‖)
    {F n Ftilde : E → ℂ} (hF : IsPaleyWienerOne Ω F) (hn : Integrable n volume)
    (hnsupp : ∀ᵐ x ∂volume, x ∉ N → n x = 0) (hFtilde : IsPaleyWienerOne Ω Ftilde)
    (hne : ¬ (Ftilde =ᵐ[volume] F)) :
    ∫ x, ‖(F + n - F) x‖ < ∫ x, ‖(F + n - Ftilde) x‖ := by
  set G : E → ℂ := Ftilde - F
  have hG_pw : IsPaleyWienerOne Ω G := hFtilde.sub hF
  have hG_int_ne : (∫ x, ‖G x‖) ≠ 0 := by
    intro hzero
    have hae : (fun x ↦ ‖G x‖) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hG_pw.integrable.norm).mp hzero
    refine hne (hae.mono fun x hx ↦ ?_)
    have hGx : G x = 0 := norm_eq_zero.mp hx
    exact sub_eq_zero.mp hGx
  have hG_conc : ∫ x in N, ‖G x‖ < (1 / 2 : ℝ) * ∫ x, ‖G x‖ := hconc G hG_pw hG_int_ne
  have hsplit_G : ∫ x, ‖G x‖ = (∫ x in N, ‖G x‖) + ∫ x in Nᶜ, ‖G x‖ :=
    (integral_add_compl hN hG_pw.integrable.norm).symm
  have hsplit_nG : ∫ x, ‖(n - G) x‖ = (∫ x in N, ‖(n - G) x‖) + ∫ x in Nᶜ, ‖(n - G) x‖ :=
    (integral_add_compl hN (hn.sub hG_pw.integrable).norm).symm
  have hsplit_n : ∫ x, ‖n x‖ = (∫ x in N, ‖n x‖) + ∫ x in Nᶜ, ‖n x‖ :=
    (integral_add_compl hN hn.norm).symm
  have hn_compl : ∫ x in Nᶜ, ‖n x‖ = 0 := by
    rw [← integral_indicator hN.compl]
    refine integral_eq_zero_of_ae (hnsupp.mono fun x h0 ↦ ?_)
    by_cases hx : x ∈ N
    · simp [hx]
    · simp [hx, h0 hx]
  have hnG_compl : ∫ x in Nᶜ, ‖(n - G) x‖ = ∫ x in Nᶜ, ‖G x‖ := by
    refine setIntegral_congr_ae hN.compl ?_
    filter_upwards [hnsupp] with x h0 hx
    simp [Pi.sub_apply, h0 hx]
  have htri : ∫ x in N, ‖n x‖ ≤ (∫ x in N, ‖(n - G) x‖) + ∫ x in N, ‖G x‖ := by
    rw [← integral_add (μ := volume.restrict N) (hn.sub hG_pw.integrable).norm.integrableOn
      hG_pw.integrable.norm.integrableOn]
    refine setIntegral_mono_on hn.norm.integrableOn
      ((hn.sub hG_pw.integrable).norm.integrableOn.add hG_pw.integrable.norm.integrableOn) hN
      fun x _ ↦ ?_
    simpa [Pi.sub_apply] using norm_le_norm_sub_add (n x) (G x)
  have hleft : (fun x ↦ ‖(F + n - F) x‖) = fun x ↦ ‖n x‖ := by
    ext x; simp [Pi.add_apply, Pi.sub_apply]
  have hright : (fun x ↦ ‖(F + n - Ftilde) x‖) = fun x ↦ ‖(n - G) x‖ := by
    ext x
    have hsub : (F + n - Ftilde) x = (n - G) x := by
      simp only [G, Pi.add_apply, Pi.sub_apply]
      ring
    rw [hsub]
  rw [hleft, hright, hsplit_n, hn_compl, add_zero, hsplit_nG, hnG_compl]
  linarith

/-- Sufficient concentration bound `(C * D < 1 / 2)` for Logan's recovery hypothesis. -/
theorem recovery_of_concentration_bound {Ω N : Set E} {C D : ℝ} (hCD : C * D < 1 / 2)
    (hbound : ∀ G : E → ℂ, IsPaleyWienerOne Ω G →
      ∫ x in N, ‖G x‖ ≤ C * D * ∫ x, ‖G x‖)
    (G : E → ℂ) (hG : IsPaleyWienerOne Ω G) (hG_ne : (∫ x, ‖G x‖) ≠ 0) :
    ∫ x in N, ‖G x‖ < (1 / 2 : ℝ) * ∫ x, ‖G x‖ := by
  have hpos : 0 < ∫ x, ‖G x‖ :=
    lt_of_le_of_ne (integral_nonneg fun _ ↦ norm_nonneg _) hG_ne.symm
  exact (hbound G hG).trans_lt (mul_lt_mul_of_pos_right hCD hpos)

/-! ### 3. General Convolution-Inversion Concentration Bound -/

/-- **General kernel-inversion concentration bound** (Section 3, eq. (4)): if `G = f * g` a.e.
with `g` bounded by `M_g` and supported in a bounded measurable set `W`, and `‖f‖₁ ≤ C_inv ‖G‖₁`,
then `∫_N ‖G‖ ≤ M_g * C_inv * (sup_y |N ∩ (y + W)|) * ‖G‖₁`. -/
theorem concentration_of_convolution_inverse {g : E → ℝ} {W N : Set E}
    (hW_meas : MeasurableSet W) (hW_bdd : Bornology.IsBounded W)
    (hN_meas : MeasurableSet N) (hg_meas : Measurable g)
    (hg_supp : Function.support g ⊆ W) {M_g : ℝ} (hMg : 0 ≤ M_g)
    (hg_bound : ∀ x : E, |g x| ≤ M_g)
    {f G : E → ℂ} (hf : Integrable f volume) (hG : Integrable G volume)
    (hconv : G =ᵐ[volume] f ⋆[mul ℂ ℂ] (fun x ↦ (g x : ℂ)))
    {C_inv : ℝ}
    (hf_bound : ∫ x, ‖f x‖ ≤ C_inv * ∫ x, ‖G x‖) :
    ∫ x in N, ‖G x‖ ≤ M_g * C_inv * (⨆ y : E, volume.real (N ∩ (y +ᵥ W))) * ∫ x, ‖G x‖ := by
  have hW_fin : volume W ≠ ⊤ := hW_bdd.measure_lt_top.ne
  have hg_int : Integrable (fun x : E ↦ (g x : ℂ)) volume := by
    refine Integrable.mono' (g := fun x : E ↦ W.indicator (fun _ ↦ M_g) x)
      ((integrableOn_const (hs := hW_fin) (hC := by simp)).integrable_indicator hW_meas)
      (Complex.measurable_ofReal.comp hg_meas).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    by_cases hx : x ∈ W
    · simp [hx, hg_bound x]
    · have hgx0 : g x = 0 := Function.notMem_support.mp fun hm ↦ hx (hg_supp hm)
      simp [hx, hgx0]
  have hprod_int : Integrable (fun p : E × E ↦ ‖f p.2‖ * |g (p.1 - p.2)|) (volume.prod volume) := by
    have h1 := (hf.convolution_integrand (mul ℂ ℂ) hg_int).norm
    refine h1.congr (Eventually.of_forall fun p ↦ ?_)
    simp [mul_apply', Complex.norm_real, Real.norm_eq_abs]
  have hprod_N_int : Integrable
      (fun p : E × E ↦ N.indicator (fun _ ↦ (1 : ℝ)) p.1 * (‖f p.2‖ * |g (p.1 - p.2)|))
      (volume.prod volume) := by
    refine hprod_int.bdd_mul (c := 1)
      ((measurable_const.indicator hN_meas).comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p.1 ∈ N <;> simp [hp]
  have h_inner_bound : ∀ y : E,
      (∫ x, N.indicator (fun _ ↦ (1 : ℝ)) x * |g (x - y)|) ≤
        M_g * volume.real (N ∩ (y +ᵥ W)) := fun y ↦ by
    have hpt : ∀ x : E,
        N.indicator (fun _ ↦ (1 : ℝ)) x * |g (x - y)| ≤
          (N ∩ (y +ᵥ W)).indicator (fun _ ↦ M_g) x := fun x ↦ by
      by_cases hxN : x ∈ N
      · by_cases hxyW : x - y ∈ W
        · have hmem : x ∈ N ∩ (y +ᵥ W) := ⟨hxN, ⟨x - y, hxyW, add_sub_cancel y x⟩⟩
          simp [hxN, hmem, hg_bound (x - y)]
        · have hgx0 : g (x - y) = 0 := Function.notMem_support.mp fun hm ↦ hxyW (hg_supp hm)
          have hnotmem : x ∉ N ∩ (y +ᵥ W) := by
            rintro ⟨_, ⟨w, hw, rfl⟩⟩
            exact hxyW (by simpa using hw)
          simp [hxN, hgx0, hnotmem]
      · have hnotmem : x ∉ N ∩ (y +ᵥ W) := fun h ↦ hxN h.1
        simp [hxN, hnotmem]
    have hNW_meas : MeasurableSet (N ∩ (y +ᵥ W)) := hN_meas.inter (hW_meas.const_vadd y)
    have hvy : volume (y +ᵥ W) = volume W := volume_vadd y W
    have hNW_fin : volume (N ∩ (y +ᵥ W)) ≠ ⊤ :=
      ne_top_of_le_ne_top (hvy ▸ hW_fin) (measure_mono inter_subset_right)
    have hrhs_int : Integrable ((N ∩ (y +ᵥ W)).indicator (fun _ ↦ M_g)) volume :=
      (integrableOn_const (hs := hNW_fin) (hC := by simp)).integrable_indicator hNW_meas
    have hlhs_int :
        Integrable (fun x : E ↦ N.indicator (fun _ ↦ (1 : ℝ)) x * |g (x - y)|) volume := by
      have hg_sub : Integrable (fun x : E ↦ |g (x - y)|) volume :=
        (hg_int.norm.comp_sub_right y).congr (Eventually.of_forall fun x ↦ by
          simp [Complex.norm_real, Real.norm_eq_abs])
      refine hg_sub.bdd_mul (c := 1) (measurable_const.indicator hN_meas).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ N <;> simp [hx]
    calc ∫ x, N.indicator (fun _ ↦ (1 : ℝ)) x * |g (x - y)|
        ≤ ∫ x, (N ∩ (y +ᵥ W)).indicator (fun _ ↦ M_g) x :=
          integral_mono hlhs_int hrhs_int hpt
      _ = volume.real (N ∩ (y +ᵥ W)) * M_g := by
          rw [integral_indicator hNW_meas, setIntegral_const, smul_eq_mul]
      _ = M_g * volume.real (N ∩ (y +ᵥ W)) := mul_comm _ _
  have hsup_bdd := bddAbove_volume_real_inter_vadd N hW_fin
  have hstep1 : ∫ x in N, ‖G x‖ ≤ ∫ x in N, ∫ y, ‖f y‖ * |g (x - y)| := by
    refine MeasureTheory.setIntegral_mono_ae hG.norm.integrableOn
      hprod_int.integral_prod_left.integrableOn ?_
    filter_upwards [hconv] with x hx
    rw [hx]
    simpa [convolution_def, mul_apply', norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun y : E ↦ f y * (g (x - y) : ℂ))
  have hstep2 : (∫ x in N, ∫ y, ‖f y‖ * |g (x - y)|) =
      ∫ y, ‖f y‖ * ∫ x, N.indicator (fun _ ↦ (1 : ℝ)) x * |g (x - y)| := by
    have hind : (∫ x in N, ∫ y, ‖f y‖ * |g (x - y)|) =
        ∫ x, ∫ y, N.indicator (fun _ ↦ (1 : ℝ)) x * (‖f y‖ * |g (x - y)|) := by
      rw [← integral_indicator hN_meas]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ N <;> simp [hx]
    rw [hind, integral_integral_swap hprod_N_int]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hrearr : (fun x : E ↦ N.indicator (fun _ ↦ (1 : ℝ)) x * (‖f y‖ * |g (x - y)|)) =
        fun x : E ↦ ‖f y‖ * (N.indicator (fun _ ↦ (1 : ℝ)) x * |g (x - y)|) := by
      ext x; ring
    simp_rw [hrearr, integral_const_mul]
  have hstep3 : (∫ y, ‖f y‖ * ∫ x, N.indicator (fun _ ↦ (1 : ℝ)) x * |g (x - y)|) ≤
      M_g * (⨆ y : E, volume.real (N ∩ (y +ᵥ W))) * ∫ y, ‖f y‖ := by
    rw [← integral_const_mul]
    have hdom :
        Integrable (fun y : E ↦ M_g * (⨆ z : E, volume.real (N ∩ (z +ᵥ W))) * ‖f y‖) volume :=
      hf.norm.const_mul _
    have hlhs : Integrable
        (fun y : E ↦ ‖f y‖ * ∫ x, N.indicator (fun _ ↦ (1 : ℝ)) x * |g (x - y)|) volume := by
      have hswap := hprod_N_int.integral_prod_right
      refine hswap.congr (Eventually.of_forall fun y ↦ ?_)
      have hrearr : (fun x : E ↦ N.indicator (fun _ ↦ (1 : ℝ)) x * (‖f y‖ * |g (x - y)|)) =
          fun x : E ↦ ‖f y‖ * (N.indicator (fun _ ↦ (1 : ℝ)) x * |g (x - y)|) := by
        ext x; ring
      simp_rw [hrearr, integral_const_mul]
    refine integral_mono hlhs hdom fun y ↦ ?_
    have hsup_le : volume.real (N ∩ (y +ᵥ W)) ≤ ⨆ z : E, volume.real (N ∩ (z +ᵥ W)) :=
      le_ciSup hsup_bdd y
    calc ‖f y‖ * ∫ x, N.indicator (fun _ ↦ (1 : ℝ)) x * |g (x - y)|
        ≤ ‖f y‖ * (M_g * volume.real (N ∩ (y +ᵥ W))) :=
          mul_le_mul_of_nonneg_left (h_inner_bound y) (norm_nonneg _)
      _ ≤ ‖f y‖ * (M_g * ⨆ z : E, volume.real (N ∩ (z +ᵥ W))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsup_le hMg) (norm_nonneg _)
      _ = M_g * (⨆ z : E, volume.real (N ∩ (z +ᵥ W))) * ‖f y‖ := by ring
  have hsup_nonneg : 0 ≤ ⨆ y : E, volume.real (N ∩ (y +ᵥ W)) :=
    Real.iSup_nonneg fun _ ↦ measureReal_nonneg
  calc ∫ x in N, ‖G x‖
      ≤ M_g * (⨆ y : E, volume.real (N ∩ (y +ᵥ W))) * ∫ y, ‖f y‖ :=
        hstep1.trans (hstep2.le.trans hstep3)
    _ ≤ M_g * (⨆ y : E, volume.real (N ∩ (y +ᵥ W))) * (C_inv * ∫ x, ‖G x‖) :=
        mul_le_mul_of_nonneg_left hf_bound (mul_nonneg hMg hsup_nonneg)
    _ = M_g * C_inv * (⨆ y : E, volume.real (N ∩ (y +ᵥ W))) * ∫ x, ‖G x‖ := by ring

end NyquistAndLogan

/-! ### 4. Discrete Atomic Measure Convolution and Inversion -/

/-- Convolution `f * ν` with a discrete atomic measure `ν = ∑_{n} c_n δ_{p_n}` on `E`. -/
@[expose] def discreteConv {ι E : Type*} [Sub E] (c : ι → ℂ) (p : ι → E) (f : E → ℂ) (x : E) : ℂ :=
  ∑' n : ι, c n * f (x - p n)

theorem discreteConv_def {ι E : Type*} [Sub E] (c : ι → ℂ) (p : ι → E) (f : E → ℂ) :
    discreteConv c p f = fun x : E ↦ ∑' n : ι, c n * f (x - p n) := rfl

@[simp]
theorem discreteConv_apply {ι E : Type*} [Sub E] (c : ι → ℂ) (p : ι → E) (f : E → ℂ) (x : E) :
    discreteConv c p f x = ∑' n : ι, c n * f (x - p n) := rfl

section DiscreteConv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_tsum_of_summable_norm {ι G : Type*} [Countable ι]
    [NormedAddCommGroup G] [CompleteSpace G]
    {F : ι → E → G} (hF_int : ∀ n : ι, Integrable (F n) volume)
    (hF_sum : Summable fun n : ι ↦ ∫ x : E, ‖F n x‖) :
    Integrable (fun x : E ↦ ∑' n : ι, F n x) volume := by
  have hae : AEStronglyMeasurable (fun x : E ↦ ∑' n : ι, F n x) volume :=
    AEStronglyMeasurable.tsum fun n ↦ (hF_int n).aestronglyMeasurable
  refine ⟨hae, ?_⟩
  have hle : (∫⁻ x : E, ‖∑' n : ι, F n x‖ₑ) ≤ ∑' n : ι, ∫⁻ x : E, ‖F n x‖ₑ := by
    calc (∫⁻ x : E, ‖∑' n : ι, F n x‖ₑ)
        ≤ ∫⁻ x : E, ∑' n : ι, ‖F n x‖ₑ :=
          lintegral_mono fun x ↦ eNorm_tsum_le_tsum_eNorm
      _ = ∑' n : ι, ∫⁻ x : E, ‖F n x‖ₑ :=
          lintegral_tsum fun n ↦ (hF_int n).aestronglyMeasurable.eNorm
  have heq : (fun n : ι ↦ ∫⁻ x : E, ‖F n x‖ₑ) =
      fun n : ι ↦ ‖∫ x : E, ‖F n x‖‖ₑ := by
    ext n
    dsimp [eNorm]
    rw [lintegral_coe_eq_integral _ (hF_int n).norm, ENNReal.coe_nnreal_eq, coe_nnNorm,
      Real.norm_of_nonneg (integral_nonneg fun x ↦ norm_nonneg (F n x))]
    simp only [coe_nnNorm]
  refine lt_of_le_of_lt hle ?_
  rw [heq]
  exact (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hF_sum.abs)).lt_top

/-- Integrability of `discreteConv c p f` when `∑' n, ‖c n‖ < ∞` and `f ∈ L¹(E)`. -/
theorem integrable_discreteConv {ι : Type*} [Countable ι] {c : ι → ℂ} {p : ι → E}
    (hc : Summable fun n : ι ↦ ‖c n‖) {f : E → ℂ} (hf : Integrable f volume) :
    Integrable (discreteConv c p f) volume := by
  have hterm : ∀ n : ι, Integrable (fun x : E ↦ c n * f (x - p n)) volume := fun n ↦
    (hf.comp_sub_right (p n)).const_mul (c n)
  have hnorm_sum : Summable fun n : ι ↦ ∫ x : E, ‖c n * f (x - p n)‖ := by
    have heq : (fun n : ι ↦ ∫ x : E, ‖c n * f (x - p n)‖) =
        fun n : ι ↦ ‖c n‖ * ∫ x : E, ‖f x‖ := by
      ext n
      simp_rw [norm_mul]
      rw [integral_const_mul, integral_sub_right_eq_self (fun x ↦ ‖f x‖) (p n)]
    rw [heq]
    exact hc.mul_right _
  exact integrable_tsum_of_summable_norm hterm hnorm_sum

/-- Young-type `L¹` norm bound `‖f * ν‖₁ ≤ (∑' n, ‖c n‖) * ‖f‖₁`. -/
theorem integral_norm_discreteConv_le {ι : Type*} [Countable ι] {c : ι → ℂ} {p : ι → E}
    (hc : Summable fun n : ι ↦ ‖c n‖) {f : E → ℂ} (hf : Integrable f volume) :
    ∫ x, ‖discreteConv c p f x‖ ≤ (∑' n : ι, ‖c n‖) * ∫ x, ‖f x‖ := by
  have hterm : ∀ n : ι, Integrable (fun x : E ↦ c n * f (x - p n)) volume := fun n ↦
    (hf.comp_sub_right (p n)).const_mul (c n)
  have hnorm_sum : Summable fun n : ι ↦ ∫ x : E, ‖c n * f (x - p n)‖ := by
    have heq : (fun n : ι ↦ ∫ x : E, ‖c n * f (x - p n)‖) =
        fun n : ι ↦ ‖c n‖ * ∫ x : E, ‖f x‖ := by
      ext n
      simp_rw [norm_mul]
      rw [integral_const_mul, integral_sub_right_eq_self (fun x ↦ ‖f x‖) (p n)]
    rw [heq]
    exact hc.mul_right _
  have hnorm_sum_norm : Summable fun n : ι ↦ ∫ x : E, ‖‖c n * f (x - p n)‖‖ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hnorm_sum
  have htsum : ∑' n : ι, ∫ x, ‖c n * f (x - p n)‖ = ∫ x, ∑' n : ι, ‖c n * f (x - p n)‖ :=
    integral_tsum_of_summable_integral_norm (fun n ↦ (hterm n).norm) hnorm_sum_norm
  calc ∫ x, ‖discreteConv c p f x‖
      ≤ ∫ x, ∑' n : ι, ‖c n * f (x - p n)‖ := by
        refine integral_mono (integrable_discreteConv hc hf).norm
          (integrable_tsum_of_summable_norm (fun n ↦ (hterm n).norm) hnorm_sum_norm) fun x ↦ ?_
        rw [discreteConv_apply]
        by_cases hsum_x : Summable (fun n : ι ↦ ‖c n * f (x - p n)‖)
        · exact norm_tsum_le_tsum_norm hsum_x
        · have hnot : ¬ Summable (fun n : ι ↦ c n * f (x - p n)) :=
            fun hs ↦ hsum_x hs.norm
          rw [tsum_eq_zero_of_not_summable hnot, tsum_eq_zero_of_not_summable hsum_x, norm_zero]
    _ = ∑' n : ι, ∫ x, ‖c n * f (x - p n)‖ := htsum.symm
    _ = ∑' n : ι, ‖c n‖ * ∫ x, ‖f x‖ := by
        refine tsum_congr fun n ↦ ?_
        simp_rw [norm_mul]
        rw [integral_const_mul, integral_sub_right_eq_self (μ := volume) (fun x ↦ ‖f x‖) (p n)]
    _ = (∑' n : ι, ‖c n‖) * ∫ x, ‖f x‖ := hc.tsum_mul_right _

/-- Fourier transform of a discrete atomic convolution:
`𝓕 (f * ν) ξ = (∑' n, c_n e^{-2π i ⟨p_n, ξ⟩}) 𝓕 f ξ`. -/
theorem fourier_discreteConv {ι : Type*} [Countable ι] {c : ι → ℂ} {p : ι → E}
    (hc : Summable fun n : ι ↦ ‖c n‖) {f : E → ℂ} (hf : Integrable f volume) (ξ : E) :
    𝓕 (discreteConv c p f) ξ = (∑' n : ι, c n * (𝐞 (-⟪p n, ξ⟫) : ℂ)) * 𝓕 f ξ := by
  have hterm :
      ∀ n : ι, Integrable (fun x : E ↦ (𝐞 (-⟪x, ξ⟫) : ℂ) * (c n * f (x - p n))) volume := by
    intro n
    have h1 : Integrable (fun x : E ↦ c n * f (x - p n)) volume :=
      (hf.comp_sub_right (p n)).const_mul (c n)
    refine h1.bdd_mul (c := 1) (by fun_prop)
      (Eventually.of_forall fun _ ↦ le_of_eq (Circle.norm_coe _))
  have hnorm_sum : Summable fun n : ι ↦ ∫ x : E, ‖(𝐞 (-⟪x, ξ⟫) : ℂ) * (c n * f (x - p n))‖ := by
    have heq : (fun n : ι ↦ ∫ x : E, ‖(𝐞 (-⟪x, ξ⟫) : ℂ) * (c n * f (x - p n))‖) =
        fun n : ι ↦ ‖c n‖ * ∫ x : E, ‖f x‖ := by
      ext n
      simp_rw [norm_mul, Circle.norm_coe, one_mul]
      rw [integral_const_mul, integral_sub_right_eq_self (fun x ↦ ‖f x‖) (p n)]
    rw [heq]
    exact hc.mul_right _
  rw [Real.fourier_eq]
  have hrewrite : (fun x : E ↦ 𝐞 (-⟪x, ξ⟫) • discreteConv c p f x) =
      fun x : E ↦ ∑' n : ι, (𝐞 (-⟪x, ξ⟫) : ℂ) * (c n * f (x - p n)) := by
    ext x
    rw [Circle.smul_def, discreteConv_apply, smul_eq_mul, ← tsum_mul_left]
  rw [hrewrite, ← integral_tsum_of_summable_integral_norm hterm hnorm_sum]
  have hterm_eq : ∀ n : ι,
      (∫ x : E, (𝐞 (-⟪x, ξ⟫) : ℂ) * (c n * f (x - p n))) =
        c n * (𝐞 (-⟪p n, ξ⟫) : ℂ) * 𝓕 f ξ := fun n ↦ by
    have hcov := integral_add_right_eq_self (μ := volume)
      (fun x : E ↦ (𝐞 (-⟪x, ξ⟫) : ℂ) * (c n * f (x - p n))) (p n)
    rw [← hcov]
    have hfun : (fun x : E ↦ (𝐞 (-⟪x + p n, ξ⟫) : ℂ) * (c n * f (x + p n - p n))) =
        fun x : E ↦ (c n * (𝐞 (-⟪p n, ξ⟫) : ℂ)) * (𝐞 (-⟪x, ξ⟫) • f x) := by
      ext x
      rw [add_sub_cancel_right, Circle.smul_def, smul_eq_mul, inner_add_left, neg_add,
        AddChar.map_add_eq_mul]
      push_cast
      ring
    rw [hfun, integral_const_mul, ← Real.fourier_eq]
  simp_rw [hterm_eq, tsum_mul_right]

/-- Discrete atomic convolution preserves `PW¹(Ω)`. -/
theorem isPaleyWienerOne_discreteConv {ι : Type*} [Countable ι] {c : ι → ℂ} {p : ι → E}
    (hc : Summable fun n : ι ↦ ‖c n‖) {Ω : Set E} {f : E → ℂ}
    (hf : IsPaleyWienerOne Ω f) :
    IsPaleyWienerOne Ω (discreteConv c p f) := by
  refine isPaleyWienerOne_iff.mpr ⟨integrable_discreteConv hc hf.integrable, ?_⟩
  filter_upwards [hf.fourier_eq_zero_ae] with ξ hξ hnot
  rw [fourier_discreteConv hc hf.integrable ξ, hξ hnot, mul_zero]

/-- **Convolution inversion on `PW¹(Ω)`**: if `Ω` is convex and
`∑_n c_n e^{-2π i ⟨p_n, ξ⟩} ĝ(ξ) = 1` on `interior Ω`, then `(f * g) * ν = f` a.e. for every
`f ∈ PW¹(Ω)`. -/
theorem discreteConv_convolution_ae_eq_self {ι : Type*} [Countable ι] {c : ι → ℂ} {p : ι → E}
    (hc : Summable fun n : ι ↦ ‖c n‖) {Ω : Set E} (hΩ : Convex ℝ Ω)
    {g : E → ℝ} (hg : Integrable (fun x : E ↦ (g x : ℂ)) volume)
    (hinv : ∀ ξ ∈ interior Ω,
      (∑' n : ι, c n * (𝐞 (-⟪p n, ξ⟫) : ℂ)) * 𝓕 (fun x : E ↦ (g x : ℂ)) ξ = 1)
    {f : E → ℂ} (hf : IsPaleyWienerOne Ω f) :
    discreteConv c p (f ⋆[mul ℂ ℂ] (fun x : E ↦ (g x : ℂ))) =ᵐ[volume] f := by
  set fg : E → ℂ := f ⋆[mul ℂ ℂ] (fun x : E ↦ (g x : ℂ))
  have hfg_int : Integrable fg volume := hf.integrable.integrable_convolution (mul ℂ ℂ) hg
  have hdiff_int : Integrable (discreteConv c p fg - f) volume :=
    (integrable_discreteConv hc hfg_int).sub hf.integrable
  have hF_zero : ∀ ξ : E, 𝓕 (discreteConv c p fg - f) ξ = 0 := fun ξ ↦ by
    rw [(integrable_discreteConv hc hfg_int).fourier_sub hf.integrable, Pi.sub_apply,
      fourier_discreteConv hc hfg_int ξ, Real.fourier_mul_convolution_eq hf.integrable hg,
      ← mul_assoc]
    by_cases hξ : ξ ∈ interior Ω
    · have h1 := hinv ξ hξ
      linear_combination 𝓕 f ξ * h1
    · have hf0 : 𝓕 f ξ = 0 :=
        ((isPaleyWienerOne_iff_forall_notMem_interior_of_convex hΩ).mp hf).2 ξ hξ
      rw [hf0]
      ring
  have hae0 := hdiff_int.ae_eq_zero_of_fourier_ae_eq_zero (Eventually.of_forall hF_zero)
  exact hae0.mono fun x hx ↦ sub_eq_zero.mp hx

end DiscreteConv

end Papers.arxiv_2210_10029
