module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehsan Seifi, Amir K. Khandani, "Diversity
   Multiplexing Trade-off and Selection Gain in Media-Based Modulation", arXiv:2202.02882 (v1),
   https://arxiv.org/abs/2202.02882. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02882.CodedDMT
public import Papers.arxiv_2202_02882.Defs
public import TauCeti.InformationTheory.Coding.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Lower Bound on MDS-Coded Ensemble ML Word Error Probability

This module proves the finite-SNR lower bound `codedEnsemble_mlWordError_prob_ge` on the actual
ensemble maximum-likelihood (ML) word error probability `codedEnsembleMLWordError` for MDS codes
and disjoint-subset MBM encoders (`DisjointMBMEncoder`), supporting the two-sided coded DMT
theorems in `Papers/arxiv_2202_02882/CodedDMTAchievability.lean`.

## Main declarations

- `Papers.arxiv_2202_02882.codedEnsemble_mlWordError_prob_ge`: explicit lower bound on
  `codedEnsembleMLWordError` via an independent-block Gaussian neighborhood event around a
  minimum-weight support-restricted subcode `exactSupportSubcode Δ I₀`.

## Source correspondence

- `DMT_arxiv.tex` (`arXiv:2202.02882v1`):
  - Section 5.2 (`Decoder Analysis`, lines 220–316): matching lower bound on ensemble ML word
    error probability for MDS-coded SIMO-MBM.
-/

public section

namespace Papers.arxiv_2202_02882

open scoped NNReal ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

private lemma coded_gaussianReal_real_Icc_sqrt_eq {snr : ℝ≥0} (hsnr : 0 < snr) :
    (gaussianReal 0 snr).real (Icc (-Real.sqrt snr) (Real.sqrt snr)) =
      (gaussianReal 0 1).real (Icc (-1 : ℝ) 1) := by
  have hsnr_pos : (0 : ℝ) < snr := NNReal.coe_pos.mpr hsnr
  have hsqrt_pos : 0 < Real.sqrt snr := Real.sqrt_pos.mpr hsnr_pos
  let a : ℝ := (Real.sqrt snr)⁻¹
  have ha_sq : NNReal.mk (a ^ 2) (sq_nonneg a) * snr = 1 := by
    ext; change a ^ 2 * (snr : ℝ) = 1
    simp only [a, inv_pow, Real.sq_sqrt hsnr_pos.le]
    exact inv_mul_cancel₀ hsnr_pos.ne'
  have hmap : (gaussianReal 0 snr).map (a * ·) = gaussianReal 0 1 := by
    rw [gaussianReal_map_const_mul, mul_zero, ha_sq]
  have hpre : (a * ·) ⁻¹' Icc (-1 : ℝ) 1 = Icc (-Real.sqrt snr) (Real.sqrt snr) := by
    ext x
    simp only [mem_preimage, mem_Icc, a, inv_mul_eq_div, le_div_iff₀ hsqrt_pos,
      div_le_iff₀ hsqrt_pos, neg_one_mul, one_mul]
  rw [← hpre, Measure.real_def, ← Measure.map_apply (measurable_const_mul a) measurableSet_Icc,
    hmap, ← Measure.real_def]

private lemma coded_gaussianReal_zero_one_Icc_neg_one_one_pos :
    0 < (gaussianReal 0 1).real (Icc (-1 : ℝ) 1) := by
  have hsub : Ioc (0 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := fun x ⟨h0, h1⟩ ↦ ⟨by linarith, h1⟩
  have hdiff : Ioc (0 : ℝ) 1 = Ioi (0 : ℝ) \ Ioi (1 : ℝ) := by
    ext x; simp
  have hle := measureReal_mono (μ := gaussianReal 0 1) hsub
  rw [hdiff, measureReal_sdiff (fun x hx ↦ lt_trans zero_lt_one hx) measurableSet_Ioi,
    ← gaussianQ_eq_measureReal_Ioi, ← gaussianQ_eq_measureReal_Ioi] at hle
  have hq : gaussianQ 1 < gaussianQ 0 := strictAnti_gaussianQ zero_lt_one
  linarith

private lemma coded_gaussianReal_real_Icc_centered_ge {snr : ℝ≥0} (hsnr1 : 1 ≤ (snr : ℝ))
    {v δ : ℝ} (hv : |v| ≤ Real.sqrt snr) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (2 * δ / Real.sqrt (2 * Real.pi)) * Real.exp (-2) * (snr : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (gaussianReal 0 snr).real (Icc (v - δ) (v + δ)) := by
  have hsnr_pos : (0 : ℝ) < snr := lt_of_lt_of_le zero_lt_one hsnr1
  have hsnr_ne : snr ≠ 0 := NNReal.coe_ne_zero.mp hsnr_pos.ne'
  have hsqrt_ge1 : 1 ≤ Real.sqrt snr := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hsnr1
  let C : ℝ := (Real.sqrt (2 * Real.pi * (snr : ℝ)))⁻¹ * Real.exp (-2)
  have hC_nn : 0 ≤ C := by positivity
  have hpt : ∀ x ∈ Icc (v - δ) (v + δ), ENNReal.ofReal C ≤ gaussianPDF 0 snr x := by
    intro x hx
    rw [gaussianPDF_def]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [gaussianPDFReal_def, sub_zero]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hx_abs : |x| ≤ 2 * Real.sqrt snr := by
      have hxv : |x - v| ≤ δ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hsum : |x| ≤ |x - v| + |v| := by
        simpa [sub_add_cancel] using abs_add_le (x - v) v
      linarith
    have hx_sq : x ^ 2 ≤ 4 * (snr : ℝ) := by
      calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        _ ≤ (2 * Real.sqrt snr) ^ 2 := by gcongr
        _ = 4 * (snr : ℝ) := by rw [mul_pow, Real.sq_sqrt hsnr_pos.le]; ring
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity : 0 < 2 * (snr : ℝ))]
    linarith
  have hlint : ENNReal.ofReal C * volume (Icc (v - δ) (v + δ)) ≤
      (gaussianReal 0 snr) (Icc (v - δ) (v + δ)) := by
    rw [gaussianReal_apply 0 hsnr_ne]
    calc ENNReal.ofReal C * volume (Icc (v - δ) (v + δ))
        = ∫⁻ _ in Icc (v - δ) (v + δ), ENNReal.ofReal C := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Icc (v - δ) (v + δ), gaussianPDF 0 snr x :=
          setLIntegral_mono' measurableSet_Icc hpt
  have hreal : (C * (2 * δ)) ≤ (gaussianReal 0 snr).real (Icc (v - δ) (v + δ)) := by
    have hvol : volume (Icc (v - δ) (v + δ)) = ENNReal.ofReal (2 * δ) := by
      rw [Real.volume_Icc, show (v + δ) - (v - δ) = 2 * δ by ring]
    rw [hvol, ← ENNReal.ofReal_mul hC_nn] at hlint
    have hto := ENNReal.toReal_mono (measure_ne_top (gaussianReal 0 snr) _) hlint
    rwa [ENNReal.toReal_ofReal (by positivity), ← Measure.real_def] at hto
  refine le_trans (le_of_eq ?_) hreal
  have hsqrt_mul : Real.sqrt (2 * Real.pi * (snr : ℝ)) =
      Real.sqrt (2 * Real.pi) * Real.sqrt snr :=
    Real.sqrt_mul (by positivity) _
  have hpow : ((snr : ℝ) ^ (-(1 / 2 : ℝ))) = (Real.sqrt snr)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hsnr_pos.le]
  simp only [C]
  rw [hsqrt_mul, mul_inv, hpow]
  ring

private lemma one_sub_prod_one_sub_ge {ι : Type*} [Fintype ι] {p : ι → ℝ} {p₀ : ℝ}
    (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1) (hp : ∀ i, p₀ ≤ p i) (hp_le1 : ∀ i, p i ≤ 1) :
    (Fintype.card ι : ℝ) * p₀ / (1 + (Fintype.card ι : ℝ) * p₀) ≤
      1 - ∏ i : ι, (1 - p i) := by
  let k : ℕ := Fintype.card ι
  have hprod_le : ∏ i : ι, (1 - p i) ≤ (1 - p₀) ^ k := by
    calc ∏ i : ι, (1 - p i)
        ≤ ∏ _i : ι, (1 - p₀) :=
          Finset.prod_le_prod₀ (fun i _ ↦ by linarith [hp_le1 i]) (fun i _ ↦ by linarith [hp i])
      _ = (1 - p₀) ^ k := by simp [k]
  have h1p : 0 < 1 + p₀ := by linarith
  have hle_inv : 1 - p₀ ≤ (1 + p₀)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ h1p]; nlinarith [sq_nonneg p₀]
  have hpow1 : (1 - p₀) ^ k ≤ ((1 + p₀) ^ k)⁻¹ := by
    rw [← inv_pow]; exact pow_le_pow_left₀ (by linarith) hle_inv k
  have hbern : 1 + (k : ℝ) * p₀ ≤ (1 + p₀) ^ k := one_add_mul_le_pow (by linarith) k
  have hpow2 : ((1 + p₀) ^ k)⁻¹ ≤ (1 + (k : ℝ) * p₀)⁻¹ := by
    rw [inv_le_inv₀ (pow_pos h1p k) (by positivity)]; exact hbern
  have hdiv : 1 - (1 + (k : ℝ) * p₀)⁻¹ = (k : ℝ) * p₀ / (1 + (k : ℝ) * p₀) := by
    have hpos : (0 : ℝ) < 1 + (k : ℝ) * p₀ := by positivity
    field_simp [hpos.ne']; ring
  linarith

private lemma coded_sum_norm_sq_toLp_sub {n : ℕ} (a b : Fin n → ℝ) :
    ‖WithLp.toLp 2 a - WithLp.toLp 2 b‖ ^ 2 = ∑ d : Fin n, (a d - b d) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun d _ ↦ by simp [sq_abs]

private lemma coded_toLp_add_toLp {n : ℕ} (a b : Fin n → ℝ) :
    WithLp.toLp 2 a + WithLp.toLp 2 b = WithLp.toLp 2 (a + b) := rfl

private lemma blockAWGN_mlWordError_prob_ge_of_close {F : Type*} [Semiring F] {N M n : ℕ}
    {Δ : TauCeti.LinearCode F (Fin N)} (g : DisjointMBMEncoder F N M)
    {h : Fin M → Fin n → ℝ} {u u' : Fin N → F} (hu'Δ : u' ∈ Δ) (hne : u' ≠ u)
    (hclose : ∑ i : Fin N,
      ‖WithLp.toLp 2 (h (g.map i (u i))) - WithLp.toLp 2 (h (g.map i (u' i)))‖ ^ 2 ≤ 1) :
    gaussianQ (1 / 2) ≤
      (Measure.pi fun _ : Fin N ↦ awgnMeasure n).real
        {z : Fin N → Fin n → ℝ | ∃ w ∈ Δ, w ≠ u ∧
          ∑ i : Fin N,
            ‖(encodeCodeword g (fun m ↦ WithLp.toLp 2 (h m)) u i + WithLp.toLp 2 (z i)) -
              encodeCodeword g (fun m ↦ WithLp.toLp 2 (h m)) w i‖ ^ 2 ≤
            ∑ i : Fin N, ‖WithLp.toLp 2 (z i)‖ ^ 2} := by
  let x₀ : Fin N → EuclideanSpace ℝ (Fin n) := encodeCodeword g (fun m ↦ WithLp.toLp 2 (h m)) u
  let x₁ : Fin N → EuclideanSpace ℝ (Fin n) := encodeCodeword g (fun m ↦ WithLp.toLp 2 (h m)) u'
  let pairSet : Set (Fin N → Fin n → ℝ) :=
    {z : Fin N → Fin n → ℝ |
      ∑ i : Fin N, ‖(x₀ i + WithLp.toLp 2 (z i)) - x₁ i‖ ^ 2 ≤
        ∑ i : Fin N, ‖WithLp.toLp 2 (z i)‖ ^ 2}
  have hsub : pairSet ⊆
      {z : Fin N → Fin n → ℝ | ∃ w ∈ Δ, w ≠ u ∧
        ∑ i : Fin N,
          ‖(encodeCodeword g (fun m ↦ WithLp.toLp 2 (h m)) u i + WithLp.toLp 2 (z i)) -
            encodeCodeword g (fun m ↦ WithLp.toLp 2 (h m)) w i‖ ^ 2 ≤
          ∑ i : Fin N, ‖WithLp.toLp 2 (z i)‖ ^ 2} := fun z hz ↦
    ⟨u', hu'Δ, hne, hz⟩
  refine le_trans ?_ (measureReal_mono hsub)
  by_cases heq : x₀ = x₁
  · have huniv : pairSet = Set.univ := by
      ext z; simp [pairSet, heq]
    rw [huniv, probReal_univ]
    exact (gaussianQ_lt_one (1 / 2)).le
  · rw [show (Measure.pi fun _ : Fin N ↦ awgnMeasure n).real pairSet =
        gaussianQ (Real.sqrt (∑ i : Fin N, ‖x₀ i - x₁ i‖ ^ 2) / 2) from
      blockAWGN_pairwiseError_prob heq]
    refine antitone_gaussianQ ?_
    have hsq : Real.sqrt (∑ i : Fin N, ‖x₀ i - x₁ i‖ ^ 2) ≤ 1 := by
      refine Real.sqrt_le_one.mpr ?_
      simpa [x₀, x₁, encodeCodeword_apply] using hclose
    linarith

/-- **Lower bound on the actual MDS-coded ensemble ML word error probability**:
for any MDS code `Δ` over a finite field `F` with minimum distance `D`, `N_r ≥ 1` receive
antennas (`n = 2 N_r` real dimensions), disjoint-subset MBM encoder `g`, `snr ≥ 1`, and any
transmitted codeword `u ∈ Δ`,
$$Q(1/2)\, c_0^{n D}\, \frac{(q - 1) p_{\mathrm{box}}}{1 + (q - 1) p_{\mathrm{box}}} \le
\mathrm{codedEnsembleMLWordError}(\Delta, g, 2 N_r, \mathsf{snr}, u),$$
where $c_0 = \mathbb{P}(|Z| \le 1) > 0$ for $Z \sim \mathcal{N}(0, 1)$ and
$p_{\mathrm{box}} = c_1^{n D}\, \mathsf{snr}^{-D N_r}$. -/
theorem codedEnsemble_mlWordError_prob_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N M : ℕ} {Δ : TauCeti.LinearCode F (Fin N)} (hMDS : TauCeti.IsMDS Δ)
    {Nr : ℕ} (hNr : 1 ≤ Nr) (g : DisjointMBMEncoder F N M)
    {snr : ℝ≥0} (hsnr : 1 ≤ (snr : ℝ)) {u : Fin N → F} (hu : u ∈ Δ) :
    let D := (Δ : Set (Fin N → F)).hammingMinDist
    let n := realDim Nr
    let c₀ := (gaussianReal 0 1).real (Icc (-1 : ℝ) 1)
    let δ := 1 / (2 * ((n * D : ℕ) : ℝ))
    let c₁ := (2 * δ / Real.sqrt (2 * Real.pi)) * Real.exp (-2)
    let p_box := c₁ ^ (n * D) * (snr : ℝ) ^ (-((D : ℝ) * Nr))
    gaussianQ (1 / 2) * c₀ ^ (n * D) *
        ((((Fintype.card F - 1 : ℕ) : ℝ) * p_box) /
          (1 + ((Fintype.card F - 1 : ℕ) : ℝ) * p_box)) ≤
      codedEnsembleMLWordError Δ g n snr u := by
  classical
  set D := (Δ : Set (Fin N → F)).hammingMinDist
  set n := realDim Nr
  have hn : 1 ≤ n := by dsimp [n]; rw [realDim_eq]; omega
  have hD_pos : 1 ≤ D := by
    refine Nat.succ_le_iff.mpr (Set.hammingMinDist_pos_iff.mpr ?_)
    obtain ⟨x, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hMDS.ne_bot
    exact ⟨0, Δ.zero_mem, x, hx.1, hx.2.symm⟩
  have hK_pos : 1 ≤ Module.finrank F Δ := by
    by_contra h0
    have h0' : Module.finrank F Δ = 0 := by omega
    exact hMDS.ne_bot (Submodule.finrank_eq_zero.mp h0')
  have hKD : Module.finrank F Δ + D = N + 1 := by simpa [D] using hMDS.finrank_add_hammingMinDist
  have hD_le_N : D ≤ N := by omega
  obtain ⟨I₀, _, hI₀⟩ :=
    Finset.exists_subset_card_eq (show D ≤ (Finset.univ : Finset (Fin N)).card by simp [hD_le_N])
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < I₀.card)
  let V := exactSupportSubcode Δ I₀
  let instFinV : Fintype V := Fintype.ofFinite V
  have hV_card : Fintype.card V = Fintype.card F - 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact mds_exactSupportSubcode_card_eq_sub_one hMDS hI₀
  have hV_diff : ∀ v₁ v₂ : V, v₁ ≠ v₂ → ∀ j ∈ I₀, v₁.1 j ≠ v₂.1 j := by
    intro v₁ v₂ hne j hj heq
    have hv₁ := mem_exactSupportSubcode_iff.mp v₁.2
    have hv₂ := mem_exactSupportSubcode_iff.mp v₂.2
    let w : Fin N → F := v₁.1 - v₂.1
    have hwΔ : w ∈ Δ := Δ.sub_mem hv₁.1 hv₂.1
    have hw0 : w ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne (Subtype.ext h))
    have hw_out : ∀ k, k ∉ I₀ → w k = 0 := fun k hk ↦ by
      have h1 : v₁.1 k = 0 := not_not.mp (mt (hv₁.2 k).mp hk)
      have h2 : v₂.1 k = 0 := not_not.mp (mt (hv₂.2 k).mp hk)
      simp [w, h1, h2]
    have hsupp : Function.support w ⊆ (I₀.erase j : Set (Fin N)) := fun k hk ↦
      Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨fun hkj ↦ hk (by simp [w, hkj, heq]),
         by_contra fun hkI ↦ hk (hw_out k hkI)⟩)
    have hnorm_lt : hammingNorm w < D := by
      rw [TauCeti.hammingNorm_eq_ncard_support]
      calc (Function.support w).ncard
          ≤ ((I₀.erase j : Finset (Fin N)) : Set (Fin N)).ncard :=
            Set.ncard_le_ncard hsupp (Finset.finite_toSet _)
        _ = I₀.card - 1 := by rw [Set.ncard_coe_finset, Finset.card_erase_of_mem hj]
        _ < D := by omega
    have hd_le := Set.hammingMinDist_le_hammingNorm Δ.zero_mem hwΔ hw0
    omega
  have hsnr_pos : (0 : ℝ) < snr := lt_of_lt_of_le zero_lt_one hsnr
  have hsnr_nn_pos : 0 < snr := NNReal.coe_pos.mp hsnr_pos
  let c₀ : ℝ := (gaussianReal 0 1).real (Icc (-1 : ℝ) 1)
  let δ : ℝ := 1 / (2 * ((n * D : ℕ) : ℝ))
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]; rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ ((n * D : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos hn hD_pos)
    linarith
  let c₁ : ℝ := (2 * δ / Real.sqrt (2 * Real.pi)) * Real.exp (-2)
  have hc₁_pos : 0 < c₁ := by positivity
  let p_box : ℝ := c₁ ^ (n * D) * (snr : ℝ) ^ (-((D : ℝ) * Nr))
  have hp_box_nn : 0 ≤ p_box := by positivity
  let S₀ : Finset (Fin M) := I₀.image (fun j ↦ g.map j (u j))
  have hS₀_inj : Set.InjOn (fun j ↦ g.map j (u j)) (I₀ : Set (Fin N)) := by
    intro j₁ _ j₂ _ heq
    by_contra hne
    exact g.disjoint_ranges j₁ j₂ hne (u j₁) (u j₂) heq
  have hS₀_card : S₀.card = D := by
    rw [Finset.card_image_of_injOn hS₀_inj, hI₀]
  let block₀ : V → Finset (Fin M) := fun v ↦ I₀.image (fun j ↦ g.map j (u j + v.1 j))
  have hblock₀_disj_S₀ : ∀ v : V, Disjoint (block₀ v) S₀ := by
    intro v; rw [Finset.disjoint_left]; intro m hm1 hm2
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hm1
    obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp hm2
    have hj_eq : j₁ = j₂ := by
      by_contra hne
      exact g.disjoint_ranges j₁ j₂ hne _ _ heq.symm
    subst hj_eq
    have hval := g.map_injective j₁ heq.symm
    have hv0 : v.1 j₁ = 0 := (add_left_cancel (show u j₁ + 0 = u j₁ + v.1 j₁ by
      simpa using hval)).symm
    exact ((mem_exactSupportSubcode_iff.mp v.2).2 j₁).mpr hj₁ hv0
  have hblock₀_pairwise : Pairwise fun v₁ v₂ : V ↦ Disjoint (block₀ v₁) (block₀ v₂) := by
    intro v₁ v₂ hne; rw [Finset.disjoint_left]; intro m hm1 hm2
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hm1
    obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp hm2
    have hj_eq : j₁ = j₂ := by
      by_contra hne_j
      exact g.disjoint_ranges j₁ j₂ hne_j _ _ heq.symm
    subst hj_eq
    have hval := g.map_injective j₁ heq.symm
    exact hV_diff v₁ v₂ hne j₁ hj₁ (add_left_cancel hval)
  let G : Set (Fin M → Fin n → ℝ) :=
    {h : Fin M → Fin n → ℝ |
      (∀ m ∈ S₀, ∀ d : Fin n, |h m d| ≤ Real.sqrt snr) ∧
      ∃ v : V, ∀ j ∈ I₀, ∀ d : Fin n,
        h (g.map j (u j + v.1 j)) d ∈ Icc (h (g.map j (u j)) d - δ) (h (g.map j (u j)) d + δ)}
  have hG_meas : MeasurableSet G := by
    have hG_eq : G =
        ((⋂ m ∈ S₀, ⋂ d : Fin n, {h : Fin M → Fin n → ℝ | -Real.sqrt snr ≤ h m d}) ∩
         (⋂ m ∈ S₀, ⋂ d : Fin n, {h : Fin M → Fin n → ℝ | h m d ≤ Real.sqrt snr})) ∩
        (⋃ v : V,
          (⋂ j ∈ I₀, ⋂ d : Fin n,
            {h : Fin M → Fin n → ℝ | h (g.map j (u j)) d - δ ≤ h (g.map j (u j + v.1 j)) d}) ∩
          (⋂ j ∈ I₀, ⋂ d : Fin n,
            {h : Fin M → Fin n → ℝ | h (g.map j (u j + v.1 j)) d ≤ h (g.map j (u j)) d + δ})) := by
      ext h; simp only [G, mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq, mem_Icc,
        abs_le]
      exact ⟨fun ⟨hS, v, hv⟩ ↦ ⟨⟨fun m hm d ↦ (hS m hm d).1, fun m hm d ↦ (hS m hm d).2⟩,
        v, fun j hj d ↦ (hv j hj d).1, fun j hj d ↦ (hv j hj d).2⟩,
        fun ⟨⟨hS1, hS2⟩, v, hv1, hv2⟩ ↦ ⟨fun m hm d ↦ ⟨hS1 m hm d, hS2 m hm d⟩,
          v, fun j hj d ↦ ⟨hv1 j hj d, hv2 j hj d⟩⟩⟩
    rw [hG_eq]
    refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_
    · refine Finset.measurableSet_biInter S₀ fun m _ ↦ MeasurableSet.iInter fun d ↦
        measurableSet_le measurable_const
          (by fun_prop : Measurable fun h : Fin M → Fin n → ℝ ↦ h m d)
    · refine Finset.measurableSet_biInter S₀ fun m _ ↦ MeasurableSet.iInter fun d ↦
        measurableSet_le (by fun_prop : Measurable fun h : Fin M → Fin n → ℝ ↦ h m d)
          measurable_const
    · refine MeasurableSet.iUnion fun v ↦ MeasurableSet.inter
        (Finset.measurableSet_biInter I₀ fun j _ ↦ MeasurableSet.iInter fun d ↦
          measurableSet_le
            (by fun_prop : Measurable fun h : Fin M → Fin n → ℝ ↦ h (g.map j (u j)) d - δ)
            (by fun_prop : Measurable fun h : Fin M → Fin n → ℝ ↦ h (g.map j (u j + v.1 j)) d))
        (Finset.measurableSet_biInter I₀ fun j _ ↦ MeasurableSet.iInter fun d ↦
          measurableSet_le
            (by fun_prop : Measurable fun h : Fin M → Fin n → ℝ ↦ h (g.map j (u j + v.1 j)) d)
            (by fun_prop : Measurable fun h : Fin M → Fin n → ℝ ↦ h (g.map j (u j)) d + δ))
  have h_close_on_G : ∀ h ∈ G,
      gaussianQ (1 / 2) ≤
        (Measure.pi fun _ : Fin N ↦ awgnMeasure n).real
          {z : Fin N → Fin n → ℝ | ∃ w ∈ Δ, w ≠ u ∧
            ∑ i : Fin N,
              ‖(encodeCodeword g (fun m ↦ WithLp.toLp 2 (h m)) u i + WithLp.toLp 2 (z i)) -
                encodeCodeword g (fun m ↦ WithLp.toLp 2 (h m)) w i‖ ^ 2 ≤
              ∑ i : Fin N, ‖WithLp.toLp 2 (z i)‖ ^ 2} := by
    intro h ⟨_, v, hv⟩
    let u' : Fin N → F := u + v.1
    have hu'Δ : u' ∈ Δ := Δ.add_mem hu (mem_exactSupportSubcode_iff.mp v.2).1
    have hv_ne0 : v.1 ≠ 0 := fun h0 ↦
      ((mem_exactSupportSubcode_iff.mp v.2).2 j₀).mpr hj₀ (by simp [h0])
    have hu'_ne : u' ≠ u := add_ne_left.mpr hv_ne0
    refine blockAWGN_mlWordError_prob_ge_of_close g hu'Δ hu'_ne ?_
    have hdiff_eq : diffSupport u u' = I₀ := by
      ext j; rw [mem_diffSupport_iff]
      have hvj := (mem_exactSupportSubcode_iff.mp v.2).2 j
      refine ⟨fun hne ↦ hvj.mp fun h0 ↦ hne (by simp [u', h0]), fun hj heq ↦ hvj.mpr hj ?_⟩
      exact add_left_cancel (show u j + v.1 j = u j + 0 by simpa [u'] using heq.symm)
    have hsum_eq :
        ∑ i : Fin N, ‖WithLp.toLp 2 (h (g.map i (u i))) -
            WithLp.toLp 2 (h (g.map i (u' i)))‖ ^ 2 =
          ∑ j ∈ I₀, ∑ d : Fin n, (h (g.map j (u j)) d - h (g.map j (u' j)) d) ^ 2 := by
      have h1 := sum_norm_sq_encodeCodeword_sub_eq g (fun m ↦ WithLp.toLp 2 (h m)) u u'
      simp only [encodeCodeword_apply] at h1
      rw [h1, hdiff_eq]
      exact Finset.sum_congr rfl fun j _ ↦ coded_sum_norm_sq_toLp_sub _ _
    rw [hsum_eq]
    have hterm : ∀ j ∈ I₀, ∑ d : Fin n, (h (g.map j (u j)) d - h (g.map j (u' j)) d) ^ 2 ≤
        (n : ℝ) * δ ^ 2 := fun j hj ↦ by
      calc ∑ d : Fin n, (h (g.map j (u j)) d - h (g.map j (u' j)) d) ^ 2
          ≤ ∑ _d : Fin n, δ ^ 2 := by
            refine Finset.sum_le_sum fun d _ ↦ ?_
            have hd : h (g.map j (u j)) d - δ ≤ h (g.map j (u' j)) d ∧
                h (g.map j (u' j)) d ≤ h (g.map j (u j)) d + δ := by
              simpa [u', mem_Icc] using hv j hj d
            have habs : |h (g.map j (u j)) d - h (g.map j (u' j)) d| ≤ δ :=
              abs_le.mpr ⟨by linarith, by linarith⟩
            calc (h (g.map j (u j)) d - h (g.map j (u' j)) d) ^ 2
                = |h (g.map j (u j)) d - h (g.map j (u' j)) d| ^ 2 := (sq_abs _).symm
              _ ≤ δ ^ 2 := by gcongr
        _ = (n : ℝ) * δ ^ 2 := by simp
    calc ∑ j ∈ I₀, ∑ d : Fin n, (h (g.map j (u j)) d - h (g.map j (u' j)) d) ^ 2
        ≤ ∑ _j ∈ I₀, (n : ℝ) * δ ^ 2 := Finset.sum_le_sum hterm
      _ = (D : ℝ) * ((n : ℝ) * δ ^ 2) := by simp [hI₀]
      _ = 1 / (4 * ((n * D : ℕ) : ℝ)) := by
          dsimp [δ]; push_cast; field_simp; ring
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (1 : ℝ) ≤ ((n * D : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos hn hD_pos)
          linarith
  have hint_ml : Integrable
      (fun h : Fin M → Fin n → ℝ ↦
        (Measure.pi fun _ : Fin N ↦ awgnMeasure n).real
          {z : Fin N → Fin n → ℝ | ∃ w ∈ Δ, w ≠ u ∧
            ∑ i : Fin N,
              ‖(encodeCodeword g (fun m ↦ WithLp.toLp 2 (h m)) u i + WithLp.toLp 2 (z i)) -
                encodeCodeword g (fun m ↦ WithLp.toLp 2 (h m)) w i‖ ^ 2 ≤
              ∑ i : Fin N, ‖WithLp.toLp 2 (z i)‖ ^ 2})
      (mbmEnsembleMeasure M n snr) := by
    refine Integrable.of_bound ?_ 1
      (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    let errCodewords : Finset (Fin N → F) := (Set.toFinset (Δ : Set (Fin N → F))).erase u
    let pairEv : (Fin N → F) → (Fin M → Fin n → ℝ) → Set (Fin N → Fin n → ℝ) := fun w h ↦
      {z : Fin N → Fin n → ℝ |
        ∑ i : Fin N, ‖(encodeCodeword g (fun m ↦ WithLp.toLp 2 (h m)) u i + WithLp.toLp 2 (z i)) -
          encodeCodeword g (fun m ↦ WithLp.toLp 2 (h m)) w i‖ ^ 2 ≤
          ∑ i : Fin N, ‖WithLp.toLp 2 (z i)‖ ^ 2}
    have hmeas_set : MeasurableSet
        {p : (Fin M → Fin n → ℝ) × (Fin N → Fin n → ℝ) |
          ∃ w ∈ Δ, w ≠ u ∧ p.2 ∈ pairEv w p.1} := by
      have hset_eq : {p : (Fin M → Fin n → ℝ) × (Fin N → Fin n → ℝ) |
          ∃ w ∈ Δ, w ≠ u ∧ p.2 ∈ pairEv w p.1} =
          ⋃ w ∈ errCodewords, {p : (Fin M → Fin n → ℝ) × (Fin N → Fin n → ℝ) |
            ∑ i : Fin N, ∑ d : Fin n,
              (p.1 (g.map i (u i)) d + p.2 i d - p.1 (g.map i (w i)) d) ^ 2 ≤
              ∑ i : Fin N, ∑ d : Fin n, p.2 i d ^ 2} := by
        ext p
        simp only [mem_ofPred_eq, mem_iUnion, errCodewords, Finset.mem_erase, Set.mem_toFinset,
          SetLike.mem_coe, pairEv, encodeCodeword_apply, coded_toLp_add_toLp,
          EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        exact ⟨fun ⟨w, h1, h2, h3⟩ ↦ ⟨w, ⟨h2, h1⟩, h3⟩, fun ⟨w, ⟨h2, h1⟩, h3⟩ ↦ ⟨w, h1, h2, h3⟩⟩
      rw [hset_eq]
      refine Finset.measurableSet_biUnion errCodewords fun w _ ↦ measurableSet_le
        (Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun d _ ↦
          by fun_prop)
        (Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun d _ ↦
          by fun_prop)
    exact (measurable_measure_prodMk_left hmeas_set).ennreal_toReal.aestronglyMeasurable
  have hint_ind : Integrable (G.indicator fun _ : Fin M → Fin n → ℝ ↦ gaussianQ (1 / 2))
      (mbmEnsembleMeasure M n snr) :=
    (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator hG_meas
  have hml_ge_ind : gaussianQ (1 / 2) * (mbmEnsembleMeasure M n snr).real G ≤
      codedEnsembleMLWordError Δ g n snr u := by
    rw [codedEnsembleMLWordError_def]
    have hle := integral_mono hint_ind hint_ml fun h ↦ by
      by_cases hh : h ∈ G
      · simp only [indicator_of_mem hh]; exact h_close_on_G h hh
      · simp only [indicator_of_notMem hh]; exact measureReal_nonneg
    rw [integral_indicator hG_meas, setIntegral_const, smul_eq_mul, mul_comm] at hle
    exact hle
  -- Split Fin M along (· ∉ S₀) using Measure.pi_apply_eq_lintegral_piEquivPiSubtypeProd_symm
  let pNotS : Fin M → Prop := (· ∉ S₀)
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin M ↦ Fin n → ℝ) pNotS
  have h_pi_split : mbmEnsembleMeasure M n snr G =
      ∫⁻ h₀ : {m : Fin M // ¬ pNotS m} → Fin n → ℝ,
        (Measure.pi fun _ : {m : Fin M // pNotS m} ↦ mbmPointMeasure n snr)
          {h₁ | eSplit.symm (h₁, h₀) ∈ G}
        ∂Measure.pi fun _ : {m : Fin M // ¬ pNotS m} ↦ mbmPointMeasure n snr := by
    rw [mbmEnsembleMeasure_def]
    exact Measure.pi_apply_eq_lintegral_piEquivPiSubtypeProd_symm
      (fun _ : Fin M ↦ mbmPointMeasure n snr) pNotS hG_meas
  let B₀_pt : Set (Fin n → ℝ) :=
    Set.univ.pi fun _ : Fin n ↦ Icc (-Real.sqrt snr) (Real.sqrt snr)
  let B₀' : Set ({m : Fin M // ¬ pNotS m} → Fin n → ℝ) :=
    Set.univ.pi fun _ : {m : Fin M // ¬ pNotS m} ↦ B₀_pt
  have hB₀'_meas : MeasurableSet B₀' :=
    MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hS₀_compl_card : Fintype.card {m : Fin M // ¬ pNotS m} = D := by
    have hfin : Fintype.card {m : Fin M // ¬ pNotS m} = S₀.card := by
      have hequiv : {m : Fin M // ¬ pNotS m} ≃ S₀ :=
        { toFun := fun m ↦ ⟨m.1, not_not.mp m.2⟩
          invFun := fun m ↦ ⟨m.1, not_not.mpr m.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr hequiv, Fintype.card_coe]
    rw [hfin, hS₀_card]
  have hB₀'_prob :
      (Measure.pi fun _ : {m : Fin M // ¬ pNotS m} ↦ mbmPointMeasure n snr).real B₀' =
        c₀ ^ (n * D) := by
    dsimp only [B₀']
    rw [Measure.real_def, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const,
      Finset.card_univ, hS₀_compl_card, mbmPointMeasure_def, Measure.pi_pi,
      ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    congr 1
    rw [← Measure.real_def]
    exact coded_gaussianReal_real_Icc_sqrt_eq hsnr_nn_pos
  have hp_box_le1 : p_box ≤ 1 := by
    let B_zero : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Icc (-δ) δ
    have hB_le1 : (mbmPointMeasure n snr).real B_zero ≤ 1 := measureReal_le_one
    have hp_le_D : p_box ≤ 1 := by
      have hp1 : (c₁ * (snr : ℝ) ^ (-(1 / 2 : ℝ))) ^ n ≤ (mbmPointMeasure n snr).real B_zero := by
        rw [mbmPointMeasure_def, Measure.real_def, Measure.pi_pi, ENNReal.toReal_prod]
        calc (c₁ * (snr : ℝ) ^ (-(1 / 2 : ℝ))) ^ n
            = ∏ _d : Fin n, (c₁ * (snr : ℝ) ^ (-(1 / 2 : ℝ))) := by simp
          _ ≤ ∏ _d : Fin n, ((gaussianReal 0 snr) (Icc (-δ) δ)).toReal := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun _ _ ↦ ?_
              rw [← Measure.real_def]
              have h0 := coded_gaussianReal_real_Icc_centered_ge hsnr (v := 0)
                (by simp [Real.sqrt_nonneg]) hδ0 hδ1
              rwa [zero_sub, zero_add] at h0
      have hp_le1' : (c₁ * (snr : ℝ) ^ (-(1 / 2 : ℝ))) ^ n ≤ 1 := hp1.trans hB_le1
      have hpowD := pow_le_one₀ (by positivity) hp_le1' (n := D)
      have hp_eq : p_box = ((c₁ * (snr : ℝ) ^ (-(1 / 2 : ℝ))) ^ n) ^ D := by
        have hcard_nD : (-(1 / 2 : ℝ)) * ((n * D : ℕ) : ℝ) = -((D : ℝ) * Nr) := by
          dsimp [n]; rw [realDim_eq]; push_cast; ring
        rw [show p_box = c₁ ^ (n * D) * (snr : ℝ) ^ (-((D : ℝ) * Nr)) from rfl,
          ← hcard_nD, Real.rpow_mul_natCast hsnr_pos.le, ← mul_pow c₁ _ (n * D), pow_mul]
      rwa [hp_eq]
    exact hp_le_D
  let q_cod : ℝ :=
    ((Fintype.card F - 1 : ℕ) : ℝ) * p_box / (1 + ((Fintype.card F - 1 : ℕ) : ℝ) * p_box)
  have hq_cod_nn : 0 ≤ q_cod := by positivity
  have hslice_ge : ∀ h₀ ∈ B₀', ENNReal.ofReal q_cod ≤
      (Measure.pi fun _ : {m : Fin M // pNotS m} ↦ mbmPointMeasure n snr)
        {h₁ | eSplit.symm (h₁, h₀) ∈ G} := by
    intro h₀ hh₀
    let μ₁ : Measure ({m : Fin M // pNotS m} → Fin n → ℝ) :=
      Measure.pi fun _ ↦ mbmPointMeasure n snr
    change ENNReal.ofReal q_cod ≤ μ₁ {h₁ | eSplit.symm (h₁, h₀) ∈ G}
    let block₁ : V → Finset {m : Fin M // pNotS m} := fun v ↦
      Finset.univ.filter (fun m : {m : Fin M // pNotS m} ↦ m.1 ∈ block₀ v)
    have hblock₁_disj : Pairwise fun v₁ v₂ : V ↦ Disjoint (block₁ v₁) (block₁ v₂) := by
      intro v₁ v₂ hne; rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [block₁, Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2
      exact Finset.disjoint_left.mp (hblock₀_pairwise hne) hm1 hm2
    have hblock₁_card : ∀ v : V, (block₁ v).card = D := fun v ↦ by
      let e : I₀ ≃ block₁ v :=
        { toFun := fun j ↦ ⟨⟨g.map j.1 (u j.1 + v.1 j.1), fun hmS ↦
            Finset.disjoint_left.mp (hblock₀_disj_S₀ v)
              (Finset.mem_image_of_mem _ j.2) hmS⟩, by
            simp only [block₁, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Finset.mem_image_of_mem _ j.2⟩
          invFun := fun m ↦
            let hm := Finset.mem_image.mp (Finset.mem_filter.mp m.2).2
            ⟨hm.choose, hm.choose_spec.1⟩
          left_inv := fun j ↦ Subtype.ext <| by
            dsimp only
            generalize_proofs hp1
            by_contra hne
            exact g.disjoint_ranges _ _ hne _ _ hp1.choose_spec.2
          right_inv := fun m ↦ Subtype.ext <| Subtype.ext <| by
            have hm := Finset.mem_image.mp (Finset.mem_filter.mp m.2).2
            exact hm.choose_spec.2 }
      rw [← Fintype.card_coe, Fintype.card_congr (Equiv.symm e), Fintype.card_coe, hI₀]
    let f_v : V → {m : Fin M // pNotS m} → Set (Fin n → ℝ) := fun v m ↦
      if hm : ∃ j ∈ I₀, g.map j (u j + v.1 j) = m.1 then
        let j := hm.choose
        let hjS : ¬ pNotS (g.map j (u j)) :=
          not_not.mpr (Finset.mem_image_of_mem _ hm.choose_spec.1)
        Set.univ.pi fun d : Fin n ↦ Icc (h₀ ⟨g.map j (u j), hjS⟩ d - δ)
          (h₀ ⟨g.map j (u j), hjS⟩ d + δ)
      else Set.univ
    have hf_v_meas : ∀ (v : V) (m : {m : Fin M // pNotS m}), MeasurableSet (f_v v m) :=
      fun v m ↦ by
        dsimp only [f_v]
        split_ifs
        · exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
        · exact MeasurableSet.univ
    let A₁ : V → Set ({m : Fin M // pNotS m} → Fin n → ℝ) := fun v ↦
      Set.univ.pi (f_v v)
    have hA₁_meas : ∀ v : V, MeasurableSet (A₁ v) := fun v ↦
      MeasurableSet.univ_pi fun m ↦ hf_v_meas v m
    have hsub_union : (⋃ v : V, A₁ v) ⊆ {h₁ | eSplit.symm (h₁, h₀) ∈ G} := by
      intro h₁ hh₁
      obtain ⟨v, hv⟩ := mem_iUnion.mp hh₁
      refine ⟨?_, v, ?_⟩
      · intro m hmS d
        have hm_not : ¬ pNotS m := not_not.mpr hmS
        have hm_eq : eSplit.symm (h₁, h₀) m = h₀ ⟨m, hm_not⟩ := by
          simp [eSplit, pNotS, hmS]
        rw [hm_eq]
        have hhd := hh₀ ⟨m, hm_not⟩ (mem_univ _) d (mem_univ _)
        rw [mem_Icc] at hhd
        exact abs_le.mpr hhd
      · intro j hj d
        let m : {m : Fin M // pNotS m} := ⟨g.map j (u j + v.1 j), fun hmS ↦
          Finset.disjoint_left.mp (hblock₀_disj_S₀ v) (Finset.mem_image_of_mem _ hj) hmS⟩
        have hmA := hv m (mem_univ m)
        have hex : ∃ j' ∈ I₀, g.map j' (u j' + v.1 j') = m.1 := ⟨j, hj, rfl⟩
        dsimp only [f_v] at hmA
        split_ifs at hmA
        have hj_choose : hex.choose = j := by
          by_contra hne
          exact g.disjoint_ranges _ _ hne _ _ hex.choose_spec.2
        have hS_j : ¬ pNotS (g.map j (u j)) :=
          not_not.mpr (Finset.mem_image_of_mem _ hj)
        have h_u : eSplit.symm (h₁, h₀) (g.map j (u j)) = h₀ ⟨g.map j (u j), hS_j⟩ := by
          simp [eSplit, hS_j]
        have h_v : eSplit.symm (h₁, h₀) (g.map j (u j + v.1 j)) = h₁ m := by
          simp [eSplit, pNotS, m.2, m]
        rw [h_u, h_v]
        have hmAd := hmA d (mem_univ d)
        simpa [hj_choose] using hmAd
    have hpi_indep : iIndepFun (fun (m : {m : Fin M // pNotS m})
        (h₁ : {m : Fin M // pNotS m} → Fin n → ℝ) ↦ h₁ m) μ₁ :=
      iIndepFun_pi (μ := fun _ : {m : Fin M // pNotS m} ↦ mbmPointMeasure n snr)
        (fun _ ↦ measurable_id.aemeasurable)
    have hblock_equiv : ∀ (v : V) (h₁ : {m : Fin M // pNotS m} → Fin n → ℝ),
        (∀ m : block₁ v, h₁ m.1 ∈ f_v v m.1) ↔ (h₁ ∈ A₁ v) := fun v h₁ ↦ by
      simp only [A₁, Set.mem_pi, mem_univ, true_implies]
      refine ⟨fun h m ↦ by
        by_cases hm : m ∈ block₁ v
        · exact h ⟨m, hm⟩
        · have hnot : ¬∃ j ∈ I₀, g.map j (u j + v.1 j) = m.1 := by
            rintro ⟨j, hj, hj_eq⟩
            exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hj_eq ▸ Finset.mem_image_of_mem _ hj⟩)
          simp [f_v, hnot], fun h m ↦ h m.1⟩
    have hinter_prod_finset : ∀ T : Finset V,
        μ₁ (⋂ v ∈ T, (A₁ v)ᶜ) = ∏ v ∈ T, μ₁ (A₁ v)ᶜ := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [measure_univ]
      | insert v T hvT ih =>
          rw [Finset.set_biInter_insert, Finset.prod_insert hvT, ← ih]
          let B_T : Finset {m : Fin M // pNotS m} := T.biUnion block₁
          have hdisj : Disjoint (block₁ v) B_T := Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
            obtain ⟨w, hwT, hmw⟩ := Finset.mem_biUnion.mp hm2
            exact Finset.disjoint_left.mp (hblock₁_disj (fun hvw : v = w ↦ hvT (hvw ▸ hwT)))
              hm1 hmw
          have hindep := hpi_indep.indepFun_finset (block₁ v) B_T hdisj
            (fun m ↦ measurable_pi_apply m)
          let S_v : Set (block₁ v → Fin n → ℝ) :=
            (Set.univ.pi fun m : block₁ v ↦ f_v v m.1)ᶜ
          have hS_v_meas : MeasurableSet S_v :=
            (MeasurableSet.univ_pi fun m : block₁ v ↦ hf_v_meas v m.1).compl
          have hpre_v :
              (fun (h₁ : {m : Fin M // pNotS m} → Fin n → ℝ) (m : block₁ v) ↦ h₁ m.1) ⁻¹' S_v =
                (A₁ v)ᶜ := by
            ext h₁
            simp only [S_v, mem_preimage, mem_compl_iff, Set.mem_pi, mem_univ, true_implies]
            exact not_congr (hblock_equiv v h₁)
          let S_T : Set (B_T → Fin n → ℝ) :=
            ⋂ w : T, (⋂ m : block₁ w.1,
              (fun g : B_T → Fin n → ℝ ↦
                g ⟨m.1, Finset.mem_biUnion.mpr ⟨w.1, w.2, m.2⟩⟩) ⁻¹' f_v w.1 m.1)ᶜ
          have hS_T_meas : MeasurableSet S_T :=
            MeasurableSet.iInter fun w : T ↦ (MeasurableSet.iInter fun m : block₁ w.1 ↦
              (hf_v_meas w.1 m.1).preimage (measurable_pi_apply _)).compl
          have hpre_T :
              (fun (h₁ : {m : Fin M // pNotS m} → Fin n → ℝ) (m : B_T) ↦ h₁ m.1) ⁻¹' S_T =
                ⋂ w ∈ T, (A₁ w)ᶜ := by
            ext h₁
            simp only [S_T, mem_preimage, mem_iInter, mem_compl_iff]
            exact ⟨fun h w hw ↦ (not_congr (hblock_equiv w h₁)).mp (h ⟨w, hw⟩),
              fun h ⟨w, hw⟩ ↦ (not_congr (hblock_equiv w h₁)).mpr (h w hw)⟩
          have hmul := hindep.measure_inter_preimage_eq_mul S_v S_T hS_v_meas hS_T_meas
          rwa [hpre_v, hpre_T] at hmul
    have hinter_prod : μ₁ (⋂ v : V, (A₁ v)ᶜ) = ∏ v : V, μ₁ (A₁ v)ᶜ := by
      simpa using hinter_prod_finset Finset.univ
    have hpv_ge : ∀ v : V, p_box ≤ μ₁.real (A₁ v) := fun v ↦ by
      dsimp only [A₁, μ₁]
      rw [Measure.real_def, Measure.pi_pi, ENNReal.toReal_prod]
      have hout : ∀ m ∉ block₁ v, ((mbmPointMeasure n snr) (f_v v m)).toReal = 1 := fun m hm ↦ by
        have hnot : ¬∃ j ∈ I₀, g.map j (u j + v.1 j) = m.1 := by
          rintro ⟨j, hj, hj_eq⟩
          exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hj_eq ▸ Finset.mem_image_of_mem _ hj⟩)
        simp [f_v, hnot, measure_univ]
      rw [← Finset.prod_subset (Finset.subset_univ (block₁ v)) (fun m _ hm ↦ hout m hm)]
      have hcard_nD : (-(1 / 2 : ℝ)) * ((n * D : ℕ) : ℝ) = -((D : ℝ) * Nr) := by
        dsimp [n]; rw [realDim_eq]; push_cast; ring
      have hp_eq : p_box = ((c₁ * (snr : ℝ) ^ (-(1 / 2 : ℝ))) ^ n) ^ D := by
        rw [show p_box = c₁ ^ (n * D) * (snr : ℝ) ^ (-((D : ℝ) * Nr)) from rfl,
          ← hcard_nD, Real.rpow_mul_natCast hsnr_pos.le, ← mul_pow c₁ _ (n * D), pow_mul]
      calc p_box = ∏ _m ∈ block₁ v, (c₁ * (snr : ℝ) ^ (-(1 / 2 : ℝ))) ^ n := by
            rw [Finset.prod_const, hblock₁_card v, hp_eq]
        _ ≤ ∏ m ∈ block₁ v, ((mbmPointMeasure n snr) (f_v v m)).toReal := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun m hm ↦ ?_
            have hex : ∃ j ∈ I₀, g.map j (u j + v.1 j) = m.1 := by
              obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm).2
              exact ⟨j, hj, hj_eq⟩
            dsimp only [f_v]
            split_ifs
            simp only [mbmPointMeasure_def, Measure.pi_pi, ENNReal.toReal_prod]
            calc (c₁ * (snr : ℝ) ^ (-(1 / 2 : ℝ))) ^ n
                = ∏ _d : Fin n, (c₁ * (snr : ℝ) ^ (-(1 / 2 : ℝ))) := by simp
              _ ≤ ∏ d : Fin n, ((gaussianReal 0 snr) (Icc (h₀ ⟨g.map hex.choose
                    (u hex.choose), not_not.mpr
                      (Finset.mem_image_of_mem _ hex.choose_spec.1)⟩ d - δ)
                    (h₀ ⟨g.map hex.choose (u hex.choose), not_not.mpr
                      (Finset.mem_image_of_mem _ hex.choose_spec.1)⟩ d + δ))).toReal := by
                  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun d _ ↦ ?_
                  rw [← Measure.real_def]
                  refine coded_gaussianReal_real_Icc_centered_ge hsnr ?_ hδ0 hδ1
                  have hhd := hh₀ ⟨g.map hex.choose (u hex.choose), not_not.mpr
                    (Finset.mem_image_of_mem _ hex.choose_spec.1)⟩ (mem_univ _) d (mem_univ _)
                  rw [mem_Icc] at hhd
                  exact abs_le.mpr hhd
    have hunion_real : q_cod ≤ μ₁.real (⋃ v : V, A₁ v) := by
      have hcompl_eq : (⋃ v : V, A₁ v) = (⋂ v : V, (A₁ v)ᶜ)ᶜ := by simp
      rw [hcompl_eq, measureReal_compl (MeasurableSet.iInter fun v ↦ (hA₁_meas v).compl),
        probReal_univ, Measure.real_def, hinter_prod, ENNReal.toReal_prod]
      have hprod_eq : ∏ v : V, (μ₁ (A₁ v)ᶜ).toReal = ∏ v : V, (1 - μ₁.real (A₁ v)) := by
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        rw [← Measure.real_def, measureReal_compl (hA₁_meas v), probReal_univ]
      rw [hprod_eq]
      have hbound :=
        one_sub_prod_one_sub_ge hp_box_nn hp_box_le1 hpv_ge (fun _ ↦ measureReal_le_one)
      simpa [q_cod, hV_card] using hbound
    have hunion_enn : ENNReal.ofReal q_cod ≤ μ₁ (⋃ v : V, A₁ v) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ₁ (⋃ v : V, A₁ v)), ← Measure.real_def]
      exact ENNReal.ofReal_le_ofReal hunion_real
    exact hunion_enn.trans (measure_mono hsub_union)
  have hprod_ge : q_cod * c₀ ^ (n * D) ≤ (mbmEnsembleMeasure M n snr).real G := by
    rw [Measure.real_def, h_pi_split]
    let μ₀ : Measure ({m : Fin M // ¬ pNotS m} → Fin n → ℝ) :=
      Measure.pi fun _ ↦ mbmPointMeasure n snr
    have hlint : ENNReal.ofReal q_cod * μ₀ B₀' ≤
        ∫⁻ h₀ : {m : Fin M // ¬ pNotS m} → Fin n → ℝ,
          (Measure.pi fun _ : {m : Fin M // pNotS m} ↦ mbmPointMeasure n snr)
            {h₁ | eSplit.symm (h₁, h₀) ∈ G}
          ∂μ₀ := by
      calc ENNReal.ofReal q_cod * μ₀ B₀'
          = ∫⁻ _ in B₀', ENNReal.ofReal q_cod ∂μ₀ := by rw [setLIntegral_const]
        _ ≤ ∫⁻ h₀ in B₀',
              (Measure.pi fun _ : {m : Fin M // pNotS m} ↦ mbmPointMeasure n snr)
                {h₁ | eSplit.symm (h₁, h₀) ∈ G} ∂μ₀ :=
            setLIntegral_mono' hB₀'_meas hslice_ge
        _ ≤ ∫⁻ h₀,
              (Measure.pi fun _ : {m : Fin M // pNotS m} ↦ mbmPointMeasure n snr)
                {h₁ | eSplit.symm (h₁, h₀) ∈ G} ∂μ₀ :=
            setLIntegral_le_lintegral _ _
    have hne_top :
        (∫⁻ h₀ : {m : Fin M // ¬ pNotS m} → Fin n → ℝ,
          (Measure.pi fun _ : {m : Fin M // pNotS m} ↦ mbmPointMeasure n snr)
            {h₁ | eSplit.symm (h₁, h₀) ∈ G} ∂μ₀) ≠ ⊤ := by
      change (∫⁻ h₀, _ ∂(Measure.pi fun _ ↦ mbmPointMeasure n snr)) ≠ ⊤
      rw [← h_pi_split]
      exact measure_ne_top _ _
    have hto := ENNReal.toReal_mono hne_top hlint
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq_cod_nn, ← Measure.real_def, hB₀'_prob] at hto
  calc gaussianQ (1 / 2) * c₀ ^ (n * D) * q_cod
      = gaussianQ (1 / 2) * (q_cod * c₀ ^ (n * D)) := by ring
    _ ≤ gaussianQ (1 / 2) * (mbmEnsembleMeasure M n snr).real G :=
        mul_le_mul_of_nonneg_left hprod_ge (gaussianQ_nonneg _)
    _ ≤ codedEnsembleMLWordError Δ g n snr u := hml_ge_ind

end Papers.arxiv_2202_02882

end
