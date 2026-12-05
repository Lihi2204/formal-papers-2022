module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Khartov, "On weak convergence of
   quasi-infinitely divisible laws", arXiv:2204.13667 (v1), https://arxiv.org/abs/2204.13667,
   DOI: https://doi.org/10.2140/pjm.2023.322.341. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_13667.KhinchineFunctional
public import Papers.arxiv_2204_13667.SpectralConvergence

import Mathlib.Topology.Algebra.Module.Cardinality
import Papers.arxiv_2204_13667.BasicConvergenceExamples

/-!
# Weak Convergence Criteria Under Bounded Negative Spectral Variation

Necessary, sufficient, and two-way weak convergence criteria for sequences of quasi-infinitely
divisible cumulative distribution functions under bounded negative spectral variation, the
repaired Hahn–Jordan tightness theorem for weak spectral convergence, and the full
one-dimensional Lévy–Khinchine–Zolotarev characterization of infinitely divisible distribution
functions, proved under standard Lean axioms (`arXiv:2204.13667v1`, Sections 1, 3, and 4).

## Main declarations

* `exists_hasQIDSpectralPair_of_weaklyConvergesBV_of_neg_bdd`,
  `exists_hasQIDSpectralPair_and_weaklyConvergesBV_spectral_of_hahnJordanNeg_tight`.
* `exists_monotone_hasQIDSpectralPair_of_isInfinitelyDivisibleCdf`,
  `isInfinitelyDivisibleCdf_iff_exists_monotone_spectral`,
  `IsInfinitelyDivisibleCdf.isQuasiInfinitelyDivisibleCdf`.
* `tendsto_spectral_of_weaklyConvergesBV`, `isQuasiInfinitelyDivisibleCdf_of_weaklyConvergesBV`,
  `exists_hasQIDSpectralPair_and_weaklyConvergesBV_of_isRelativelyCompact_of_neg_bdd`,
  `weaklyConvergesBV_of_isRelativelyCompact_of_neg_bdd`, `weaklyConvergesBV_iff_of_neg_bdd`.
* `exists_nonstationary_nonID_qid_convergent_seq`.

## Source correspondence

* `arXiv:2204.13667v1`, Section 1 (`\label{def_ReprLevyKhinchine}`, `main.tex` lines 114–120):
  one-dimensional Lévy–Khinchine–Zolotarev equivalence and inclusion in QID laws
  (`exists_monotone_hasQIDSpectralPair_of_isInfinitelyDivisibleCdf`,
  `isInfinitelyDivisibleCdf_iff_exists_monotone_spectral`,
  `IsInfinitelyDivisibleCdf.isQuasiInfinitelyDivisibleCdf`).
* `arXiv:2204.13667v1`, Section 3 (`\label{th_LPS2}`, `main.tex` lines 304–311): repaired Theorem
  4 (`exists_hasQIDSpectralPair_and_weaklyConvergesBV_spectral_of_hahnJordanNeg_tight`).
* `arXiv:2204.13667v1`, Sections 3 & 4 (`\label{th_FnconvtoFminus}`, `main.tex` lines 332–334,
  780–839): Theorem 6 (`exists_hasQIDSpectralPair_of_weaklyConvergesBV_of_neg_bdd`).
* `arXiv:2204.13667v1`, Section 3 (`\label{co_FnconvF_ness}`, `main.tex` lines
  339–347): Corollaries 1 and 2 (`tendsto_spectral_of_weaklyConvergesBV`,
  `isQuasiInfinitelyDivisibleCdf_of_weaklyConvergesBV`).
* `arXiv:2204.13667v1`, Section 3 (`\label{th_FnconvtoFminus_suff}`, `main.tex` lines 390–405):
  Theorem 9, Corollary 4, and Theorem 10
  (`exists_hasQIDSpectralPair_and_weaklyConvergesBV_of_isRelativelyCompact_of_neg_bdd`,
  `weaklyConvergesBV_of_isRelativelyCompact_of_neg_bdd`, `weaklyConvergesBV_iff_of_neg_bdd`).

## Formalization Notes

* `arXiv:2204.13667v1`, Section 3, Theorem 4 (`\label{th_LPS2}`, `main.tex` line 308): the
  printed tightness condition $\lim_{r \to \infty} \sup_{n \in \mathbb{N}} (1 - |G_n^-|(r) +
  |G_n^-|(-r)) = 0$ carries over the unit total mass $1$ from cumulative distribution functions
  to the unnormalized Hahn–Jordan negative part $G_n^-$, whose total
  variation $\|G_n^-\|$ need not equal $1$; as $r \to \infty$, $1 - |G_n^-|(r) + |G_n^-|(-r)
  \to 1 - \|G_n^-\|$ for each $n$ (disproved in
  `Papers/arxiv_2204_13667/TightnessCounterexample.lean`). Replacing $1$ by $\|G_n^-\|$
  (`totalVariationReal (hahnJordanNeg (G_seq n))`) expresses true uniform tail tightness of
  $(\mu_{G_n}^-)_{n \in \mathbb{N}}$ and yields
  `exists_hasQIDSpectralPair_and_weaklyConvergesBV_spectral_of_hahnJordanNeg_tight`.
-/

public section

namespace Papers.arxiv_2204_13667

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal Topology

/-! ### Necessary spectral convergence under bounded negative variation -/

section NegativeVariationClosure

private lemma nonneg_limsup_of_nonneg {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop u) : 0 ≤ limsup u atTop :=
  le_limsup_of_le hbdd fun _ ha ↦ let ⟨n, hn⟩ := ha.exists; (h0 n).trans hn

private lemma isCoboundedUnder_of_nonneg {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n) :
    IsCoboundedUnder (· ≤ ·) atTop u :=
  ⟨0, fun _ ha ↦ let ⟨n, hn⟩ := (eventually_map.mp ha).exists; (h0 n).trans hn⟩

/-- If a sequence `F_seq` of quasi-infinitely divisible distribution functions with Zolotarev
spectral pairs `(γ_seq n, G_seq n)` at centering parameter `τ` admits monotone decompositions
`G_seq n = G_pos n - G_neg n` in `IsRightContBVZeroAtBot` whose negative limits
`limAtTop (G_neg n)` are bounded above with `limsup ≤ M`, and `F_seq` converges weakly to a
cumulative distribution function `F`, then `totalVariationReal (G_seq n)` is uniformly bounded
with `B = limsup totalVariationReal (G_seq n) ≥ 0`, `F` admits a Zolotarev spectral pair `(γ, G)`
at `τ` satisfying `totalVariationReal G ≤ B` and `B ≤ limAtTop G + 2 * M`, `γ_seq → γ`, `G_seq`
converges basically to `G`, and `limAtTop (G_seq n) → limAtTop G`. -/
theorem exists_hasQIDSpectralPair_of_weaklyConvergesBV_of_neg_bdd
    {τ : ℝ} {F_seq : ℕ → ℝ → ℝ} {γ_seq : ℕ → ℝ} {G_seq G_pos G_neg : ℕ → ℝ → ℝ}
    {F : ℝ → ℝ} {M : ℝ}
    (hQID : ∀ n, HasQIDSpectralPair τ (F_seq n) (γ_seq n) (G_seq n))
    (hdecomp : ∀ n, IsMonotoneBVDecomp (G_seq n) (G_pos n) (G_neg n))
    (hbdd_neg : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ limAtTop (G_neg n)))
    (hM : Filter.limsup (fun n ↦ limAtTop (G_neg n)) Filter.atTop ≤ M)
    (hF : IsCdf F) (hw : WeaklyConvergesBV F_seq F) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ totalVariationReal (G_seq n)) ∧
      ∃ (B γ : ℝ) (G : ℝ → ℝ),
        0 ≤ B ∧ Filter.limsup (fun n ↦ totalVariationReal (G_seq n)) Filter.atTop = B ∧
        HasQIDSpectralPair τ F γ G ∧ totalVariationReal G ≤ B ∧ B ≤ limAtTop G + 2 * M ∧
        Filter.Tendsto γ_seq Filter.atTop (nhds γ) ∧ ConvergesBasically G_seq G ∧
        Filter.Tendsto (fun n ↦ limAtTop (G_seq n)) Filter.atTop (nhds (limAtTop G)) := by
  have hbdd := isBoundedUnder_totalVariationReal_of_weaklyConvergesBV_of_neg_bdd
    hQID hdecomp hbdd_neg hF hw
  set B : ℝ := limsup (fun n ↦ totalVariationReal (G_seq n)) atTop
  have hB0 : 0 ≤ B := nonneg_limsup_of_nonneg (fun n ↦ totalVariationReal_nonneg (G_seq n)) hbdd
  obtain ⟨γ, G, hFG, hG_tv, hγ, hbasic, hlim⟩ :=
    exists_hasQIDSpectralPair_of_weaklyConvergesBV_of_totalVariation_bdd hQID hbdd le_rfl hF hw
  exact ⟨hbdd, B, γ, G, hB0, rfl, hFG, hG_tv,
    limsup_totalVariationReal_le_of_tendsto_limAtTop_of_neg_bdd hdecomp hbdd_neg hM hlim,
    hγ, hbasic, hlim⟩

end NegativeVariationClosure

/-! ### Repaired Hahn–Jordan tightness theorem -/

section HahnJordanTightness

private lemma nhdsWithin_compl_inter_Ioi_neBot {D : Set ℝ} (hD : D.Countable) (x : ℝ) :
    (nhdsWithin x (Dᶜ ∩ Set.Ioi x)).NeBot :=
  nhdsWithin_neBot.mpr fun U hU ↦ by
    obtain ⟨a, b, ⟨hax, hxb⟩, habU⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    obtain ⟨y, hyI, hyD⟩ := (Set.Countable.dense_compl ℝ hD).inter_open_nonempty
      (Set.Ioo x b) isOpen_Ioo ⟨(x + b) / 2, by linarith, by linarith⟩
    exact ⟨y, habU ⟨hax.trans hyI.1, hyI.2⟩, hyD, hyI.1⟩

private lemma monotone_of_compl_countable {H : ℝ → ℝ} (hH : IsRightContBVZeroAtBot H)
    {D : Set ℝ} (hD : D.Countable)
    (hmono_compl : ∀ x₁ ∉ D, ∀ x₂ ∉ D, x₁ ≤ x₂ → H x₁ ≤ H x₂) : Monotone H := by
  intro a b hab
  have hsub (z : ℝ) : Dᶜ ∩ Set.Ioi z ⊆ Set.Ici z :=
    Set.inter_subset_right.trans Set.Ioi_subset_Ici_self
  have hHa_le_y {y : ℝ} (hyD : y ∉ D) (hby : b < y) : H a ≤ H y := by
    have _ := nhdsWithin_compl_inter_Ioi_neBot hD a
    have hev : ∀ᶠ x in nhdsWithin a (Dᶜ ∩ Set.Ioi a), H x ≤ H y := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (hab.trans_lt hby)), self_mem_nhdsWithin]
        with x hxy hxD
      exact hmono_compl x hxD.1 y hyD hxy.le
    exact le_of_tendsto ((hH.right_continuous a).mono (hsub a)) hev
  have _ := nhdsWithin_compl_inter_Ioi_neBot hD b
  exact ge_of_tendsto ((hH.right_continuous b).mono (hsub b))
    (eventually_nhdsWithin_of_forall fun y hy ↦ hHa_le_y hy.1 hy.2)

private lemma monotone_of_increment_tendsto_compl {H_seq : ℕ → ℝ → ℝ} {H : ℝ → ℝ} {D : Set ℝ}
    (hmono_seq : ∀ k, Monotone (H_seq k)) (hH : IsRightContBVZeroAtBot H) (hD : D.Countable)
    (hinc : ∀ x₁ ∉ D, ∀ x₂ ∉ D,
      Tendsto (fun k ↦ H_seq k x₂ - H_seq k x₁) atTop (nhds (H x₂ - H x₁))) : Monotone H :=
  monotone_of_compl_countable hH hD fun x₁ hx₁ x₂ hx₂ h12 ↦ by
    linarith [ge_of_tendsto' (hinc x₁ hx₁ x₂ hx₂) fun k ↦ sub_nonneg.mpr (hmono_seq k h12)]

private lemma convergesBasically_of_tendsto_compl {H_seq : ℕ → ℝ → ℝ} {H : ℝ → ℝ} {D : Set ℝ}
    (hHn : ∀ k, IsRightContBVZeroAtBot (H_seq k)) (hH : IsRightContBVZeroAtBot H)
    (hD : D.Countable) (hinc : ∀ x₁ ∉ D, ∀ x₂ ∉ D,
      Tendsto (fun k ↦ H_seq k x₂ - H_seq k x₁) atTop (nhds (H x₂ - H x₁))) :
    ConvergesBasically H_seq H :=
  (convergesBasically_def H_seq H).mpr ⟨hHn, hH, fun _ hφ ↦
    ⟨id, strictMono_id, D, hD, fun x₁ hx₁ x₂ hx₂ ↦ (hinc x₁ hx₁ x₂ hx₂).comp hφ.tendsto_atTop⟩⟩

private lemma exists_gt_avoidSymm {D : Set ℝ} (hD : D.Countable) (R : ℝ) :
    ∃ r : ℝ, R < r ∧ r ∉ D ∧ -r ∉ D := by
  obtain ⟨r, hrI, hrD⟩ := (Set.Countable.dense_compl ℝ (hD.union (hD.image Neg.neg)))
    |>.inter_open_nonempty (Set.Ioi R) isOpen_Ioi ⟨R + 1, Set.mem_Ioi.mpr (by linarith)⟩
  exact ⟨r, hrI, fun h ↦ hrD (Or.inl h), fun h ↦ hrD (Or.inr ⟨-r, h, neg_neg r⟩)⟩

private lemma apply_le_limAtTop_of_monotone {H : ℝ → ℝ} (hH : IsRightContBVZeroAtBot H)
    (hmono : Monotone H) (x : ℝ) : H x ≤ limAtTop H :=
  ge_of_tendsto hH.tendsto_limAtTop (eventually_atTop.mpr ⟨x, fun _ hy ↦ hmono hy⟩)

private lemma tendsto_limAtTop_of_tight_monotone {Neg : ℕ → ℝ → ℝ} {H_neg : ℝ → ℝ} {M₀ : ℝ}
    {ω : ℕ → ℕ} {D : Set ℝ}
    (hNeg_bv : ∀ n, IsRightContBVZeroAtBot (Neg n)) (hNeg_mono : ∀ n, Monotone (Neg n))
    (hM₀ : ∀ n, limAtTop (Neg n) ≤ M₀)
    (htight : Tendsto (fun r ↦ ⨆ n : ℕ, (limAtTop (Neg n) - Neg n r + Neg n (-r)))
      atTop (nhds 0))
    (hH_bv : IsRightContBVZeroAtBot H_neg) (hD : D.Countable)
    (hinc : ∀ x₁ ∉ D, ∀ x₂ ∉ D,
      Tendsto (fun j ↦ Neg (ω j) x₂ - Neg (ω j) x₁) atTop (nhds (H_neg x₂ - H_neg x₁))) :
    Tendsto (fun j ↦ limAtTop (Neg (ω j))) atTop (nhds (limAtTop H_neg)) := by
  have htail_nn (n : ℕ) (r : ℝ) : 0 ≤ limAtTop (Neg n) - Neg n r + Neg n (-r) := by
    linarith [apply_le_limAtTop_of_monotone (hNeg_bv n) (hNeg_mono n) r,
      nonneg_of_monotone (hNeg_bv n) (hNeg_mono n) (-r)]
  have htail_bdd (r : ℝ) : BddAbove (Set.range fun n ↦ limAtTop (Neg n) - Neg n r + Neg n (-r)) :=
    ⟨2 * M₀, by
      rintro _ ⟨n, rfl⟩
      linarith [hM₀ n, nonneg_of_monotone (hNeg_bv n) (hNeg_mono n) r,
        apply_le_limAtTop_of_monotone (hNeg_bv n) (hNeg_mono n) (-r)]⟩
  have hH_tail : Tendsto (fun r ↦ limAtTop H_neg - H_neg r + H_neg (-r)) atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds (x := limAtTop H_neg)).sub hH_bv.tendsto_limAtTop).add
      (hH_bv.tendsto_atBot.comp tendsto_neg_atTop_atBot)
  rw [Metric.tendsto_atTop]; intro ε hε; have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp htight) (ε / 3) hε3
  obtain ⟨R₂, hR₂⟩ := (Metric.tendsto_atTop.mp hH_tail) (ε / 3) hε3
  obtain ⟨r, hrR, hrD, hnrD⟩ := exists_gt_avoidSymm hD (max R₁ R₂)
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp (hinc (-r) hnrD r hrD)) (ε / 3) hε3
  refine ⟨J, fun j hj ↦ ?_⟩
  have hsup_lt : (⨆ n : ℕ, (limAtTop (Neg n) - Neg n r + Neg n (-r))) < ε / 3 := by
    have hd := hR₁ r ((le_max_left R₁ R₂).trans hrR.le)
    rw [Real.dist_eq, sub_zero] at hd; exact (le_abs_self _).trans_lt hd
  have htail_j := (le_ciSup (htail_bdd r) (ω j)).trans_lt hsup_lt
  have htail_j_nn := htail_nn (ω j) r
  have hH_r := hR₂ r ((le_max_right R₁ R₂).trans hrR.le)
  have hinc_j := hJ j hj
  rw [Real.dist_eq, sub_zero, abs_lt] at hH_r
  rw [Real.dist_eq, abs_lt] at hinc_j ⊢
  constructor <;> linarith

/-- If a sequence `F_seq` of quasi-infinitely divisible distribution functions with Zolotarev
spectral pairs `(γ_seq n, G_seq n)` at centering parameter `τ` converges weakly to a cumulative
distribution function `F`, and the Hahn–Jordan negative parts `hahnJordanNeg (G_seq n)` are
uniformly bounded in total variation and tight in total variation in the sense that
`⨆ n, (totalVariationReal (hahnJordanNeg (G_seq n)) -
prefixVariationReal (hahnJordanNeg (G_seq n)) r +
prefixVariationReal (hahnJordanNeg (G_seq n)) (-r)) → 0` as `r → +∞`, then `F` admits a Zolotarev
spectral pair `(γ, G)` at `τ` with `γ_seq → γ` and `G_seq` converging weakly in bounded variation
to `G`. -/
theorem exists_hasQIDSpectralPair_and_weaklyConvergesBV_spectral_of_hahnJordanNeg_tight
    {τ : ℝ} {F_seq : ℕ → ℝ → ℝ} {γ_seq : ℕ → ℝ} {G_seq : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hQID : ∀ n, HasQIDSpectralPair τ (F_seq n) (γ_seq n) (G_seq n))
    (hF : IsCdf F) (hw : WeaklyConvergesBV F_seq F)
    (hbdd : BddAbove (Set.range fun n ↦ totalVariationReal (hahnJordanNeg (G_seq n))))
    (htight : Filter.Tendsto
      (fun r ↦ ⨆ n : ℕ, (totalVariationReal (hahnJordanNeg (G_seq n)) -
        prefixVariationReal (hahnJordanNeg (G_seq n)) r +
        prefixVariationReal (hahnJordanNeg (G_seq n)) (-r)))
      Filter.atTop (nhds 0)) :
    ∃ γ : ℝ, ∃ G : ℝ → ℝ, HasQIDSpectralPair τ F γ G ∧
      Filter.Tendsto γ_seq Filter.atTop (nhds γ) ∧ WeaklyConvergesBV G_seq G := by
  have hGn (n : ℕ) : IsRightContBVZeroAtBot (G_seq n) := (hQID n).bv_spectral
  let Pos : ℕ → ℝ → ℝ := fun n ↦ hahnJordanPos (G_seq n)
  let Neg : ℕ → ℝ → ℝ := fun n ↦ hahnJordanNeg (G_seq n)
  have hdecomp (n : ℕ) : IsMonotoneBVDecomp (G_seq n) (Pos n) (Neg n) :=
    (hGn n).isMonotoneBVDecomp_hahnJordan
  obtain ⟨M₀, hM₀_mem⟩ := hbdd
  have hM₀_tv (n : ℕ) : totalVariationReal (Neg n) ≤ M₀ := hM₀_mem (Set.mem_range_self n)
  have htv_eq_lim (n : ℕ) : totalVariationReal (Neg n) = limAtTop (Neg n) :=
    (hGn n).totalVariationReal_hahnJordanNeg
  have hM₀_lim (n : ℕ) : limAtTop (Neg n) ≤ M₀ := htv_eq_lim n ▸ hM₀_tv n
  have hbdd_neg : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ limAtTop (Neg n)) :=
    isBoundedUnder_of ⟨M₀, hM₀_lim⟩
  have hlimsup_neg : limsup (fun n ↦ limAtTop (Neg n)) atTop ≤ M₀ :=
    limsup_le_of_le (isCoboundedUnder_of_nonneg fun n ↦
      limAtTop_nonneg_of_monotone (hdecomp n).bv_neg (hdecomp n).monotone_neg)
      (Eventually.of_forall hM₀_lim)
  obtain ⟨-, _, γ, G, -, -, hFG, -, -, hγ, hbasic, hlimG⟩ :=
    exists_hasQIDSpectralPair_of_weaklyConvergesBV_of_neg_bdd
      hQID hdecomp hbdd_neg hlimsup_neg hF hw
  have htight_lim : Tendsto (fun r ↦ ⨆ n : ℕ, (limAtTop (Neg n) - Neg n r + Neg n (-r)))
      atTop (nhds 0) :=
    htight.congr fun r ↦ iSup_congr fun n ↦ by
      change totalVariationReal (Neg n) - prefixVariationReal (Neg n) r +
          prefixVariationReal (Neg n) (-r) = _
      rw [htv_eq_lim n, prefixVariationReal_eq_of_monotone (hdecomp n).bv_neg
        (hdecomp n).monotone_neg, prefixVariationReal_eq_of_monotone (hdecomp n).bv_neg
        (hdecomp n).monotone_neg]
  refine ⟨γ, G, hFG, hγ, weaklyConvergesBV_iff_bcf.mpr ⟨hGn, hFG.bv_spectral, fun f ↦ ?_⟩⟩
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨α, _, hφ⟩ := strictMono_subseq_of_tendsto_atTop hns; let φ : ℕ → ℕ := ns ∘ α
  obtain ⟨ψ, _, H_neg, D, hψ, _, _, _, hH_neg_bv, _, hD, _, hinc_neg⟩ :=
    helly_first_theorem (fun k ↦ (hdecomp (φ k)).bv_neg) (fun k ↦ hM₀_tv (φ k))
  have hH_neg_mono : Monotone H_neg :=
    monotone_of_increment_tendsto_compl (fun j ↦ (hdecomp (φ (ψ j))).monotone_neg)
      hH_neg_bv hD hinc_neg
  have hlim_neg : Tendsto (fun j ↦ limAtTop (Neg (φ (ψ j)))) atTop (nhds (limAtTop H_neg)) :=
    tendsto_limAtTop_of_tight_monotone (fun n ↦ (hdecomp n).bv_neg)
      (fun n ↦ (hdecomp n).monotone_neg) hM₀_lim htight_lim hH_neg_bv hD hinc_neg
  have hw_neg : WeaklyConvergesBV (fun j ↦ Neg (φ (ψ j))) H_neg :=
    (weaklyConvergesBV_iff_convergesBasically_and_tendsto_limAtTop_of_monotone
      (fun j ↦ (hdecomp (φ (ψ j))).bv_neg) (fun j ↦ (hdecomp (φ (ψ j))).monotone_neg)
      hH_neg_bv hH_neg_mono).mpr
      ⟨convergesBasically_of_tendsto_compl (fun j ↦ (hdecomp (φ (ψ j))).bv_neg)
        hH_neg_bv hD hinc_neg, hlim_neg⟩
  obtain ⟨θ, hθ, D', hD', hinc_G⟩ :=
    ((convergesBasically_def G_seq G).mp hbasic).2.2 (φ ∘ ψ) (hφ.comp hψ)
  let H_pos : ℝ → ℝ := G + H_neg
  have hH_pos_bv : IsRightContBVZeroAtBot H_pos := hFG.bv_spectral.add hH_neg_bv
  have hPos_eq (n : ℕ) : Pos n = G_seq n + Neg n :=
    funext fun x ↦ by simp only [Pi.add_apply]; linarith [(hdecomp n).eq_sub x]
  have hinc_pos : ∀ x₁ ∉ D ∪ D', ∀ x₂ ∉ D ∪ D',
      Tendsto (fun i ↦ Pos (φ (ψ (θ i))) x₂ - Pos (φ (ψ (θ i))) x₁) atTop
        (nhds (H_pos x₂ - H_pos x₁)) := by
    intro x₁ hx₁ x₂ hx₂
    have hsum := (hinc_G x₁ (fun h ↦ hx₁ (Or.inr h)) x₂ (fun h ↦ hx₂ (Or.inr h))).add
      ((hinc_neg x₁ (fun h ↦ hx₁ (Or.inl h)) x₂ (fun h ↦ hx₂ (Or.inl h))).comp hθ.tendsto_atTop)
    rw [show (G x₂ - G x₁) + (H_neg x₂ - H_neg x₁) = H_pos x₂ - H_pos x₁ by
      dsimp only [H_pos, Pi.add_apply]; ring] at hsum
    exact hsum.congr fun i ↦ by simp only [Function.comp_apply, hPos_eq, Pi.add_apply]; ring
  have hH_pos_mono : Monotone H_pos :=
    monotone_of_increment_tendsto_compl (fun i ↦ (hdecomp (φ (ψ (θ i)))).monotone_pos)
      hH_pos_bv (hD.union hD') hinc_pos
  have hlim_pos :
      Tendsto (fun i ↦ limAtTop (Pos (φ (ψ (θ i))))) atTop (nhds (limAtTop H_pos)) := by
    have hsum := (hlimG.comp (hφ.comp (hψ.comp hθ)).tendsto_atTop).add
      (hlim_neg.comp hθ.tendsto_atTop)
    rw [← limAtTop_add hFG.bv_spectral.1 hH_neg_bv.1] at hsum
    exact hsum.congr fun i ↦ by
      simp only [φ, Function.comp_apply, hPos_eq, limAtTop_add (hGn _).1 (hdecomp _).bv_neg.1]
  have hw_pos : WeaklyConvergesBV (fun i ↦ Pos (φ (ψ (θ i)))) H_pos :=
    (weaklyConvergesBV_iff_convergesBasically_and_tendsto_limAtTop_of_monotone
      (fun i ↦ (hdecomp (φ (ψ (θ i)))).bv_pos) (fun i ↦ (hdecomp (φ (ψ (θ i)))).monotone_pos)
      hH_pos_bv hH_pos_mono).mpr
      ⟨convergesBasically_of_tendsto_compl (fun i ↦ (hdecomp (φ (ψ (θ i)))).bv_pos)
        hH_pos_bv (hD.union hD') hinc_pos, hlim_pos⟩
  refine ⟨α ∘ ψ ∘ θ, ?_⟩
  have hf_int (W : ℝ → ℝ) : (signedStieltjesMeasure W).Integrable f :=
    integrable_signedStieltjesMeasure_of_continuous_bounded W f.continuous f.isBounded_range
  have hdiff := ((weaklyConvergesBV_iff_bcf.mp hw_pos).2.2 f).sub
    ((weaklyConvergesBV_iff_bcf.mp (hw_neg.subseq hθ)).2.2 f)
  rw [← stieltjesIntegralReal_sub_left hH_pos_bv hH_neg_bv (hf_int H_pos) (hf_int H_neg),
    show H_pos - H_neg = G from
      funext fun x ↦ by dsimp only [H_pos, Pi.add_apply, Pi.sub_apply]; ring] at hdiff
  refine hdiff.congr fun i ↦ ?_
  have hGi : G_seq (φ (ψ (θ i))) = Pos (φ (ψ (θ i))) - Neg (φ (ψ (θ i))) :=
    funext (hdecomp (φ (ψ (θ i)))).eq_sub
  dsimp only [φ, Function.comp_apply] at hGi ⊢
  rw [hGi, stieltjesIntegralReal_sub_left (hdecomp _).bv_pos (hdecomp _).bv_neg
    (hf_int _) (hf_int _)]

end HahnJordanTightness

/-! ### Full one-dimensional Lévy–Khinchine–Zolotarev equivalence -/

section LevyKhinchineEquivalence

/-- Every infinitely divisible cumulative distribution function `F` admits a monotone spectral
function `G` in `IsRightContBVZeroAtBot` and shift parameter `γ` forming a Zolotarev spectral pair
at centering parameter `τ > 0`. -/
theorem exists_monotone_hasQIDSpectralPair_of_isInfinitelyDivisibleCdf {τ : ℝ} (hτ : 0 < τ)
    {F : ℝ → ℝ} (hid : IsInfinitelyDivisibleCdf F) :
    ∃ γ : ℝ, ∃ G : ℝ → ℝ, Monotone G ∧ HasQIDSpectralPair τ F γ G := by
  have hF : IsCdf F := ((isInfinitelyDivisibleCdf_def F).mp hid).1
  obtain ⟨P_seq, γ_seq, G_seq, hmono_seq, hQID_seq, hw⟩ :=
    exists_monotone_qid_approx_of_isInfinitelyDivisibleCdf hτ hid
  have hdecomp (n : ℕ) : IsMonotoneBVDecomp (G_seq n) (G_seq n) 0 :=
    (isMonotoneBVDecomp_def (G_seq n) (G_seq n) 0).mpr
      ⟨(hQID_seq n).bv_spectral, hmono_seq n, .zero, monotone_const, fun _ ↦ (sub_zero _).symm⟩
  have hbdd_zero : IsBoundedUnder (· ≤ ·) atTop (fun _ : ℕ ↦ limAtTop (0 : ℝ → ℝ)) :=
    (tendsto_const_nhds (x := limAtTop (0 : ℝ → ℝ))).isBoundedUnder_le
  obtain ⟨-, _, γ, G, -, -, hFG, -, -, -, hbasic, -⟩ :=
    exists_hasQIDSpectralPair_of_weaklyConvergesBV_of_neg_bdd (M := 0) hQID_seq hdecomp
      hbdd_zero (by simp [limAtTop_zero]) hF hw
  obtain ⟨ψ, _, D, hD, hinc⟩ := ((convergesBasically_def G_seq G).mp hbasic).2.2 id strictMono_id
  exact ⟨γ, G,
    monotone_of_increment_tendsto_compl (fun k ↦ hmono_seq (ψ k)) hFG.bv_spectral hD hinc, hFG⟩

/-- One-dimensional Lévy–Khinchine–Zolotarev characterization: a cumulative distribution function
`F` is infinitely divisible if and only if it admits a Zolotarev spectral pair `(γ, G)` at
centering parameter `τ > 0` with `G` monotone. -/
theorem isInfinitelyDivisibleCdf_iff_exists_monotone_spectral {τ : ℝ} (hτ : 0 < τ) {F : ℝ → ℝ} :
    IsInfinitelyDivisibleCdf F ↔
      ∃ γ : ℝ, ∃ G : ℝ → ℝ, Monotone G ∧ HasQIDSpectralPair τ F γ G := by
  refine ⟨exists_monotone_hasQIDSpectralPair_of_isInfinitelyDivisibleCdf hτ, ?_⟩
  rintro ⟨γ, G, hmono, hFG⟩
  obtain ⟨F', hid', hF'G⟩ :=
    exists_isInfinitelyDivisibleCdf_of_monotone_spectral hτ γ hFG.bv_spectral hmono
  exact (eq_of_charFunCdf_eq hF'G.isCdf hFG.isCdf fun t ↦ by
    rw [hF'G.charFunCdf_eq t, hFG.charFunCdf_eq t]) ▸ hid'

/-- Every infinitely divisible cumulative distribution function is quasi-infinitely divisible. -/
theorem IsInfinitelyDivisibleCdf.isQuasiInfinitelyDivisibleCdf {F : ℝ → ℝ}
    (hid : IsInfinitelyDivisibleCdf F) : IsQuasiInfinitelyDivisibleCdf F := by
  obtain ⟨_, _, -, hFG⟩ :=
    exists_monotone_hasQIDSpectralPair_of_isInfinitelyDivisibleCdf zero_lt_one hid
  exact hFG.isQuasiInfinitelyDivisibleCdf

end LevyKhinchineEquivalence

/-! ### Corollaries and relative-compactness criteria under bounded negative variation -/

section CorollariesAndCriteria

private lemma isBoundedUnder_totalVariationReal_of_disj_assum
    {τ : ℝ} {F_seq : ℕ → ℝ → ℝ} {γ_seq : ℕ → ℝ} {G_seq : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hQID : ∀ n, HasQIDSpectralPair τ (F_seq n) (γ_seq n) (G_seq n))
    (hassum : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ totalVariationReal (G_seq n)) ∨
      ∃ G_pos G_neg : ℕ → ℝ → ℝ, (∀ n, IsMonotoneBVDecomp (G_seq n) (G_pos n) (G_neg n)) ∧
        IsBoundedUnder (· ≤ ·) atTop (fun n ↦ limAtTop (G_neg n)))
    (hF : IsCdf F) (hw : WeaklyConvergesBV F_seq F) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ totalVariationReal (G_seq n)) :=
  hassum.elim id fun ⟨_, _, hdecomp, hbdd_neg⟩ ↦
    isBoundedUnder_totalVariationReal_of_weaklyConvergesBV_of_neg_bdd
      hQID hdecomp hbdd_neg hF hw

/-- If a sequence `F_seq` of quasi-infinitely divisible distribution functions with Zolotarev
spectral pairs `(γ_seq n, G_seq n)` at `τ` has either uniformly bounded total variations
`totalVariationReal (G_seq n)` or bounded negative limits `limAtTop (G_neg n)` along monotone
decompositions in `IsRightContBVZeroAtBot`, and `F_seq` converges weakly to `F` having Zolotarev
spectral pair `(γ, G)` at `τ`, then `γ_seq → γ`, `G_seq` converges basically to `G`, and
`limAtTop (G_seq n) → limAtTop G`. -/
theorem tendsto_spectral_of_weaklyConvergesBV
    {τ : ℝ} {F_seq : ℕ → ℝ → ℝ} {γ_seq : ℕ → ℝ} {G_seq : ℕ → ℝ → ℝ}
    {F : ℝ → ℝ} {γ : ℝ} {G : ℝ → ℝ}
    (hQID : ∀ n, HasQIDSpectralPair τ (F_seq n) (γ_seq n) (G_seq n))
    (hassum : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ totalVariationReal (G_seq n)) ∨
      ∃ G_pos G_neg : ℕ → ℝ → ℝ, (∀ n, IsMonotoneBVDecomp (G_seq n) (G_pos n) (G_neg n)) ∧
        Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ limAtTop (G_neg n)))
    (hF : HasQIDSpectralPair τ F γ G) (hw : WeaklyConvergesBV F_seq F) :
    Filter.Tendsto γ_seq Filter.atTop (nhds γ) ∧ ConvergesBasically G_seq G ∧
      Filter.Tendsto (fun n ↦ limAtTop (G_seq n)) Filter.atTop (nhds (limAtTop G)) := by
  have hbdd := isBoundedUnder_totalVariationReal_of_disj_assum hQID hassum hF.isCdf hw
  obtain ⟨γ', G', hF', -, hγ', hbasic', hlim'⟩ :=
    exists_hasQIDSpectralPair_of_weaklyConvergesBV_of_totalVariation_bdd
      hQID hbdd le_rfl hF.isCdf hw
  obtain ⟨rfl, rfl⟩ := hF'.unique hF
  exact ⟨hγ', hbasic', hlim'⟩

/-- Any cumulative distribution function `F` that is the weak limit of a sequence `F_seq` of
quasi-infinitely divisible distribution functions with Zolotarev spectral pairs
`(γ_seq n, G_seq n)` at `τ` having either uniformly bounded total variations
`totalVariationReal (G_seq n)` or bounded negative limits `limAtTop (G_neg n)` along monotone
decompositions in `IsRightContBVZeroAtBot` is itself quasi-infinitely divisible. -/
theorem isQuasiInfinitelyDivisibleCdf_of_weaklyConvergesBV
    {τ : ℝ} {F_seq : ℕ → ℝ → ℝ} {γ_seq : ℕ → ℝ} {G_seq : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hQID : ∀ n, HasQIDSpectralPair τ (F_seq n) (γ_seq n) (G_seq n))
    (hassum : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ totalVariationReal (G_seq n)) ∨
      ∃ G_pos G_neg : ℕ → ℝ → ℝ, (∀ n, IsMonotoneBVDecomp (G_seq n) (G_pos n) (G_neg n)) ∧
        Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ limAtTop (G_neg n)))
    (hF : IsCdf F) (hw : WeaklyConvergesBV F_seq F) : IsQuasiInfinitelyDivisibleCdf F := by
  have hbdd := isBoundedUnder_totalVariationReal_of_disj_assum hQID hassum hF hw
  obtain ⟨_, _, hFG, -⟩ :=
    exists_hasQIDSpectralPair_of_weaklyConvergesBV_of_totalVariation_bdd hQID hbdd le_rfl hF hw
  exact hFG.isQuasiInfinitelyDivisibleCdf

/-- If a relatively compact sequence `F_seq` of quasi-infinitely divisible distribution functions
with Zolotarev spectral pairs `(γ_seq n, G_seq n)` at `τ` admits monotone decompositions
`G_seq n = G_pos n - G_neg n` in `IsRightContBVZeroAtBot` with bounded negative limits
`limAtTop (G_neg n)`, and satisfies `γ_seq → γ`, `G_seq` converging basically to `G`, and
`limAtTop (G_seq n) → limAtTop G`, then `(γ, G)` is the Zolotarev spectral pair of a cumulative
distribution function `F` to which `F_seq` converges weakly. -/
theorem exists_hasQIDSpectralPair_and_weaklyConvergesBV_of_isRelativelyCompact_of_neg_bdd
    {τ : ℝ} {F_seq : ℕ → ℝ → ℝ} {γ_seq : ℕ → ℝ} {G_seq G_pos G_neg : ℕ → ℝ → ℝ}
    {γ : ℝ} {G : ℝ → ℝ}
    (hQID : ∀ n, HasQIDSpectralPair τ (F_seq n) (γ_seq n) (G_seq n))
    (hdecomp : ∀ n, IsMonotoneBVDecomp (G_seq n) (G_pos n) (G_neg n))
    (hbdd_neg : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ limAtTop (G_neg n)))
    (hcomp : IsRelativelyCompactCdfSeq F_seq)
    (hγ : Filter.Tendsto γ_seq Filter.atTop (nhds γ)) (hbasic : ConvergesBasically G_seq G)
    (hlim : Filter.Tendsto (fun n ↦ limAtTop (G_seq n)) Filter.atTop (nhds (limAtTop G))) :
    ∃ F : ℝ → ℝ, HasQIDSpectralPair τ F γ G ∧ WeaklyConvergesBV F_seq F :=
  exists_hasQIDSpectralPair_and_weaklyConvergesBV_of_isRelativelyCompact hQID
    (isBoundedUnder_totalVariationReal_of_neg_bdd_of_limAtTop_bdd
      hdecomp hbdd_neg hlim.isBoundedUnder_le)
    hcomp hγ hbasic

/-- If `F_seq` has Zolotarev spectral pairs `(γ_seq n, G_seq n)` at `τ` admitting monotone
decompositions `G_seq n = G_pos n - G_neg n` in `IsRightContBVZeroAtBot` with bounded negative
limits `limAtTop (G_neg n)`, `F` has Zolotarev spectral pair `(γ, G)` at `τ`, `F_seq` is
relatively compact, `γ_seq → γ`, `G_seq` converges basically to `G`, and
`limAtTop (G_seq n) → limAtTop G`, then `F_seq` converges weakly to `F`. -/
theorem weaklyConvergesBV_of_isRelativelyCompact_of_neg_bdd
    {τ : ℝ} {F_seq : ℕ → ℝ → ℝ} {γ_seq : ℕ → ℝ} {G_seq G_pos G_neg : ℕ → ℝ → ℝ}
    {F : ℝ → ℝ} {γ : ℝ} {G : ℝ → ℝ}
    (hQID : ∀ n, HasQIDSpectralPair τ (F_seq n) (γ_seq n) (G_seq n))
    (hdecomp : ∀ n, IsMonotoneBVDecomp (G_seq n) (G_pos n) (G_neg n))
    (hbdd_neg : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ limAtTop (G_neg n)))
    (hF : HasQIDSpectralPair τ F γ G) (hcomp : IsRelativelyCompactCdfSeq F_seq)
    (hγ : Filter.Tendsto γ_seq Filter.atTop (nhds γ)) (hbasic : ConvergesBasically G_seq G)
    (hlim : Filter.Tendsto (fun n ↦ limAtTop (G_seq n)) Filter.atTop (nhds (limAtTop G))) :
    WeaklyConvergesBV F_seq F := by
  obtain ⟨F', hF', hw⟩ :=
    exists_hasQIDSpectralPair_and_weaklyConvergesBV_of_isRelativelyCompact_of_neg_bdd
      hQID hdecomp hbdd_neg hcomp hγ hbasic hlim
  exact (eq_of_charFunCdf_eq hF'.isCdf hF.isCdf fun t ↦ by
    rw [hF'.charFunCdf_eq t, hF.charFunCdf_eq t]) ▸ hw

/-- Necessary and sufficient criterion for weak convergence `F_seq → F` of quasi-infinitely
divisible distribution functions under bounded negative spectral limits `limAtTop (G_neg n)`:
`F_seq` converges weakly to `F` if and only if `F_seq` is relatively compact, `γ_seq → γ`, `G_seq`
converges basically to `G`, and `limAtTop (G_seq n) → limAtTop G`. -/
theorem weaklyConvergesBV_iff_of_neg_bdd
    {τ : ℝ} {F_seq : ℕ → ℝ → ℝ} {γ_seq : ℕ → ℝ} {G_seq G_pos G_neg : ℕ → ℝ → ℝ}
    {F : ℝ → ℝ} {γ : ℝ} {G : ℝ → ℝ}
    (hQID : ∀ n, HasQIDSpectralPair τ (F_seq n) (γ_seq n) (G_seq n))
    (hdecomp : ∀ n, IsMonotoneBVDecomp (G_seq n) (G_pos n) (G_neg n))
    (hbdd_neg : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ limAtTop (G_neg n)))
    (hF : HasQIDSpectralPair τ F γ G) :
    WeaklyConvergesBV F_seq F ↔
      IsRelativelyCompactCdfSeq F_seq ∧ Filter.Tendsto γ_seq Filter.atTop (nhds γ) ∧
        ConvergesBasically G_seq G ∧
        Filter.Tendsto (fun n ↦ limAtTop (G_seq n)) Filter.atTop (nhds (limAtTop G)) :=
  ⟨fun hw ↦ ⟨hw.isRelativelyCompactCdfSeq (fun n ↦ (hQID n).isCdf) hF.isCdf,
    tendsto_spectral_of_weaklyConvergesBV hQID (Or.inr ⟨G_pos, G_neg, hdecomp, hbdd_neg⟩) hF hw⟩,
   fun ⟨hcomp, hγ, hbasic, hlim⟩ ↦ weaklyConvergesBV_of_isRelativelyCompact_of_neg_bdd
    hQID hdecomp hbdd_neg hF hcomp hγ hbasic hlim⟩

end CorollariesAndCriteria

/-! ### Non-stationary non-infinitely-divisible QID convergence witness -/

section NonVacuityWitness

private lemma bv_monotone_limAtTop_measureReal_Iic (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsRightContBVZeroAtBot (fun x ↦ μ.real (Set.Iic x)) ∧ Monotone (fun x ↦ μ.real (Set.Iic x)) ∧
      limAtTop (fun x ↦ μ.real (Set.Iic x)) = μ.real Set.univ := by
  have hmono : Monotone (fun x ↦ μ.real (Set.Iic x)) :=
    fun _ _ hxy ↦ measureReal_mono (Set.Iic_subset_Iic.mpr hxy) (measure_ne_top μ _)
  have hbv : IsRightContBVZeroAtBot (fun x ↦ μ.real (Set.Iic x)) := by
    by_cases hμ : μ Set.univ = 0
    · exact (funext fun _ ↦ by simp [Measure.measure_univ_eq_zero.mp hμ] :
        (fun x ↦ μ.real (Set.Iic x)) = 0) ▸ .zero
    · let ρ : Measure ℝ := (μ Set.univ)⁻¹ • μ
      have : IsProbabilityMeasure ρ :=
        ⟨by simp [ρ, ENNReal.inv_mul_cancel hμ (measure_ne_top μ _)]⟩
      have hne : (μ Set.univ).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hμ, measure_ne_top μ _⟩
      have heq : (fun x ↦ μ.real (Set.Iic x)) = fun x ↦ μ.real Set.univ * cdf ρ x :=
        funext fun x ↦ by
          simp [ρ, cdf_eq_real, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_inv,
            ← mul_assoc, mul_inv_cancel₀ hne]
      exact heq ▸ (isRightContBVZeroAtBot_of_isCdf (isCdf_cdf ρ)).const_mul (μ.real Set.univ)
  have htend : Tendsto (fun x ↦ μ.real (Set.Iic x)) atTop (nhds (μ.real Set.univ)) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ Set.univ)).comp (tendsto_measure_Iic_atTop μ)
  exact ⟨hbv, hmono, (limAtTop_def _).trans htend.limUnder_eq⟩

private lemma abs_bernoulliAtomWeight_le_geom {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 7 / 20) (k : ℕ) :
    |bernoulliAtomWeight a k| ≤ (7 / 13 : ℝ) ^ (k + 1) := by
  set r : ℝ := a / (1 - a); have h1a : 0 < 1 - a := by linarith
  have hr0 : 0 ≤ r := div_nonneg ha0.le h1a.le
  have hr_le : r ≤ 7 / 13 := (div_le_iff₀ h1a).mpr (by linarith)
  have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  rw [bernoulliAtomWeight_def, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (div_nonneg (pow_nonneg hr0 _) (by positivity)), abs_of_nonneg (by positivity)]
  exact ((mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith)))
    |>.trans (div_le_self (pow_nonneg hr0 _) hk1)).trans (pow_le_pow_left₀ hr0 hr_le (k + 1))

private lemma exists_monotoneBVDecomp_bernoulliSpectralG_le {a : ℝ} (ha0 : 0 < a)
    (ha1 : a ≤ 7 / 20) :
    ∃ G_pos G_neg : ℝ → ℝ, IsMonotoneBVDecomp (bernoulliSpectralG a) G_pos G_neg ∧
      limAtTop G_neg ≤ ∑' k : ℕ, (7 / 13 : ℝ) ^ (k + 1) := by
  have hgeom : Summable (fun k : ℕ ↦ (7 / 13 : ℝ) ^ (k + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
  let wp : ℕ → ℝ := fun k ↦ max (bernoulliAtomWeight a k) 0
  let wn : ℕ → ℝ := fun k ↦ max (-bernoulliAtomWeight a k) 0
  have hwp_le (k : ℕ) : wp k ≤ (7 / 13 : ℝ) ^ (k + 1) :=
    max_le ((le_abs_self _).trans (abs_bernoulliAtomWeight_le_geom ha0 ha1 k)) (by positivity)
  have hwn_le (k : ℕ) : wn k ≤ (7 / 13 : ℝ) ^ (k + 1) :=
    max_le ((neg_le_abs _).trans (abs_bernoulliAtomWeight_le_geom ha0 ha1 k)) (by positivity)
  have hwp_sum : Summable wp := Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _) hwp_le hgeom
  have hwn_sum : Summable wn := Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _) hwn_le hgeom
  let μp : Measure ℝ := Measure.sum fun k : ℕ ↦ ENNReal.ofReal (wp k) • Measure.dirac (k + 1 : ℝ)
  let μn : Measure ℝ := Measure.sum fun k : ℕ ↦ ENNReal.ofReal (wn k) • Measure.dirac (k + 1 : ℝ)
  have hfin (w : ℕ → ℝ) (hnn : ∀ k, 0 ≤ w k) (hsum : Summable w) :
      IsFiniteMeasure (Measure.sum fun k : ℕ ↦
        ENNReal.ofReal (w k) • Measure.dirac (k + 1 : ℝ)) := by
    refine ⟨?_⟩; rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum]; exact ENNReal.ofReal_lt_top
  let _ := hfin wp (fun _ ↦ le_max_right _ _) hwp_sum
  let _ := hfin wn (fun _ ↦ le_max_right _ _) hwn_sum
  obtain ⟨hbv_p, hmono_p, -⟩ := bv_monotone_limAtTop_measureReal_Iic μp
  obtain ⟨hbv_n, hmono_n, hlim_n⟩ := bv_monotone_limAtTop_measureReal_Iic μn
  refine ⟨fun x ↦ μp.real (Set.Iic x), fun x ↦ μn.real (Set.Iic x),
    (isMonotoneBVDecomp_def _ _ _).mpr ⟨hbv_p, hmono_p, hbv_n, hmono_n,
      fun x ↦ bernoulliSpectralG_def a x⟩, ?_⟩
  rw [hlim_n, measureReal_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ le_max_right _ _) hwn_sum,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ le_max_right _ _)]
  exact hwn_sum.tsum_le_tsum hwn_le hgeom

/-- Joint non-vacuity witness on non-stationary Bernoulli distributions outside the infinitely
divisible class: for `a_seq n = 1 / 4 + 1 / (10 * (n + 1))` and `a_lim = 1 / 4`, the sequence
`F_seq n = bernoulliCdf (a_seq n)` and limit `F = bernoulliCdf a_lim` are pairwise distinct from
`F`, strictly quasi-infinitely divisible (`¬ IsInfinitelyDivisibleCdf`, with nonzero negative
Hahn–Jordan spectral variation), converge weakly `F_seq → F` with uniformly bounded spectral total
variation, converging shifts `bernoulliDrift (a_seq n) → bernoulliDrift a_lim`, basic spectral
convergence `bernoulliSpectralG (a_seq n) ⇒ bernoulliSpectralG a_lim`, and convergence of `+∞`
limits `limAtTop (bernoulliSpectralG (a_seq n)) → limAtTop (bernoulliSpectralG a_lim)`. -/
theorem exists_nonstationary_nonID_qid_convergent_seq :
    let a_seq : ℕ → ℝ := fun n ↦ (1 / 4 : ℝ) + 1 / (10 * ((n : ℝ) + 1))
    let a_lim : ℝ := 1 / 4
    let F_seq : ℕ → ℝ → ℝ := fun n ↦ bernoulliCdf (a_seq n)
    let F : ℝ → ℝ := bernoulliCdf a_lim
    (∀ n, F_seq n ≠ F) ∧ (∀ n, ¬ IsInfinitelyDivisibleCdf (F_seq n)) ∧
      ¬ IsInfinitelyDivisibleCdf F ∧
      (∀ n, hahnJordanNeg (bernoulliSpectralG (a_seq n)) ≠ 0) ∧
      hahnJordanNeg (bernoulliSpectralG a_lim) ≠ 0 ∧
      (∀ n, HasQIDSpectralPair 1 (F_seq n) (bernoulliDrift (a_seq n))
        (bernoulliSpectralG (a_seq n))) ∧
      HasQIDSpectralPair 1 F (bernoulliDrift a_lim) (bernoulliSpectralG a_lim) ∧
      WeaklyConvergesBV F_seq F ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun n ↦ totalVariationReal (bernoulliSpectralG (a_seq n))) ∧
      Filter.Tendsto (fun n ↦ bernoulliDrift (a_seq n)) Filter.atTop
        (nhds (bernoulliDrift a_lim)) ∧
      ConvergesBasically (fun n ↦ bernoulliSpectralG (a_seq n)) (bernoulliSpectralG a_lim) ∧
      Filter.Tendsto (fun n ↦ limAtTop (bernoulliSpectralG (a_seq n))) Filter.atTop
        (nhds (limAtTop (bernoulliSpectralG a_lim))) := by
  intro a_seq a_lim F_seq F
  have ha_pos (n : ℕ) : 0 < a_seq n := by dsimp [a_seq]; positivity
  have ha_le (n : ℕ) : a_seq n ≤ 7 / 20 := by
    dsimp [a_seq]; linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10)
      (show (10 : ℝ) ≤ 10 * ((n : ℝ) + 1) by linarith [Nat.cast_nonneg (α := ℝ) n])]
  have ha_mem (n : ℕ) : a_seq n ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨ha_pos n, (ha_le n).trans_lt (by norm_num)⟩
  have halim_mem : a_lim ∈ Set.Ioo (0 : ℝ) (1 / 2) := by dsimp [a_lim]; norm_num
  have hQID_n (n : ℕ) := hasQIDSpectralPair_bernoulliCdf (ha_mem n)
  have hQID_lim := hasQIDSpectralPair_bernoulliCdf halim_mem
  have ha_tendsto : Tendsto a_seq atTop (nhds a_lim) := by
    simpa [a_seq, a_lim, one_div, mul_inv_rev, mul_comm] using
      (tendsto_const_nhds (x := (1 / 4 : ℝ))).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 10 : ℝ))
  have hw : WeaklyConvergesBV F_seq F :=
    weaklyConvergesBV_of_tendsto_on_dense (fun n ↦ (hQID_n n).isCdf) hQID_lim.isCdf dense_univ
      fun x _ ↦ by
        simp only [F_seq, F, bernoulliCdf_def]
        exact ((tendsto_const_nhds.sub ha_tendsto).mul_const (stepCdf 0 x)).add
          (ha_tendsto.mul_const (stepCdf 1 x))
  choose G_pos G_neg hdecomp hG_neg_le using fun n : ℕ ↦
    exists_monotoneBVDecomp_bernoulliSpectralG_le (ha_pos n) (ha_le n)
  set C_neg : ℝ := ∑' k : ℕ, (7 / 13 : ℝ) ^ (k + 1)
  have hbdd_tv := (exists_hasQIDSpectralPair_of_weaklyConvergesBV_of_neg_bdd hQID_n hdecomp
    (isBoundedUnder_of ⟨C_neg, hG_neg_le⟩)
    (limsup_le_of_le (isCoboundedUnder_of_nonneg fun n ↦
      limAtTop_nonneg_of_monotone (hdecomp n).bv_neg (hdecomp n).monotone_neg)
      (Eventually.of_forall hG_neg_le))
    hQID_lim.isCdf hw).1
  obtain ⟨hdrift, hbasic, hlim⟩ :=
    tendsto_spectral_of_weaklyConvergesBV hQID_n (Or.inl hbdd_tv) hQID_lim hw
  have hne (n : ℕ) : F_seq n ≠ F := fun hEq ↦ by
    have h0 := congr_fun hEq 0
    simp only [F_seq, F, bernoulliCdf_def, stepCdf_of_le le_rfl,
      stepCdf_of_lt (zero_lt_one : (0 : ℝ) < 1), mul_one, mul_zero, add_zero] at h0
    dsimp [a_seq, a_lim] at h0; linarith [show (0 : ℝ) < 1 / (10 * ((n : ℝ) + 1)) by positivity]
  exact ⟨hne,
    fun n ↦ not_isInfinitelyDivisibleCdf_bernoulliCdf
      ⟨ha_pos n, (ha_mem n).2.trans (by norm_num)⟩,
    not_isInfinitelyDivisibleCdf_bernoulliCdf ⟨halim_mem.1, halim_mem.2.trans (by norm_num)⟩,
    fun n ↦ hahnJordanNeg_bernoulliSpectralG_ne_zero (ha_mem n),
    hahnJordanNeg_bernoulliSpectralG_ne_zero halim_mem,
    hQID_n, hQID_lim, hw, hbdd_tv, hdrift, hbasic, hlim⟩

end NonVacuityWitness

end Papers.arxiv_2204_13667
