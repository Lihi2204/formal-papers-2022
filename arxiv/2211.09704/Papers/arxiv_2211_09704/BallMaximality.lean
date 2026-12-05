module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyeong Min Kim, "Regions exhibiting
   stationary values of average cross section", arXiv:2211.09704 (v1),
   https://arxiv.org/abs/2211.09704. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09704.CrossSection
import PaperLib.MeasureTheory.Integral.BathtubPrinciple
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Connected.PathConnected

/-!
# Centered-Ball Global Maximization and Dumbbell Non-Attainment for Nonzero Centroid

Formalization of Section 4.2 (Eqs. 4.7--4.13, Figs. 2--3) of `arXiv:2211.09704v1`
(*Regions exhibiting stationary values of average cross section* by Kyeong Min Kim) on
`EuclideanSpace ℝ (Fin n)`, `Metric.closedBall`, `MeasureTheory.volume`, and `Convex.centroid`:

* **Centered-ball global maximization & uniqueness (Eq. 4.7, Fig. 2)**:
  `setIntegral_outside_le_setIntegral_inside`, `avgCrossSection_le_avgCrossSection_closedBall`,
  `avgCrossSection_le_maxBallThickness`,
  `avgCrossSection_lt_avgCrossSection_closedBall_of_sdiff_pos`,
  `ae_eq_closedBall_of_avgCrossSection_eq`, `centroid_eq_zero_of_avgCrossSection_eq`, and
  `avgCrossSection_lt_of_centroid_ne_zero`.
* **2D dumbbell algebraic & Taylor formulas (Eqs. 4.8--4.13)**:
  `dumbbellThickness2D`, `dumbbell2D_constraints_and_thickness`, `abs_sqrt_one_sub_sub_taylor_le`,
  `dumbbellThickness2D_taylor_bound`, `dumbbellThickness2D_isBigO`, and
  `dumbbellThickness2D_gt_sub_eps`.
* **$n$-D dumbbell constructions, supremum, and non-attainment (Fig. 3)**:
  `twoBallDumbbell`, `exists_twoBallDumbbell_avgCrossSection_gt`, `boxNeck`, `thinNeckDumbbell`,
  `exists_thinNeckDumbbell_avgCrossSection_gt`, `sSup_avgCrossSection_eq_of_centroid_ne_zero`, and
  `sSup_avgCrossSection_pathConnected_eq_of_centroid_ne_zero`.

## Source correspondence

* `Regionsexhibitingstationaryvaluesofaveragecrosssection.tex`, Section 4.2, Eqs. (4.7)--(4.13),
  Fig. 2, and Fig. 3 (`arXiv:2211.09704v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_09704

open MeasureTheory Metric Set Filter
open scoped ENNReal RealInnerProductSpace Topology

local notation "EFin " n:arg => EuclideanSpace ℝ (Fin n)

/-! ### 1. Centered-ball global maximization and uniqueness (Eq. 4.7, Fig. 2) -/

private lemma nontrivial_eFin_bm {k : ℕ} (hk : 1 ≤ k) : Nontrivial (EFin k) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩; infer_instance

/-- Maximum average $m$-dimensional cross-sectional thickness
$V_m (V / V_n)^{m/n}$ attained by the centered ball of volume $V$ in $\mathbb{R}^n$. -/
def maxBallThickness (m n : ℕ) (V : ℝ) : ℝ :=
  EuclideanSpace.unitBallVolume m * (V / EuclideanSpace.unitBallVolume n) ^ ((m : ℝ) / (n : ℝ))

theorem maxBallThickness_def (m n : ℕ) (V : ℝ) :
    maxBallThickness m n V =
      EuclideanSpace.unitBallVolume m *
        (V / EuclideanSpace.unitBallVolume n) ^ ((m : ℝ) / (n : ℝ)) := by rfl

/-- Volume-to-radius formula $R = (V / V_n)^{1/n}$ for the centered ball of volume $V \ge 0$ in
$\mathbb{R}^n$ ($n \ge 1$). -/
theorem volume_real_closedBall_eq_of_radius {n : ℕ} (hn : 1 ≤ n) {V : ℝ} (hV : 0 ≤ V) :
    let R := (V / EuclideanSpace.unitBallVolume n) ^ (1 / (n : ℝ))
    0 ≤ R ∧ volume.real (closedBall (0 : EFin n) R) = V := by
  intro R
  have hVn := EuclideanSpace.unitBallVolume_pos n
  have hR : 0 ≤ R := Real.rpow_nonneg (div_nonneg hV hVn.le) _
  refine ⟨hR, ?_⟩
  rw [measureReal_def, EuclideanSpace.volume_closedBall_toReal_eq n hR]
  dsimp only [R]
  rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (div_nonneg hV hVn.le),
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one,
    mul_div_cancel₀ _ hVn.ne']

/-- Average cross-section of the centered closed ball of volume $V \ge 0$ equals
`maxBallThickness m n V`. -/
theorem avgCrossSection_closedBall_of_volume {m n : ℕ} (hmn : m ≤ n) {V : ℝ} (hV : 0 ≤ V) :
    let R := (V / EuclideanSpace.unitBallVolume n) ^ (1 / (n : ℝ))
    avgCrossSection m n hmn (closedBall (0 : EFin n) R) = maxBallThickness m n V := by
  intro R
  have hVn := EuclideanSpace.unitBallVolume_pos n
  have hR : 0 ≤ R := Real.rpow_nonneg (div_nonneg hV hVn.le) _
  rw [avgCrossSection_closedBall hmn hR, maxBallThickness_def]
  congr 1; dsimp only [R]
  rw [← Real.rpow_natCast _ m, ← Real.rpow_mul (div_nonneg hV hVn.le), one_div_mul_eq_div]

private lemma radialPrefactor_pos {m n : ℕ} (hm : 1 ≤ m) :
    0 < (m : ℝ) * EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1) :=
  div_pos (mul_pos (Nat.cast_pos.mpr hm) (EuclideanSpace.unitBallVolume_pos m))
    (TauCeti.roundSphereVolume_pos (n - 1))

private lemma norm_rpow_neg_codim_le_on_outside {m n : ℕ} (hmn : m ≤ n) {R : ℝ} (hR : 0 < R)
    {x : EFin n} (hx : x ∉ closedBall (0 : EFin n) R \ {(0 : EFin n)}) :
    ‖x‖ ^ (-((n : ℝ) - (m : ℝ))) ≤ R ^ (-((n : ℝ) - (m : ℝ))) := by
  by_cases hx0 : x = 0
  · subst hx0; rw [norm_zero]
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp
    · rw [Real.zero_rpow (by linarith [Nat.cast_lt (α := ℝ).mpr hlt])]
      exact Real.rpow_nonneg hR.le _
  · have hxR : R < ‖x‖ := not_le.mp (mem_closedBall_zero_iff.not.mp fun hb ↦ hx ⟨hb, hx0⟩)
    exact Real.rpow_le_rpow_of_nonpos hR hxR.le (by linarith [Nat.cast_le (α := ℝ).mpr hmn])

private lemma norm_rpow_neg_codim_ge_on_inside_ne {m n : ℕ} (hmn : m ≤ n)
    {R : ℝ} {x : EFin n} (hxB : x ∈ closedBall (0 : EFin n) R) (hx0 : x ≠ 0) :
    R ^ (-((n : ℝ) - (m : ℝ))) ≤ ‖x‖ ^ (-((n : ℝ) - (m : ℝ))) :=
  Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hx0) (mem_closedBall_zero_iff.mp hxB)
    (by linarith [Nat.cast_le (α := ℝ).mpr hmn])

private lemma closedBall_sdiff_zero_ae_eq {n : ℕ} (hn : 1 ≤ n) (R : ℝ) :
    closedBall (0 : EFin n) R \ {(0 : EFin n)} =ᵐ[volume] closedBall (0 : EFin n) R := by
  have := nontrivial_eFin_bm hn
  rw [ae_eq_set]
  refine ⟨by simp, measure_mono_null (fun x hx ↦ ?_) (measure_singleton (0 : EFin n))⟩
  by_contra hne; exact hx.2 ⟨hx.1, hne⟩

/-- **Equation (4.7) & Figure 2** (Inside/Outside volume-element comparison): for any bounded
measurable $\Omega \subseteq \mathbb{R}^n$ of the same volume as $\overline{B}(0, R)$ ($R > 0$,
$1 \le m \le n$), letting $\mathrm{Outside} = \Omega \setminus \overline{B}(0, R)$ and
$\mathrm{Inside} = \overline{B}(0, R) \setminus \Omega$,
$$\int_{\mathrm{Outside}} \frac{m V_m}{S_{n-1}} \|x\|^{-(n-m)} \, dx
  \le \frac{m V_m}{S_{n-1}} R^{-(n-m)} \mathrm{vol}(\mathrm{Outside})
  = \frac{m V_m}{S_{n-1}} R^{-(n-m)} \mathrm{vol}(\mathrm{Inside})
  \le \int_{\mathrm{Inside}} \frac{m V_m}{S_{n-1}} \|x\|^{-(n-m)} \, dx.$$ -/
theorem setIntegral_outside_le_setIntegral_inside {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {R : ℝ} (hR : 0 < R) {Ω : Set (EFin n)} (hΩ : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω)
    (hvol : volume.real Ω = volume.real (closedBall (0 : EFin n) R)) :
    let c := (m : ℝ) * EuclideanSpace.unitBallVolume m / TauCeti.roundSphereVolume (n - 1)
    let Outside := Ω \ closedBall (0 : EFin n) R
    let Inside := closedBall (0 : EFin n) R \ Ω
    (∫ x in Outside, c * ‖x‖ ^ (-((n : ℝ) - (m : ℝ)))) ≤
        c * R ^ (-((n : ℝ) - (m : ℝ))) * volume.real Outside ∧
      c * R ^ (-((n : ℝ) - (m : ℝ))) * volume.real Outside =
        c * R ^ (-((n : ℝ) - (m : ℝ))) * volume.real Inside ∧
      c * R ^ (-((n : ℝ) - (m : ℝ))) * volume.real Inside ≤
        ∫ x in Inside, c * ‖x‖ ^ (-((n : ℝ) - (m : ℝ))) := by
  intro c Outside Inside
  have hn : 1 ≤ n := hm.trans hmn
  have := nontrivial_eFin_bm hn
  have hc_pos := radialPrefactor_pos (n := n) hm
  have hOut_fin : volume Outside ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hbdd.measure_lt_top).ne
  have hIn_fin : volume Inside ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.sdiff_subset) (isCompact_closedBall 0 R).measure_lt_top).ne
  have hint_Ω := integrableOn_norm_rpow_neg_codim_of_isBounded hm hmn hbdd
  have hint_B := integrableOn_norm_rpow_neg_codim_of_isBounded hm hmn
    (isBounded_closedBall (x := (0 : EFin n)) (r := R))
  have h1 : (∫ x in Outside, c * ‖x‖ ^ (-((n : ℝ) - (m : ℝ)))) ≤
      c * R ^ (-((n : ℝ) - (m : ℝ))) * volume.real Outside := by
    refine (setIntegral_mono_on ((hint_Ω.mono_set Set.sdiff_subset).const_mul c)
      (integrableOn_const hOut_fin) (hΩ.diff measurableSet_closedBall) fun x hx ↦
      mul_le_mul_of_nonneg_left
        (norm_rpow_neg_codim_le_on_outside hmn hR fun h ↦ hx.2 h.1) hc_pos.le).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h2 : c * R ^ (-((n : ℝ) - (m : ℝ))) * volume.real Outside =
      c * R ^ (-((n : ℝ) - (m : ℝ))) * volume.real Inside := by
    rw [measureReal_sdiff_eq_of_measureReal_eq hΩ measurableSet_closedBall hbdd.measure_lt_top.ne
      (isCompact_closedBall 0 R).measure_lt_top.ne hvol.symm]
  have h3 : c * R ^ (-((n : ℝ) - (m : ℝ))) * volume.real Inside ≤
      ∫ x in Inside, c * ‖x‖ ^ (-((n : ℝ) - (m : ℝ))) := by
    have hne0 : ∀ᵐ x : EFin n ∂volume, x ≠ 0 := by rw [ae_iff]; simp [measure_singleton]
    have hge : ∀ᵐ x ∂volume, x ∈ Inside →
        c * R ^ (-((n : ℝ) - (m : ℝ))) ≤ c * ‖x‖ ^ (-((n : ℝ) - (m : ℝ))) := by
      filter_upwards [hne0] with x hx0 hxIn
      exact mul_le_mul_of_nonneg_left (norm_rpow_neg_codim_ge_on_inside_ne hmn hxIn.1 hx0)
        hc_pos.le
    rw [show c * R ^ (-((n : ℝ) - (m : ℝ))) * volume.real Inside =
        ∫ _ in Inside, c * R ^ (-((n : ℝ) - (m : ℝ))) by rw [setIntegral_const, smul_eq_mul,
          mul_comm]]
    exact setIntegral_mono_on_ae (integrableOn_const hIn_fin)
      ((hint_B.mono_set Set.sdiff_subset).const_mul c) (measurableSet_closedBall.diff hΩ) hge
  exact ⟨h1, h2, h3⟩

/-- **Global Centered-Ball Maximization (Eq. 4.7, Fig. 2)**: any bounded measurable region
$\Omega \subseteq \mathbb{R}^n$ of the same volume as $\overline{B}(0, R)$ ($R > 0$, $1 \le m \le
n$)
satisfies $T(m, n)(\Omega) \le T(m, n)(\overline{B}(0, R))$. -/
theorem avgCrossSection_le_avgCrossSection_closedBall {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {R : ℝ} (hR : 0 < R) {Ω : Set (EFin n)} (hΩ : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω)
    (hvol : volume.real Ω = volume.real (closedBall (0 : EFin n) R)) :
    avgCrossSection m n hmn Ω ≤ avgCrossSection m n hmn (closedBall (0 : EFin n) R) := by
  have hn : 1 ≤ n := hm.trans hmn
  rw [avgCrossSection_eq_radialKernelThickness_of_isBounded hm hmn hΩ hbdd,
    avgCrossSection_eq_radialKernelThickness_of_isBounded hm hmn measurableSet_closedBall
      isBounded_closedBall,
    radialKernelThickness_def, radialKernelThickness_def]
  refine mul_le_mul_of_nonneg_left ?_ (radialPrefactor_pos hm).le
  set B₀ : Set (EFin n) := closedBall (0 : EFin n) R \ {(0 : EFin n)}
  have hB₀_ae := closedBall_sdiff_zero_ae_eq hn R
  have hB₀_meas : MeasurableSet B₀ := measurableSet_closedBall.diff (measurableSet_singleton 0)
  have hB₀_bdd : Bornology.IsBounded B₀ := isBounded_closedBall.subset Set.sdiff_subset
  rw [← setIntegral_congr_set hB₀_ae]
  exact setIntegral_rearrangement_le_of_measureReal_eq (t_bar := R ^ (-((n : ℝ) - (m : ℝ))))
    hB₀_meas hΩ hB₀_bdd.measure_lt_top.ne hbdd.measure_lt_top.ne
    (integrableOn_norm_rpow_neg_codim_of_isBounded hm hmn hB₀_bdd)
    (integrableOn_norm_rpow_neg_codim_of_isBounded hm hmn hbdd)
    (by rw [measureReal_congr hB₀_ae, hvol])
    (fun _ hx ↦ norm_rpow_neg_codim_le_on_outside hmn hR hx.2)
    (fun _ hx ↦ norm_rpow_neg_codim_ge_on_inside_ne hmn hx.1.1 hx.1.2)

/-- Volume-parametrized global upper bound $T(m, n)(\Omega) \le V_m (V / V_n)^{m/n}$ for any bounded
measurable set $\Omega \subseteq \mathbb{R}^n$ of volume $V > 0$ ($1 \le m \le n$). -/
theorem avgCrossSection_le_maxBallThickness {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {V : ℝ} (hV : 0 < V) {Ω : Set (EFin n)} (hΩ : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω)
    (hvol : volume.real Ω = V) :
    avgCrossSection m n hmn Ω ≤ maxBallThickness m n V := by
  have hn : 1 ≤ n := hm.trans hmn
  set R := (V / EuclideanSpace.unitBallVolume n) ^ (1 / (n : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hV (EuclideanSpace.unitBallVolume_pos n)) _
  calc avgCrossSection m n hmn Ω
      ≤ avgCrossSection m n hmn (closedBall (0 : EFin n) R) :=
        avgCrossSection_le_avgCrossSection_closedBall hm hmn hR_pos hΩ hbdd
          (hvol.trans (volume_real_closedBall_eq_of_radius hn hV.le).2.symm)
    _ = maxBallThickness m n V := avgCrossSection_closedBall_of_volume hmn hV.le

private lemma exists_inner_ball_subset_sdiff_pos {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    {Ω : Set (EFin n)} (hΩ : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω)
    (hvol : volume.real Ω = volume.real (closedBall (0 : EFin n) R))
    (hpos : 0 < volume.real (Ω \ closedBall (0 : EFin n) R)) :
    ∃ k : ℕ, 0 < volume.real {x : EFin n | x ∈ (closedBall (0 : EFin n) R \ {(0 : EFin n)}) \ Ω ∧
      ‖x‖ ≤ R * (1 - 1 / ((k : ℝ) + 2))} := by
  have := nontrivial_eFin_bm hn
  set B₀ : Set (EFin n) := closedBall (0 : EFin n) R \ {(0 : EFin n)}
  have hB₀_ae := closedBall_sdiff_zero_ae_eq hn R
  have hIn_pos : 0 < volume.real (B₀ \ Ω) := by
    have heq := measureReal_sdiff_eq_of_measureReal_eq hΩ measurableSet_closedBall
      hbdd.measure_lt_top.ne (isCompact_closedBall 0 R).measure_lt_top.ne hvol.symm
    have hdiff_ae : B₀ \ Ω =ᵐ[volume] closedBall (0 : EFin n) R \ Ω := by
      rw [ae_eq_set]
      refine ⟨?_, measure_mono_null (fun x hx ↦ ?_) (measure_singleton (0 : EFin n))⟩
      · have hempty : (B₀ \ Ω) \ (closedBall (0 : EFin n) R \ Ω) = ∅ :=
          Set.eq_empty_of_forall_notMem fun x hx ↦ hx.2 ⟨hx.1.1.1, hx.1.2⟩
        rw [hempty, measure_empty]
      · by_contra hne; exact hx.2 ⟨⟨hx.1.1, hne⟩, hx.1.2⟩
    rw [measureReal_congr hdiff_ae, heq]; exact hpos
  have hball_pos : volume ((ball (0 : EFin n) R \ {(0 : EFin n)}) \ Ω) ≠ 0 := by
    have hsub : B₀ \ Ω ⊆ ((ball (0 : EFin n) R \ {(0 : EFin n)}) \ Ω) ∪ sphere (0 : EFin n) R :=
      fun x hx ↦ if hlt : ‖x‖ < R then Or.inl ⟨⟨mem_ball_zero_iff.mpr hlt, hx.1.2⟩, hx.2⟩ else
        Or.inr (mem_sphere_zero_iff_norm.mpr (le_antisymm (mem_closedBall_zero_iff.mp hx.1.1)
          (not_lt.mp hlt)))
    intro h0
    have hnull : volume (B₀ \ Ω) = 0 :=
      measure_mono_null hsub (measure_union_null h0 (Measure.addHaar_sphere volume 0 R))
    linarith [show volume.real (B₀ \ Ω) = 0 by rw [measureReal_def, hnull, ENNReal.toReal_zero]]
  have hcover : (ball (0 : EFin n) R \ {(0 : EFin n)}) \ Ω ⊆
      ⋃ k : ℕ, {x : EFin n | x ∈ B₀ \ Ω ∧ ‖x‖ ≤ R * (1 - 1 / ((k : ℝ) + 2))} := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr
      ((div_lt_one hR).mpr (mem_ball_zero_iff.mp hx.1.1)))
    refine Set.mem_iUnion.mpr ⟨k, ⟨⟨ball_subset_closedBall hx.1.1, hx.1.2⟩, hx.2⟩, ?_⟩
    have hle : ‖x‖ / R ≤ 1 - 1 / ((k : ℝ) + 2) := by
      have : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) := by gcongr; linarith
      linarith
    rw [mul_comm R]; exact (div_le_iff₀ hR).mp hle
  have hex : ∃ k : ℕ,
      volume {x : EFin n | x ∈ B₀ \ Ω ∧ ‖x‖ ≤ R * (1 - 1 / ((k : ℝ) + 2))} ≠ 0 := by
    by_contra h_all; push Not at h_all
    exact hball_pos (measure_mono_null hcover (measure_iUnion_null_iff.mpr h_all))
  obtain ⟨k, hk_ne⟩ := hex
  exact ⟨k, ENNReal.toReal_pos hk_ne (lt_of_le_of_lt (measure_mono
    (s := {x : EFin n | x ∈ B₀ \ Ω ∧ ‖x‖ ≤ R * (1 - 1 / ((k : ℝ) + 2))}) fun _ hx ↦ hx.1.1.1)
    (isCompact_closedBall 0 R).measure_lt_top).ne⟩

/-- **Strict Improvement Under Deformation (Eq. 4.7, Fig. 2)**: if $1 \le m < n$, $R > 0$,
$\mathrm{vol}(\Omega) = \mathrm{vol}(\overline{B}(0, R))$, and
$\mathrm{vol}(\Omega \setminus \overline{B}(0, R)) > 0$, then
$T(m, n)(\Omega) < T(m, n)(\overline{B}(0, R))$. -/
theorem avgCrossSection_lt_avgCrossSection_closedBall_of_sdiff_pos {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m < n) {R : ℝ} (hR : 0 < R) {Ω : Set (EFin n)} (hΩ : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω)
    (hvol : volume.real Ω = volume.real (closedBall (0 : EFin n) R))
    (hpos : 0 < volume.real (Ω \ closedBall (0 : EFin n) R)) :
    avgCrossSection m n hmn.le Ω < avgCrossSection m n hmn.le (closedBall (0 : EFin n) R) := by
  have hn : 1 ≤ n := hm.trans hmn.le
  rw [avgCrossSection_eq_radialKernelThickness_of_isBounded hm hmn.le hΩ hbdd,
    avgCrossSection_eq_radialKernelThickness_of_isBounded hm hmn.le measurableSet_closedBall
      isBounded_closedBall,
    radialKernelThickness_def, radialKernelThickness_def]
  refine mul_lt_mul_of_pos_left ?_ (radialPrefactor_pos hm)
  set B₀ : Set (EFin n) := closedBall (0 : EFin n) R \ {(0 : EFin n)}
  have hB₀_ae := closedBall_sdiff_zero_ae_eq hn R
  have hB₀_meas : MeasurableSet B₀ := measurableSet_closedBall.diff (measurableSet_singleton 0)
  have hB₀_bdd : Bornology.IsBounded B₀ := isBounded_closedBall.subset Set.sdiff_subset
  rw [← setIntegral_congr_set hB₀_ae]
  obtain ⟨k, hAk_pos⟩ := exists_inner_ball_subset_sdiff_pos hn hR hΩ hbdd hvol hpos
  set r_k : ℝ := R * (1 - 1 / ((k : ℝ) + 2))
  set A_k : Set (EFin n) := {x | x ∈ B₀ \ Ω ∧ ‖x‖ ≤ r_k}
  have hrk_pos : 0 < r_k := mul_pos hR (by
    have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := by gcongr; linarith
    linarith)
  have hrk_lt : r_k < R := mul_lt_of_lt_one_right hR
    (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity])
  have hAk_meas : MeasurableSet A_k :=
    (hB₀_meas.diff hΩ).inter (measurableSet_le continuous_norm.measurable measurable_const)
  have hcodim_neg : -((n : ℝ) - (m : ℝ)) < 0 := by linarith [Nat.cast_lt (α := ℝ).mpr hmn]
  exact setIntegral_rearrangement_lt_of_subset_general hB₀_meas hΩ hAk_meas
    hB₀_bdd.measure_lt_top.ne hbdd.measure_lt_top.ne
    (integrableOn_norm_rpow_neg_codim_of_isBounded hm hmn.le hB₀_bdd)
    (integrableOn_norm_rpow_neg_codim_of_isBounded hm hmn.le hbdd)
    (by rw [measureReal_congr hB₀_ae, hvol]) (fun _ hx ↦ hx.1) hAk_pos
    (Real.rpow_lt_rpow_of_neg hrk_pos hrk_lt hcodim_neg)
    (fun _ hx ↦ norm_rpow_neg_codim_le_on_outside hmn.le hR hx.2)
    (fun _ hx ↦ norm_rpow_neg_codim_ge_on_inside_ne hmn.le hx.1.1 hx.1.2)
    (fun _ hx ↦ Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hx.1.1.2) hx.2 hcodim_neg.le)

/-- **A.e. Ball Uniqueness of the Global Maximizer (Fig. 2)**: if $1 \le m < n$, $R > 0$,
$\Omega \subseteq \mathbb{R}^n$ is bounded measurable with
$\mathrm{vol}(\Omega) = \mathrm{vol}(\overline{B}(0, R))$, and
$T(m, n)(\Omega) =
  T(m, n)(\overline{B}(0, R))$, then $\Omega =^{\mathrm{ae}} \overline{B}(0, R)$. -/
theorem ae_eq_closedBall_of_avgCrossSection_eq {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {R : ℝ} (hR : 0 < R) {Ω : Set (EFin n)} (hΩ : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω)
    (hvol : volume.real Ω = volume.real (closedBall (0 : EFin n) R))
    (heq : avgCrossSection m n hmn.le Ω = avgCrossSection m n hmn.le (closedBall (0 : EFin n) R)) :
    Ω =ᵐ[volume] closedBall (0 : EFin n) R := by
  have hOut_fin : volume (Ω \ closedBall (0 : EFin n) R) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hbdd.measure_lt_top).ne
  have hIn_fin : volume (closedBall (0 : EFin n) R \ Ω) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.sdiff_subset) (isCompact_closedBall 0 R).measure_lt_top).ne
  have hOut_zero : volume.real (Ω \ closedBall (0 : EFin n) R) = 0 := by
    by_contra hne
    exact (avgCrossSection_lt_avgCrossSection_closedBall_of_sdiff_pos hm hmn hR hΩ hbdd hvol
      (lt_of_le_of_ne measureReal_nonneg (Ne.symm hne))).ne heq
  have hIn_zero : volume.real (closedBall (0 : EFin n) R \ Ω) = 0 := by
    rw [measureReal_sdiff_eq_of_measureReal_eq hΩ measurableSet_closedBall hbdd.measure_lt_top.ne
      (isCompact_closedBall 0 R).measure_lt_top.ne hvol.symm]; exact hOut_zero
  rw [ae_eq_set]
  exact ⟨(measureReal_eq_zero_iff hOut_fin).mp hOut_zero,
    (measureReal_eq_zero_iff hIn_fin).mp hIn_zero⟩

/-- **Zero-Centroid Necessity for Global Maximization**: if $1 \le m < n$, $R > 0$,
$\Omega \subseteq \mathbb{R}^n$ is bounded measurable with
$\mathrm{vol}(\Omega) = \mathrm{vol}(\overline{B}(0, R))$, and
$T(m, n)(\Omega) = T(m, n)(\overline{B}(0, R))$, then $\mathrm{centroid}(\Omega) = 0$. -/
theorem centroid_eq_zero_of_avgCrossSection_eq {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {R : ℝ} (hR : 0 < R) {Ω : Set (EFin n)} (hΩ : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω)
    (hvol : volume.real Ω = volume.real (closedBall (0 : EFin n) R))
    (heq : avgCrossSection m n hmn.le Ω = avgCrossSection m n hmn.le (closedBall (0 : EFin n) R)) :
    Convex.centroid Ω = 0 := by
  have hae := ae_eq_closedBall_of_avgCrossSection_eq hm hmn hR hΩ hbdd hvol heq
  have hmom_eq : regionMoment Ω = regionMoment (closedBall (0 : EFin n) R) := by
    rw [regionMoment_def, regionMoment_def]; exact setIntegral_congr_set hae
  have hB_inv : Convex.IsGroupInvariantSet (⊤ : Subgroup (EFin n ≃ₗᵢ[ℝ] EFin n))
      (closedBall (0 : EFin n) R) := by
    rw [Convex.isGroupInvariantSet_iff_mem_iff]; intro g _ x; simp [g.norm_map]
  rw [centroid_eq_inv_volume_smul_regionMoment, hvol, hmom_eq,
    ← centroid_eq_inv_volume_smul_regionMoment,
    hB_inv.centroid_eq_zero_of_hasNoNonzeroFixedPoint Convex.hasNoNonzeroFixedPoint_top]

/-- **Strict Suboptimality for Nonzero Centroid**: for $1 \le m < n$ and any bounded measurable
region $\Omega \subseteq \mathbb{R}^n$ with $\mathrm{vol}(\Omega) = V > 0$ and
$\mathrm{centroid}(\Omega) \ne 0$,
$$T(m, n)(\Omega) < V_m \left(\frac{V}{V_n}\right)^{m/n}.$$ -/
theorem avgCrossSection_lt_of_centroid_ne_zero {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {V : ℝ} (hV : 0 < V) {Ω : Set (EFin n)} (hΩ : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω)
    (hvol : volume.real Ω = V) (hcent : Convex.centroid Ω ≠ 0) :
    avgCrossSection m n hmn.le Ω < maxBallThickness m n V := by
  have hn : 1 ≤ n := hm.trans hmn.le
  set R := (V / EuclideanSpace.unitBallVolume n) ^ (1 / (n : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hV (EuclideanSpace.unitBallVolume_pos n)) _
  refine lt_of_le_of_ne (avgCrossSection_le_maxBallThickness hm hmn.le hV hΩ hbdd hvol)
    fun heq ↦ hcent ?_
  rw [← avgCrossSection_closedBall_of_volume hmn.le hV.le] at heq
  exact centroid_eq_zero_of_avgCrossSection_eq hm hmn hR_pos hΩ hbdd
    (hvol.trans (volume_real_closedBall_eq_of_radius hn hV.le).2.symm) heq

/-! ### 2. 2D Dumbbell Algebraic and Taylor Formulas (Eqs. 4.8--4.13) -/

/-- Exact 2D dumbbell thickness formula (Eqs. 4.10--4.11):
$T(\gamma) = 2 \sqrt{\frac{A}{\pi}(1 - \gamma)} + \frac{A}{\pi G} \gamma^2$. -/
def dumbbellThickness2D (A G γ : ℝ) : ℝ :=
  2 * Real.sqrt ((A / Real.pi) * (1 - γ)) + (A / (Real.pi * G)) * γ ^ 2

theorem dumbbellThickness2D_def (A G γ : ℝ) :
    dumbbellThickness2D A G γ =
      2 * Real.sqrt ((A / Real.pi) * (1 - γ)) + (A / (Real.pi * G)) * γ ^ 2 := by rfl

/-- **Equations (4.8)--(4.11)**: exact 2D two-disk constraint identities and algebraic reduction of
$2\sqrt{A_1/\pi} + A_2/(\pi x_2)$ to `dumbbellThickness2D A G γ`. -/
theorem dumbbell2D_constraints_and_thickness {A G γ : ℝ} (hA : 0 < A) (hG : 0 < G)
    (hγ0 : 0 < γ) :
    let A₂ := γ * A; let A₁ := A - A₂; let x₂ := A * G / A₂
    A = A₁ + A₂ ∧ G = A₂ * x₂ / A ∧
      2 * Real.sqrt (A₁ / Real.pi) + A₂ / (Real.pi * x₂) = dumbbellThickness2D A G γ := by
  intro A₂ A₁ x₂
  have hA₂_pos : 0 < A₂ := mul_pos hγ0 hA
  refine ⟨by ring, ?_, ?_⟩
  · dsimp only [A₂, x₂]; field_simp [hA.ne', hA₂_pos.ne']
  · rw [dumbbellThickness2D_def]
    rw [show A₁ / Real.pi = (A / Real.pi) * (1 - γ) by dsimp only [A₁, A₂]; ring,
      show A₂ / (Real.pi * x₂) = (A / (Real.pi * G)) * γ ^ 2 by
        dsimp only [A₂, x₂]; field_simp [hA.ne', hG.ne', hγ0.ne', Real.pi_ne_zero]]

/-- Algebraic square-root cubic remainder bound
$\left|\sqrt{1 - \gamma} - \left(1 - \frac{\gamma}{2} - \frac{\gamma^2}{8}\right)\right|
  \le \frac{1}{2} |\gamma|^3$ for $|\gamma| \le \frac{1}{2}$. -/
theorem abs_sqrt_one_sub_sub_taylor_le {γ : ℝ} (hγ : |γ| ≤ 1 / 2) :
    |Real.sqrt (1 - γ) - (1 - γ / 2 - γ ^ 2 / 8)| ≤ (1 / 2) * |γ| ^ 3 := by
  obtain ⟨hγ_lo, hγ_hi⟩ := abs_le.mp hγ
  have h1γ : 0 ≤ 1 - γ := by linarith
  set s := Real.sqrt (1 - γ); set p := 1 - γ / 2 - γ ^ 2 / 8
  have hp_pos : 1 / 2 ≤ p := by dsimp only [p]; nlinarith [sq_nonneg γ]
  have hsp_pos : 0 < s + p :=
    lt_of_lt_of_le (by positivity) (add_le_add (Real.sqrt_nonneg _) hp_pos)
  have hsq_diff : s ^ 2 - p ^ 2 = -(γ ^ 3 * (8 + γ)) / 64 := by
    dsimp only [s, p]; rw [Real.sq_sqrt h1γ]; ring
  have hdiff_eq : s - p = -(γ ^ 3 * (8 + γ)) / (64 * (s + p)) := by
    have hmul : (s - p) * (s + p) = s ^ 2 - p ^ 2 := by ring
    rw [hsq_diff] at hmul; field_simp [hsp_pos.ne']; linarith
  rw [hdiff_eq, abs_div, abs_neg, abs_mul, abs_pow, abs_of_pos (show 0 < 8 + γ by linarith),
    abs_of_pos (show 0 < 64 * (s + p) by positivity)]
  calc |γ| ^ 3 * (8 + γ) / (64 * (s + p))
      ≤ (|γ| ^ 3 * (17 / 2)) / 32 := div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (abs_nonneg γ) 3)) (by positivity)
          (by linarith [Real.sqrt_nonneg (1 - γ)])
    _ ≤ (1 / 2) * |γ| ^ 3 := by
        rw [show |γ| ^ 3 * (17 / 2) / 32 = (17 / 64) * |γ| ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (abs_nonneg γ) 3)

/-- **Equation (4.12) (Explicit Cubic Taylor Error Bound)**: for $A > 0$, $G > 0$, and
$|\gamma| \le \frac{1}{2}$,
$$\left|T(\gamma) - \left(2\sqrt{\frac{A}{\pi}} - \sqrt{\frac{A}{\pi}}\gamma
  + \left(\frac{A}{\pi G} - \frac{1}{4}\sqrt{\frac{A}{\pi}}\right)\gamma^2\right)\right|
  \le \sqrt{\frac{A}{\pi}} |\gamma|^3.$$ -/
theorem dumbbellThickness2D_taylor_bound {A G γ : ℝ} (hA : 0 < A) (hγ : |γ| ≤ 1 / 2) :
    |dumbbellThickness2D A G γ - (2 * Real.sqrt (A / Real.pi) - Real.sqrt (A / Real.pi) * γ +
        (A / (Real.pi * G) - (1 / 4) * Real.sqrt (A / Real.pi)) * γ ^ 2)| ≤
      Real.sqrt (A / Real.pi) * |γ| ^ 3 := by
  rw [dumbbellThickness2D_def, Real.sqrt_mul (div_pos hA Real.pi_pos).le]
  rw [show 2 * (Real.sqrt (A / Real.pi) * Real.sqrt (1 - γ)) + (A / (Real.pi * G)) * γ ^ 2 -
      (2 * Real.sqrt (A / Real.pi) - Real.sqrt (A / Real.pi) * γ +
        (A / (Real.pi * G) - (1 / 4) * Real.sqrt (A / Real.pi)) * γ ^ 2) =
      2 * Real.sqrt (A / Real.pi) * (Real.sqrt (1 - γ) - (1 - γ / 2 - γ ^ 2 / 8)) by ring,
    abs_mul, abs_of_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg _))]
  calc 2 * Real.sqrt (A / Real.pi) * |Real.sqrt (1 - γ) - (1 - γ / 2 - γ ^ 2 / 8)|
      ≤ 2 * Real.sqrt (A / Real.pi) * ((1 / 2) * |γ| ^ 3) :=
        mul_le_mul_of_nonneg_left (abs_sqrt_one_sub_sub_taylor_le hγ) (by positivity)
    _ = Real.sqrt (A / Real.pi) * |γ| ^ 3 := by ring

/-- **Equation (4.12) (`Asymptotics.IsBigO` Form)**: as $\gamma \to 0$,
$T(\gamma) = 2\sqrt{A/\pi} - \sqrt{A/\pi}\,\gamma + (A/(\pi G) - \frac{1}{4}\sqrt{A/\pi})\gamma^2
+ \mathcal{O}(\gamma^3)$. -/
theorem dumbbellThickness2D_isBigO {A G : ℝ} (hA : 0 < A) :
    (fun γ : ℝ ↦ dumbbellThickness2D A G γ -
      (2 * Real.sqrt (A / Real.pi) - Real.sqrt (A / Real.pi) * γ +
        (A / (Real.pi * G) - (1 / 4) * Real.sqrt (A / Real.pi)) * γ ^ 2)) =O[𝓝 0]
      (fun γ : ℝ ↦ γ ^ 3) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨Real.sqrt (A / Real.pi), ?_⟩
  rw [Metric.eventually_nhds_iff]; refine ⟨1 / 2, by norm_num, fun γ hγ ↦ ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs] at hγ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  exact dumbbellThickness2D_taylor_bound hA hγ.le

/-- **Equation (4.13) (Explicit 2D $\gamma$-Threshold)**: for any $A > 0$, $G > 0$, and
$\varepsilon > 0$, choosing $0 < \gamma < \min\!\left(1, \frac{1}{2}\sqrt{\frac{\pi}{A}}
\varepsilon\right)$ yields $2\sqrt{A/\pi} - \varepsilon < T(\gamma)$. -/
theorem dumbbellThickness2D_gt_sub_eps {A G ε γ : ℝ} (hA : 0 < A) (hG : 0 < G)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hγε : γ < (1 / 2) * Real.sqrt (Real.pi / A) * ε) :
    2 * Real.sqrt (A / Real.pi) - ε < dumbbellThickness2D A G γ := by
  have hpi := Real.pi_pos
  have hprod : Real.sqrt (A / Real.pi) * Real.sqrt (Real.pi / A) = 1 := by
    rw [← Real.sqrt_mul (div_pos hA hpi).le,
      show (A / Real.pi) * (Real.pi / A) = 1 by field_simp [hA.ne', hpi.ne'], Real.sqrt_one]
  have hlin_lt : 2 * Real.sqrt (A / Real.pi) * γ < ε := by
    calc 2 * Real.sqrt (A / Real.pi) * γ
        < 2 * Real.sqrt (A / Real.pi) * ((1 / 2) * Real.sqrt (Real.pi / A) * ε) :=
          mul_lt_mul_of_pos_left hγε (by positivity)
      _ = (Real.sqrt (A / Real.pi) * Real.sqrt (Real.pi / A)) * ε := by ring
      _ = ε := by rw [hprod, one_mul]
  have hsqrt_le : 1 - γ ≤ Real.sqrt (1 - γ) := by
    have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1.le
    calc 1 - γ = Real.sqrt (1 - γ) * Real.sqrt (1 - γ) := (Real.mul_self_sqrt h1γ).symm
      _ ≤ 1 * Real.sqrt (1 - γ) :=
          mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).mpr ⟨zero_le_one, by linarith⟩)
            (Real.sqrt_nonneg _)
      _ = Real.sqrt (1 - γ) := one_mul _
  rw [dumbbellThickness2D_def, Real.sqrt_mul (div_pos hA hpi).le]
  have hquad_pos : 0 < (A / (Real.pi * G)) * γ ^ 2 :=
    mul_pos (div_pos hA (mul_pos hpi hG)) (sq_pos_of_pos hγ0)
  have h1 : 2 * Real.sqrt (A / Real.pi) - 2 * Real.sqrt (A / Real.pi) * γ ≤
      2 * (Real.sqrt (A / Real.pi) * Real.sqrt (1 - γ)) := by
    calc 2 * Real.sqrt (A / Real.pi) - 2 * Real.sqrt (A / Real.pi) * γ
        = 2 * Real.sqrt (A / Real.pi) * (1 - γ) := by ring
      _ ≤ 2 * Real.sqrt (A / Real.pi) * Real.sqrt (1 - γ) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = 2 * (Real.sqrt (A / Real.pi) * Real.sqrt (1 - γ)) := by ring
  linarith [hlin_lt, hquad_pos, h1]

/-! ### 3. Higher-Dimensional Dumbbell Constructions, Supremum, and Non-Attainment (Fig. 3) -/

/-- Disconnected two-ball dumbbell $\overline{B}(0, r_1) \cup \overline{B}(c_2, r_2)$ in
$\mathbb{R}^n$ (Fig. 3 without neck). -/
def twoBallDumbbell {n : ℕ} (r₁ r₂ : ℝ) (c₂ : EFin n) : Set (EFin n) :=
  closedBall (0 : EFin n) r₁ ∪ closedBall c₂ r₂

theorem twoBallDumbbell_def {n : ℕ} (r₁ r₂ : ℝ) (c₂ : EFin n) :
    twoBallDumbbell r₁ r₂ c₂ = closedBall (0 : EFin n) r₁ ∪ closedBall c₂ r₂ := by rfl

/-- Axisymmetric rectangular neck connecting $a \cdot b_0$ to $c \cdot b_0$ with transverse
half-width $\delta$ in an orthonormal basis $b$ of $\mathbb{R}^n$. -/
def boxNeck {n : ℕ} [NeZero n] (b : OrthonormalBasis (Fin n) ℝ (EFin n)) (a c δ : ℝ) :
    Set (EFin n) :=
  {x : EFin n | b.repr x 0 ∈ Icc a c ∧ ∀ i : Fin n, i ≠ 0 → b.repr x i ∈ Icc (-δ) δ}

theorem boxNeck_def {n : ℕ} [NeZero n] (b : OrthonormalBasis (Fin n) ℝ (EFin n)) (a c δ : ℝ) :
    boxNeck b a c δ =
      {x : EFin n | b.repr x 0 ∈ Icc a c ∧ ∀ i : Fin n, i ≠ 0 → b.repr x i ∈ Icc (-δ) δ} := by
  rfl

/-- Path-connected compact thin-neck dumbbell $\overline{B}(0, r_1) \cup \mathrm{boxNeck}\;b\;r_1\;
(x_2 - r_2)\;\delta \cup \overline{B}(x_2 b_0, r_2)$ in $\mathbb{R}^n$ (Fig. 3). -/
def thinNeckDumbbell {n : ℕ} [NeZero n] (b : OrthonormalBasis (Fin n) ℝ (EFin n))
    (r₁ r₂ δ x₂ : ℝ) : Set (EFin n) :=
  closedBall (0 : EFin n) r₁ ∪ boxNeck b r₁ (x₂ - r₂) δ ∪ closedBall (x₂ • b 0) r₂

theorem thinNeckDumbbell_def {n : ℕ} [NeZero n] (b : OrthonormalBasis (Fin n) ℝ (EFin n))
    (r₁ r₂ δ x₂ : ℝ) :
    thinNeckDumbbell b r₁ r₂ δ x₂ =
      closedBall (0 : EFin n) r₁ ∪ boxNeck b r₁ (x₂ - r₂) δ ∪ closedBall (x₂ • b 0) r₂ := by rfl

private lemma volume_real_closedBall_at {n : ℕ} (c : EFin n) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall c r) = EuclideanSpace.unitBallVolume n * r ^ n := by
  rw [measureReal_def, Measure.addHaar_closedBall_center volume c r,
    EuclideanSpace.volume_closedBall_toReal_eq n hr]

private lemma regionMoment_closedBall {n : ℕ} (hn : 1 ≤ n) (c : EFin n) {r : ℝ} (hr : 0 ≤ r) :
    regionMoment (closedBall c r) = (EuclideanSpace.unitBallVolume n * r ^ n) • c := by
  have := nontrivial_eFin_bm hn
  rw [regionMoment_def, ← integral_indicator measurableSet_closedBall]
  have hshift : (∫ x : EFin n, (closedBall c r).indicator (fun y : EFin n ↦ y) x) =
      ∫ y : EFin n, (closedBall (0 : EFin n) r).indicator (fun z : EFin n ↦ c + z) y := by
    rw [← integral_add_left_eq_self (fun x : EFin n ↦
      (closedBall c r).indicator (fun y : EFin n ↦ y) x) c]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
    have hmem : c + y ∈ closedBall c r ↔ y ∈ closedBall (0 : EFin n) r := by
      simp [mem_closedBall, dist_eq_norm]
    by_cases hy : y ∈ closedBall (0 : EFin n) r
    · rw [indicator_of_mem (hmem.mpr hy), indicator_of_mem hy]
    · rw [indicator_of_notMem (hy ∘ hmem.mp), indicator_of_notMem hy]
  have hint_id : IntegrableOn (fun x : EFin n ↦ x) (closedBall (0 : EFin n) r) volume :=
    continuous_id.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)
  rw [hshift, integral_indicator measurableSet_closedBall,
    integral_add (integrableOn_const (isCompact_closedBall 0 r).measure_lt_top.ne) hint_id,
    setIntegral_const, volume_real_closedBall_at 0 hr]
  have hzero_mom : (∫ y : EFin n in closedBall (0 : EFin n) r, y) = 0 := by
    let T : EFin n ≃ₗᵢ[ℝ] EFin n :=
      { toLinearEquiv :=
          { toFun := Neg.neg, invFun := Neg.neg,
            map_add' := neg_add, map_smul' := fun c x ↦ (smul_neg c x).symm,
            left_inv := neg_neg, right_inv := neg_neg },
        norm_map' := norm_neg }
    have hT : T '' closedBall (0 : EFin n) r = closedBall (0 : EFin n) r := by
      ext x; simp [T]
    have hfix := Convex.setIntegral_image_linearIsometryEquiv T (closedBall (0 : EFin n) r)
    rw [hT] at hfix
    change _ = -(∫ y : EFin n in closedBall (0 : EFin n) r, y) at hfix
    have h2 : (2 : ℝ) • ∫ y : EFin n in closedBall (0 : EFin n) r, y = 0 := by
      rw [two_smul]
      conv_lhs => rhs; rw [hfix]
      exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [hzero_mom, add_zero]

private lemma exists_small_gamma_ballThickness (m n : ℕ)
    (V : ℝ) {ε : ℝ} (hε : 0 < ε) (B : ℝ) (hB : 0 < B) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 / 2 ∧ γ < B ∧
      maxBallThickness m n V - ε <
        EuclideanSpace.unitBallVolume m *
          ((1 - γ) * V / EuclideanSpace.unitBallVolume n) ^ ((m : ℝ) / (n : ℝ)) := by
  set M := maxBallThickness m n V
  have hcont_t : Continuous (fun t : ℝ ↦ EuclideanSpace.unitBallVolume m *
      ((1 - t) * V / EuclideanSpace.unitBallVolume n) ^ ((m : ℝ) / (n : ℝ))) :=
    continuous_const.mul ((((continuous_const.sub continuous_id).mul continuous_const).div_const
      _).rpow_const fun _ ↦ Or.inr (by positivity))
  have hev_eps : ∀ᶠ t in 𝓝 (0 : ℝ), M - ε < EuclideanSpace.unitBallVolume m *
      ((1 - t) * V / EuclideanSpace.unitBallVolume n) ^ ((m : ℝ) / (n : ℝ)) :=
    hcont_t.continuousAt.eventually (lt_mem_nhds (by
      simp only [sub_zero, one_mul, ← maxBallThickness_def, M]; linarith))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hev_eps
  set γ := min (min (1 / 4) (δ₀ / 2)) (B / 2)
  have hγ_pos : 0 < γ := by positivity
  have hγ_half : γ < 1 / 2 := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have hγ_B : γ < B := (min_le_right _ _).trans_lt (half_lt_self hB)
  have hγ_δ₀ : dist γ 0 < δ₀ := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hγ_pos]
    exact (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₀_pos))
  exact ⟨γ, hγ_pos, hγ_half, hγ_B, hδ₀ hγ_δ₀⟩

private lemma avgCrossSection_mono_closedBall {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {r : ℝ}
    {Ω : Set (EFin n)} (hΩ : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω)
    (hsub : closedBall (0 : EFin n) r ⊆ Ω) :
    avgCrossSection m n hmn (closedBall (0 : EFin n) r) ≤ avgCrossSection m n hmn Ω := by
  rw [avgCrossSection_eq_radialKernelThickness_of_isBounded hm hmn measurableSet_closedBall
      isBounded_closedBall,
    avgCrossSection_eq_radialKernelThickness_of_isBounded hm hmn hΩ hbdd,
    radialKernelThickness_def, radialKernelThickness_def]
  refine mul_le_mul_of_nonneg_left ?_ (radialPrefactor_pos hm).le
  exact setIntegral_mono_set (integrableOn_norm_rpow_neg_codim_of_isBounded hm hmn hbdd)
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg x) _) hsub.eventuallySubset

/-- **$n$-D Disconnected Two-Ball Dumbbell Theorem (Fig. 3)**: for $1 \le m < n$, any volume
$V > 0$, any nonzero centroid $G \in \mathbb{R}^n \setminus \{0\}$, and any $\varepsilon > 0$,
there exist radii $r_1, r_2 > 0$ and center $c_2 \in \mathbb{R}^n$ such that
$\Omega = \overline{B}(0, r_1) \cup \overline{B}(c_2, r_2)$ is a disjoint compact union with
$\mathrm{vol}_n(\Omega) = V$, $\mathrm{centroid}(\Omega) = G$, and
$$V_m \left(\frac{V}{V_n}\right)^{m/n} - \varepsilon < T(m, n)(\Omega)
  < V_m \left(\frac{V}{V_n}\right)^{m/n}.$$ -/
theorem exists_twoBallDumbbell_avgCrossSection_gt {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {V : ℝ} (hV : 0 < V) {G : EFin n} (hG : G ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₁ r₂ : ℝ, ∃ c₂ : EFin n,
      0 < r₁ ∧ 0 < r₂ ∧
      Disjoint (closedBall (0 : EFin n) r₁) (closedBall c₂ r₂) ∧
      let Ω := twoBallDumbbell r₁ r₂ c₂
      IsCompact Ω ∧ volume.real Ω = V ∧ Convex.centroid Ω = G ∧
        maxBallThickness m n V - ε < avgCrossSection m n hmn.le Ω ∧
        avgCrossSection m n hmn.le Ω < maxBallThickness m n V := by
  have hn : 1 ≤ n := hm.trans hmn.le
  have hVn := EuclideanSpace.unitBallVolume_pos n
  set R := (V / EuclideanSpace.unitBallVolume n) ^ (1 / (n : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hV hVn) _
  have hG_norm : 0 < ‖G‖ := norm_pos_iff.mpr hG
  obtain ⟨γ, hγ_pos, hγ_half, hγ_sep, hγ_eps⟩ :=
    exists_small_gamma_ballThickness m n V hε (‖G‖ / (2 * R)) (by positivity)
  have hγ1 : γ < 1 := by linarith
  set r₁ := ((1 - γ) * V / EuclideanSpace.unitBallVolume n) ^ (1 / (n : ℝ))
  set r₂ := (γ * V / EuclideanSpace.unitBallVolume n) ^ (1 / (n : ℝ))
  set c₂ : EFin n := γ⁻¹ • G
  have hr₁_pos : 0 < r₁ := Real.rpow_pos_of_pos (div_pos (mul_pos (sub_pos.mpr hγ1) hV) hVn) _
  have hr₂_pos : 0 < r₂ := Real.rpow_pos_of_pos (div_pos (mul_pos hγ_pos hV) hVn) _
  have hr₁_le : r₁ ≤ R := Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left hV.le (by linarith)) hVn.le) (by positivity)
  have hr₂_le : r₂ ≤ R := Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left hV.le hγ1.le) hVn.le) (by positivity)
  have hdisj : Disjoint (closedBall (0 : EFin n) r₁) (closedBall c₂ r₂) := by
    apply Metric.closedBall_disjoint_closedBall
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ_pos.le), inv_mul_eq_div]
    have hlt : 2 * R < ‖G‖ / γ :=
      (lt_div_iff₀' hγ_pos).mpr ((lt_div_iff₀ (by positivity : 0 < 2 * R)).mp hγ_sep)
    linarith
  set Ω := twoBallDumbbell r₁ r₂ c₂
  have hΩ_comp : IsCompact Ω := (isCompact_closedBall 0 r₁).union (isCompact_closedBall c₂ r₂)
  have hvol₁ : volume.real (closedBall (0 : EFin n) r₁) = (1 - γ) * V :=
    (volume_real_closedBall_eq_of_radius hn (mul_nonneg (sub_pos.mpr hγ1).le hV.le)).2
  have hvol₂ : volume.real (closedBall c₂ r₂) = γ * V := by
    rw [measureReal_def, Measure.addHaar_closedBall_center volume c₂ r₂, ← measureReal_def]
    exact (volume_real_closedBall_eq_of_radius hn (mul_nonneg hγ_pos.le hV.le)).2
  have hΩ_vol : volume.real Ω = V := by
    change volume.real (twoBallDumbbell r₁ r₂ c₂) = V
    rw [twoBallDumbbell_def, measureReal_union hdisj measurableSet_closedBall
      (isCompact_closedBall 0 r₁).measure_lt_top.ne
      (isCompact_closedBall c₂ r₂).measure_lt_top.ne, hvol₁, hvol₂]; ring
  have hmom₁ : regionMoment (closedBall (0 : EFin n) r₁) = 0 := by
    rw [regionMoment_closedBall hn 0 hr₁_pos.le, smul_zero]
  have hmom₂ : regionMoment (closedBall c₂ r₂) = V • G := by
    rw [regionMoment_closedBall hn c₂ hr₂_pos.le]
    have hr₂_pow : EuclideanSpace.unitBallVolume n * r₂ ^ n = γ * V := by
      have := hvol₂; rwa [volume_real_closedBall_at c₂ hr₂_pos.le] at this
    rw [hr₂_pow, smul_smul, show γ * V * γ⁻¹ = V by field_simp [hγ_pos.ne']]
  have hint₁ : IntegrableOn (fun x : EFin n ↦ x) (closedBall (0 : EFin n) r₁) volume :=
    continuous_id.continuousOn.integrableOn_compact (isCompact_closedBall 0 r₁)
  have hint₂ : IntegrableOn (fun x : EFin n ↦ x) (closedBall c₂ r₂) volume :=
    continuous_id.continuousOn.integrableOn_compact (isCompact_closedBall c₂ r₂)
  have hΩ_cent : Convex.centroid Ω = G := by
    dsimp only [Ω]
    rw [centroid_eq_inv_volume_smul_regionMoment,
      show volume.real (twoBallDumbbell r₁ r₂ c₂) = V from hΩ_vol,
      regionMoment_def, twoBallDumbbell_def,
      setIntegral_union hdisj measurableSet_closedBall hint₁ hint₂,
      ← regionMoment_def, ← regionMoment_def, hmom₁, hmom₂, zero_add, smul_smul,
      inv_mul_cancel₀ hV.ne', one_smul]
  have hB₁_avg : avgCrossSection m n hmn.le (closedBall (0 : EFin n) r₁) =
      EuclideanSpace.unitBallVolume m * ((1 - γ) * V /
        EuclideanSpace.unitBallVolume n) ^ ((m : ℝ) / (n : ℝ)) :=
    avgCrossSection_closedBall_of_volume hmn.le (mul_nonneg (sub_pos.mpr hγ1).le hV.le)
  have hΩ_gt : maxBallThickness m n V - ε < avgCrossSection m n hmn.le Ω :=
    (hγ_eps.trans_eq hB₁_avg.symm).trans_le
      (avgCrossSection_mono_closedBall hm hmn.le hΩ_comp.measurableSet hΩ_comp.isBounded
        subset_union_left)
  have hΩ_lt : avgCrossSection m n hmn.le Ω < maxBallThickness m n V :=
    avgCrossSection_lt_of_centroid_ne_zero hm hmn hV hΩ_comp.measurableSet hΩ_comp.isBounded
      hΩ_vol (hΩ_cent ▸ hG)
  exact ⟨r₁, r₂, c₂, hr₁_pos, hr₂_pos, hdisj, hΩ_comp, hΩ_vol, hΩ_cent, hΩ_gt, hΩ_lt⟩

private lemma boxNeck_compact_and_convex {n : ℕ} [NeZero n]
    (b : OrthonormalBasis (Fin n) ℝ (EFin n)) {a c δ : ℝ} :
    IsCompact (boxNeck b a c δ) ∧ Convex ℝ (boxNeck b a c δ) := by
  let S : Set (Fin n → ℝ) := Set.univ.pi fun i : Fin n ↦ if i = 0 then Icc a c else Icc (-δ) δ
  have hS_comp : IsCompact S := isCompact_univ_pi fun i ↦ by split_ifs <;> exact isCompact_Icc
  have hS_conv : Convex ℝ S := convex_pi fun i _ ↦ by split_ifs <;> exact convex_Icc _ _
  let Φ : EFin n ≃L[ℝ] (Fin n → ℝ) :=
    b.repr.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin n) ℝ)
  have hpre : boxNeck b a c δ = Φ.symm '' S := by
    ext x; simp only [boxNeck_def, mem_ofPred_eq, S, mem_image, Set.mem_pi, mem_univ,
      forall_true_left]
    constructor
    · intro ⟨h0, hi⟩
      refine ⟨Φ x, fun i ↦ ?_, Φ.symm_apply_apply x⟩
      by_cases hi0 : i = 0
      · subst hi0; simpa [Φ] using h0
      · simpa [Φ, hi0] using hi i hi0
    · rintro ⟨y, hy, rfl⟩
      have hΦ : Φ (Φ.symm y) = y := Φ.apply_symm_apply y
      refine ⟨by simpa [Φ, hΦ] using hy 0, fun i hi0 ↦ by simpa [Φ, hi0, hΦ] using hy i⟩
  exact ⟨hpre ▸ hS_comp.image Φ.symm.continuous, hpre ▸ hS_conv.linear_image Φ.symm.toLinearMap⟩

private lemma boxNeck_volume_real {n : ℕ} [NeZero n] (b : OrthonormalBasis (Fin n) ℝ (EFin n))
    {a c δ : ℝ} (hac : a ≤ c) (hδ : 0 ≤ δ) :
    volume.real (boxNeck b a c δ) = (c - a) * (2 * δ) ^ (n - 1) := by
  let S : Set (Fin n → ℝ) := Set.univ.pi fun i : Fin n ↦ if i = 0 then Icc a c else Icc (-δ) δ
  let Ψ : EFin n ≃ᵐ (Fin n → ℝ) :=
    b.repr.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have hΨ_mp : MeasurePreserving Ψ volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin n)).comp
      b.repr.measurePreserving
  have hpre : boxNeck b a c δ = Ψ ⁻¹' S := by
    ext x; simp only [boxNeck_def, mem_preimage, S, Set.mem_pi, mem_univ, forall_true_left, Ψ]
    exact ⟨fun ⟨h0, hi⟩ i ↦ by by_cases hi0 : i = 0 <;> simp [*],
      fun h ↦ ⟨by simpa using h 0, fun i hi0 ↦ by simpa [hi0] using h i⟩⟩
  rw [measureReal_def, hpre, hΨ_mp.measure_preimage (MeasurableSet.univ_pi fun i ↦ by
    split_ifs <;> exact measurableSet_Icc).nullMeasurableSet,
    MeasureTheory.volume_pi_pi, ENNReal.toReal_prod]
  have h0_mem : (0 : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ 0
  rw [← Finset.mul_prod_erase Finset.univ _ h0_mem]
  have h0_vol : (volume (if (0 : Fin n) = 0 then Icc a c else Icc (-δ) δ)).toReal = c - a := by
    simp [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hac)]
  have hrest : ∀ i ∈ Finset.univ.erase (0 : Fin n),
      (volume (if i = 0 then Icc a c else Icc (-δ) δ)).toReal = 2 * δ := fun i hi ↦ by
    have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
    simp only [hi0, ↓reduceIte, Real.volume_Icc]
    rw [show δ - -δ = 2 * δ by ring, ENNReal.toReal_ofReal (by linarith)]
  rw [h0_vol, Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem h0_mem,
    Finset.card_fin]

private lemma regionMoment_boxNeck {n : ℕ} [NeZero n] (b : OrthonormalBasis (Fin n) ℝ (EFin n))
    {a c δ : ℝ} :
    regionMoment (boxNeck b a c δ) =
      (volume.real (boxNeck b a c δ) * ((a + c) / 2)) • b 0 := by
  have hcomp : IsCompact (boxNeck b a c δ) := (boxNeck_compact_and_convex b).1
  let w : EFin n := (a + c) • b 0
  have hcoord : ∀ x : EFin n, ∀ i : Fin n,
      b.repr (w - x) i = (if i = 0 then a + c else 0) - b.repr x i := fun x i ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply, inner_sub_right, inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal i 0]
    split_ifs <;> ring
  have hinv_mem : ∀ x : EFin n, w - x ∈ boxNeck b a c δ ↔ x ∈ boxNeck b a c δ := fun x ↦ by
    simp only [boxNeck_def, mem_ofPred_eq, hcoord, ↓reduceIte, mem_Icc]
    constructor
    · rintro ⟨h0, hi⟩
      refine ⟨⟨by linarith [h0.2], by linarith [h0.1]⟩, fun i hi0 ↦ ?_⟩
      have hxi := hi i hi0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0, zero_sub] at hxi
      exact ⟨by linarith [hxi.2], by linarith [hxi.1]⟩
    · rintro ⟨h0, hi⟩
      refine ⟨⟨by linarith [h0.2], by linarith [h0.1]⟩, fun i hi0 ↦ ?_⟩
      have hxi := hi i hi0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0, zero_sub]
      exact ⟨by linarith [hxi.2], by linarith [hxi.1]⟩
  have hsym : ∫ x in boxNeck b a c δ, (w - x) = ∫ x in boxNeck b a c δ, x := by
    rw [← integral_indicator hcomp.measurableSet, ← integral_indicator hcomp.measurableSet]
    rw [← integral_add_left_eq_self (fun y ↦ (boxNeck b a c δ).indicator (fun z ↦ z) y) w]
    rw [← integral_neg_eq_self (fun y ↦ (boxNeck b a c δ).indicator (fun z ↦ z) (w + y)) volume]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
    rw [← sub_eq_add_neg w y]
    by_cases hy : y ∈ boxNeck b a c δ
    · rw [indicator_of_mem ((hinv_mem y).mpr hy), indicator_of_mem hy]
    · rw [indicator_of_notMem (hy ∘ (hinv_mem y).mp), indicator_of_notMem hy]
  have hint_w : IntegrableOn (fun _ : EFin n ↦ w) (boxNeck b a c δ) volume :=
    integrableOn_const hcomp.measure_lt_top.ne
  have hint_id : IntegrableOn (fun x : EFin n ↦ x) (boxNeck b a c δ) volume :=
    continuous_id.continuousOn.integrableOn_compact hcomp
  have h2 : (2 : ℝ) • regionMoment (boxNeck b a c δ) = volume.real (boxNeck b a c δ) • w := by
    rw [two_smul, regionMoment_def]
    have h3 := congrArg (· + ∫ x in boxNeck b a c δ, x) hsym
    rw [integral_sub hint_w hint_id, setIntegral_const, sub_add_cancel] at h3
    exact h3.symm
  have hmul := congrArg ((1 / 2 : ℝ) • ·) h2
  rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, smul_smul] at hmul
  rw [hmul]; dsimp only [w]; rw [smul_smul]; congr 1; ring

private lemma closedBall_inter_boxNeck_ae_disjoint {n : ℕ} [NeZero n] (hn : 1 ≤ n)
    (b : OrthonormalBasis (Fin n) ℝ (EFin n)) {r₁ r₂ δ x₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hsep : r₁ + r₂ < x₂) :
    AEDisjoint volume (closedBall (0 : EFin n) r₁) (boxNeck b r₁ (x₂ - r₂) δ) ∧
      AEDisjoint volume (boxNeck b r₁ (x₂ - r₂) δ) (closedBall (x₂ • b 0) r₂) ∧
      Disjoint (closedBall (0 : EFin n) r₁) (closedBall (x₂ • b 0) r₂) := by
  have hb0_norm : ‖b 0‖ = 1 := b.orthonormal.1 0
  have hdisj12 : Disjoint (closedBall (0 : EFin n) r₁) (closedBall (x₂ • b 0) r₂) := by
    apply Metric.closedBall_disjoint_closedBall
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (by linarith), hb0_norm, mul_one]; exact hsep
  have hsub1 : closedBall (0 : EFin n) r₁ ∩ boxNeck b r₁ (x₂ - r₂) δ ⊆ {r₁ • b 0} := by
    intro x ⟨hxB, hxN⟩
    have hx_norm : ‖x‖ ≤ r₁ := mem_closedBall_zero_iff.mp hxB
    have hx_in : r₁ ≤ ⟪b 0, x⟫ := by simpa [b.repr_apply_apply] using hxN.1.1
    have hcs : ⟪b 0, x⟫ ≤ r₁ := (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (by rw [hb0_norm, one_mul]; exact hx_norm))
    have hsq : ‖x - r₁ • b 0‖ ^ 2 ≤ 0 := by
      calc ‖x - r₁ • b 0‖ ^ 2
          = ‖x‖ ^ 2 - 2 * r₁ * ⟪b 0, x⟫ + r₁ ^ 2 := by
              rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hb0_norm, mul_one, sq_abs,
                real_inner_smul_right, real_inner_comm]; ring
        _ ≤ r₁ ^ 2 - 2 * r₁ * r₁ + r₁ ^ 2 := by
              nlinarith [sq_le_sq' (by linarith [norm_nonneg x]) hx_norm]
        _ = 0 := by ring
    exact mem_singleton_iff.mpr (sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))))
  have hsub2 : boxNeck b r₁ (x₂ - r₂) δ ∩ closedBall (x₂ • b 0) r₂ ⊆ {(x₂ - r₂) • b 0} := by
    intro x ⟨hxN, hxB⟩
    have hx_norm : ‖x₂ • b 0 - x‖ ≤ r₂ := by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hxB; exact hxB
    have hx_in : r₂ ≤ ⟪b 0, x₂ • b 0 - x⟫ := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hb0_norm, one_pow, mul_one]
      have hxN2 : b.repr x 0 ≤ x₂ - r₂ := hxN.1.2
      rw [b.repr_apply_apply] at hxN2; linarith
    have hsq : ‖(x₂ • b 0 - x) - r₂ • b 0‖ ^ 2 ≤ 0 := by
      calc ‖(x₂ • b 0 - x) - r₂ • b 0‖ ^ 2
          = ‖x₂ • b 0 - x‖ ^ 2 - 2 * r₂ * ⟪b 0, x₂ • b 0 - x⟫ + r₂ ^ 2 := by
              rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hb0_norm, mul_one, sq_abs,
                real_inner_smul_right, real_inner_comm]; ring
        _ ≤ r₂ ^ 2 - 2 * r₂ * r₂ + r₂ ^ 2 := by
              nlinarith [sq_le_sq' (by linarith [norm_nonneg (x₂ • b 0 - x)]) hx_norm]
        _ = 0 := by ring
    have hx_eq : x₂ • b 0 - x = r₂ • b 0 := sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
    have hx_eq' := sub_eq_iff_eq_add.mp hx_eq
    exact mem_singleton_iff.mpr (by rw [sub_smul, hx_eq', add_sub_cancel_left])
  have := nontrivial_eFin_bm hn
  exact ⟨measure_mono_null hsub1 (measure_singleton _),
    measure_mono_null hsub2 (measure_singleton _), hdisj12⟩

/-- **$n$-D Path-Connected Compact Thin-Neck Dumbbell Theorem (Fig. 3)**: for $1 \le m < n$, any
volume $V > 0$, any nonzero centroid $G \in \mathbb{R}^n \setminus \{0\}$, and any $\varepsilon >
0$,
there exists a compact, path-connected thin-neck dumbbell $\Omega \subseteq \mathbb{R}^n$ with
$\mathrm{vol}_n(\Omega) = V$, $\mathrm{centroid}(\Omega) = G$, and
$$V_m \left(\frac{V}{V_n}\right)^{m/n} - \varepsilon < T(m, n)(\Omega)
  < V_m \left(\frac{V}{V_n}\right)^{m/n}.$$ -/
theorem exists_thinNeckDumbbell_avgCrossSection_gt {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {V : ℝ} (hV : 0 < V) {G : EFin n} (hG : G ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ Ω : Set (EFin n), IsCompact Ω ∧ IsPathConnected Ω ∧
      volume.real Ω = V ∧ Convex.centroid Ω = G ∧
      maxBallThickness m n V - ε < avgCrossSection m n hmn.le Ω ∧
      avgCrossSection m n hmn.le Ω < maxBallThickness m n V := by
  have hn : 1 ≤ n := hm.trans hmn.le
  have : NeZero n := ⟨by omega⟩
  have hVn := EuclideanSpace.unitBallVolume_pos n
  set R := (V / EuclideanSpace.unitBallVolume n) ^ (1 / (n : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hV hVn) _
  have hG_norm : 0 < ‖G‖ := norm_pos_iff.mpr hG
  obtain ⟨γ, hγ_pos, hγ_half, hγ_sep, hγ_eps⟩ :=
    exists_small_gamma_ballThickness m n V hε (‖G‖ / (2 * R)) (by positivity)
  have hγ1 : γ < 1 := by linarith
  set r₁ := ((1 - γ) * V / EuclideanSpace.unitBallVolume n) ^ (1 / (n : ℝ))
  set r₂ := ((γ / 2) * V / EuclideanSpace.unitBallVolume n) ^ (1 / (n : ℝ))
  set x₂ : ℝ := (4 * ‖G‖) / (3 * γ) - (r₁ - r₂) / 3
  have hr₁_pos : 0 < r₁ := Real.rpow_pos_of_pos (div_pos (mul_pos (sub_pos.mpr hγ1) hV) hVn) _
  have hr₂_pos : 0 < r₂ := Real.rpow_pos_of_pos (div_pos (mul_pos (half_pos hγ_pos) hV) hVn) _
  have hr₁_le : r₁ ≤ R := Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left hV.le (by linarith)) hVn.le) (by positivity)
  have hr₂_le : r₂ ≤ R := Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left hV.le (by linarith)) hVn.le) (by positivity)
  have hsep : r₁ + r₂ < x₂ := by
    have hgt : 2 * R < ‖G‖ / γ :=
      (lt_div_iff₀' hγ_pos).mpr ((lt_div_iff₀ (by positivity : 0 < 2 * R)).mp hγ_sep)
    have hcalc : x₂ - (r₁ + r₂) = (4 / 3) * (‖G‖ / γ) - (4 * r₁ + 2 * r₂) / 3 := by
      dsimp only [x₂]; ring
    linarith
  have hneck_len : 0 < x₂ - r₂ - r₁ := by linarith
  have hn_sub_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set δ : ℝ := (1 / 2) * ((γ / 2) * V / (x₂ - r₂ - r₁)) ^ (1 / ((n - 1 : ℕ) : ℝ))
  have hδ_pos : 0 < δ := by positivity
  let u : EFin n := ‖G‖⁻¹ • G
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hG_norm.le), inv_mul_cancel₀ hG_norm.ne']
  have hu_orth : Orthonormal ℝ (({(0 : Fin n)} : Set (Fin n)).domRestrict fun _ ↦ u) := by
    rw [orthonormal_iff_ite]; intro i j
    have hij : i = j := Subtype.ext (i.2.trans j.2.symm); simp [hij, hu_norm]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin n)) hu_orth
  have hb0 : b 0 = u := by simpa using hb (0 : Fin n) (Set.mem_singleton (0 : Fin n))
  set B₁ := closedBall (0 : EFin n) r₁
  set N := boxNeck b r₁ (x₂ - r₂) δ
  set B₂ := closedBall (x₂ • b 0) r₂
  set Ω := thinNeckDumbbell b r₁ r₂ δ x₂
  have hN_cc := boxNeck_compact_and_convex b (a := r₁) (c := x₂ - r₂) (δ := δ)
  have hΩ_comp : IsCompact Ω :=
    ((isCompact_closedBall 0 r₁).union hN_cc.1).union (isCompact_closedBall (x₂ • b 0) r₂)
  have hmem_N : ∀ t ∈ Icc r₁ (x₂ - r₂), t • b 0 ∈ N := fun t ht ↦ by
    have horth := orthonormal_iff_ite.mp b.orthonormal
    simp only [N, boxNeck_def, mem_ofPred_eq, b.repr_apply_apply, inner_smul_right, horth]
    refine ⟨by simpa using ht, fun i hi0 ↦ ?_⟩; simp [hi0, hδ_pos.le]
  have hΩ_path : IsPathConnected Ω := by
    have hB₁_p : IsPathConnected B₁ :=
      (convex_closedBall (0 : EFin n) r₁).isPathConnected ⟨0, mem_closedBall_self hr₁_pos.le⟩
    have hN_p : IsPathConnected N :=
      hN_cc.2.isPathConnected ⟨r₁ • b 0, hmem_N r₁ ⟨le_rfl, by linarith⟩⟩
    have hB₂_p : IsPathConnected B₂ :=
      (convex_closedBall (x₂ • b 0) r₂).isPathConnected ⟨x₂ • b 0, mem_closedBall_self hr₂_pos.le⟩
    have h1_in_B₁ : r₁ • b 0 ∈ B₁ := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr₁_pos.le, b.orthonormal.1 0,
        mul_one]
    have h2_in_B₂ : (x₂ - r₂) • b 0 ∈ B₂ := by
      rw [mem_closedBall, dist_eq_norm, sub_smul, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hr₂_pos.le, b.orthonormal.1 0, mul_one]
    exact (hB₁_p.union hN_p ⟨r₁ • b 0, h1_in_B₁, hmem_N r₁ ⟨le_rfl, by linarith⟩⟩).union hB₂_p
      ⟨(x₂ - r₂) • b 0, Or.inr (hmem_N (x₂ - r₂) ⟨by linarith, le_rfl⟩), h2_in_B₂⟩
  obtain ⟨hd1N, hdNB, hd12⟩ := closedBall_inter_boxNeck_ae_disjoint hn b hr₁_pos.le hr₂_pos.le hsep
  have hd_left_B₂ : AEDisjoint volume (B₁ ∪ N) B₂ := by
    rw [AEDisjoint, Set.union_inter_distrib_right, hd12.inter_eq, empty_union]; exact hdNB
  have hvol_B₁ : volume.real B₁ = (1 - γ) * V :=
    (volume_real_closedBall_eq_of_radius hn (mul_nonneg (sub_pos.mpr hγ1).le hV.le)).2
  have hvol_B₂ : volume.real B₂ = (γ / 2) * V := by
    rw [measureReal_def, Measure.addHaar_closedBall_center volume (x₂ • b 0) r₂, ← measureReal_def]
    exact (volume_real_closedBall_eq_of_radius hn (mul_nonneg (half_pos hγ_pos).le hV.le)).2
  have hvol_N : volume.real N = (γ / 2) * V := by
    rw [boxNeck_volume_real b (by linarith : r₁ ≤ x₂ - r₂) hδ_pos.le]
    have h2δ : (2 * δ) ^ (n - 1) = (γ / 2) * V / (x₂ - r₂ - r₁) := by
      dsimp only [δ]
      rw [show 2 * (1 / 2 * ((γ / 2) * V / (x₂ - r₂ - r₁)) ^ (1 / ((n - 1 : ℕ) : ℝ))) =
          ((γ / 2) * V / (x₂ - r₂ - r₁)) ^ (1 / ((n - 1 : ℕ) : ℝ)) by ring,
        ← Real.rpow_natCast _ (n - 1), ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hn_sub_ne, Real.rpow_one]
    rw [h2δ, mul_div_cancel₀ _ hneck_len.ne']
  have hΩ_vol : volume.real Ω = V := by
    dsimp only [Ω]; rw [thinNeckDumbbell_def]
    rw [measureReal_union₀ measurableSet_closedBall.nullMeasurableSet hd_left_B₂
        ((isCompact_closedBall 0 r₁).union hN_cc.1).measure_lt_top.ne
        (isCompact_closedBall (x₂ • b 0) r₂).measure_lt_top.ne,
      measureReal_union₀ hN_cc.1.measurableSet.nullMeasurableSet hd1N
        (isCompact_closedBall 0 r₁).measure_lt_top.ne hN_cc.1.measure_lt_top.ne,
      hvol_B₁, hvol_N, hvol_B₂]; ring
  have hmom_B₁ : regionMoment B₁ = 0 := by
    rw [regionMoment_closedBall hn 0 hr₁_pos.le, smul_zero]
  have hmom_N : regionMoment N = ((γ / 2 * V) * ((r₁ + (x₂ - r₂)) / 2)) • u := by
    rw [regionMoment_boxNeck b, hvol_N, hb0]
  have hmom_B₂ : regionMoment B₂ = ((γ / 2 * V) * x₂) • u := by
    rw [regionMoment_closedBall hn (x₂ • b 0) hr₂_pos.le]
    have hr₂_pow : EuclideanSpace.unitBallVolume n * r₂ ^ n = (γ / 2) * V := by
      have := hvol_B₂; rwa [volume_real_closedBall_at (x₂ • b 0) hr₂_pos.le] at this
    rw [hr₂_pow, hb0, smul_smul]
  have hint_B₁ : IntegrableOn (fun x : EFin n ↦ x) (closedBall (0 : EFin n) r₁) volume :=
    continuous_id.continuousOn.integrableOn_compact (isCompact_closedBall 0 r₁)
  have hint_N : IntegrableOn (fun x : EFin n ↦ x) (boxNeck b r₁ (x₂ - r₂) δ) volume :=
    continuous_id.continuousOn.integrableOn_compact hN_cc.1
  have hint_B₁N : IntegrableOn (fun x : EFin n ↦ x)
      (closedBall (0 : EFin n) r₁ ∪ boxNeck b r₁ (x₂ - r₂) δ) volume :=
    continuous_id.continuousOn.integrableOn_compact ((isCompact_closedBall 0 r₁).union hN_cc.1)
  have hint_B₂ : IntegrableOn (fun x : EFin n ↦ x) (closedBall (x₂ • b 0) r₂) volume :=
    continuous_id.continuousOn.integrableOn_compact (isCompact_closedBall (x₂ • b 0) r₂)
  have hΩ_mom : regionMoment Ω = V • G := by
    dsimp only [Ω]; rw [regionMoment_def, thinNeckDumbbell_def,
      setIntegral_union₀ hd_left_B₂ measurableSet_closedBall.nullMeasurableSet hint_B₁N hint_B₂,
      setIntegral_union₀ hd1N hN_cc.1.measurableSet.nullMeasurableSet hint_B₁ hint_N,
      ← regionMoment_def, ← regionMoment_def, ← regionMoment_def, hmom_B₁, hmom_N, hmom_B₂,
      zero_add, ← add_smul]
    rw [show γ / 2 * V * ((r₁ + (x₂ - r₂)) / 2) + γ / 2 * V * x₂ = V * ‖G‖ by
      dsimp only [x₂]; field_simp [hγ_pos.ne']; ring]
    dsimp only [u]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hG_norm.ne', mul_one]
  have hΩ_cent : Convex.centroid Ω = G := by
    rw [centroid_eq_inv_volume_smul_regionMoment, hΩ_vol, hΩ_mom, smul_smul,
      inv_mul_cancel₀ hV.ne', one_smul]
  have hB₁_avg : avgCrossSection m n hmn.le B₁ =
      EuclideanSpace.unitBallVolume m * ((1 - γ) * V /
        EuclideanSpace.unitBallVolume n) ^ ((m : ℝ) / (n : ℝ)) :=
    avgCrossSection_closedBall_of_volume hmn.le (mul_nonneg (sub_pos.mpr hγ1).le hV.le)
  have hΩ_gt : maxBallThickness m n V - ε < avgCrossSection m n hmn.le Ω :=
    (hγ_eps.trans_eq hB₁_avg.symm).trans_le
      (avgCrossSection_mono_closedBall hm hmn.le hΩ_comp.measurableSet hΩ_comp.isBounded
        (subset_union_left.trans subset_union_left))
  have hΩ_lt : avgCrossSection m n hmn.le Ω < maxBallThickness m n V :=
    avgCrossSection_lt_of_centroid_ne_zero hm hmn hV hΩ_comp.measurableSet hΩ_comp.isBounded
      hΩ_vol (hΩ_cent ▸ hG)
  exact ⟨Ω, hΩ_comp, hΩ_path, hΩ_vol, hΩ_cent, hΩ_gt, hΩ_lt⟩

/-- **Supremum and Non-Attainment Theorem (All Bounded Measurable Regions, Fig. 3)**: for
$1 \le m < n$, $V > 0$, and nonzero centroid $G \in \mathbb{R}^n \setminus \{0\}$, the supremum of
`avgCrossSection m n hmn` over all bounded measurable $\Omega \subseteq \mathbb{R}^n$ with
$\mathrm{vol}_n(\Omega) = V$ and $\mathrm{centroid}(\Omega) = G$ equals
`maxBallThickness m n V`, and no region attains this supremum. -/
theorem sSup_avgCrossSection_eq_of_centroid_ne_zero {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {V : ℝ} (hV : 0 < V) {G : EFin n} (hG : G ≠ 0) :
    let ℱ : Set (Set (EFin n)) :=
      {Ω | MeasurableSet Ω ∧ Bornology.IsBounded Ω ∧ volume.real Ω = V ∧ Convex.centroid Ω = G}
    sSup (avgCrossSection m n hmn.le '' ℱ) = maxBallThickness m n V ∧
      ¬ ∃ Ω ∈ ℱ, avgCrossSection m n hmn.le Ω = maxBallThickness m n V := by
  intro ℱ
  have hne : (avgCrossSection m n hmn.le '' ℱ).Nonempty := by
    obtain ⟨Ω, hcomp, _, hvol, hcent, _, _⟩ :=
      exists_thinNeckDumbbell_avgCrossSection_gt hm hmn hV hG zero_lt_one
    exact ⟨avgCrossSection m n hmn.le Ω, Ω, ⟨hcomp.measurableSet, hcomp.isBounded, hvol, hcent⟩,
      rfl⟩
  refine ⟨csSup_eq_of_forall_le_of_forall_lt_exists_gt hne ?_ ?_, ?_⟩
  · rintro _ ⟨Ω, ⟨hΩ, hbdd, hvol, _⟩, rfl⟩
    exact avgCrossSection_le_maxBallThickness hm hmn.le hV hΩ hbdd hvol
  · intro w hw
    obtain ⟨Ω, hcomp, _, hvol, hcent, hgt, _⟩ :=
      exists_thinNeckDumbbell_avgCrossSection_gt hm hmn hV hG (sub_pos.mpr hw)
    exact ⟨avgCrossSection m n hmn.le Ω,
      ⟨Ω, ⟨hcomp.measurableSet, hcomp.isBounded, hvol, hcent⟩, rfl⟩, by linarith⟩
  · rintro ⟨Ω, ⟨hΩ, hbdd, hvol, hcent⟩, heq⟩
    exact (avgCrossSection_lt_of_centroid_ne_zero hm hmn hV hΩ hbdd hvol (hcent ▸ hG)).ne heq

/-- **Supremum and Non-Attainment Theorem (Path-Connected Compact Regions, Fig. 3)**: the
supremum `maxBallThickness m n V` and non-attainment persist when restricted to path-connected
compact regions $\Omega \subseteq \mathbb{R}^n$ with $\mathrm{vol}_n(\Omega) = V$ and
$\mathrm{centroid}(\Omega) = G \ne 0$. -/
theorem sSup_avgCrossSection_pathConnected_eq_of_centroid_ne_zero {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m < n) {V : ℝ} (hV : 0 < V) {G : EFin n} (hG : G ≠ 0) :
    let ℱc : Set (Set (EFin n)) :=
      {Ω | IsCompact Ω ∧ IsPathConnected Ω ∧ volume.real Ω = V ∧ Convex.centroid Ω = G}
    sSup (avgCrossSection m n hmn.le '' ℱc) = maxBallThickness m n V ∧
      ¬ ∃ Ω ∈ ℱc, avgCrossSection m n hmn.le Ω = maxBallThickness m n V := by
  intro ℱc
  have hne : (avgCrossSection m n hmn.le '' ℱc).Nonempty := by
    obtain ⟨Ω, hcomp, hpath, hvol, hcent, _, _⟩ :=
      exists_thinNeckDumbbell_avgCrossSection_gt hm hmn hV hG zero_lt_one
    exact ⟨avgCrossSection m n hmn.le Ω, Ω, ⟨hcomp, hpath, hvol, hcent⟩, rfl⟩
  refine ⟨csSup_eq_of_forall_le_of_forall_lt_exists_gt hne ?_ ?_, ?_⟩
  · rintro _ ⟨Ω, ⟨hcomp, _, hvol, _⟩, rfl⟩
    exact avgCrossSection_le_maxBallThickness hm hmn.le hV hcomp.measurableSet hcomp.isBounded hvol
  · intro w hw
    obtain ⟨Ω, hcomp, hpath, hvol, hcent, hgt, _⟩ :=
      exists_thinNeckDumbbell_avgCrossSection_gt hm hmn hV hG (sub_pos.mpr hw)
    exact ⟨avgCrossSection m n hmn.le Ω, ⟨Ω, ⟨hcomp, hpath, hvol, hcent⟩, rfl⟩, by linarith⟩
  · rintro ⟨Ω, ⟨hcomp, _, hvol, hcent⟩, heq⟩
    exact (avgCrossSection_lt_of_centroid_ne_zero hm hmn hV hcomp.measurableSet hcomp.isBounded hvol
      (hcent ▸ hG)).ne heq

end Papers.arxiv_2211_09704

end

end
