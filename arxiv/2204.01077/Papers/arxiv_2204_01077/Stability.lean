module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Edelsbrunner, Alexey Garber,
   Mohadese Ghafari, Teresa Heiss, Morteza Saghafian, Mathijs Wintraecken, "Brillouin Zones of
   Integer Lattices and Their Perturbations", arXiv:2204.01077,
   https://arxiv.org/abs/2204.01077, DOI: https://doi.org/10.1137/22m1489071. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2204_01077.LatticeCounting
public import Papers.arxiv_2204_01077.PlaneArrangements

/-!
# Stability of Brillouin Zones (`arXiv:2204.01077`, §4.2)

Formalization of the radial crossing-rank characterization `domRayRadius_eq_minRank`, the
uniform stability theorem for Brillouin zone boundaries `stability_of_Brillouin_zones`, and the
uniform inner/outer radial boundary and Hausdorff distance stability corollaries.

## Main declarations

- `domRayRadius_eq_minRank`
- `stability_of_Brillouin_zones`
- `hausdorff_stability_domRayRadius`
- `hausdorffDist_brillouinZone_lt`

## Source correspondence

- `Brillouin_20240318.tex`: Section 4.2 (lines 657–739,
  , ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_01077

open scoped RealInnerProductSpace

section Stability

/-- If a finite injective family $a : \mathrm{Fin}\, n \to P \setminus \{0\}$ captures every
point of a coarsely dense set $P \subseteq \mathbb{R}^d$ whose radial crossing along unit vector
$u \in \mathbb{S}^{d-1}$ lies strictly below $\lambda_0$ and contains at least $k \ge 1$ such
crossings, then `domRayRadius k P u` equals the $k$-th smallest radial crossing among `a`. -/
theorem domRayRadius_eq_minRank {d n k : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hcd : IsCoarselyDense P) (hk : 1 ≤ k)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {a : Fin n → EuclideanSpace ℝ (Fin d)} (ha_inj : Function.Injective a)
    (ha_sub : ∀ i : Fin n, a i ∈ P \ {0}) {lam₀ : ℝ}
    (hua : ∀ i : Fin n, 0 < inner ℝ u (a i))
    (hcard : k ≤ (Finset.univ.filter fun i : Fin n ↦ rayCrossing u (a i) < lam₀).card)
    (hout : ∀ p ∈ P \ {0}, p ∉ Set.range a → inner ℝ u p ≤ 0 ∨ lam₀ ≤ rayCrossing u p) :
    domRayRadius k P u = minRank k (fun i ↦ rayCrossing u (a i)) := by
  classical
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  let x : Fin n → ℝ := fun i ↦ rayCrossing u (a i)
  have hkn : k ≤ n := hcard.trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin n))
  let r : ℝ := minRank k x
  have hr_pos : 0 < r := by
    let j : Fin n := Tuple.sort x ⟨k - 1, by omega⟩
    have haj0 : a j ≠ 0 := (ha_sub j).2
    have haj_in : 0 < inner ℝ u (a j) := hua j
    dsimp [r]; rw [minRank_eq_of_le hk hkn x]; dsimp [x]; rw [rayCrossing_def]; positivity
  have hr_lt : r < lam₀ := (minRank_lt_iff_le_card_lt hk hkn x lam₀).mpr hcard
  have hr_mem : r • u ∈ brillouinDom k 0 P := by
    intro T hT
    have hT_sub : T ⊆ (Finset.univ.filter fun i : Fin n ↦ x i < r).image a := by
      intro p hpT
      obtain ⟨hpP, hdist⟩ := hT hpT
      have hdist_r : dist (r • u) p < r := by
        simpa [dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le, hu_norm] using hdist
      obtain ⟨hup, hcross⟩ := (dist_smul_lt_iff_rayCrossing_lt hu_norm hr_pos hpP.2).mp hdist_r
      have hp_range : p ∈ Set.range a := by
        by_contra hnot
        rcases hout p hpP hnot with hle | hge
        · exact hup.not_ge hle
        · exact (hcross.trans hr_lt).not_ge hge
      obtain ⟨i, rfl⟩ := hp_range
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcross⟩, rfl⟩
    have hlt_k : (Finset.univ.filter fun i : Fin n ↦ x i < r).card < k :=
      (le_minRank_iff_card_lt_lt hk hkn x r).mp le_rfl
    exact ((Finset.card_le_card hT_sub).trans Finset.card_image_le).trans_lt hlt_k
  have hr_le : r ≤ domRayRadius k P u := (mem_brillouinDom_smul_iff hcd hk hu hr_pos.le).mp hr_mem
  refine le_antisymm ?_ hr_le
  by_contra hgt; push Not at hgt
  set t : ℝ := domRayRadius k P u
  have ht_pos : 0 < t := hr_pos.trans hgt
  have ht_mem : t • u ∈ brillouinDom k 0 P :=
    (mem_brillouinDom_smul_iff hcd hk hu ht_pos.le).mpr le_rfl
  have hcard_t : k ≤ (Finset.univ.filter fun i : Fin n ↦ x i < t).card :=
    (minRank_lt_iff_le_card_lt hk hkn x t).mp hgt
  let S := (Finset.univ.filter fun i : Fin n ↦ x i < t).image a
  have hS_sub : (S : Set (EuclideanSpace ℝ (Fin d))) ⊆
      {p ∈ P \ {0} | dist (t • u) p < dist (t • u) 0} := by
    intro p hp
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨i, hi, rfl⟩
    refine ⟨ha_sub i, ?_⟩
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
    exact (dist_smul_lt_iff_rayCrossing_lt hu_norm ht_pos (ha_sub i).2).mpr
      ⟨hua i, (Finset.mem_filter.mp hi).2⟩
  have hS_lt := ht_mem S hS_sub
  have hS_card : S.card = (Finset.univ.filter fun i : Fin n ↦ x i < t).card :=
    Finset.card_image_of_injective _ ha_inj
  omega

private lemma card_intLattice_inter_ball_radius_ge {d k : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    let lam₀ := ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) + Real.sqrt d / 2 + 1
    k ≤ (intLattice d ∩ Metric.ball x (lam₀ - 1 / 2)).ncard := by
  intro lam₀
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let c : ℝ := ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ))
  have hc_nonneg : 0 ≤ c :=
    Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg k) (unitBallVolume_pos d).le) _
  have hcount := le_card_intLattice_inter_ball hd x (by dsimp [lam₀, c]; linarith :
    Real.sqrt d / 2 ≤ lam₀ - 1 / 2)
  have hpow_c : c ^ d = (k : ℝ) / unitBallVolume d := by
    dsimp [c]
    rw [← Real.rpow_natCast,
      ← Real.rpow_mul (div_nonneg (Nat.cast_nonneg k) (unitBallVolume_pos d).le),
      one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  have hlt_pow : c ^ d < (lam₀ - 1 / 2 - Real.sqrt d / 2) ^ d :=
    pow_lt_pow_left₀ (by dsimp [lam₀, c]; linarith) hc_nonneg (by omega)
  have hvol := unitBallVolume_pos d
  have hmul : (k : ℝ) < unitBallVolume d * (lam₀ - 1 / 2 - Real.sqrt d / 2) ^ d := by
    rw [← mul_div_cancel₀ (k : ℝ) hvol.ne', ← hpow_c]
    exact mul_lt_mul_of_pos_left hlt_pow hvol
  exact_mod_cast (hmul.trans_le hcount).le

private lemma norm_sq_lt_two_mul_inner_of_mem_ball {d : ℕ}
    {u z : EuclideanSpace ℝ (Fin d)} (hu_norm : ‖u‖ = 1) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hz : z ∈ Metric.ball (lam₀ • u) lam₀) :
    ‖z‖ ^ 2 < 2 * lam₀ * inner ℝ u z ∧ ‖z‖ < 2 * lam₀ ∧ z ≠ 0 := by
  have hdist : dist (lam₀ • u) z < lam₀ := by simpa [dist_comm] using Metric.mem_ball.mp hz
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    rw [h0, dist_zero_right, norm_smul, Real.norm_of_nonneg hlam₀.le, hu_norm, mul_one] at hdist
    exact lt_irrefl _ hdist
  have hsq : dist (lam₀ • u) z ^ 2 < lam₀ ^ 2 := by
    nlinarith [dist_nonneg (x := lam₀ • u) (y := z)]
  have hexp : dist (lam₀ • u) z ^ 2 = lam₀ ^ 2 - 2 * lam₀ * inner ℝ u z + ‖z‖ ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hlam₀.le, hu_norm, mul_one,
      real_inner_smul_left]; ring
  have hnorm_lt : ‖z‖ < 2 * lam₀ := by
    have htri := dist_triangle z (lam₀ • u) 0
    rw [dist_zero_right, dist_zero_right, norm_smul, Real.norm_of_nonneg hlam₀.le, hu_norm,
      mul_one] at htri
    linarith [Metric.mem_ball.mp hz]
  exact ⟨by linarith, hnorm_lt, hz_ne⟩

private lemma inner_and_norm_bounds_of_perturbation {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d)} (hu_norm : ‖u‖ = 1) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} (hψ : IsBoundedPerturbation ψ)
    (hmag : perturbationMagnitude ψ < min (1 / 2) (1 / (16 * lam₀)))
    {a : Fin d → ℤ} (ha0 : a ≠ 0)
    (haB : intVec a ∈ Metric.ball (lam₀ • u) lam₀ ∨ ψ a ∈ Metric.ball (lam₀ • u) lam₀) :
    min (1 / 2) (1 / (16 * lam₀)) ≤ inner ℝ u (intVec a) ∧
      min (1 / 2) (1 / (16 * lam₀)) ≤ ‖intVec a‖ ∧ ‖intVec a‖ ≤ 2 * lam₀ + 1 := by
  have hint0 : intVec a ≠ 0 := by simpa [intVec_zero] using intVec_injective.ne ha0
  have hnorm_ge : 1 ≤ ‖intVec a‖ := by
    simpa [dist_zero_right] using
      one_le_dist_of_mem_intLattice_ne (intVec_mem_intLattice a) zero_mem_intLattice hint0
  have hℓ_inv : min (1 / 2) (1 / (16 * lam₀)) ≤ 1 / (16 * lam₀) := min_le_right _ _
  have hδ_lt : dist (intVec a) (ψ a) < min (1 / 2) (1 / (16 * lam₀)) :=
    (dist_intVec_le_perturbationMagnitude hψ a).trans_lt hmag
  have hδ_half : dist (intVec a) (ψ a) < 1 / 2 := hδ_lt.trans_le (min_le_left _ _)
  have hδ_inv : dist (intVec a) (ψ a) < 1 / (16 * lam₀) := hδ_lt.trans_le hℓ_inv
  have hcore : min (1 / 2) (1 / (16 * lam₀)) ≤ inner ℝ u (intVec a) ∧
      ‖intVec a‖ ≤ 2 * lam₀ + 1 := by
    rcases haB with haB | haB
    · obtain ⟨hsq, hlt, _⟩ := norm_sq_lt_two_mul_inner_of_mem_ball hu_norm hlam₀ haB
      have h1 : 1 ≤ ‖intVec a‖ ^ 2 := by nlinarith
      have h2 : 1 / (16 * lam₀) < inner ℝ u (intVec a) :=
        (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
      exact ⟨hℓ_inv.trans h2.le, by linarith⟩
    · obtain ⟨hsq, hlt, _⟩ := norm_sq_lt_two_mul_inner_of_mem_ball hu_norm hlam₀ haB
      have hnorm_diff : |‖intVec a‖ - ‖ψ a‖| ≤ dist (intVec a) (ψ a) := by
        rw [dist_eq_norm]; exact abs_norm_sub_norm_le _ _
      have hψ_ge : 1 / 2 < ‖ψ a‖ := by linarith [(abs_sub_le_iff.mp hnorm_diff).1]
      have hψ_sq : 1 / 4 < ‖ψ a‖ ^ 2 := by nlinarith
      have hψ_in : 1 / (8 * lam₀) < inner ℝ u (ψ a) := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      have hin_diff : |inner ℝ u (intVec a) - inner ℝ u (ψ a)| ≤ dist (intVec a) (ψ a) := by
        rw [← inner_sub_right, dist_eq_norm]
        simpa [hu_norm] using abs_real_inner_le_norm u (intVec a - ψ a)
      have hin_ge : 1 / (16 * lam₀) < inner ℝ u (intVec a) := by
        have hsub : 1 / (8 * lam₀) - 1 / (16 * lam₀) = 1 / (16 * lam₀) := by
          field_simp [hlam₀.ne']; ring
        linarith [(abs_sub_le_iff.mp hin_diff).2]
      exact ⟨hℓ_inv.trans hin_ge.le, by linarith [(abs_sub_le_iff.mp hnorm_diff).1]⟩
  exact ⟨hcore.1, (min_le_left _ _).trans (by linarith), hcore.2⟩

/-- **Stability of Brillouin Zones**: for every
$k \ge 1$ and $\varepsilon > 0$, there exists $\tau > 0$ such that every bounded perturbation
$\psi : \mathbb{Z}^d \to \mathbb{R}^d$ with magnitude strictly below $\tau$ shifts the
radial boundary $\alpha_k(u)$ of $\mathrm{dom}_k(0, \cdot)$ by strictly less than
$\varepsilon$ uniformly over all directions $u \in \mathbb{S}^{d-1}$. -/
theorem stability_of_Brillouin_zones {d k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)},
      IsBoundedPerturbation ψ → perturbationMagnitude ψ < τ →
      ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        |domRayRadius k (Set.range ψ) u - domRayRadius k (intLattice d) u| < ε := by
  classical
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, one_pos, fun {ψ} _ _ u hu ↦ ?_⟩
    rw [Subsingleton.elim u 0, Metric.mem_sphere, dist_self] at hu; norm_num at hu
  · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
    let lam₀ : ℝ := ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) + Real.sqrt d / 2 + 1
    let ℓ : ℝ := min (1 / 2) (1 / (16 * lam₀))
    let M : ℝ := 2 * lam₀ + 1
    have hlam₀ : 0 < lam₀ := by
      have hnonneg : 0 ≤ ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) :=
        Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg k) (unitBallVolume_pos d).le) _
      dsimp [lam₀]; linarith [Real.sqrt_nonneg d]
    have hℓ : 0 < ℓ := lt_min (by norm_num) (by positivity)
    have hM : 0 < M := by positivity
    obtain ⟨τ₀, hτ₀, hcross⟩ := exists_uniform_stability_of_crossing hℓ hM hε
    refine ⟨min τ₀ ℓ, lt_min hτ₀ hℓ, fun {ψ} hψ hmag u hu ↦ ?_⟩
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
    let B₀ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball (lam₀ • u) lam₀
    let Aset : Set (Fin d → ℤ) := {a : Fin d → ℤ | a ≠ 0 ∧ (intVec a ∈ B₀ ∨ ψ a ∈ B₀)}
    have hmag_ℓ : perturbationMagnitude ψ < ℓ := hmag.trans_le (min_le_right _ _)
    have hmag_τ₀ : perturbationMagnitude ψ < τ₀ := hmag.trans_le (min_le_left _ _)
    have hA_fin : Aset.Finite := by
      refine ((isLocallyFinitePointSet_intLattice 0 M).preimage
        intVec_injective.injOn).subset fun a ha ↦ ?_
      have hbnd := inner_and_norm_bounds_of_perturbation hu_norm hlam₀ hψ hmag_ℓ ha.1 ha.2
      exact ⟨intVec_mem_intLattice a, Metric.mem_closedBall.mpr
        (by simpa [dist_zero_right] using hbnd.2.2)⟩
    let Afin : Finset (Fin d → ℤ) := hA_fin.toFinset
    let n : ℕ := Afin.card
    let e : Fin n ≃ Afin := (Finset.equivFin Afin).symm
    let a₁ : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ intVec (e i).1
    let a₂ : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ ψ (e i).1
    have hA_mem : ∀ i : Fin n, (e i).1 ≠ 0 ∧ (intVec (e i).1 ∈ B₀ ∨ ψ (e i).1 ∈ B₀) :=
      fun i ↦ hA_fin.mem_toFinset.mp (e i).2
    have hpt_stab : ∀ i : Fin n, 0 < inner ℝ u (a₁ i) ∧ 0 < inner ℝ u (a₂ i) ∧
        |rayCrossing u (a₂ i) - rayCrossing u (a₁ i)| < ε := fun i ↦ by
      have hbnd := inner_and_norm_bounds_of_perturbation hu_norm hlam₀ hψ hmag_ℓ
        (hA_mem i).1 (hA_mem i).2
      have hdist_lt : dist (a₂ i) (a₁ i) < τ₀ := by
        rw [dist_comm]; exact (dist_intVec_le_perturbationMagnitude hψ (e i).1).trans_lt hmag_τ₀
      have hc := hcross hu hbnd.1 hbnd.2.1 hbnd.2.2 hdist_lt
      exact ⟨hℓ.trans_le hbnd.1, hc.1, hc.2⟩
    let S' : Set (EuclideanSpace ℝ (Fin d)) :=
      intLattice d ∩ Metric.ball (lam₀ • u) (lam₀ - 1 / 2)
    have hS'_fin : S'.Finite :=
      (isLocallyFinitePointSet_intLattice (lam₀ • u) (lam₀ - 1 / 2)).subset
        (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall)
    have hk_S' : k ≤ hS'_fin.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card S' hS'_fin]
      exact card_intLattice_inter_ball_radius_ge hd (lam₀ • u)
    have hS'_sub : ∀ z ∈ hS'_fin.toFinset, ∃ i : Fin n, a₁ i = z ∧
        rayCrossing u (a₁ i) < lam₀ ∧ rayCrossing u (a₂ i) < lam₀ := fun z hz ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_inter_iff] at hz
      obtain ⟨b, rfl⟩ := range_intVec.symm ▸ hz.1
      have hball' : dist (lam₀ • u) (intVec b) < lam₀ - 1 / 2 := by
        simpa [dist_comm] using Metric.mem_ball.mp hz.2
      have hb_B₀ : intVec b ∈ B₀ := Metric.mem_ball.mpr (by rw [dist_comm]; linarith)
      have hb_ne : intVec b ≠ 0 := (norm_sq_lt_two_mul_inner_of_mem_ball hu_norm hlam₀ hb_B₀).2.2
      have hbA : b ∈ Afin := hA_fin.mem_toFinset.mpr ⟨fun h ↦ hb_ne (by simp [h]), Or.inl hb_B₀⟩
      let i : Fin n := e.symm ⟨b, hbA⟩
      have hi_eq : (e i).1 = b := congrArg Subtype.val (e.apply_symm_apply ⟨b, hbA⟩)
      have ha₁_eq : a₁ i = intVec b := by dsimp [a₁]; rw [hi_eq]
      have hψ_dist : dist (intVec b) (ψ b) < 1 / 2 :=
        (dist_intVec_le_perturbationMagnitude hψ b).trans_lt (hmag_ℓ.trans_le (min_le_left _ _))
      have hψ_B₀ : ψ b ∈ B₀ := Metric.mem_ball.mpr (by
        rw [dist_comm]; exact (dist_triangle (lam₀ • u) (intVec b) (ψ b)).trans_lt (by linarith))
      have hψ_ne : ψ b ≠ 0 := (norm_sq_lt_two_mul_inner_of_mem_ball hu_norm hlam₀ hψ_B₀).2.2
      have hrc₁ : rayCrossing u (a₁ i) < lam₀ := ha₁_eq ▸ ((dist_smul_lt_iff_rayCrossing_lt
        hu_norm hlam₀ hb_ne).mp (by simpa [dist_comm] using Metric.mem_ball.mp hb_B₀)).2
      have hrc₂ : rayCrossing u (a₂ i) < lam₀ := (show a₂ i = ψ b by dsimp [a₂]; rw [hi_eq]) ▸
        ((dist_smul_lt_iff_rayCrossing_lt hu_norm hlam₀ hψ_ne).mp
          (by simpa [dist_comm] using Metric.mem_ball.mp hψ_B₀)).2
      exact ⟨i, ha₁_eq, hrc₁, hrc₂⟩
    have hcard₁ : k ≤ (Finset.univ.filter fun i : Fin n ↦ rayCrossing u (a₁ i) < lam₀).card := by
      refine hk_S'.trans ((Finset.card_le_card ?_).trans (Finset.card_image_le (f := a₁)))
      intro z hz; obtain ⟨i, rfl, hrc₁, -⟩ := hS'_sub z hz
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hrc₁⟩, rfl⟩
    have hcard₂ : k ≤ (Finset.univ.filter fun i : Fin n ↦ rayCrossing u (a₂ i) < lam₀).card := by
      refine hk_S'.trans ((Finset.card_le_card ?_).trans (Finset.card_image_le (f := a₁)))
      intro z hz; obtain ⟨i, rfl, -, hrc₂⟩ := hS'_sub z hz
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hrc₂⟩, rfl⟩
    have ha₁_sub : ∀ i : Fin n, a₁ i ∈ intLattice d \ {0} := fun i ↦
      ⟨intVec_mem_intLattice _, fun h ↦ (hA_mem i).1 (intVec_injective (by simpa using h))⟩
    have ha₂_sub : ∀ i : Fin n, a₂ i ∈ Set.range ψ \ {0} := fun i ↦
      ⟨⟨(e i).1, rfl⟩, fun h ↦ (hA_mem i).1 (hψ.1.1 (by simpa [hψ.1.2] using h))⟩
    have hout₁ : ∀ p ∈ intLattice d \ {0}, p ∉ Set.range a₁ →
        inner ℝ u p ≤ 0 ∨ lam₀ ≤ rayCrossing u p := by
      intro p ⟨hpL, hp0⟩ hp_rng; by_contra hnot; rw [not_or, not_le, not_le] at hnot
      obtain ⟨b, rfl⟩ := range_intVec.symm ▸ hpL
      have hbA : b ∈ Afin := hA_fin.mem_toFinset.mpr ⟨fun h ↦ hp0 (by simp [h]), Or.inl
        (Metric.mem_ball.mpr (by
          rw [dist_comm]; exact (dist_smul_lt_iff_rayCrossing_lt hu_norm hlam₀ hp0).mpr hnot))⟩
      exact hp_rng ⟨e.symm ⟨b, hbA⟩, by
        dsimp [a₁]; rw [congrArg Subtype.val (e.apply_symm_apply ⟨b, hbA⟩)]⟩
    have hout₂ : ∀ p ∈ Set.range ψ \ {0}, p ∉ Set.range a₂ →
        inner ℝ u p ≤ 0 ∨ lam₀ ≤ rayCrossing u p := by
      intro p ⟨hpR, hp0⟩ hp_rng; by_contra hnot; rw [not_or, not_le, not_le] at hnot
      obtain ⟨b, rfl⟩ := hpR
      have hbA : b ∈ Afin := hA_fin.mem_toFinset.mpr ⟨fun h ↦ hp0 (by simp [h, hψ.1.2]), Or.inr
        (Metric.mem_ball.mpr (by
          rw [dist_comm]; exact (dist_smul_lt_iff_rayCrossing_lt hu_norm hlam₀ hp0).mpr hnot))⟩
      exact hp_rng ⟨e.symm ⟨b, hbA⟩, by
        dsimp [a₂]; rw [congrArg Subtype.val (e.apply_symm_apply ⟨b, hbA⟩)]⟩
    have hrad₁ : domRayRadius k (intLattice d) u = minRank k (fun i ↦ rayCrossing u (a₁ i)) :=
      domRayRadius_eq_minRank isCoarselyDense_intLattice hk hu
        (intVec_injective.comp (Subtype.val_injective.comp e.injective))
        ha₁_sub (fun i ↦ (hpt_stab i).1) hcard₁ hout₁
    have hrad₂ : domRayRadius k (Set.range ψ) u = minRank k (fun i ↦ rayCrossing u (a₂ i)) :=
      domRayRadius_eq_minRank hψ.isCoarselyDense hk hu
        (hψ.1.1.comp (Subtype.val_injective.comp e.injective))
        ha₂_sub (fun i ↦ (hpt_stab i).2.1) hcard₂ hout₂
    have hkn : k ≤ n := hcard₁.trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin n))
    rw [hrad₁, hrad₂]
    exact stability_of_rank_lt hk hkn fun i ↦ (hpt_stab i).2.2

/-- Uniform radial inner/outer boundary stability for $k \ge 2$: for any $\varepsilon > 0$,
sufficiently small perturbations shift both $\alpha_{k-1}(u)$ and $\alpha_k(u)$ by strictly
less than $\varepsilon$ across all unit directions $u \in \mathbb{S}^{d-1}$. -/
theorem hausdorff_stability_domRayRadius {d k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)},
      IsBoundedPerturbation ψ → perturbationMagnitude ψ < τ →
      ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        |domRayRadius (k - 1) (Set.range ψ) u - domRayRadius (k - 1) (intLattice d) u| < ε ∧
        |domRayRadius k (Set.range ψ) u - domRayRadius k (intLattice d) u| < ε := by
  obtain ⟨τ₁, hτ₁, h₁⟩ := stability_of_Brillouin_zones (d := d) (by omega : 1 ≤ k - 1) hε
  obtain ⟨τ₂, hτ₂, h₂⟩ := stability_of_Brillouin_zones (d := d) (by omega : 1 ≤ k) hε
  exact ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, fun hψ hmag u hu ↦
    ⟨h₁ hψ (hmag.trans_le (min_le_left _ _)) u hu,
     h₂ hψ (hmag.trans_le (min_le_right _ _)) u hu⟩⟩

private lemma exists_mem_brillouinZone_dist_le {d k : ℕ} (hk : 1 ≤ k)
    {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hlfA : IsLocallyFinitePointSet A) (hcdA : IsCoarselyDense A)
    (h0A : (0 : EuclideanSpace ℝ (Fin d)) ∈ A)
    (hlfB : IsLocallyFinitePointSet B) (hcdB : IsCoarselyDense B)
    (h0B : (0 : EuclideanSpace ℝ (Fin d)) ∈ B)
    {ε : ℝ} (hε : 0 ≤ ε)
    (houter : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      |domRayRadius k A u - domRayRadius k B u| ≤ ε)
    (hinner : 2 ≤ k → ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      |domRayRadius (k - 1) A u - domRayRadius (k - 1) B u| ≤ ε) :
    ∀ x ∈ brillouinZone k 0 A, ∃ y ∈ brillouinZone k 0 B, dist x y ≤ ε := by
  intro x hx
  rcases eq_or_ne x 0 with rfl | hx0
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · refine ⟨0, ?_, by simp [hε]⟩
      rw [brillouinZone_one_eq_voronoiCell h0B]
      exact Metric.self_mem_voronoiCell _ _
    · exact absurd hx (zero_notMem_brillouinZone hk2 A)
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x
    have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
    have hx_eq : x = ‖x‖ • u := by
      dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
    have hdist_smul : ∀ s : ℝ, dist x (s • u) = |‖x‖ - s| := fun s ↦ by
      conv_lhs => rw [hx_eq]
      rw [dist_eq_norm, ← sub_smul, norm_smul, hu_norm, mul_one, Real.norm_eq_abs]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hdomA : ‖x‖ ≤ domRayRadius 1 A u :=
        (mem_brillouinDom_smul_iff hcdA le_rfl hu hxn.le).mp
          (hx_eq ▸ brillouinZone_subset_brillouinDom le_rfl hx)
      let s : ℝ := min ‖x‖ (domRayRadius 1 B u)
      have hs_pos : 0 ≤ s := le_min hxn.le (domRayRadius_pos hlfB hcdB h0B le_rfl hu).le
      have hs_dom : s • u ∈ brillouinDom 1 0 B :=
        (mem_brillouinDom_smul_iff hcdB le_rfl hu hs_pos).mpr (min_le_right _ _)
      refine ⟨s • u, ⟨fun S hS ↦ Nat.le_of_lt_succ (hs_dom S hS), ⟨∅, by simp⟩⟩, ?_⟩
      rw [hdist_smul]; dsimp [s]
      rcases le_total ‖x‖ (domRayRadius 1 B u) with hle | hle
      · rw [min_eq_left hle, sub_self, abs_zero]; exact hε
      · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [(abs_sub_le_iff.mp (houter u hu)).1]
    · have hk1 : 1 ≤ k - 1 := by omega
      have hboundsA := (mem_brillouinZone_smul_iff hlfA hcdA h0A hk2 hu hxn.le).mp (hx_eq ▸ hx)
      let b₁ := domRayRadius (k - 1) B u
      let b₂ := domRayRadius k B u
      have hb12 : b₁ ≤ b₂ := domRayRadius_mono (Nat.sub_le k 1) hlfB hcdB h0B hk1 hu
      have hb1_pos : 0 < b₁ := domRayRadius_pos hlfB hcdB h0B hk1 hu
      let s : ℝ := max b₁ (min ‖x‖ b₂)
      have hs_lo : b₁ ≤ s := le_max_left _ _
      have hs_hi : s ≤ b₂ := max_le hb12 (min_le_right _ _)
      have hs_zone : s • u ∈ brillouinZone k 0 B :=
        (mem_brillouinZone_smul_iff hlfB hcdB h0B hk2 hu (hb1_pos.le.trans hs_lo)).mpr
          ⟨hs_lo, hs_hi⟩
      refine ⟨s • u, hs_zone, ?_⟩
      rw [hdist_smul]
      have ho := abs_sub_le_iff.mp (houter u hu)
      have hi := abs_sub_le_iff.mp (hinner hk2 u hu)
      rcases le_total ‖x‖ b₁ with h1 | h1
      · have hs_eq : s = b₁ := by dsimp [s]; rw [min_eq_left (h1.trans hb12), max_eq_left h1]
        rw [hs_eq, abs_of_nonpos (sub_nonpos.mpr h1)]; linarith
      · rcases le_total ‖x‖ b₂ with h2 | h2
        · have hs_eq : s = ‖x‖ := by dsimp [s]; rw [min_eq_left h2, max_eq_right h1]
          rw [hs_eq, sub_self, abs_zero]; exact hε
        · have hs_eq : s = b₂ := by dsimp [s]; rw [min_eq_right h2, max_eq_right hb12]
          rw [hs_eq, abs_of_nonneg (sub_nonneg.mpr h2)]; linarith

/-- Hausdorff stability of the $k$-th Brillouin zone ($k \ge 1$): for every $\varepsilon > 0$,
there exists $\tau > 0$ such that any bounded perturbation $\psi$ with magnitude strictly below
$\tau$ satisfies $\mathrm{dist}_H(\mathrm{Zone}_k(0, \psi(\mathbb{Z}^d)),
\mathrm{Zone}_k(0, \mathbb{Z}^d)) < \varepsilon$. -/
theorem hausdorffDist_brillouinZone_lt {d k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)},
      IsBoundedPerturbation ψ → perturbationMagnitude ψ < τ →
      Metric.hausdorffDist (brillouinZone k 0 (Set.range ψ))
        (brillouinZone k 0 (intLattice d)) < ε := by
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨τ, hτ, hboth⟩ : ∃ τ > 0, ∀ {ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)},
      IsBoundedPerturbation ψ → perturbationMagnitude ψ < τ →
      ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        |domRayRadius k (Set.range ψ) u - domRayRadius k (intLattice d) u| < ε / 2 ∧
        (2 ≤ k → |domRayRadius (k - 1) (Set.range ψ) u -
          domRayRadius (k - 1) (intLattice d) u| < ε / 2) := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · obtain ⟨τ, hτ, h⟩ := stability_of_Brillouin_zones (d := d) (k := 1) le_rfl hε2
      exact ⟨τ, hτ, fun hψ hmag u hu ↦ ⟨h hψ hmag u hu, fun h2 ↦ by omega⟩⟩
    · obtain ⟨τ, hτ, h⟩ := hausdorff_stability_domRayRadius (d := d) hk2 hε2
      exact ⟨τ, hτ, fun hψ hmag u hu ↦ ⟨(h hψ hmag u hu).2, fun _ ↦ (h hψ hmag u hu).1⟩⟩
  refine ⟨τ, hτ, fun {ψ} hψ hmag ↦ ?_⟩
  have H1 := exists_mem_brillouinZone_dist_le hk hψ.isLocallyFinitePointSet hψ.isCoarselyDense
    hψ.1.zero_mem_range isLocallyFinitePointSet_intLattice isCoarselyDense_intLattice
    zero_mem_intLattice hε2.le (fun u hu ↦ (hboth hψ hmag u hu).1.le)
    (fun hk2 u hu ↦ ((hboth hψ hmag u hu).2 hk2).le)
  have H2 := exists_mem_brillouinZone_dist_le hk isLocallyFinitePointSet_intLattice
    isCoarselyDense_intLattice zero_mem_intLattice hψ.isLocallyFinitePointSet hψ.isCoarselyDense
    hψ.1.zero_mem_range hε2.le
    (fun u hu ↦ by rw [abs_sub_comm]; exact (hboth hψ hmag u hu).1.le)
    (fun hk2 u hu ↦ by rw [abs_sub_comm]; exact ((hboth hψ hmag u hu).2 hk2).le)
  exact (Metric.hausdorffDist_le_of_mem_dist hε2.le H1 H2).trans_lt (half_lt_self hε)

end Stability

end Papers.arxiv_2204_01077

end
