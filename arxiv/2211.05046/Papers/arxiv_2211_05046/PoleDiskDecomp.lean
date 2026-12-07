module

/- Source paper attribution (adapted work):
   Adapted from: Giovanni Domenico Di Salvo (Giovanni D. Di Salvo), "Extended explanation of
   Orevkov's paper on proper holomorphic embeddings of complements of Cantor sets in C^2 and a
   discussion of their measure", arXiv:2211.05046 (v3), https://arxiv.org/abs/2211.05046
   (DOI: 10.48550/arXiv.2211.05046v2). Copyright (c) 2022 Giovanni Domenico Di Salvo, retained
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensor is implied.
-/

public import «Papers».arxiv_2211_05046.RationalMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import TauCeti.Analysis.Normed.Module.Connected

/-!
# Punctured-Disk Pole Decomposition for Rational Maps

This module formalizes Lemma 2.2 (`\label{analysis}`, lines 247–265) of Giovanni D. Di Salvo's
exposition `arXiv:2211.05046v3` of S. Yu. Orevkov's construction, decomposing the superlevel set
$\Omega(r, T) = \{z \in \overline{\mathbb{C}} \setminus r^{-1}(\infty) : |r(z)| > T\}$ of a
complex rational map with simple poles into pairwise disjoint punctured topological disks around the
poles.

## Main declarations

* `Papers.arxiv_2211_05046.ComplexRatMap.exists_puncturedDisk_decomp_of_hasSimplePoles`:
  punctured-disk decomposition of $\{z : |r(z)| > T\}$ near simple poles (`\label{analysis}`).

## Source correspondence

* `\label{analysis}` (`main.tex`, lines 247–265):
  `Papers.arxiv_2211_05046.ComplexRatMap.exists_puncturedDisk_decomp_of_hasSimplePoles`.
-/

public section

open Filter Function Metric Polynomial Set Topology
open scoped Manifold OnePoint

namespace Papers.arxiv_2211_05046

namespace ComplexRatMap

private lemma exists_local_inv_around_simple_pole {r : ComplexRatMap}
    (hs : r.HasSimplePoles) (p : OnePoint ℂ) (hp : p ∈ r.poleFinset) :
    ∃ (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ),
      p ∈ e.source ∧ e p = 0 ∧
      (∀ z ∈ e.source, r.eval z = OnePoint.invChart.symm (e z)) ∧
      ∃ ρ > 0, Metric.ball (0 : ℂ) ρ ⊆ e.target := by
  induction p using OnePoint.rec with
  | coe z₀ =>
    have hz₀ : r.den.eval z₀ = 0 := (r.coe_mem_poleFinset z₀).mp hp
    have hnum0 : r.num.eval z₀ ≠ 0 := fun h ↦ r.not_both_eval_eq_zero z₀ ⟨h, hz₀⟩
    have hsep := (r.hasSimplePoles_iff_separable_and_natDegree_le.mp hs).1
    have hden' : (Polynomial.derivative r.den).eval z₀ ≠ 0 :=
      hsep.eval₂_derivative_ne_zero (RingHom.id ℂ) hz₀
    let g : ℂ → ℂ := fun z ↦ r.den.eval z / r.num.eval z
    have hdg : HasStrictDerivAt g ((Polynomial.derivative r.den).eval z₀ / r.num.eval z₀) z₀ := by
      have hd := (r.den.hasStrictDerivAt z₀).div (r.num.hasStrictDerivAt z₀) hnum0
      have hderiv : ((Polynomial.derivative r.den).eval z₀ * r.num.eval z₀ - r.den.eval z₀ *
          (Polynomial.derivative r.num).eval z₀) / r.num.eval z₀ ^ 2 =
          (Polynomial.derivative r.den).eval z₀ / r.num.eval z₀ := by
        rw [hz₀, zero_mul, sub_zero, sq, mul_div_mul_right _ _ hnum0]
      exact hderiv ▸ hd
    let invg : OpenPartialHomeomorph ℂ ℂ :=
      (hdg.hasStrictFDerivAt_equiv (div_ne_zero hden' hnum0)).toOpenPartialHomeomorph g
    let U₀ : Set ℂ := invg.source ∩ {z : ℂ | r.num.eval z ≠ 0}
    let invgR := invg.restrOpen U₀ (invg.open_source.inter (isOpen_ne.preimage r.num.continuous))
    let e : OpenPartialHomeomorph (OnePoint ℂ) ℂ := (OnePoint.affineChart (𝕜 := ℂ)).trans invgR
    have hp_src : (z₀ : OnePoint ℂ) ∈ e.source := by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨by simp, by simpa [OnePoint.affineChart_coe] using
        ⟨HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _,
          HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _, hnum0⟩⟩
    have he_p : e (z₀ : OnePoint ℂ) = 0 := by
      change invgR (OnePoint.affineChart (z₀ : OnePoint ℂ)) = 0
      rw [OnePoint.affineChart_coe]; change g z₀ = 0; simp [g, hz₀]
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp e.open_target 0 (he_p ▸ e.map_source hp_src)
    refine ⟨e, hp_src, he_p, fun z hz ↦ ?_, ρ, hρ, hball⟩
    rw [OpenPartialHomeomorph.trans_source] at hz
    obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (by simpa using hz.1)
    have hx_U₀ : x ∈ U₀ := by simpa [OnePoint.affineChart_coe, invgR] using hz.2.2
    simpa [e, invgR, invg, g, OnePoint.affineChart_coe] using
      eval_coe_eq_invChart_symm r hx_U₀.2
  | infty =>
    have hlt : r.den.natDegree < r.num.natDegree := (r.infty_mem_poleFinset).mp hp
    have hdeg_le := (r.hasSimplePoles_iff_separable_and_natDegree_le.mp hs).2
    have hnum_eq : r.num.natDegree = r.den.natDegree + 1 := by omega
    have hrdeg : r.deg = r.num.natDegree := by
      rw [ComplexRatMap.deg_def]; exact max_eq_left hlt.le
    have hnum0 : r.num ≠ 0 := r.num_ne_zero_of_one_le_deg (by rw [ComplexRatMap.deg_def]; omega)
    let P := r.num.reflect r.deg; let Q := r.den.reflect r.deg
    have hP0 : P.eval 0 ≠ 0 := by
      rw [eval_reflect_zero, hrdeg, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hnum0
    have hQ0 : Q.eval 0 = 0 := by
      rw [eval_reflect_zero, hrdeg]; exact coeff_eq_zero_of_natDegree_lt hlt
    have hQ'0 : (Polynomial.derivative Q).eval 0 ≠ 0 := by
      rw [eval_eq_sum_range, Finset.sum_eq_single 0]
      · simp only [pow_zero, mul_one, coeff_derivative, Nat.cast_zero, zero_add]
        rw [coeff_reflect, revAt_le (by rw [hrdeg]; omega), hrdeg, hnum_eq,
          show r.den.natDegree + 1 - 1 = r.den.natDegree by omega, coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr r.den_ne_zero
      · intro b _ hb; simp [zero_pow hb]
      · simp
    let g : ℂ → ℂ := fun w ↦ Q.eval w / P.eval w
    have hdg : HasStrictDerivAt g ((Polynomial.derivative Q).eval 0 / P.eval 0) 0 := by
      have hd := (Q.hasStrictDerivAt 0).div (P.hasStrictDerivAt 0) hP0
      have hderiv : ((Polynomial.derivative Q).eval 0 * P.eval 0 - Q.eval 0 *
          (Polynomial.derivative P).eval 0) / P.eval 0 ^ 2 =
          (Polynomial.derivative Q).eval 0 / P.eval 0 := by
        rw [hQ0, zero_mul, sub_zero, sq, mul_div_mul_right _ _ hP0]
      exact hderiv ▸ hd
    let invg : OpenPartialHomeomorph ℂ ℂ :=
      (hdg.hasStrictFDerivAt_equiv (div_ne_zero hQ'0 hP0)).toOpenPartialHomeomorph g
    let U₀ : Set ℂ := invg.source ∩ {w : ℂ | P.eval w ≠ 0}
    let invgR := invg.restrOpen U₀ (invg.open_source.inter (isOpen_ne.preimage P.continuous))
    let e : OpenPartialHomeomorph (OnePoint ℂ) ℂ := (OnePoint.invChart (𝕜 := ℂ)).trans invgR
    have hp_src : (∞ : OnePoint ℂ) ∈ e.source := by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨by simp, by simpa [OnePoint.invChart_infty] using
        ⟨HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _,
          HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _, hP0⟩⟩
    have he_p : e ∞ = 0 := by
      change invgR (OnePoint.invChart (∞ : OnePoint ℂ)) = 0
      rw [OnePoint.invChart_infty]; change g 0 = 0; simp [g, hQ0]
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp e.open_target 0 (he_p ▸ e.map_source hp_src)
    refine ⟨e, hp_src, he_p, fun z hz ↦ ?_, ρ, hρ, hball⟩
    rw [OpenPartialHomeomorph.trans_source] at hz
    have hw_U₀ : OnePoint.invChart z ∈ U₀ := by simpa [invgR] using hz.2.2
    calc r.eval z = r.eval (OnePoint.invChart.symm (OnePoint.invChart z)) := by
          rw [OnePoint.invChart.left_inv hz.1]
      _ = OnePoint.invChart.symm (Q.eval (OnePoint.invChart z) / P.eval (OnePoint.invChart z)) :=
        eval_invChart_symm_of_den_lt_num r hlt hw_U₀.2
      _ = OnePoint.invChart.symm (e z) := rfl

private lemma disj_nhds_finset (S : Finset (OnePoint ℂ)) :
    ∃ N : OnePoint ℂ → Set (OnePoint ℂ),
      (∀ p ∈ S, IsOpen (N p) ∧ p ∈ N p) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint (N p) (N q)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ Set.univ, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | @insert a s ha ih =>
    obtain ⟨N₀, hN₀_open, hN₀_disj⟩ := ih
    have hsep : ∀ q ∈ s, ∃ Uq Vq : Set (OnePoint ℂ),
        IsOpen Uq ∧ IsOpen Vq ∧ a ∈ Uq ∧ q ∈ Vq ∧ Disjoint Uq Vq :=
      fun q hq ↦ t2_separation (fun h ↦ ha (h ▸ hq))
    let Ua : OnePoint ℂ → Set (OnePoint ℂ) := fun q ↦
      if hq : q ∈ s then Classical.choose (hsep q hq) else Set.univ
    let Vq : OnePoint ℂ → Set (OnePoint ℂ) := fun q ↦
      if hq : q ∈ s then Classical.choose (Classical.choose_spec (hsep q hq)) else Set.univ
    let Na : Set (OnePoint ℂ) := ⋂ q ∈ s, Ua q
    let N : OnePoint ℂ → Set (OnePoint ℂ) := fun p ↦ if p = a then Na else N₀ p ∩ Vq p
    have hUa_open : ∀ q ∈ s, IsOpen (Ua q) := fun q hq ↦ by
      dsimp only [Ua]; simp only [hq, ↓reduceDIte]
      exact (Classical.choose_spec (Classical.choose_spec (hsep q hq))).1
    have hUa_mem : ∀ q ∈ s, a ∈ Ua q := fun q hq ↦ by
      dsimp only [Ua]; simp only [hq, ↓reduceDIte]
      exact (Classical.choose_spec (Classical.choose_spec (hsep q hq))).2.2.1
    have hVq_open : ∀ q ∈ s, IsOpen (Vq q) := fun q hq ↦ by
      dsimp only [Vq]; simp only [hq, ↓reduceDIte]
      exact (Classical.choose_spec (Classical.choose_spec (hsep q hq))).2.1
    have hVq_mem : ∀ q ∈ s, q ∈ Vq q := fun q hq ↦ by
      dsimp only [Vq]; simp only [hq, ↓reduceDIte]
      exact (Classical.choose_spec (Classical.choose_spec (hsep q hq))).2.2.2.1
    have hUV_disj : ∀ q ∈ s, Disjoint (Ua q) (Vq q) := fun q hq ↦ by
      dsimp only [Ua, Vq]; simp only [hq, ↓reduceDIte]
      exact (Classical.choose_spec (Classical.choose_spec (hsep q hq))).2.2.2.2
    refine ⟨N, fun p hp ↦ ?_, fun p hp q hq hpq ↦ ?_⟩
    · rcases Finset.mem_insert.mp hp with rfl | hps
      · refine ⟨?_, ?_⟩
        · dsimp only [N]; simp only [↓reduceIte]; exact isOpen_biInter_finset hUa_open
        · dsimp only [N]; simp only [↓reduceIte]; exact Set.mem_iInter₂.mpr hUa_mem
      · have hpa : p ≠ a := fun h ↦ ha (h ▸ hps)
        dsimp only [N]; simp only [hpa, ↓reduceIte]
        exact ⟨(hN₀_open p hps).1.inter (hVq_open p hps), (hN₀_open p hps).2, hVq_mem p hps⟩
    · rcases Finset.mem_insert.mp hp with rfl | hps <;>
        rcases Finset.mem_insert.mp hq with rfl | hqs
      · exact (hpq rfl).elim
      · have hqa : q ≠ p := Ne.symm hpq
        dsimp only [N]; simp only [↓reduceIte, hqa]
        exact (hUV_disj q hqs).mono (Set.biInter_subset_of_mem hqs) Set.inter_subset_right
      · have hpa : p ≠ q := hpq
        dsimp only [N]; simp only [hpa, ↓reduceIte]
        exact (hUV_disj p hps).symm.mono Set.inter_subset_right (Set.biInter_subset_of_mem hps)
      · have hpa : p ≠ a := fun h ↦ ha (h ▸ hps)
        have hqa : q ≠ a := fun h ↦ ha (h ▸ hqs)
        dsimp only [N]; simp only [hpa, hqa, ↓reduceIte]
        exact (hN₀_disj p hps q hqs hpq).mono Set.inter_subset_left Set.inter_subset_left

/-- **Lemma 2.2 (`\label{analysis}`):** Let `r : ComplexRatMap` have simple poles
(`r.HasSimplePoles`). Given any threshold `T₀ : ℝ` and open neighborhoods `O p ∈ 𝓝 p` of the
poles `p ∈ r.poleFinset`, there exists `T₁ ≥ max T₀ 1` such that for every `T ≥ T₁`, each pole
`p` admits an open connected neighborhood `U p` with `closure (U p) ⊆ O p`, pairwise disjoint
closures, `r.omegaSetWithPoles T = ⋃ p ∈ r.poleFinset, U p`,
`r.omegaSet T = ⋃ p ∈ r.poleFinset, (U p \ {p})`, each punctured neighborhood `U p \ {p}`
homeomorphic to the punctured unit disk `Metric.ball (0 : ℂ) 1 \ {0}`, and containing a unique
solution of `r(z) = a` for every `a : ℂ` with `T < ‖a‖`. -/
theorem exists_puncturedDisk_decomp_of_hasSimplePoles {r : ComplexRatMap}
    (hs : r.HasSimplePoles) (T₀ : ℝ) {O : OnePoint ℂ → Set (OnePoint ℂ)}
    (hO : ∀ p ∈ r.poleFinset, O p ∈ 𝓝 p) :
    ∃ T₁ : ℝ, max T₀ 1 ≤ T₁ ∧ ∀ T : ℝ, T₁ ≤ T →
      ∃ U : OnePoint ℂ → Set (OnePoint ℂ),
        (∀ p ∈ r.poleFinset, IsOpen (U p) ∧ IsConnected (U p) ∧ p ∈ U p ∧
          closure (U p) ⊆ O p) ∧
        (∀ p ∈ r.poleFinset, ∀ q ∈ r.poleFinset, p ≠ q →
          Disjoint (closure (U p)) (closure (U q))) ∧
        r.omegaSetWithPoles T = ⋃ p ∈ r.poleFinset, U p ∧
        r.omegaSet T = ⋃ p ∈ r.poleFinset, (U p \ {p}) ∧
        (∀ p ∈ r.poleFinset, IsOpen (U p \ {p}) ∧ IsConnected (U p \ {p}) ∧
          Nonempty (↑(U p \ {p}) ≃ₜ ↑(Metric.ball (0 : ℂ) 1 \ {0}))) ∧
        (∀ a : ℂ, T < ‖a‖ → ∀ p ∈ r.poleFinset,
          ∃! z, z ∈ U p \ {p} ∧ r.eval z = (a : OnePoint ℂ)) := by
  classical
  have hloc_spec : ∀ p : OnePoint ℂ,
      ∃ (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ) (ρ : ℝ),
        p ∈ r.poleFinset →
          p ∈ e.source ∧ e p = 0 ∧
          (∀ z ∈ e.source, r.eval z = OnePoint.invChart.symm (e z)) ∧
          0 < ρ ∧ Metric.closedBall (0 : ℂ) ρ ⊆ e.target := by
    intro p; by_cases hp : p ∈ r.poleFinset
    · obtain ⟨e, hp_src, hep, heval, ρ₀, hρ₀, hball₀⟩ :=
        exists_local_inv_around_simple_pole hs p hp
      refine ⟨e, ρ₀ / 2, fun _ ↦ ⟨hp_src, hep, heval, half_pos hρ₀, fun w hw ↦ hball₀ ?_⟩⟩
      have hw' : ‖w‖ ≤ ρ₀ / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt hw' (half_lt_self hρ₀)
    · exact ⟨(OpenPartialHomeomorph.refl (OnePoint ℂ)).trans OnePoint.affineChart, 1,
        fun hp' ↦ (hp hp').elim⟩
  let eOf : OnePoint ℂ → OpenPartialHomeomorph (OnePoint ℂ) ℂ := fun p ↦
    Classical.choose (hloc_spec p)
  let ρOf : OnePoint ℂ → ℝ := fun p ↦ Classical.choose (Classical.choose_spec (hloc_spec p))
  have heOf : ∀ p ∈ r.poleFinset,
      p ∈ (eOf p).source ∧ eOf p p = 0 ∧
      (∀ z ∈ (eOf p).source, r.eval z = OnePoint.invChart.symm (eOf p z)) ∧
      0 < ρOf p ∧ Metric.closedBall (0 : ℂ) (ρOf p) ⊆ (eOf p).target :=
    fun p hp ↦ Classical.choose_spec (Classical.choose_spec (hloc_spec p)) hp
  obtain ⟨N, hN_open, hN_disj⟩ := disj_nhds_finset r.poleFinset
  have hradius : ∀ p : OnePoint ℂ, ∃ r_rad : ℝ, p ∈ r.poleFinset →
      0 < r_rad ∧ r_rad ≤ ρOf p ∧
      (eOf p).symm '' Metric.closedBall (0 : ℂ) r_rad ⊆ N p ∩ interior (O p) := by
    intro p; by_cases hp : p ∈ r.poleFinset
    · obtain ⟨hp_src, hep, _, hρ, _⟩ := heOf p hp
      have hpre : (eOf p).symm ⁻¹' (N p ∩ interior (O p)) ∈ 𝓝 (0 : ℂ) := by
        have hcont : ContinuousAt (eOf p).symm 0 :=
          (eOf p).continuousAt_symm (hep ▸ (eOf p).map_source hp_src)
        refine hcont.preimage_mem_nhds ?_
        rw [show (eOf p).symm 0 = p from hep ▸ (eOf p).left_inv hp_src]
        exact IsOpen.mem_nhds ((hN_open p hp).1.inter isOpen_interior)
          ⟨(hN_open p hp).2, mem_interior_iff_mem_nhds.mpr (hO p hp)⟩
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hpre
      let r_rad := min (ρOf p) (δ / 2)
      refine ⟨r_rad, fun _ ↦ ⟨lt_min hρ (half_pos hδ), min_le_left _ _, ?_⟩⟩
      rintro z ⟨w, hw, rfl⟩; apply hδ_sub
      have hw' : ‖w‖ ≤ r_rad := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      simpa [Metric.mem_ball, dist_zero_right] using
        lt_of_le_of_lt (hw'.trans (min_le_right _ _)) (half_lt_self hδ)
    · exact ⟨1, fun hp' ↦ (hp hp').elim⟩
  let radOf : OnePoint ℂ → ℝ := fun p ↦ Classical.choose (hradius p)
  have hradOf : ∀ p ∈ r.poleFinset, 0 < radOf p ∧ radOf p ≤ ρOf p ∧
      (eOf p).symm '' Metric.closedBall (0 : ℂ) (radOf p) ⊆ N p ∩ interior (O p) :=
    fun p hp ↦ Classical.choose_spec (hradius p) hp
  let U₀ : OnePoint ℂ → Set (OnePoint ℂ) := fun p ↦ (eOf p).symm '' Metric.ball (0 : ℂ) (radOf p)
  have hU₀_open : ∀ p ∈ r.poleFinset, IsOpen (U₀ p) := fun p hp ↦ by
    obtain ⟨_, _, _, _, hcb⟩ := heOf p hp
    exact (eOf p).isOpen_image_symm_of_subset_target Metric.isOpen_ball
      ((Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (hradOf p hp).2.1)).trans hcb)
  have hU₀_mem : ∀ p ∈ r.poleFinset, p ∈ U₀ p := fun p hp ↦ by
    obtain ⟨hp_src, hep, _, _, _⟩ := heOf p hp
    exact ⟨0, Metric.mem_ball_self (hradOf p hp).1, hep ▸ (eOf p).left_inv hp_src⟩
  let K : Set (OnePoint ℂ) := (⋃ p ∈ r.poleFinset, U₀ p)ᶜ
  have hK_compact : IsCompact K :=
    (isOpen_biUnion fun p hp ↦ hU₀_open p hp).isClosed_compl.isCompact
  have hK_no_pole : ∀ z ∈ K, r.eval z ≠ ∞ := fun z hz hinf ↦
    hz (Set.mem_biUnion ((r.mem_poleFinset z).mpr hinf) (hU₀_mem z ((r.mem_poleFinset z).mpr hinf)))
  let normEv : OnePoint ℂ → ℝ := fun z ↦ (r.eval z).elim 0 norm
  have hnormEv_cont : ContinuousOn normEv K := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    rintro ⟨z, hz⟩
    have hz_ne : r.eval z ≠ ∞ := hK_no_pole z hz
    obtain ⟨w₀, hw₀⟩ := OnePoint.ne_infty_iff_exists.mp hz_ne
    have hcont_n : ContinuousAt (fun y : K ↦ ‖OnePoint.affineChart (r.eval y.1)‖) ⟨z, hz⟩ :=
      continuous_norm.continuousAt.comp ((OnePoint.affineChart.continuousAt (by simp [← hw₀])).comp
        (r.continuous_eval.continuousAt.comp continuous_subtype_val.continuousAt))
    have heq : (fun y : K ↦ ‖OnePoint.affineChart (r.eval y.1)‖) =ᶠ[𝓝 ⟨z, hz⟩]
        K.domRestrict normEv := by
      have hopen_ne : IsOpen (r.eval ⁻¹' {(∞ : OnePoint ℂ)}ᶜ) :=
        OnePoint.isClosed_infty.isOpen_compl.preimage r.continuous_eval
      have hmem : (Subtype.val ⁻¹' (r.eval ⁻¹' {(∞ : OnePoint ℂ)}ᶜ)) ∈ 𝓝 (⟨z, hz⟩ : K) :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds
          (hopen_ne.mem_nhds (by simpa using hz_ne))
      filter_upwards [hmem] with ⟨y, hy⟩ hy_ne
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp (by simpa using hy_ne : r.eval y ≠ ∞)
      simp [normEv, ← hw]
    exact hcont_n.congr heq
  obtain ⟨M₀, hM₀_nonneg, hM₀⟩ : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ z ∈ K, normEv z ≤ M₀ := by
    by_cases hKne : K.Nonempty
    · obtain ⟨z₀, -, hz₀_max⟩ := hK_compact.exists_isMaxOn hKne hnormEv_cont
      refine ⟨max 0 (normEv z₀), le_max_left _ _, fun z hz ↦ (hz₀_max hz).trans (le_max_right _ _)⟩
    · exact ⟨0, le_rfl, fun z hz ↦ (hKne ⟨z, hz⟩).elim⟩
  let T_rad : ℝ :=
    if h : r.poleFinset.Nonempty then (r.poleFinset.sup' h fun p ↦ (radOf p)⁻¹) else 1
  let T₁ := max (max T₀ 1) (max (M₀ + 1) (T_rad + 1))
  refine ⟨T₁, le_max_left _ _, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T :=
    lt_of_lt_of_le zero_lt_one ((le_max_right T₀ 1).trans ((le_max_left _ _).trans hT))
  have hT_gt_M₀ : M₀ < T := by
    have h1 : M₀ + 1 ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hT); linarith
  have hT_inv_lt_rad : ∀ p ∈ r.poleFinset, T⁻¹ < radOf p := fun p hp ↦ by
    have hne : r.poleFinset.Nonempty := ⟨p, hp⟩
    have hsup : (radOf p)⁻¹ ≤ T_rad := by
      dsimp only [T_rad]; simp only [hne, ↓reduceDIte]
      exact Finset.le_sup' (fun q ↦ (radOf q)⁻¹) hp
    have hlt_T : (radOf p)⁻¹ < T := by
      have h1 : T_rad + 1 ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hT); linarith
    have := inv_strictAnti₀ (inv_pos.mpr (hradOf p hp).1) hlt_T
    rwa [inv_inv] at this
  let U : OnePoint ℂ → Set (OnePoint ℂ) := fun p ↦ (eOf p).symm '' Metric.ball (0 : ℂ) T⁻¹
  have hU_ball_sub_tgt : ∀ p ∈ r.poleFinset, Metric.closedBall (0 : ℂ) T⁻¹ ⊆ (eOf p).target :=
    fun p hp ↦ (Metric.closedBall_subset_closedBall (hT_inv_lt_rad p hp).le).trans
      ((Metric.closedBall_subset_closedBall (hradOf p hp).2.1).trans (heOf p hp).2.2.2.2)
  have hU_cl_sub_NO : ∀ p ∈ r.poleFinset, closure (U p) ⊆ N p ∩ interior (O p) := by
    intro p hp
    have hcomp : IsCompact ((eOf p).symm '' Metric.closedBall (0 : ℂ) T⁻¹) :=
      IsCompact.image_of_continuousOn (isCompact_closedBall (0 : ℂ) T⁻¹)
        ((eOf p).continuousOn_symm.mono (hU_ball_sub_tgt p hp))
    have hcl : closure (U p) ⊆ (eOf p).symm '' Metric.closedBall (0 : ℂ) T⁻¹ :=
      hcomp.isClosed.closure_subset_iff.mpr fun z ⟨w, hw, hzw⟩ ↦
        ⟨w, Metric.ball_subset_closedBall hw, hzw⟩
    exact hcl.trans ((Set.image_mono (Metric.closedBall_subset_closedBall
      (hT_inv_lt_rad p hp).le)).trans (hradOf p hp).2.2)
  have hU_open : ∀ p ∈ r.poleFinset, IsOpen (U p) := fun p hp ↦
    (eOf p).isOpen_image_symm_of_subset_target Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans (hU_ball_sub_tgt p hp))
  have hU_mem : ∀ p ∈ r.poleFinset, p ∈ U p := fun p hp ↦ by
    obtain ⟨hp_src, hep, _, _, _⟩ := heOf p hp
    exact ⟨0, Metric.mem_ball_self (inv_pos.mpr hT_pos), hep ▸ (eOf p).left_inv hp_src⟩
  have hU_conn : ∀ p ∈ r.poleFinset, IsConnected (U p) := fun p hp ↦
    ((convex_ball (0 : ℂ) T⁻¹).isConnected ⟨0, Metric.mem_ball_self (inv_pos.mpr hT_pos)⟩).image
      (eOf p).symm ((eOf p).continuousOn_symm.mono
        (Metric.ball_subset_closedBall.trans (hU_ball_sub_tgt p hp)))
  have hU_eq_U₀_eval : ∀ p ∈ r.poleFinset, ∀ z ∈ U p,
      r.eval z = OnePoint.invChart.symm (eOf p z) ∧ eOf p z ∈ Metric.ball (0 : ℂ) T⁻¹ := by
    intro p hp z ⟨w, hw, hzw⟩
    have hw_tgt : w ∈ (eOf p).target := hU_ball_sub_tgt p hp (Metric.ball_subset_closedBall hw)
    have hz_src : z ∈ (eOf p).source := by rw [← hzw]; exact (eOf p).map_target hw_tgt
    have hez : eOf p z = w := by rw [← hzw]; exact (eOf p).right_inv hw_tgt
    exact ⟨(heOf p hp).2.2.1 z hz_src, hez ▸ hw⟩
  have hU_punc_img : ∀ p ∈ r.poleFinset,
      U p \ {p} = (eOf p).symm '' (Metric.ball (0 : ℂ) T⁻¹ \ {0}) := by
    intro p hp; obtain ⟨hp_src, hep, _, _, _⟩ := heOf p hp; ext z; constructor
    · rintro ⟨⟨w, hw, rfl⟩, hzp⟩
      refine ⟨w, ⟨hw, fun hw0 ↦ hzp ?_⟩, rfl⟩
      rw [Set.mem_singleton_iff] at hw0 ⊢; rw [hw0, ← hep, (eOf p).left_inv hp_src]
    · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
      refine ⟨⟨w, hw, rfl⟩, fun hEq ↦ hw0 ?_⟩
      rw [Set.mem_singleton_iff] at hEq ⊢
      have := congrArg (eOf p) hEq
      rwa [(eOf p).right_inv (hU_ball_sub_tgt p hp (Metric.ball_subset_closedBall hw)), hep] at this
  have hU_punc_conn : ∀ p ∈ r.poleFinset, IsConnected (U p \ {p}) := fun p hp ↦ by
    rw [hU_punc_img p hp]
    have hball_conn : IsConnected (Metric.ball (0 : ℂ) T⁻¹ \ {0}) :=
      TauCeti.isConnected_ball_sdiff_singleton (by simp [Complex.rank_real_complex]) (0 : ℂ)
        (inv_pos.mpr hT_pos)
    exact hball_conn.image (eOf p).symm ((eOf p).continuousOn_symm.mono
      (Set.sdiff_subset.trans (Metric.ball_subset_closedBall.trans (hU_ball_sub_tgt p hp))))
  have hU_punc_homeo : ∀ p ∈ r.poleFinset,
      Nonempty (↑(U p \ {p}) ≃ₜ ↑(Metric.ball (0 : ℂ) 1 \ {0})) := by
    intro p hp
    have hsub_tgt : Metric.ball (0 : ℂ) T⁻¹ \ {0} ⊆ (eOf p).target :=
      Set.sdiff_subset.trans (Metric.ball_subset_closedBall.trans (hU_ball_sub_tgt p hp))
    have hsub_src : U p \ {p} ⊆ (eOf p).source := by
      rw [hU_punc_img p hp]; exact fun z ⟨w, hw, hzw⟩ ↦ hzw ▸ (eOf p).map_target (hsub_tgt hw)
    have himg_eq : eOf p '' (U p \ {p}) = Metric.ball (0 : ℂ) T⁻¹ \ {0} := by
      rw [hU_punc_img p hp]; ext w; constructor
      · rintro ⟨z, ⟨u, hu, rfl⟩, rfl⟩; rwa [(eOf p).right_inv (hsub_tgt hu)]
      · intro hw; exact ⟨(eOf p).symm w, ⟨w, hw, rfl⟩, (eOf p).right_inv (hsub_tgt hw)⟩
    have h1 : ↑(U p \ {p}) ≃ₜ ↑(Metric.ball (0 : ℂ) T⁻¹ \ {0}) :=
      { toFun := fun z ↦ ⟨eOf p z.1, himg_eq ▸ Set.mem_image_of_mem (eOf p) z.2⟩
        invFun := fun w ↦ ⟨(eOf p).symm w.1,
          (hU_punc_img p hp).symm ▸ Set.mem_image_of_mem (eOf p).symm w.2⟩
        left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext ((eOf p).left_inv (hsub_src hz))
        right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext ((eOf p).right_inv (hsub_tgt hw))
        continuous_toFun := ((eOf p).continuousOn.comp_continuous continuous_subtype_val
          fun z ↦ hsub_src z.2).subtype_mk _
        continuous_invFun := ((eOf p).continuousOn_symm.comp_continuous continuous_subtype_val
          fun w ↦ hsub_tgt w.2).subtype_mk _ }
    have h2 : ↑(Metric.ball (0 : ℂ) T⁻¹ \ {0}) ≃ₜ ↑(Metric.ball (0 : ℂ) 1 \ {0}) :=
      { toFun := fun w ↦ ⟨(T : ℂ) * w.1, ⟨by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hT_pos]
          have hwT : ‖w.1‖ < T⁻¹ := by simpa [Metric.mem_ball, dist_zero_right] using w.2.1
          exact (mul_lt_mul_of_pos_left hwT hT_pos).trans_eq (mul_inv_cancel₀ hT_pos.ne'),
          mul_ne_zero (Complex.ofReal_ne_zero.mpr hT_pos.ne') w.2.2⟩⟩
        invFun := fun u ↦ ⟨((T⁻¹ : ℝ) : ℂ) * u.1, ⟨by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hT_pos)]
          have hu1 : ‖u.1‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using u.2.1
          simpa using mul_lt_mul_of_pos_left hu1 (inv_pos.mpr hT_pos),
          mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hT_pos).ne') u.2.2⟩⟩
        left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (by
          dsimp only; rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hT_pos.ne',
            Complex.ofReal_one, one_mul])
        right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (by
          dsimp only; rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hT_pos.ne',
            Complex.ofReal_one, one_mul])
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact ⟨h1.trans h2⟩
  have homega_with : r.omegaSetWithPoles T = ⋃ p ∈ r.poleFinset, U p := by
    ext z; rw [ComplexRatMap.mem_omegaSetWithPoles_iff, ComplexRatMap.mem_omegaSet_iff]; constructor
    · rintro (hp | ⟨_, w, hw, hwT⟩)
      · exact Set.mem_biUnion hp (hU_mem z hp)
      · have hz_not_K : z ∉ K := fun hzK ↦ by
          have hle := hM₀ z hzK; have hnorm_eq : normEv z = ‖w‖ := by simp [normEv, hw]
          linarith
        simp only [K, Set.mem_compl_iff, not_not, Set.mem_iUnion] at hz_not_K
        obtain ⟨p, hp, u, hu, rfl⟩ := hz_not_K
        have hu_tgt : u ∈ (eOf p).target :=
          (heOf p hp).2.2.2.2 (Metric.closedBall_subset_closedBall (hradOf p hp).2.1
            (Metric.ball_subset_closedBall hu))
        have hz_src : (eOf p).symm u ∈ (eOf p).source := (eOf p).map_target hu_tgt
        have hev := (heOf p hp).2.2.1 ((eOf p).symm u) hz_src
        have hez0 : eOf p ((eOf p).symm u) ≠ 0 := fun h0 ↦ by
          rw [h0, OnePoint.invChart_symm_zero] at hev
          exact OnePoint.coe_ne_infty w (hw.symm.trans hev)
        rw [hw, OnePoint.invChart_symm_of_ne_zero hez0, OnePoint.coe_eq_coe] at hev
        have hez_eq : eOf p ((eOf p).symm u) = w⁻¹ := by
          calc eOf p ((eOf p).symm u) = ((eOf p ((eOf p).symm u))⁻¹)⁻¹ := (inv_inv _).symm
            _ = w⁻¹ := congrArg Inv.inv hev.symm
        refine Set.mem_biUnion hp ⟨eOf p ((eOf p).symm u), ?_, (eOf p).left_inv hz_src⟩
        rw [Metric.mem_ball, dist_zero_right, hez_eq, norm_inv]; exact inv_strictAnti₀ hT_pos hwT
    · intro hz; obtain ⟨p, hp, hzU⟩ := Set.mem_iUnion₂.mp hz
      by_cases hzp : z = p
      · exact Or.inl (hzp ▸ hp)
      · refine Or.inr ⟨?_, ?_⟩
        · exact fun hq ↦ Set.disjoint_left.mp (hN_disj p hp z hq (Ne.symm hzp))
            (hU_cl_sub_NO p hp (subset_closure hzU)).1 (hN_open z hq).2
        · have hz_not_pole : z ∉ (r.poleFinset : Set (OnePoint ℂ)) := fun hq ↦
            Set.disjoint_left.mp (hN_disj p hp z hq (Ne.symm hzp))
              (hU_cl_sub_NO p hp (subset_closure hzU)).1 (hN_open z hq).2
          obtain ⟨hev, hez_ball⟩ := hU_eq_U₀_eval p hp z hzU
          have hez0 : eOf p z ≠ 0 := fun h0 ↦ hz_not_pole
            (by rw [Finset.mem_coe, r.mem_poleFinset, hev, h0, OnePoint.invChart_symm_zero])
          refine ⟨(eOf p z)⁻¹, by rw [hev, OnePoint.invChart_symm_of_ne_zero hez0], ?_⟩
          rw [norm_inv]
          exact lt_inv_of_lt_inv₀ (norm_pos_iff.mpr hez0)
            (by simpa [Metric.mem_ball, dist_zero_right] using hez_ball)
  have homega : r.omegaSet T = ⋃ p ∈ r.poleFinset, (U p \ {p}) := by
    ext z; constructor
    · intro hz
      have hzin : z ∈ r.omegaSetWithPoles T :=
        (ComplexRatMap.mem_omegaSetWithPoles_iff r T z).mpr (Or.inr hz)
      rw [homega_with] at hzin
      obtain ⟨p, hp, hzU⟩ := Set.mem_iUnion₂.mp hzin
      have hnp : z ∉ (r.poleFinset : Set (OnePoint ℂ)) :=
        ((ComplexRatMap.mem_omegaSet_iff r T z).mp hz).1
      exact Set.mem_biUnion hp ⟨hzU, fun hzp ↦ hnp (hzp ▸ hp)⟩
    · intro hz; obtain ⟨p, hp, hzU, hzp⟩ := Set.mem_iUnion₂.mp hz
      have hzin : z ∈ r.omegaSetWithPoles T := by rw [homega_with]; exact Set.mem_biUnion hp hzU
      rcases (ComplexRatMap.mem_omegaSetWithPoles_iff r T z).mp hzin with hqp | hz_om
      · exact False.elim (Set.disjoint_left.mp (hN_disj p hp z hqp (Ne.symm hzp))
          (hU_cl_sub_NO p hp (subset_closure hzU)).1 (hN_open z hqp).2)
      · exact hz_om
  refine ⟨U, fun p hp ↦ ⟨hU_open p hp, hU_conn p hp, hU_mem p hp,
      (hU_cl_sub_NO p hp).trans (Set.inter_subset_right.trans interior_subset)⟩,
    fun p hp q hq hpq ↦ (hN_disj p hp q hq hpq).mono
      ((hU_cl_sub_NO p hp).trans Set.inter_subset_left)
      ((hU_cl_sub_NO q hq).trans Set.inter_subset_left),
    homega_with, homega, fun p hp ↦ ⟨(hU_open p hp).sdiff isClosed_singleton, hU_punc_conn p hp,
      hU_punc_homeo p hp⟩, fun a ha p hp ↦ ?_⟩
  have ha0 : a ≠ 0 := norm_pos_iff.mp (hT_pos.trans ha)
  have hainv_ball : a⁻¹ ∈ Metric.ball (0 : ℂ) T⁻¹ := by
    rw [Metric.mem_ball, dist_zero_right, norm_inv]; exact inv_strictAnti₀ hT_pos ha
  have hainv_tgt : a⁻¹ ∈ (eOf p).target :=
    hU_ball_sub_tgt p hp (Metric.ball_subset_closedBall hainv_ball)
  let z₀ := (eOf p).symm a⁻¹
  have hz₀_U : z₀ ∈ U p := ⟨a⁻¹, hainv_ball, rfl⟩
  have hz₀_ne : z₀ ≠ p := fun hEq ↦ by
    have := congrArg (eOf p) hEq
    rw [(eOf p).right_inv hainv_tgt, (heOf p hp).2.1] at this; exact inv_ne_zero ha0 this
  have hz₀_eval : r.eval z₀ = (a : OnePoint ℂ) := by
    obtain ⟨hev, _⟩ := hU_eq_U₀_eval p hp z₀ hz₀_U
    rw [hev, (eOf p).right_inv hainv_tgt, OnePoint.invChart_symm_of_ne_zero (inv_ne_zero ha0),
      inv_inv]
  refine ⟨z₀, ⟨⟨hz₀_U, hz₀_ne⟩, hz₀_eval⟩, fun z ⟨⟨hzU, _⟩, hz_eval⟩ ↦ ?_⟩
  obtain ⟨hev, _⟩ := hU_eq_U₀_eval p hp z hzU
  have hez0 : eOf p z ≠ 0 := fun h0 ↦ by
    rw [h0, OnePoint.invChart_symm_zero] at hev
    exact OnePoint.coe_ne_infty a (hz_eval.symm.trans hev)
  rw [hev, OnePoint.invChart_symm_of_ne_zero hez0, OnePoint.coe_eq_coe] at hz_eval
  have hez_eq : eOf p z = a⁻¹ := by
    calc eOf p z = ((eOf p z)⁻¹)⁻¹ := (inv_inv _).symm
      _ = a⁻¹ := congrArg Inv.inv hz_eval
  have hz_src : z ∈ (eOf p).source := by
    rcases hzU with ⟨w, hw, rfl⟩
    exact (eOf p).map_target (hU_ball_sub_tgt p hp (Metric.ball_subset_closedBall hw))
  calc z = (eOf p).symm (eOf p z) := ((eOf p).left_inv hz_src).symm
    _ = z₀ := congrArg (eOf p).symm hez_eq

end ComplexRatMap

end Papers.arxiv_2211_05046
