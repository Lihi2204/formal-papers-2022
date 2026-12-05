module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shusen Ding, Dylan Helliwell, Gavin Pandya,
   Arya Yae, "Further Study on Domains and Quasihyperbolic Distances", arXiv:2207.08039v1,
   https://arxiv.org/abs/2207.08039. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08039.DiskAndRooms
public import Papers.arxiv_2207_08039.EssentialTubesCore
public import Papers.arxiv_2207_08039.RoomsAndHalls

/-!
# Essential Tubes, Quasihyperbolic Lower Bounds, and Counterexamples

Formalization of Section 3 of Ding, Helliwell, Pandya, and Yae (*Further
Study on Domains and Quasihyperbolic Distances*, `arXiv:2207.08039v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_08039.Tube`, `Papers.arxiv_2207_08039.Tube.localCoord`,
  `Papers.arxiv_2207_08039.Tube.toSet`, `Papers.arxiv_2207_08039.Tube.ends`,
  `Papers.arxiv_2207_08039.Tube.wall`, `Papers.arxiv_2207_08039.Tube.slice`: oriented
  Euclidean tubes and their local cylinder coordinates, ends, walls, and slices (in
  `EssentialTubesCore`).
* `Papers.arxiv_2207_08039.IsEssentialTube`,
  `Papers.arxiv_2207_08039.boundaryDist_le_of_mem_essentialTube`: essential tubes for a domain
  $\Omega$ and the upper bound $\delta_\Omega(z) \le r$ on $\Omega_T$ (in `EssentialTubesCore`).
* `Papers.arxiv_2207_08039.lintegral_quasihyperbolicDist_rpow_ge_of_isEssentialTube`,
  `Papers.arxiv_2207_08039.not_isLsAveraging_of_essentialTubes`,
  `Papers.arxiv_2207_08039.essentialTubeSum`,
  `Papers.arxiv_2207_08039.not_isLsAveraging_of_essentialTubeSum_eq_top`: lower bound on the $L^s$
  quasihyperbolic integral over an essential tube and divergence criteria for ruling out
  `MeasureTheory.IsLsAveraging` (in `EssentialTubesCore`).
* `Papers.arxiv_2207_08039.roomsAndHalls`,
  `Papers.arxiv_2207_08039.not_isPoincareDomain_roomsAndHalls`,
  `Papers.arxiv_2207_08039.not_isLsAveraging_roomsAndHalls`: bounded connected planar
  rooms-and-halls domain failing both $p$-Poincaré ($1 \le p < \infty$) and $L^s$-averaging
  ($1 \le s$) (in `RoomsAndHalls`).
* `Papers.arxiv_2207_08039.diskAndRooms`,
  `Papers.arxiv_2207_08039.isPoincareDomain_diskAndRooms`,
  `Papers.arxiv_2207_08039.not_isLsAveraging_diskAndRooms`: bounded star-shaped planar
  disk-and-rooms domain that is $p$-Poincaré for all $1 \le p < \infty$ yet fails $L^s$-averaging
  for every $1 \le s$ (in `DiskAndRooms`).
* `Papers.arxiv_2207_08039.quasihyperbolicEDist_eq_top_of_notMem_right`,
  `Papers.arxiv_2207_08039.quasihyperbolicDist_eq_zero_of_notMem_right`,
  `Papers.arxiv_2207_08039.exists_essentialTube_quasihyperbolicEDist_eq_top`: formal witnesses
  that `quasihyperbolicEDist ΩT z z₀ = ⊤` (and `.toReal` totalizes to `0`) when `z₀ ∈ Ω \ ΩT`.

## Source correspondence

* Section 3.1 of `domains.tex`: `Tube`, `IsEssentialTube`.
* Section 3.2, first theorem and Corollary :
  `lintegral_quasihyperbolicDist_rpow_ge_of_isEssentialTube`,
  `not_isLsAveraging_of_essentialTubes`, `essentialTubeSum`,
  `not_isLsAveraging_of_essentialTubeSum_eq_top`.
* Section 3.3, Examples 1 and 2: `roomsAndHalls`, `not_isPoincareDomain_roomsAndHalls`,
  `not_isLsAveraging_roomsAndHalls`, `diskAndRooms`, `isPoincareDomain_diskAndRooms`,
  `not_isLsAveraging_diskAndRooms`.

## Formalization Notes

* In Section 3.2 of `domains.tex` (first theorem display), the
  displayed integrand literally writes $k(z, z_0; \Omega_T)$ even though $z_0 \in \Omega \setminus
  \Omega_T$. The proof actually bounds $k(z, z_0; \Omega)$
  (`lintegral_quasihyperbolicDist_rpow_ge_of_isEssentialTube`); with $k(z, z_0; \Omega_T)$, no
  admissible curve in $\Omega_T$ reaches $z_0 \notin \Omega_T$
  (`quasihyperbolicEDist_eq_top_of_notMem_right`), and under `.toReal` totalization the displayed
  integral vanishes (`exists_essentialTube_quasihyperbolicEDist_eq_top`).
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace Papers.arxiv_2207_08039

section EssentialTubeIntegrandErratum

/-- When `z₀ ∉ ΩT`, no admissible curve in `ΩT` reaches `z₀`, so
`Metric.quasihyperbolicEDist ΩT z z₀ = ⊤`. -/
theorem quasihyperbolicEDist_eq_top_of_notMem_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ΩT : Set E} {z z₀ : E} (hz₀ : z₀ ∉ ΩT) :
    quasihyperbolicEDist ΩT z z₀ = ⊤ := by
  rw [quasihyperbolicEDist_def]
  simp only [iInf_eq_top]
  intro γ _ h1 _ hmem
  exact False.elim (hz₀ (h1 ▸ hmem 1 (right_mem_Icc.mpr zero_le_one)))

/-- Under `.toReal` totalization, `Metric.quasihyperbolicDist ΩT z z₀ = 0` whenever `z₀ ∉ ΩT`. -/
theorem quasihyperbolicDist_eq_zero_of_notMem_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ΩT : Set E} {z z₀ : E} (hz₀ : z₀ ∉ ΩT) :
    quasihyperbolicDist ΩT z z₀ = 0 := by
  rw [quasihyperbolicDist_def, quasihyperbolicEDist_eq_top_of_notMem_right hz₀, ENNReal.toReal_top]

/-- Concrete planar essential-tube witness (`Ω = (-1, 2) × (-1, 1)`, `T = [0, 1] × [-2, 2]`,
`ΩT = [0, 1] × (-1, 1)`, `z₀ = (-1/2, 0) ∈ Ω \ ΩT`) demonstrating that for every `z ∈ ΩT`,
`quasihyperbolicEDist ΩT z z₀ = ⊤` while the `.toReal`-totalized integral of
`quasihyperbolicDist ΩT z z₀` over `ΩT` vanishes and violates the positive lower bound. -/
theorem exists_essentialTube_quasihyperbolicEDist_eq_top :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (T : Tube 1)
      (ΩT : Set (EuclideanSpace ℝ (Fin 2))) (c : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)),
      IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧ Ωᶜ.Nonempty ∧
      IsEssentialTube Ω T ΩT c ∧ z₀ ∈ Ω \ ΩT ∧
      (∀ z ∈ ΩT, quasihyperbolicEDist ΩT z z₀ = ⊤) ∧
      ∫⁻ z in ΩT, ENNReal.ofReal (quasihyperbolicDist ΩT z z₀) ^ (1 : ℝ) ∂volume <
        ENNReal.ofReal (c * T.r ^ 2 * (T.l / T.r) ^ ((1 : ℝ) + 1) / (2 : ℝ) ^ ((1 : ℝ) + 1)) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := openBox ![-1, -1] ![2, 1]
  let T : Tube 1 :=
    { l := 1, r := 2, hl := zero_lt_one, hr := zero_lt_two,
      origin := 0, orient := LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) }
  let ΩT : Set (EuclideanSpace ℝ (Fin 2)) := T.toSet ∩ Ω
  let c : ℝ := (unitBallVol 1)⁻¹
  let z₀ : EuclideanSpace ℝ (Fin 2) := !₂[-1 / 2, 0]
  have hmemΩ : ∀ z : EuclideanSpace ℝ (Fin 2),
      z ∈ Ω ↔ (-1 < z 0 ∧ z 0 < 2) ∧ (-1 < z 1 ∧ z 1 < 1) :=
    fun z ↦ by simp [Ω, mem_openBox, Fin.forall_fin_two]
  have hcoord : ∀ z : EuclideanSpace ℝ (Fin 2),
      (T.localCoord z).1 = z 0 ∧ ‖(T.localCoord z).2‖ = |z 1| := fun z ↦ by
    refine ⟨by simp [Tube.localCoord_apply, T]; rfl, ?_⟩
    rw [Tube.localCoord_apply, EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    simp only [T, sub_zero, splitFirstEquiv_symm_snd, Fin.succ_zero_eq_one, Real.norm_eq_abs,
      sq_abs, Real.sqrt_sq_eq_abs]
    rfl
  have hmemΩT : ∀ z : EuclideanSpace ℝ (Fin 2),
      z ∈ ΩT ↔ (0 ≤ z 0 ∧ z 0 ≤ 1) ∧ (-1 < z 1 ∧ z 1 < 1) := fun z ↦ by
    rw [mem_inter_iff, Tube.mem_toSet, hmemΩ, (hcoord z).1, mem_Icc, mem_closedBall,
      dist_zero_right, (hcoord z).2]
    change ((0 ≤ z 0 ∧ z 0 ≤ 1) ∧ |z 1| ≤ 2) ∧ (-1 < z 0 ∧ z 0 < 2) ∧ (-1 < z 1 ∧ z 1 < 1) ↔ _
    exact ⟨fun ⟨⟨hx, _⟩, _, hy⟩ ↦ ⟨hx, hy⟩,
      fun ⟨hx, hy⟩ ↦ ⟨⟨hx, abs_le.mpr ⟨by linarith, by linarith⟩⟩, ⟨by linarith, by linarith⟩, hy⟩⟩
  have hconvΩ : Convex ℝ Ω := by
    intro x hx y hy a b ha hb hab
    rw [hmemΩ] at hx hy ⊢
    rcases ha.eq_or_lt with rfl | ha_pos; · simpa [show b = 1 by linarith] using hy
    rcases hb.eq_or_lt with rfl | hb_pos; · simpa [show a = 1 by linarith] using hx
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hcomb : ∀ u : ℝ, u = a * u + b * u := fun u ↦ by linear_combination -u * hab
    exact ⟨⟨by linarith [hcomb (-1), mul_lt_mul_of_pos_left hx.1.1 ha_pos,
        mul_lt_mul_of_pos_left hy.1.1 hb_pos],
      by linarith [hcomb 2, mul_lt_mul_of_pos_left hx.1.2 ha_pos,
        mul_lt_mul_of_pos_left hy.1.2 hb_pos]⟩,
      ⟨by linarith [hcomb (-1), mul_lt_mul_of_pos_left hx.2.1 ha_pos,
        mul_lt_mul_of_pos_left hy.2.1 hb_pos],
      by linarith [hcomb 1, mul_lt_mul_of_pos_left hx.2.2 ha_pos,
        mul_lt_mul_of_pos_left hy.2.2 hb_pos]⟩⟩
  have h0Ω : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω := (hmemΩ 0).mpr (by simp)
  have hbddΩ : Bornology.IsBounded Ω := by
    refine isBounded_iff_forall_norm_le.mpr ⟨6, fun z hz ↦ ?_⟩
    rw [← dist_zero_right]
    refine (dist_le_of_mem_closedBox (a := ![-1, -1]) (b := ![2, 1]) (L := 3) (by norm_num)
      (fun i ↦ by fin_cases i <;> norm_num) (openBox_subset_closedBox _ _ hz)
      (openBox_subset_closedBox _ _ h0Ω)).trans ?_
    have hsq2 : √(2 : ℝ) ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    push_cast; linarith
  have hcomplΩ : Ωᶜ.Nonempty :=
    ⟨!₂[3, 0], fun h ↦ by have := ((hmemΩ _).mp h).1.2; simp at this; linarith⟩
  have hconvΩT : Convex ℝ ΩT := by
    intro x hx y hy a b ha hb hab
    rw [hmemΩT] at hx hy ⊢
    rcases ha.eq_or_lt with rfl | ha_pos; · simpa [show b = 1 by linarith] using hy
    rcases hb.eq_or_lt with rfl | hb_pos; · simpa [show a = 1 by linarith] using hx
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hcomb : ∀ u : ℝ, u = a * u + b * u := fun u ↦ by linear_combination -u * hab
    exact ⟨⟨by nlinarith [hx.1.1, hy.1.1],
      by linarith [hcomb 1, mul_le_mul_of_nonneg_left hx.1.2 ha,
        mul_le_mul_of_nonneg_left hy.1.2 hb]⟩,
      ⟨by linarith [hcomb (-1), mul_lt_mul_of_pos_left hx.2.1 ha_pos,
        mul_lt_mul_of_pos_left hy.2.1 hb_pos],
      by linarith [hcomb 1, mul_lt_mul_of_pos_left hx.2.2 ha_pos,
        mul_lt_mul_of_pos_left hy.2.2 hb_pos]⟩⟩
  have h0ΩT : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ΩT := (hmemΩT 0).mpr (by simp)
  have hess : IsEssentialTube Ω T ΩT c := by
    refine isEssentialTube_iff.mpr ⟨Subset.rfl, (hconvΩT.isPathConnected ⟨0, h0ΩT⟩).isConnected,
      fun C hC _ hsub ↦ Subset.antisymm hC hsub, ?_, inv_pos.mpr (unitBallVol_pos 1),
      fun t ht ↦ ?_⟩
    · rw [Set.disjoint_left]; intro z hz hw
      have hz' := (hmemΩT z).mp hz
      rw [Tube.mem_wall, mem_sphere, dist_zero_right, (hcoord z).2] at hw
      change _ ∧ |z 1| = 2 at hw
      linarith [abs_lt.mpr hz'.2, hw.2]
    · have hslice : T.slice ΩT t = openBox ![-1] ![1] := by
        ext y; rw [Tube.mem_slice, hmemΩT, mem_openBox, Fin.forall_fin_one]
        have h0 : (T.localCoord.symm (t, y)) 0 = t := by simp [Tube.localCoord_symm_apply, T]
        have h1 : (T.localCoord.symm (t, y)) 1 = y 0 := by simp [Tube.localCoord_symm_apply, T]
        rw [h0, h1]
        exact ⟨fun h ↦ by simpa using h.2, fun hy ↦ ⟨ht, by simpa using hy⟩⟩
      rw [hslice, volume_openBox, Fin.prod_univ_one]
      simp only [Matrix.cons_val_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpos : unitBallVol 1 ≠ 0 := (unitBallVol_pos 1).ne'
      dsimp [c, T]; rw [inv_mul_cancel₀ hpos]; norm_num
  have hz₀ : z₀ ∈ Ω \ ΩT := ⟨(hmemΩ z₀).mpr (by simp [z₀]; norm_num),
    fun h ↦ by have := ((hmemΩT z₀).mp h).1.1; simp [z₀] at this; linarith⟩
  refine ⟨Ω, T, ΩT, c, z₀, isOpen_openBox _ _, (hconvΩ.isPathConnected ⟨0, h0Ω⟩).isConnected,
    hbddΩ, hcomplΩ, hess, hz₀, fun z _ ↦ quasihyperbolicEDist_eq_top_of_notMem_right hz₀.2, ?_⟩
  have hzero : ∫⁻ z in ΩT, ENNReal.ofReal (quasihyperbolicDist ΩT z z₀) ^ (1 : ℝ) ∂volume = 0 := by
    simp [quasihyperbolicDist_eq_zero_of_notMem_right hz₀.2]
  rw [hzero, ENNReal.ofReal_pos]
  have hc_pos : 0 < c := inv_pos.mpr (unitBallVol_pos 1)
  dsimp [T]; positivity

end EssentialTubeIntegrandErratum

end Papers.arxiv_2207_08039

end
