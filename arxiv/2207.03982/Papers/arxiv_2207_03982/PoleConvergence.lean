module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael W. Fisher, Gabriela Hug, Florian
   Dörfler, "Approximation by Simple Poles -- Part I: Density and Geometric Convergence Rate in
   Hardy Space", arXiv:2207.03982 (v1), https://arxiv.org/abs/2207.03982. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03982.PoleSelection
public import Papers.arxiv_2207_03982.SpiralCovering

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Equivalence of Space-Filling and Geometric Convergence and Spiral Convergence Rate

Formalizes compact metric equivalence between Kuratowski and Hausdorff set convergence, sub-ball
cardinality growth for space-filling pole sequences, equivalence of space-filling and geometric
convergence, uniform closed-ball truncation and plant-pole separation, and the Archimedes spiral
geometric convergence rate $1 / n^{1/2}$ from `arXiv:2207.03982v1`, proved under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2207.03982».tendstoSetKuratowski_iff_tendsto_hausdorffDist`: compact metric
  equivalence of Kuratowski set convergence and Hausdorff-distance convergence.
- `Papers.«arxiv-2207.03982».IsSpaceFilling.eventually_card_filter_norm_le`,
  `Papers.«arxiv-2207.03982».IsSpaceFilling.exhibitsGeometricConvergence`,
  `Papers.«arxiv-2207.03982».ExhibitsGeometricConvergence.isSpaceFilling`,
  `Papers.«arxiv-2207.03982».isSpaceFilling_iff_exhibitsGeometricConvergence`: sub-ball pole count
  and equivalence of space-filling and geometric convergence.
- `Papers.«arxiv-2207.03982».IsSpaceFilling.exists_truncated_uniform`,
  `Papers.«arxiv-2207.03982».ExhibitsGeometricConvergence.exists_truncated_uniform`: uniform
  closed-ball truncation preserving `poleMaxDist` and satisfying `AssumptionA2`–`AssumptionA5`.
- `Papers.«arxiv-2207.03982».spiralPoleSeq`,
  `Papers.«arxiv-2207.03982».poleMaxDist_spiralPoleSet_le`,
  `Papers.«arxiv-2207.03982».geometricConvergenceRate_spiralPoleSeq`,
  `Papers.«arxiv-2207.03982».isSpaceFilling_spiralPoleSeq`,
  `Papers.«arxiv-2207.03982».tendsto_hausdorffDist_spiralPoleSet`,
  `Papers.«arxiv-2207.03982».exists_truncated_spiralPoleSet_uniform`: Archimedes spiral rate and
  uniform truncation.

## Source correspondence

- `part1_v2.tex`, lines 653–655:
  `tendstoSetKuratowski_iff_tendsto_hausdorffDist`
- `part1_v2.tex`, Lemma 1 (`\label{lem:equiv}`, lines 834–839,
  2159–2240): `IsSpaceFilling.exhibitsGeometricConvergence`,
  `ExhibitsGeometricConvergence.isSpaceFilling`, `isSpaceFilling_iff_exhibitsGeometricConvergence`
- `part1_v2.tex`, Theorem 4 (`\label{thm:spiral}`, lines 1024–1036,
  2962–3070): `spiralPoleSeq`, `isPoleSequence_spiralPoleSeq`, `poleMaxDist_spiralPoleSet_le`,
  `geometricConvergenceRate_spiralPoleSeq`, `isSpaceFilling_spiralPoleSeq`,
  `tendsto_hausdorffDist_spiralPoleSet`, `exists_truncated_spiralPoleSet_uniform`
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_2207_03982

/-! ### Compact Metric Equivalence of Kuratowski and Hausdorff Set Convergence -/

section CompactHausdorffKuratowski

private lemma exists_strictMono_of_frequently {P : ℕ → Prop} (hP : ∃ᶠ n in atTop, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P (φ k) := by
  have hstep : ∀ m : ℕ, ∃ n > m, P n := fun m ↦ by
    obtain ⟨n, hn, hp⟩ := frequently_atTop.mp hP (m + 1); exact ⟨n, Nat.lt_of_succ_le hn, hp⟩
  have h0 : ∃ n, P n := by obtain ⟨n, -, hp⟩ := frequently_atTop.mp hP 0; exact ⟨n, hp⟩
  let φ : ℕ → ℕ := Nat.rec h0.choose fun _ prev ↦ (hstep prev).choose
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ (hstep (φ k)).choose_spec.1, fun k ↦ ?_⟩
  cases k <;> [exact h0.choose_spec; exact (hstep (φ _)).choose_spec.2]

private lemma tendsto_hausdorffDist_of_tendstoSetKuratowski {U : Type*} [MetricSpace U]
    [CompactSpace U] {S : ℕ → Set U} {T : Set U} (hK : TendstoSetKuratowski S T) :
    Tendsto (fun n : ℕ ↦ Metric.hausdorffDist (S n) T) atTop (𝓝 0) := by
  obtain ⟨hliminf, hlimsup⟩ := tendstoSetKuratowski_iff.mp hK
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq₀⟩ := hnot
  have hhalf : 0 < ε / 2 := half_pos hε
  have hfreq : ∃ᶠ n in atTop, (∃ x ∈ S n, ε / 2 < Metric.infDist x T) ∨
      (∃ y ∈ T, ε / 2 < Metric.infDist y (S n)) := by
    refine (frequently_atTop.mpr hfreq₀).mono fun n hn ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg] at hn
    have hlt : ε / 2 < Metric.hausdorffDist (S n) T := by linarith
    by_contra! hboth
    exact hlt.not_ge (hausdorffDist_le_of_subset_epsNeighborhood hhalf.le
      (fun x hx ↦ mem_epsNeighborhood_iff.mpr (hboth.1 x hx))
      (fun y hy ↦ mem_epsNeighborhood_iff.mpr (hboth.2 y hy)))
  rcases Filter.frequently_or_distrib.mp hfreq with hfreqS | hfreqT
  · obtain ⟨φ, hφ, hφ_spec⟩ := exists_strictMono_of_frequently hfreqS
    choose u hu_mem hu_dist using hφ_spec
    obtain ⟨x, -, ψ, hψ, huψ⟩ := isCompact_univ.tendsto_subseq fun k ↦ mem_univ (u k)
    have hx_mem : x ∈ T := by
      rw [← hlimsup, TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq]
      exact ⟨φ ∘ ψ, u ∘ ψ, hφ.comp hψ, huψ, fun k ↦ hu_mem (ψ k)⟩
    have hx_inf : Metric.infDist x T = 0 := Metric.infDist_zero_of_mem hx_mem
    have hcont : Tendsto (fun k ↦ Metric.infDist (u (ψ k)) T) atTop (𝓝 0) :=
      hx_inf ▸ (Metric.continuous_infDist_pt T).tendsto x |>.comp huψ
    obtain ⟨k, hk⟩ := ((tendsto_order.mp hcont).2 (ε / 2) hhalf).exists
    exact hk.not_ge (hu_dist (ψ k)).le
  · obtain ⟨φ, hφ, hφ_spec⟩ := exists_strictMono_of_frequently hfreqT
    choose y hy_mem hy_dist using hφ_spec
    obtain ⟨y₀, -, ψ, hψ, hyψ⟩ := isCompact_univ.tendsto_subseq fun k ↦ mem_univ (y k)
    have hy₀_mem : y₀ ∈ T := (hlimsup ▸ TopologicalSpace.isClosed_seqSetLimsup S).mem_of_tendsto
      hyψ (Eventually.of_forall fun k ↦ hy_mem (ψ k))
    have hy₀_liminf : y₀ ∈ TopologicalSpace.seqSetLiminf S := hliminf.symm ▸ hy₀_mem
    have hq : 0 < ε / 4 := by positivity
    have hev₁ : ∀ᶠ k in atTop, Metric.infDist y₀ (S (φ (ψ k))) < ε / 4 :=
      ((hφ.comp hψ).tendsto_atTop.eventually
        (TopologicalSpace.mem_seqSetLiminf_iff_eventually_nonempty_and_infDist_lt.mp
          hy₀_liminf (ε / 4) hq)).mono fun _ h ↦ h.2
    obtain ⟨k, hk₁, hk₂⟩ := (hev₁.and (Metric.tendsto_nhds.mp hyψ (ε / 4) hq)).exists
    dsimp only [Function.comp_apply] at hk₂
    have hlip := Metric.infDist_le_infDist_add_dist (x := y (ψ k)) (y := y₀) (s := S (φ (ψ k)))
    linarith [hy_dist (ψ k)]

private lemma tendstoSetKuratowski_of_tendsto_hausdorffDist {U : Type*} [MetricSpace U]
    [CompactSpace U] {S : ℕ → Set U} (hS : ∀ ⦃n : ℕ⦄, 1 ≤ n → (S n).Nonempty)
    {T : Set U} (hT_ne : T.Nonempty) (hT_cl : IsClosed T)
    (hH : Tendsto (fun n : ℕ ↦ Metric.hausdorffDist (S n) T) atTop (𝓝 0)) :
    TendstoSetKuratowski S T := by
  have hbT : Bornology.IsBounded T := isCompact_univ.isBounded.subset (subset_univ T)
  have hbS : ∀ n, Bornology.IsBounded (S n) :=
    fun n ↦ isCompact_univ.isBounded.subset (subset_univ (S n))
  have hsub_inf : T ⊆ TopologicalSpace.seqSetLiminf S := fun x hx ↦ by
    rw [TopologicalSpace.mem_seqSetLiminf_iff_eventually_nonempty_and_infDist_lt]; intro ε hε
    filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hH).2 ε hε] with n hn hlt
    obtain ⟨y, hy, hyd⟩ := exists_mem_dist_lt_of_hausdorffDist_lt (hS hn) (hbS n) hbT hlt hx
    exact ⟨hS hn, (Metric.infDist_lt_iff (hS hn)).mpr ⟨y, hy, hyd⟩⟩
  have hsub_sup : TopologicalSpace.seqSetLimsup S ⊆ T := fun x hx ↦ by
    obtain ⟨φ, u, hφ, hu_lim, hu_mem⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hx
    rw [hT_cl.mem_iff_infDist_zero hT_ne]; refine le_antisymm ?_ Metric.infDist_nonneg
    by_contra! hpos; set ε : ℝ := Metric.infDist x T; have hhalf : 0 < ε / 2 := half_pos hpos
    obtain ⟨k, hk₁, hk₂⟩ := ((Metric.tendsto_nhds.mp hu_lim (ε / 2) hhalf).and
      (hφ.tendsto_atTop.eventually ((tendsto_order.mp hH).2 (ε / 2) hhalf))).exists
    obtain ⟨y, hy, hyd⟩ := exists_mem_dist_lt_of_hausdorffDist_lt hT_ne hbT (hbS (φ k))
      (Metric.hausdorffDist_comm.trans_lt hk₂) (hu_mem k)
    linarith [Metric.infDist_le_dist_of_mem (x := x) hy,
      dist_triangle x (u k) y, dist_comm x (u k)]
  have hinf_sup := TopologicalSpace.seqSetLiminf_subset_seqSetLimsup S
  exact tendstoSetKuratowski_iff.mpr ⟨subset_antisymm (hinf_sup.trans hsub_sup) hsub_inf,
    subset_antisymm hsub_sup (hsub_inf.trans hinf_sup)⟩

/-- On a compact metric space `U`, Kuratowski set convergence `TendstoSetKuratowski S T` of a
sequence of nonempty subsets `S n` (`n ≥ 1`) to a nonempty closed set `T` is equivalent to
convergence `Metric.hausdorffDist (S n) T → 0`. -/
theorem tendstoSetKuratowski_iff_tendsto_hausdorffDist {U : Type*} [MetricSpace U] [CompactSpace U]
    {S : ℕ → Set U} (hS : ∀ ⦃n : ℕ⦄, 1 ≤ n → (S n).Nonempty)
    {T : Set U} (hT_ne : T.Nonempty) (hT_cl : IsClosed T) :
    TendstoSetKuratowski S T ↔ Tendsto (fun n : ℕ ↦ Metric.hausdorffDist (S n) T) atTop (𝓝 0) :=
  ⟨tendsto_hausdorffDist_of_tendstoSetKuratowski,
    tendstoSetKuratowski_of_tendsto_hausdorffDist hS hT_ne hT_cl⟩

end CompactHausdorffKuratowski

/-! ### Space-Filling Sub-Ball Cardinality, Equivalence, and Uniform Truncation -/

section SpaceFillingAndEquivalence

private lemma exists_subset_card_dist_le_of_hausdorffDist_lt {P : Finset ℂ} (hP_ne : P.Nonempty)
    (hP_disk : (P : Set ℂ) ⊆ Complex.openUnitDisk) {q : ℂ} (hq : q ∈ Complex.openUnitDisk)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ)
    (hH : Metric.hausdorffDist (P : Set ℂ) Complex.closedUnitDisk <
      min (min (ε / 2) ((1 - ‖q‖) / 2) / ((m : ℝ) + 1) / 2) (ε / 2)) :
    ∃ B ⊆ P, B.card = m ∧ ∀ p ∈ B, dist p q ≤ ε := by
  classical
  have hq_norm : ‖q‖ < 1 := Complex.mem_openUnitDisk_iff.mp hq
  set η : ℝ := min (ε / 2) ((1 - ‖q‖) / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε) (by linarith)
  set δ : ℝ := η / ((m : ℝ) + 1); have hδ_pos : 0 < δ := div_pos hη_pos (by positivity)
  set τ : ℝ := min (δ / 2) (ε / 2)
  let x : Fin m → ℂ := fun i ↦ q + ((((i.1 : ℝ) + 1) * δ : ℝ) : ℂ)
  have hx_dist_q : ∀ i : Fin m, dist (x i) q ≤ η := fun i ↦ by
    have hi_nn : 0 ≤ ((i.1 : ℝ) + 1) * δ := mul_nonneg (by positivity) hδ_pos.le
    have hi_le : (i.1 : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast le_trans i.2 (Nat.le_succ m)
    rw [dist_eq_norm, show x i - q = ((((i.1 : ℝ) + 1) * δ : ℝ) : ℂ) by simp [x],
      Complex.norm_real, Real.norm_of_nonneg hi_nn]
    exact (mul_le_mul_of_nonneg_right hi_le hδ_pos.le).trans_eq (mul_div_cancel₀ η (by positivity))
  have hx_disk : ∀ i : Fin m, x i ∈ Complex.closedUnitDisk := fun i ↦ by
    rw [Complex.mem_closedUnitDisk_iff]
    have htr : ‖x i‖ ≤ ‖q‖ + dist (x i) q := by simpa [dist_eq_norm] using norm_add_le q (x i - q)
    linarith [hx_dist_q i, min_le_right (ε / 2) ((1 - ‖q‖) / 2)]
  have hbP : Bornology.IsBounded (P : Set ℂ) :=
    Complex.isCompact_closedUnitDisk.isBounded.subset (hP_disk.trans Metric.ball_subset_closedBall)
  have hex : ∀ i : Fin m, ∃ p ∈ P, dist (x i) p < τ := fun i ↦ by
    obtain ⟨p, hp, hdp⟩ := exists_mem_dist_lt_of_hausdorffDist_lt (Finset.coe_nonempty.mpr hP_ne)
      hbP Complex.isCompact_closedUnitDisk.isBounded hH (hx_disk i)
    exact ⟨p, Finset.mem_coe.mp hp, hdp⟩
  choose f hfP hf_dist using hex
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have hsep : δ ≤ dist (x i) (x j) := by
      have hdiff : x i - x j = (((((i.1 : ℝ) - (j.1 : ℝ)) * δ) : ℝ) : ℂ) := by
        dsimp only [x]; push_cast; ring
      rw [dist_eq_norm, hdiff, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hδ_pos]
      have h1 : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
        · have hle : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
          rw [abs_of_nonpos (by linarith)]; linarith
        · have hle : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
          rw [abs_of_nonneg (by linarith)]; linarith
      nlinarith
    have hlt_i : dist (x i) (f i) < δ / 2 := (hf_dist i).trans_le (min_le_left _ _)
    have hlt_j : dist (x j) (f j) < δ / 2 := (hf_dist j).trans_le (min_le_left _ _)
    have htr : dist (x i) (x j) ≤ dist (x i) (f i) + dist (x j) (f j) := by
      simpa [hij, dist_comm (f j)] using dist_triangle (x i) (f i) (x j)
    linarith
  refine ⟨Finset.univ.image f, Finset.image_subset_iff.mpr fun i _ ↦ hfP i,
    by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin], fun p hp ↦ ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  have h1 : dist (f i) (x i) < ε / 2 :=
    dist_comm (f i) (x i) ▸ (hf_dist i).trans_le (min_le_right _ _)
  linarith [dist_triangle (f i) (x i) q, hx_dist_q i, min_le_left (ε / 2) ((1 - ‖q‖) / 2)]

/-- For any space-filling pole sequence `P`, any positive radius `r > 0`, and any multiplicity `m`,
`P n ∩ closedBall 0 r` eventually contains at least `m` distinct poles. -/
theorem IsSpaceFilling.eventually_card_filter_norm_le {P : ℕ → Finset ℂ}
    (hP : IsSpaceFilling P) {r : ℝ} (hr : 0 < r) (m : ℕ) :
    ∀ᶠ n in atTop, m ≤ ((P n).filter fun p ↦ ‖p‖ ≤ r).card := by
  rw [isSpaceFilling_def, isPoleSequence_def] at hP; obtain ⟨hP_seq, hP_lim⟩ := hP
  set τ : ℝ := min (min (r / 2) ((1 - ‖(0 : ℂ)‖) / 2) / ((m : ℝ) + 1) / 2) (r / 2)
  have hτ_pos : 0 < τ := by
    have h1 : 0 < min (r / 2) ((1 - ‖(0 : ℂ)‖) / 2) := lt_min (half_pos hr) (by simp)
    dsimp only [τ]; positivity
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hP_lim).2 τ hτ_pos] with n hn hlt
  obtain ⟨hPn_ne, hPn_disk, -⟩ := hP_seq hn
  obtain ⟨B, hBP, hBcard, hBdist⟩ :=
    exists_subset_card_dist_le_of_hausdorffDist_lt hPn_ne hPn_disk (by simp) hr m hlt
  exact hBcard ▸ Finset.card_le_card fun p hp ↦
    Finset.mem_filter.mpr ⟨hBP hp, by simpa using hBdist p hp⟩

/-- Every space-filling sequence of poles exhibits geometric convergence on
`StrictlyProperTransferFun mHat nHat`. -/
theorem IsSpaceFilling.exhibitsGeometricConvergence {mHat nHat : Type*} [Fintype mHat]
    [Fintype nHat] {P : ℕ → Finset ℂ} (hP : IsSpaceFilling P) :
    ExhibitsGeometricConvergence mHat nHat P := by
  rw [isSpaceFilling_def] at hP; obtain ⟨hP_pole, hP_lim⟩ := hP
  rw [exhibitsGeometricConvergence_def]; refine ⟨hP_pole, fun S ↦ ?_⟩
  rw [isPoleSequence_def] at hP_pole
  rcases eq_or_ne S 0 with rfl | hS; · simp
  have hQ_ne : S.poles.Nonempty := S.poles_nonempty_iff.mpr hS
  rw [Metric.tendsto_atTop]; intro ε' hε'
  set ε : ℝ := ε' / 2; have hε : 0 < ε := half_pos hε'
  set M : ℕ := S.maxPoleMultiplicity
  let τ : ℂ → ℝ := fun q ↦ min (min (ε / 2) ((1 - ‖q‖) / 2) / ((M : ℝ) + 1) / 2) (ε / 2)
  have hτ_pos : ∀ q ∈ S.poles, 0 < τ q := fun q hq ↦ by
    have hq1 : ‖q‖ < 1 := Complex.mem_openUnitDisk_iff.mp (S.poles_subset_openUnitDisk hq)
    have h1 : 0 < min (ε / 2) ((1 - ‖q‖) / 2) := lt_min (half_pos hε) (by linarith)
    dsimp only [τ]; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    ((tendsto_order.mp hP_lim).2 (S.poles.inf' hQ_ne τ) ((Finset.lt_inf'_iff hQ_ne).mpr hτ_pos)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hH_lt⟩ := hN n hn; obtain ⟨hPn_ne, hPn_disk, -⟩ := hP_pole hn1
  have hle : poleMaxDist S (P n) ≤ ε := by
    rw [poleMaxDist_le_iff hε.le]; intro q hq; rw [poleApproxDist_def]
    obtain ⟨B, hBP, hBcard, hBdist⟩ := exists_subset_card_dist_le_of_hausdorffDist_lt hPn_ne
      hPn_disk (S.poles_subset_openUnitDisk hq) hε M (hH_lt.trans_le (Finset.inf'_le τ hq))
    have hcard : min (S.poleMultiplicity q) (P n).card ≤ B.card :=
      (min_le_left _ _).trans ((S.poleMultiplicity_le_maxPoleMultiplicity q).trans hBcard.symm.le)
    exact (poleSetMaxDist_le_of_isClosestPoleSubset
      (closestPoles_isClosestPoleSubset (P n) q (S.poleMultiplicity q)) hBP hcard).trans
      ((poleSetMaxDist_le_iff hε.le).mpr hBdist)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (poleMaxDist_nonneg S (P n))]
  exact hle.trans_lt (half_lt_self hε')

/-- For nonempty input and output dimensions, every pole sequence exhibiting geometric convergence
is space-filling. -/
theorem ExhibitsGeometricConvergence.isSpaceFilling {mHat nHat : Type*} [Fintype mHat]
    [Fintype nHat] [Nonempty mHat] [Nonempty nHat] {P : ℕ → Finset ℂ}
    (hP : ExhibitsGeometricConvergence mHat nHat P) : IsSpaceFilling P := by
  classical
  rw [exhibitsGeometricConvergence_def] at hP; obtain ⟨hP_pole, hP_geom⟩ := hP
  rw [isSpaceFilling_def]; refine ⟨hP_pole, Metric.tendsto_atTop.mpr fun ε' hε' ↦ ?_⟩
  rw [isPoleSequence_def] at hP_pole
  set ε : ℝ := ε' / 2; have hε : 0 < ε := half_pos hε'
  set ρ : ℝ := 1 - min (ε / 4) (1 / 2)
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith [min_le_right (ε / 4) (1 / 2)]
  have hρ_lt : ρ < 1 := by
    have hgt : 0 < min (ε / 4) (1 / 2) := lt_min (by positivity) (by norm_num)
    dsimp only [ρ]; linarith
  have h1_sub_ρ : 1 - ρ ≤ ε / 4 := by
    dsimp only [ρ]
    exact (by ring : 1 - (1 - min (ε / 4) (1 / 2)) = min (ε / 4) (1 / 2)).trans_le
      (min_le_left _ _)
  obtain ⟨S₀, hS₀_sub, hS₀_fin, hS₀_cov⟩ :=
    (isCompact_closedBall (0 : ℂ) ρ).elim_finite_subcover_image
      (fun c _ ↦ Metric.isOpen_ball (x := c) (ε := ε / 4))
      (fun z hz ↦ mem_iUnion₂.mpr ⟨z, hz, Metric.mem_ball_self (by positivity)⟩)
  let Q₀ : Finset ℂ := hS₀_fin.toFinset; let Q : Finset ℂ := Q₀ ∪ Q₀.image star
  have hQ_disk : (Q : Set ℂ) ⊆ Complex.openUnitDisk := fun q hq ↦ by
    rw [Complex.mem_openUnitDisk_iff]
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hq) with hq0 | hqs
    · exact (mem_closedBall_zero_iff.mp (hS₀_sub (hS₀_fin.mem_toFinset.mp hq0))).trans_lt hρ_lt
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hqs
      exact (norm_star c).trans_lt
        ((mem_closedBall_zero_iff.mp (hS₀_sub (hS₀_fin.mem_toFinset.mp hc))).trans_lt hρ_lt)
  have hQ_conj : ∀ q ∈ Q, star q ∈ Q := fun q hq ↦ by
    rcases Finset.mem_union.mp hq with hq0 | hqs
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem star hq0)
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hqs
      rw [star_star]; exact Finset.mem_union_left _ hc
  let S : StrictlyProperTransferFun mHat nHat :=
    simplePoleTransferFun_of_conjClosed Q hQ_disk hQ_conj
  have hS_poles : S.poles = Q := poles_simplePoleTransferFun_of_conjClosed Q hQ_disk hQ_conj
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1).and ((tendsto_order.mp (hP_geom S)).2 (ε / 4) (by positivity)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hD_lt⟩ := hN n hn; obtain ⟨hPn_ne, hPn_disk, -⟩ := hP_pole hn1
  have hH_le : Metric.hausdorffDist (P n : Set ℂ) Complex.closedUnitDisk ≤ ε := by
    refine hausdorffDist_le_of_subset_epsNeighborhood hε.le
      ((hPn_disk.trans Metric.ball_subset_closedBall).trans (self_subset_epsNeighborhood _ hε.le))
      fun z hz ↦ ?_
    rw [mem_epsNeighborhood_iff]
    have hz_norm : ‖z‖ ≤ 1 := Complex.mem_closedUnitDisk_iff.mp hz
    let w : ℂ := (ρ : ℂ) * z
    have hw_ball : w ∈ Metric.closedBall (0 : ℂ) ρ := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      exact mul_le_of_le_one_right hρ_pos.le hz_norm
    have hzw : dist z w ≤ ε / 4 := by
      rw [dist_eq_norm, show z - w = ((1 - ρ : ℝ) : ℂ) * z by dsimp only [w]; push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact (mul_le_of_le_one_right (by linarith) hz_norm).trans h1_sub_ρ
    obtain ⟨q, hqS₀, hwq⟩ := mem_iUnion₂.mp (hS₀_cov hw_ball)
    have hqQ : q ∈ Q := Finset.mem_union_left _ (hS₀_fin.mem_toFinset.mpr hqS₀)
    have hmult1 : S.poleMultiplicity q = 1 :=
      poleMultiplicity_simplePoleTransferFun_of_conjClosed Q hQ_disk hQ_conj hqQ
    have happrox_lt : poleApproxDist S (P n) q < ε / 4 :=
      (poleMaxDist_lt_iff (by positivity)).mp hD_lt q (hS_poles ▸ hqQ)
    obtain ⟨p, hp_cp⟩ : (closestPoles (P n) q (S.poleMultiplicity q)).Nonempty :=
      Finset.card_pos.mp (by rw [card_closestPoles, hmult1, min_eq_left hPn_ne.card_pos]; omega)
    have hpP : p ∈ P n := closestPoles_subset (P n) q (S.poleMultiplicity q) hp_cp
    have hpq : dist p q < ε / 4 :=
      (dist_le_poleSetMaxDist hp_cp).trans_lt (poleApproxDist_def S (P n) q ▸ happrox_lt)
    have hzp : dist z p ≤ ε := by
      linarith [Metric.mem_ball.mp hwq, dist_triangle z w p, dist_triangle w q p, dist_comm p q]
    exact (Metric.infDist_le_dist_of_mem (Finset.mem_coe.mpr hpP)).trans hzp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
  exact hH_le.trans_lt (half_lt_self hε')

/-- For nonempty input and output dimensions, a pole sequence `P` is space-filling if and only if
it exhibits geometric convergence on `StrictlyProperTransferFun mHat nHat`. -/
theorem isSpaceFilling_iff_exhibitsGeometricConvergence {mHat nHat : Type*} [Fintype mHat]
    [Fintype nHat] [Nonempty mHat] [Nonempty nHat] {P : ℕ → Finset ℂ} :
    IsSpaceFilling P ↔ ExhibitsGeometricConvergence mHat nHat P :=
  ⟨IsSpaceFilling.exhibitsGeometricConvergence, ExhibitsGeometricConvergence.isSpaceFilling⟩

/-- Uniform closed-ball truncation and plant-pole separation for any space-filling pole sequence:
for every `S` and finite plant-pole set `σ ⊆ Complex.openUnitDisk`, there exist `rHat ∈ (0, 1)`,
`δ > 0`, and `N ≥ 1` such that for all `n ≥ N`, `P_n = (P n).filter (‖·‖ ≤ rHat)` satisfies
`PolesInClosedBall` and `AssumptionA2`–`AssumptionA5`, preserves or improves `poleMaxDist`, and
achieves plant separation at least `δ`. -/
theorem IsSpaceFilling.exists_truncated_uniform {mHat nHat : Type*} [Fintype mHat] [Fintype nHat]
    {P : ℕ → Finset ℂ} (hP : IsSpaceFilling P)
    (S : StrictlyProperTransferFun mHat nHat) (σ : Finset ℂ)
    (hσ : (σ : Set ℂ) ⊆ Complex.openUnitDisk) :
    ∃ (rHat δ : ℝ) (N : ℕ), 1 ≤ N ∧ 0 < rHat ∧ rHat < 1 ∧ 0 < δ ∧ ∀ ⦃n : ℕ⦄, N ≤ n →
      let P_n := (P n).filter fun p ↦ ‖p‖ ≤ rHat
      PolesInClosedBall P_n rHat ∧ AssumptionA2 S P_n ∧ AssumptionA3 P_n ∧ AssumptionA4 S P_n ∧
        poleMaxDist S P_n ≤ poleMaxDist S (P n) ∧
        AssumptionA5 S P_n σ (fun q ↦ closestPoles P_n q (S.poleMultiplicity q)) ∧
        δ ≤ plantSeparationDelta S σ (fun q ↦ closestPoles P_n q (S.poleMultiplicity q)) := by
  classical
  obtain ⟨r₀, hr⟩ := (assumptionA1_def S.poles).mp
    (assumptionA1_iff_subset_openUnitDisk.mpr S.poles_subset_openUnitDisk)
  obtain ⟨hr₀_pos, hr₀_lt, hq_le_r₀⟩ := polesInClosedBall_def S.poles r₀ ▸ hr
  set rHat : ℝ := (r₀ + 1) / 2
  have hrHat_pos : 0 < rHat := by dsimp only [rHat]; linarith
  have hrHat_lt : rHat < 1 := by dsimp only [rHat]; linarith
  let pairs := (S.poles ×ˢ σ).filter fun x : ℂ × ℂ ↦ x.2 ≠ x.1
  let η : ℝ := if hp : pairs.Nonempty then pairs.inf' hp (fun x ↦ dist x.2 x.1) else 2
  have hη_pos : 0 < η := by
    dsimp only [η]; split_ifs with hp
    · exact (Finset.lt_inf'_iff hp).mpr fun x hx ↦ dist_pos.mpr (Finset.mem_filter.mp hx).2
    · norm_num
  set δ : ℝ := min (η / 2) 1; have hδ_pos : 0 < δ := lt_min (half_pos hη_pos) one_pos
  set τ : ℝ := min ((1 - r₀) / 2) (min 1 (η / 2))
  have hτ_pos : 0 < τ := lt_min (by linarith) (lt_min one_pos (half_pos hη_pos))
  have hgeom := hP.exhibitsGeometricConvergence (mHat := mHat) (nHat := nHat)
  rw [exhibitsGeometricConvergence_def, isPoleSequence_def] at hgeom
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    (((tendsto_order.mp (hgeom.2 S)).2 τ hτ_pos).and
      (hP.eventually_card_filter_norm_le hrHat_pos S.maxPoleMultiplicity)))
  refine ⟨rHat, δ, max N 1, le_max_right N 1, hrHat_pos, hrHat_lt, hδ_pos, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hD_lt_τ, hcard_ge⟩ := hN n ((le_max_left N 1).trans hn)
  obtain ⟨-, -, hPn_conj⟩ := hgeom.1 hn1; rw [assumptionA3_def] at hPn_conj
  set P_n := (P n).filter fun p ↦ ‖p‖ ≤ rHat
  have hD_le_Pn : poleMaxDist S P_n ≤ poleMaxDist S (P n) :=
    poleMaxDist_filter_norm_le fun q hq ↦ by
      have hD_gap := hD_lt_τ.le.trans (min_le_left _ _)
      dsimp only [rHat]; linarith [mem_closedBall_zero_iff.mp (hq_le_r₀ hq)]
  have hD_lt_η2 : poleMaxDist S P_n < η / 2 :=
    hD_le_Pn.trans_lt (hD_lt_τ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  let Psub : ℂ → Finset ℂ := fun q ↦ closestPoles P_n q (S.poleMultiplicity q)
  have hsep_pt : ∀ q ∈ S.poles, ∀ lam ∈ σ, lam ≠ q →
      ∀ p ∈ Psub q, η / 2 < dist lam p := fun q hq lam hlam hne p hp ↦ by
    have hmem_pair : (q, lam) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq, hlam⟩, hne⟩
    have hη_le : η ≤ dist lam q := by
      dsimp only [η]; rw [dite_eq_left ⟨(q, lam), hmem_pair⟩]
      exact Finset.inf'_le (fun x : ℂ × ℂ ↦ dist x.2 x.1) hmem_pair
    have hpq : dist p q < η / 2 := ((poleApproxDist_def S P_n q ▸ dist_le_poleSetMaxDist hp).trans
      (poleApproxDist_le_poleMaxDist P_n hq)).trans_lt hD_lt_η2
    linarith [dist_triangle lam p q]
  refine ⟨polesInClosedBall_def P_n rHat ▸ ⟨hrHat_pos, hrHat_lt, fun p hp ↦
      mem_closedBall_zero_iff.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2⟩,
    assumptionA2_def S P_n ▸ hcard_ge,
    assumptionA3_def P_n ▸ fun p hp ↦ Finset.mem_filter.mpr
      ⟨hPn_conj p (Finset.mem_filter.mp hp).1, (norm_star p).trans_le (Finset.mem_filter.mp hp).2⟩,
    assumptionA4_def S P_n ▸
      hD_le_Pn.trans_lt (hD_lt_τ.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
    hD_le_Pn,
    assumptionA5_def S P_n σ Psub ▸
      ⟨hσ, fun q _ ↦ closestPoles_isClosestPoleSubset P_n q (S.poleMultiplicity q),
        fun q hq lam hlam hne hmem ↦
          by linarith [dist_self lam ▸ hsep_pt q hq lam hlam hne lam hmem]⟩,
    le_plantSeparationDelta (min_le_right _ _) fun q hq lam hlam hne ↦ ?_⟩
  have hmq_pos : 0 < S.poleMultiplicity q := (S.poleMultiplicity_pos_iff q).mpr hq
  have hmq_le : S.poleMultiplicity q ≤ P_n.card :=
    (S.poleMultiplicity_le_maxPoleMultiplicity q).trans hcard_ge
  have hsub_ne : (Psub q : Set ℂ).Nonempty := Finset.coe_nonempty.mpr
    (Finset.card_pos.mp (by rw [card_closestPoles, min_eq_left hmq_le]; exact hmq_pos))
  exact (min_le_left _ _).trans ((Metric.le_infDist hsub_ne).mpr fun p hp_mem ↦
    (hsep_pt q hq lam hlam hne p (Finset.mem_coe.mp hp_mem)).le)

/-- Uniform closed-ball truncation and plant-pole separation for any pole sequence exhibiting
geometric convergence on `StrictlyProperTransferFun mHat nHat` (valid without `[Nonempty]`
assumptions on `mHat` or `nHat`, since `S = 0` is handled directly and `S ≠ 0` witnesses nonempty
dimensions). -/
theorem ExhibitsGeometricConvergence.exists_truncated_uniform {mHat nHat : Type*} [Fintype mHat]
    [Fintype nHat] {P : ℕ → Finset ℂ} (hP : ExhibitsGeometricConvergence mHat nHat P)
    (S : StrictlyProperTransferFun mHat nHat) (σ : Finset ℂ)
    (hσ : (σ : Set ℂ) ⊆ Complex.openUnitDisk) :
    ∃ (rHat δ : ℝ) (N : ℕ), 1 ≤ N ∧ 0 < rHat ∧ rHat < 1 ∧ 0 < δ ∧ ∀ ⦃n : ℕ⦄, N ≤ n →
      let P_n := (P n).filter fun p ↦ ‖p‖ ≤ rHat
      PolesInClosedBall P_n rHat ∧ AssumptionA2 S P_n ∧ AssumptionA3 P_n ∧ AssumptionA4 S P_n ∧
        poleMaxDist S P_n ≤ poleMaxDist S (P n) ∧
        AssumptionA5 S P_n σ (fun q ↦ closestPoles P_n q (S.poleMultiplicity q)) ∧
        δ ≤ plantSeparationDelta S σ (fun q ↦ closestPoles P_n q (S.poleMultiplicity q)) := by
  rcases eq_or_ne S 0 with rfl | hS
  · have hP_pole : IsPoleSequence P := (exhibitsGeometricConvergence_def mHat nHat P ▸ hP).1
    rw [isPoleSequence_def] at hP_pole
    refine ⟨1 / 2, 1, 1, le_rfl, by norm_num, by norm_num, one_pos, fun n hn ↦ ?_⟩
    obtain ⟨-, -, hPn_conj⟩ := hP_pole hn; rw [assumptionA3_def] at hPn_conj
    set P_n := (P n).filter fun p ↦ ‖p‖ ≤ (1 / 2 : ℝ)
    refine ⟨polesInClosedBall_def P_n (1 / 2) ▸ ⟨by norm_num, by norm_num, fun p hp ↦
        mem_closedBall_zero_iff.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2⟩,
      by rw [assumptionA2_def, (StrictlyProperTransferFun.maxPoleMultiplicity_eq_zero_iff 0).mpr
        rfl]; exact Nat.zero_le _,
      assumptionA3_def P_n ▸ fun p hp ↦ Finset.mem_filter.mpr
        ⟨hPn_conj p (Finset.mem_filter.mp hp).1,
          (norm_star p).trans_le (Finset.mem_filter.mp hp).2⟩,
      by rw [assumptionA4_def]; simp, by simp,
      by rw [assumptionA5_def]; refine ⟨hσ, fun q hq ↦ ?_, fun q hq ↦ ?_⟩ <;> simp at hq,
      le_plantSeparationDelta le_rfl fun q hq ↦ by simp at hq⟩
  · obtain ⟨q₀, hq₀⟩ := S.poles_nonempty_iff.mpr hS
    obtain ⟨i₀, j₀, -⟩ := (S.mem_poles_iff q₀).mp hq₀
    have : Nonempty mHat := ⟨i₀⟩; have : Nonempty nHat := ⟨j₀⟩
    exact hP.isSpaceFilling.exists_truncated_uniform S σ hσ

end SpaceFillingAndEquivalence

/-! ### Archimedes Spiral Convergence Rate and Space-Filling -/

section SpiralConvergence

private lemma poleMaxDist_le_two_of_subset_openUnitDisk {mHat nHat : Type*} [Fintype mHat]
    [Fintype nHat] (S : StrictlyProperTransferFun mHat nHat) {P : Finset ℂ}
    (hP : (P : Set ℂ) ⊆ Complex.openUnitDisk) : poleMaxDist S P ≤ 2 := by
  rw [poleMaxDist_le_iff zero_le_two]; intro q hq
  rw [poleApproxDist_def, poleSetMaxDist_le_iff zero_le_two]; intro p hp
  have hp1 := Complex.mem_openUnitDisk_iff.mp (hP (closestPoles_subset P q _ hp))
  have hq1 := Complex.mem_openUnitDisk_iff.mp (S.poles_subset_openUnitDisk hq)
  linarith [dist_le_norm_add_norm p q]

/-- `1`-indexed Archimedes spiral pole sequence agreeing with `spiralPoleSet n` for all `n ≥ 2` and
padded by `spiralPoleSet 2` for `n < 2`. -/
def spiralPoleSeq (n : ℕ) : Finset ℂ := spiralPoleSet (max n 2)

/-- Definitional expansion of `spiralPoleSeq`. -/
theorem spiralPoleSeq_def (n : ℕ) : spiralPoleSeq n = spiralPoleSet (max n 2) := by rfl

/-- For `n ≥ 2`, `spiralPoleSeq n` coincides with `spiralPoleSet n`. -/
@[simp] theorem spiralPoleSeq_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    spiralPoleSeq n = spiralPoleSet n := by
  rw [spiralPoleSeq_def, max_eq_left hn]

/-- `spiralPoleSeq` is a valid pole sequence (`IsPoleSequence`). -/
theorem isPoleSequence_spiralPoleSeq : IsPoleSequence spiralPoleSeq := by
  rw [isPoleSequence_def]; intro n _; rw [spiralPoleSeq_def]
  have hm : 2 ≤ max n 2 := le_max_right n 2
  refine ⟨spiralPoleSet_nonempty hm, spiralPoleSet_subset_openUnitDisk hm, ?_⟩
  rw [assumptionA3_def]; exact fun p hp ↦ (star_mem_spiralPoleSet_iff (max n 2) p).mpr hp

/-- For every `S : StrictlyProperTransferFun mHat nHat` and integer `n ≥ 2`,
`poleMaxDist S (spiralPoleSet n) ≤ √π * (1 + S.maxPoleMultiplicity) / n ^ (1 / 2)`. -/
theorem poleMaxDist_spiralPoleSet_le {mHat nHat : Type*} [Fintype mHat] [Fintype nHat]
    (S : StrictlyProperTransferFun mHat nHat) {n : ℕ} (hn : 2 ≤ n) :
    poleMaxDist S (spiralPoleSet n) ≤
      Real.sqrt Real.pi * (1 + (S.maxPoleMultiplicity : ℝ)) / (n : ℝ) ^ (1 / 2 : ℝ) := by
  set B : ℝ := Real.sqrt Real.pi * (1 + (S.maxPoleMultiplicity : ℝ)) / (n : ℝ) ^ (1 / 2 : ℝ)
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  rw [poleMaxDist_le_iff hB_nn]; intro q hq
  have hq_disk : q ∈ Complex.openUnitDisk := S.poles_subset_openUnitDisk hq
  have hmq_pos : 1 ≤ S.poleMultiplicity q :=
    Nat.succ_le_of_lt ((S.poleMultiplicity_pos_iff q).mpr hq)
  have hmq_max : S.poleMultiplicity q ≤ S.maxPoleMultiplicity :=
    S.poleMultiplicity_le_maxPoleMultiplicity q
  by_cases hle : S.poleMultiplicity q ≤ 2 * n - 2
  · rw [poleApproxDist_def]
    obtain ⟨A, hA_sub, hA_card, hA_dist⟩ :=
      exists_subset_spiralPoleSet_card_dist_lt hn hq_disk hmq_pos hle
    have hcard : min (S.poleMultiplicity q) (spiralPoleSet n).card ≤ A.card :=
      (min_le_left _ _).trans hA_card.symm.le
    refine (poleSetMaxDist_le_of_isClosestPoleSubset
      (closestPoles_isClosestPoleSubset (spiralPoleSet n) q (S.poleMultiplicity q))
      hA_sub hcard).trans ((poleSetMaxDist_le_iff hB_nn).mpr fun p hp ↦ ?_)
    have hp_lt := (hA_dist p hp).le
    rw [two_pi_mul_spiralConst_two_mul_sub_two hn] at hp_lt
    have hm_le : (S.poleMultiplicity q : ℝ) + 1 ≤ 1 + (S.maxPoleMultiplicity : ℝ) := by
      linarith [show (S.poleMultiplicity q : ℝ) ≤ S.maxPoleMultiplicity from
        Nat.cast_le.mpr hmq_max]
    calc dist p q
        ≤ ((S.poleMultiplicity q : ℝ) + 1) * (Real.sqrt Real.pi / (n : ℝ) ^ (1 / 2 : ℝ)) := hp_lt
      _ ≤ (1 + (S.maxPoleMultiplicity : ℝ)) * (Real.sqrt Real.pi / (n : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hm_le (by positivity)
      _ = B := by dsimp only [B]; ring
  · have hge_cast : 2 * (n : ℝ) ≤ 1 + (S.maxPoleMultiplicity : ℝ) := by
      have hc : ((2 * n : ℕ) : ℝ) ≤ ((S.maxPoleMultiplicity + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      push_cast at hc; linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have htwo_le_B : 2 ≤ B := by
      have hB_ge : 2 * Real.sqrt (Real.pi * (n : ℝ)) ≤ B := by
        dsimp only [B]; rw [← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le]
        calc 2 * (Real.sqrt Real.pi * Real.sqrt (n : ℝ))
            = Real.sqrt Real.pi * (2 * (n : ℝ)) / Real.sqrt (n : ℝ) := by
                have hsq := Real.mul_self_sqrt hn_pos.le
                field_simp [Real.sqrt_ne_zero'.mpr hn_pos]; linarith
          _ ≤ Real.sqrt Real.pi * (1 + (S.maxPoleMultiplicity : ℝ)) / Real.sqrt (n : ℝ) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hge_cast (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      have hsqrt_gt : 1 ≤ Real.sqrt (Real.pi * (n : ℝ)) := by
        rw [← Real.sqrt_one]; refine Real.sqrt_le_sqrt ?_
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [Real.pi_gt_three]
      linarith
    exact ((poleApproxDist_le_poleMaxDist (spiralPoleSet n) hq).trans
      (poleMaxDist_le_two_of_subset_openUnitDisk S (spiralPoleSet_subset_openUnitDisk hn))).trans
      htwo_le_B

/-- The Archimedes spiral pole sequence `spiralPoleSeq` has geometric convergence rate `1 / 2` with
explicit constant `√π * (1 + S.maxPoleMultiplicity)`. -/
theorem geometricConvergenceRate_spiralPoleSeq {mHat nHat : Type*} [Fintype mHat] [Fintype nHat] :
    GeometricConvergenceRate mHat nHat spiralPoleSeq (1 / 2) := by
  rw [geometricConvergenceRate_def]
  refine ⟨isPoleSequence_spiralPoleSeq, by norm_num, fun S ↦ ?_⟩
  let cS : ℝ := Real.sqrt Real.pi * (1 + (S.maxPoleMultiplicity : ℝ))
  refine ⟨cS, by dsimp only [cS]; positivity, fun n hn ↦ ?_⟩
  by_cases hn2 : 2 ≤ n
  · simpa [spiralPoleSeq_of_two_le hn2, cS] using poleMaxDist_spiralPoleSet_le S hn2
  · have hn1 : n = 1 := by omega
    subst hn1; rw [spiralPoleSeq_def, Nat.cast_one, Real.one_rpow, div_one]
    rcases eq_or_ne S 0 with rfl | hS
    · rw [poleMaxDist_zero]; dsimp only [cS]; positivity
    · have hm1 : (1 : ℝ) ≤ (S.maxPoleMultiplicity : ℝ) :=
        by exact_mod_cast Nat.succ_le_of_lt (S.maxPoleMultiplicity_pos_iff.mpr hS)
      have hsqrt_gt : 1 ≤ Real.sqrt Real.pi := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
      exact (poleMaxDist_le_two_of_subset_openUnitDisk S
        (spiralPoleSet_subset_openUnitDisk (le_rfl : 2 ≤ 2))).trans (by dsimp only [cS]; nlinarith)

/-- The Archimedes spiral pole sequence `spiralPoleSeq` is space-filling. -/
theorem isSpaceFilling_spiralPoleSeq : IsSpaceFilling spiralPoleSeq :=
  (geometricConvergenceRate_spiralPoleSeq
    (mHat := Fin 1) (nHat := Fin 1)).exhibitsGeometricConvergence.isSpaceFilling

/-- The Hausdorff distance from the unpadded spiral pole selection `spiralPoleSet n` to
`Complex.closedUnitDisk` tends to `0` as `n → ∞`. -/
theorem tendsto_hausdorffDist_spiralPoleSet :
    Tendsto (fun n : ℕ ↦ Metric.hausdorffDist (spiralPoleSet n : Set ℂ) Complex.closedUnitDisk)
      atTop (𝓝 0) := by
  refine (isSpaceFilling_def spiralPoleSeq ▸ isSpaceFilling_spiralPoleSeq).2.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn; rw [spiralPoleSeq_of_two_le hn]

/-- Uniform closed-ball truncation and plant-pole separation for the Archimedes spiral pole
selection: for every transfer function `S` and finite plant-pole set `σ ⊆ Complex.openUnitDisk`,
there exist `rHat ∈ (0, 1)`, `δ > 0`, and `N ≥ 2` such that for all `n ≥ N`,
`P_n = (spiralPoleSet n).filter (‖·‖ ≤ rHat)` satisfies `PolesInClosedBall` and
`AssumptionA2`–`AssumptionA5`, preserves the `O(n ^ (-1/2))` geometric error bound, and maintains
uniform plant separation `δ`. -/
theorem exists_truncated_spiralPoleSet_uniform {mHat nHat : Type*} [Fintype mHat] [Fintype nHat]
    (S : StrictlyProperTransferFun mHat nHat) (σ : Finset ℂ)
    (hσ : (σ : Set ℂ) ⊆ Complex.openUnitDisk) :
    ∃ (rHat δ : ℝ) (N : ℕ), 2 ≤ N ∧ 0 < rHat ∧ rHat < 1 ∧ 0 < δ ∧
      ∀ ⦃n : ℕ⦄, N ≤ n →
        let P_n := (spiralPoleSet n).filter fun p ↦ ‖p‖ ≤ rHat
        PolesInClosedBall P_n rHat ∧ AssumptionA2 S P_n ∧ AssumptionA3 P_n ∧ AssumptionA4 S P_n ∧
          poleMaxDist S P_n ≤
            Real.sqrt Real.pi * (1 + (S.maxPoleMultiplicity : ℝ)) / (n : ℝ) ^ (1 / 2 : ℝ) ∧
          AssumptionA5 S P_n σ (fun q ↦ closestPoles P_n q (S.poleMultiplicity q)) ∧
          δ ≤ plantSeparationDelta S σ (fun q ↦ closestPoles P_n q (S.poleMultiplicity q)) := by
  obtain ⟨rHat, δ, N₀, -, hrHat_pos, hrHat_lt, hδ_pos, hN₀⟩ :=
    isSpaceFilling_spiralPoleSeq.exists_truncated_uniform S σ hσ
  refine ⟨rHat, δ, max N₀ 2, le_max_right N₀ 2, hrHat_pos, hrHat_lt, hδ_pos, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_right N₀ 2).trans hn
  obtain ⟨h1, h2, h3, h4, hD, h5, h6⟩ :=
    spiralPoleSeq_of_two_le hn2 ▸ hN₀ ((le_max_left N₀ 2).trans hn)
  exact ⟨h1, h2, h3, h4, hD.trans (poleMaxDist_spiralPoleSet_le S hn2), h5, h6⟩

end SpiralConvergence

end Papers.arxiv_2207_03982
