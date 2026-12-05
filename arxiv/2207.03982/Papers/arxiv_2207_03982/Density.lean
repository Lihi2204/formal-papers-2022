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

public import Papers.arxiv_2207_03982.PoleConvergence
public import Papers.arxiv_2207_03982.SimplePoleApprox

/-!
# Density and Uniform Convergence Rates in Hardy Space (`arXiv:2207.03982v1`)

Formalizes the main density theorem (`\label{thm:dens}`), uniform geometric convergence-rate
theorem (`\label{thm:conv}`), and Archimedes spiral $1 / n^{1/2}$ approximation convergence-rate
corollary (`\label{cor:spiral}`) from Section 3 of `arXiv:2207.03982v1`, proved under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2207.03982».exists_simplePoleApprox_tendsto_zero_of_isSpaceFilling`: explicit
  sequence of simple-pole approximants converging in both $\mathcal{H}_2$ and $\mathcal{H}_\infty$
  to any $S \in \frac{1}{z}\mathcal{R}\mathcal{H}_\infty$ along a space-filling pole sequence.
- `Papers.«arxiv-2207.03982».tendstoSetKuratowski_simplePoleApproxSpace_h2`,
  `Papers.«arxiv-2207.03982».tendstoSetKuratowski_simplePoleApproxSpace_hInf`,
  `Papers.«arxiv-2207.03982».tendstoSetKuratowski_simplePoleApproxSpace`: Theorem 2
  (`\label{thm:dens}`), Kuratowski convergence of the simple-pole subspaces $\mathcal{A}_n$ to
  $\frac{1}{z}\mathcal{R}\mathcal{H}_\infty$ with respect to both $d_{\mathcal{H}_2}$ and
  $d_{\mathcal{H}_\infty}$.
- `Papers.«arxiv-2207.03982».exists_simplePole_convergenceRate`,
  `Papers.«arxiv-2207.03982».exists_mem_simplePoleApproxSpace_convergenceRate`: Theorem 3
  (`\label{thm:conv}`), uniform $\mathcal{H}_2$ and $\mathcal{H}_\infty$ approximation rate
  $O(n^{-k})$ for any pole sequence with geometric convergence rate $1 / n^k$ ($k > 0$).
- `Papers.«arxiv-2207.03982».exists_spiral_simplePole_convergenceRate`,
  `Papers.«arxiv-2207.03982».exists_mem_simplePoleApproxSpace_spiral_convergenceRate`: Corollary 1
  (`\label{cor:spiral}`), uniform $1 / n^{1/2}$ approximation rate for the Archimedes spiral pole
  selection `spiralPoleSet n`.

## Source correspondence

- `part1_v2.tex`, Theorem 2 (`\label{thm:dens}`, lines 854–874,
  proof lines 2244–2327): `tendstoSetKuratowski_simplePoleApproxSpace_h2`,
  `tendstoSetKuratowski_simplePoleApproxSpace_hInf`, `tendstoSetKuratowski_simplePoleApproxSpace`
- `part1_v2.tex`, Theorem 3 (`\label{thm:conv}`, lines 887–901,
  proof lines 2331–2401): `exists_simplePole_convergenceRate`,
  `exists_mem_simplePoleApproxSpace_convergenceRate`
- `part1_v2.tex`, Corollary 1 (`\label{cor:spiral}`, lines
  1043–1055, proof lines 3072–3076): `exists_spiral_simplePole_convergenceRate`,
  `exists_mem_simplePoleApproxSpace_spiral_convergenceRate`
-/

public section

noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2207_03982

/-! ### 1. Simple-Pole Density in $\mathcal{H}_2$ and $\mathcal{H}_\infty$ (Theorem 2) -/

section Density

variable {mHat nHat : Type*} [Fintype mHat] [Fintype nHat]

private lemma exists_simplePoleTransferFun_of_subset {P P' : Finset ℂ} (hsub : P' ⊆ P)
    (hP_disk : (P : Set ℂ) ⊆ Complex.openUnitDisk) (hP_conj : ∀ p ∈ P, star p ∈ P)
    (hP'_disk : (P' : Set ℂ) ⊆ Complex.openUnitDisk) (hP'_conj : ∀ p ∈ P', star p ∈ P')
    (G' : ℂ → Matrix mHat nHat ℂ) (hG'_conj : ∀ p ∈ P', G' (star p) = (G' p).map star) :
    ∃ (G : ℂ → Matrix mHat nHat ℂ) (hG_conj : ∀ p ∈ P, G (star p) = (G p).map star),
      simplePoleTransferFun P hP_disk hP_conj G hG_conj =
        simplePoleTransferFun P' hP'_disk hP'_conj G' hG'_conj := by
  classical
  let G : ℂ → Matrix mHat nHat ℂ := fun p ↦ if p ∈ P' then G' p else 0
  have hG_conj : ∀ p ∈ P, G (star p) = (G p).map star := fun p _ ↦ by
    dsimp only [G]; by_cases hp : p ∈ P'
    · have hst : star p ∈ P' := hP'_conj p hp
      simp only [hp, hst, ↓reduceIte, hG'_conj p hp]
    · have hst : star p ∉ P' := fun h ↦ hp (by simpa using hP'_conj (star p) h)
      simp only [hp, hst, ↓reduceIte]; ext i j; simp
  refine ⟨G, hG_conj, ?_⟩
  refine @eq_of_dist_eq_zero _ hInfMetricSpace _ _ ?_
  rw [hInfMetricSpace_dist, distHInf_def]
  refine le_antisymm (hardyHInfNorm_le_of_forall fun z hz ↦ ?_) (hardyHInfNorm_nonneg _)
  have hz1 : 1 ≤ ‖z‖ := (Complex.mem_unitCircleSet_iff.mp hz).ge
  rw [eval_simplePoleTransferFun_of_one_le_norm P hP_disk hP_conj G hG_conj hz1,
    eval_simplePoleTransferFun_of_one_le_norm P' hP'_disk hP'_conj G' hG'_conj hz1]
  have hsum : (∑ p ∈ P, (z - p)⁻¹ • G p) = ∑ p ∈ P', (z - p)⁻¹ • G' p := by
    rw [← Finset.sum_subset hsub fun p _ hp' ↦ by
      dsimp only [G]; simp only [hp', ↓reduceIte, smul_zero]]
    exact Finset.sum_congr rfl fun p hp' ↦ by dsimp only [G]; simp only [hp', ↓reduceIte]
  rw [hsum, sub_self, matrixOpNorm_zero]

/-- For any space-filling pole sequence `P` and any transfer function
`S : StrictlyProperTransferFun mHat nHat`, there exist approximants
`T n ∈ simplePoleApproxSpace mHat nHat (P n)` (explicitly realized via `simplePoleTransferFun (P n)`
for `n ≥ 1`) whose $\mathcal{H}_2$ and $\mathcal{H}_\infty$ distances to `S` both converge to `0`
as `n → ∞`. -/
theorem exists_simplePoleApprox_tendsto_zero_of_isSpaceFilling {P : ℕ → Finset ℂ}
    (hP : IsSpaceFilling P) (S : StrictlyProperTransferFun mHat nHat) :
    ∃ T : ℕ → StrictlyProperTransferFun mHat nHat,
      (∀ n : ℕ, T n ∈ simplePoleApproxSpace mHat nHat (P n)) ∧
      (∀ ⦃n : ℕ⦄, 1 ≤ n → ∃ (hP_disk : (P n : Set ℂ) ⊆ Complex.openUnitDisk)
        (hP_conj : ∀ p ∈ P n, star p ∈ P n) (G : ℂ → Matrix mHat nHat ℂ)
        (hG_conj : ∀ p ∈ P n, G (star p) = (G p).map star),
        T n = simplePoleTransferFun (P n) hP_disk hP_conj G hG_conj) ∧
      Tendsto (fun n : ℕ ↦ distH2 (T n) S) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ distHInf (T n) S) atTop (𝓝 0) := by
  classical
  have hP_seq : IsPoleSequence P := (isSpaceFilling_def P ▸ hP).1
  obtain ⟨rHat, δ, N, hN1, hrHat_pos, hrHat_lt, hδ_pos, htrunc⟩ :=
    hP.exists_truncated_uniform S ∅ (by simp)
  have hhex : ∀ n : ℕ, ∃ T : StrictlyProperTransferFun mHat nHat,
      T ∈ simplePoleApproxSpace mHat nHat (P n) ∧
      (1 ≤ n → ∃ (hP_disk : (P n : Set ℂ) ⊆ Complex.openUnitDisk)
        (hP_conj : ∀ p ∈ P n, star p ∈ P n) (G : ℂ → Matrix mHat nHat ℂ)
        (hG_conj : ∀ p ∈ P n, G (star p) = (G p).map star),
        T = simplePoleTransferFun (P n) hP_disk hP_conj G hG_conj) ∧
      (N ≤ n → distH2 T S ≤ mimoApproxConstH2 S rHat * poleMaxDist S (P n) ∧
        distHInf T S ≤ mimoApproxConstHInf S rHat * poleMaxDist S (P n)) := by
    intro n
    by_cases hn : N ≤ n
    · obtain ⟨hP_ball, hA2, hA3, hA4, hD_le, -, -⟩ := htrunc hn
      obtain ⟨hc2_pos, hcInf_pos, hPn_disk, hPn_conj, G', hG'_conj, hd2, hdInf⟩ :=
        exists_simplePoleApprox_of_polesInClosedBall S hP_ball hA2 hA3 hA4
      obtain ⟨-, hP_disk, hP_conj⟩ := (isPoleSequence_def P).mp hP_seq (hN1.trans hn)
      obtain ⟨G, hG_conj, hT_eq⟩ := exists_simplePoleTransferFun_of_subset
        (Finset.filter_subset _ _) hP_disk ((assumptionA3_def (P n)).mp hP_conj)
        hPn_disk hPn_conj G' hG'_conj
      let T := simplePoleTransferFun (P n) hP_disk ((assumptionA3_def (P n)).mp hP_conj) G hG_conj
      refine ⟨T, simplePoleTransferFun_mem_simplePoleApproxSpace _ _ _ _ _,
        fun _ ↦ ⟨hP_disk, (assumptionA3_def (P n)).mp hP_conj, G, hG_conj, rfl⟩,
        fun _ ↦ ⟨?_, ?_⟩⟩
      · dsimp only [T]; rw [hT_eq]
        exact hd2.trans (mul_le_mul_of_nonneg_left hD_le hc2_pos.le)
      · dsimp only [T]; rw [hT_eq]
        exact hdInf.trans (mul_le_mul_of_nonneg_left hD_le hcInf_pos.le)
    · by_cases hn1 : 1 ≤ n
      · obtain ⟨-, hP_disk, hP_conj⟩ := (isPoleSequence_def P).mp hP_seq hn1
        let T := simplePoleTransferFun (P n) hP_disk ((assumptionA3_def (P n)).mp hP_conj)
          (0 : ℂ → Matrix mHat nHat ℂ) (fun _ _ ↦ by simp)
        exact ⟨T, simplePoleTransferFun_mem_simplePoleApproxSpace _ _ _ _ _,
          fun _ ↦ ⟨hP_disk, (assumptionA3_def (P n)).mp hP_conj, 0, fun _ _ ↦ by simp, rfl⟩,
          fun h ↦ absurd h hn⟩
      · exact ⟨0, zero_mem_simplePoleApproxSpace (P n), fun h ↦ absurd h hn1,
          fun h ↦ absurd h hn⟩
  choose T hT_mem hT_spf hT_bd using hhex
  have hgeom : Tendsto (fun n : ℕ ↦ poleMaxDist S (P n)) atTop (𝓝 0) :=
    ((exhibitsGeometricConvergence_def mHat nHat P).mp
      (IsSpaceFilling.exhibitsGeometricConvergence hP)).2 S
  refine ⟨T, hT_mem, hT_spf, ?_, ?_⟩
  · have hlim : Tendsto (fun n : ℕ ↦ mimoApproxConstH2 S rHat * poleMaxDist S (P n))
        atTop (𝓝 (mimoApproxConstH2 S rHat * 0)) := hgeom.const_mul _
    rw [mul_zero] at hlim
    exact squeeze_zero'
      (Eventually.of_forall fun n ↦ by rw [distH2_def]; exact hardyH2Norm_nonneg _)
      ((eventually_ge_atTop N).mono fun n hn ↦ (hT_bd n hn).1) hlim
  · have hlim : Tendsto (fun n : ℕ ↦ mimoApproxConstHInf S rHat * poleMaxDist S (P n))
        atTop (𝓝 (mimoApproxConstHInf S rHat * 0)) := hgeom.const_mul _
    rw [mul_zero] at hlim
    exact squeeze_zero'
      (Eventually.of_forall fun n ↦ by rw [distHInf_def]; exact hardyHInfNorm_nonneg _)
      ((eventually_ge_atTop N).mono fun n hn ↦ (hT_bd n hn).2) hlim

private lemma tendstoSetKuratowski_univ_of_exists_tendsto
    {M : MetricSpace (StrictlyProperTransferFun mHat nHat)} {P : ℕ → Finset ℂ}
    (hconv : ∀ S : StrictlyProperTransferFun mHat nHat,
      ∃ T : ℕ → StrictlyProperTransferFun mHat nHat,
        (∀ n : ℕ, T n ∈ simplePoleApproxSpace mHat nHat (P n)) ∧
        Tendsto (fun n : ℕ ↦ @Dist.dist _ M.toDist (T n) S) atTop (𝓝 0)) :
    @TendstoSetKuratowski _ M.toUniformSpace.toTopologicalSpace
      (fun n : ℕ ↦ simplePoleApproxSpace mHat nHat (P n)) Set.univ := by
  let _inst : MetricSpace (StrictlyProperTransferFun mHat nHat) := M
  have hsub_inf : (Set.univ : Set (StrictlyProperTransferFun mHat nHat)) ⊆
      TopologicalSpace.seqSetLiminf (fun n ↦ simplePoleApproxSpace mHat nHat (P n)) := by
    intro S _
    obtain ⟨T, hT_mem, hT_dist⟩ := hconv S
    rw [TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto]
    exact ⟨T, tendsto_iff_dist_tendsto_zero.mpr hT_dist, Eventually.of_forall hT_mem⟩
  have hinf_eq : TopologicalSpace.seqSetLiminf (fun n ↦ simplePoleApproxSpace mHat nHat (P n)) =
      Set.univ :=
    Set.eq_univ_of_univ_subset hsub_inf
  have hsup_eq : TopologicalSpace.seqSetLimsup (fun n ↦ simplePoleApproxSpace mHat nHat (P n)) =
      Set.univ :=
    Set.eq_univ_of_univ_subset
      (hinf_eq ▸ TopologicalSpace.seqSetLiminf_subset_seqSetLimsup
        (fun n ↦ simplePoleApproxSpace mHat nHat (P n)))
  exact tendstoSetKuratowski_iff.mpr ⟨hinf_eq, hsup_eq⟩

/-- Theorem 2 (`\label{thm:dens}`), $\mathcal{H}_2$ metric: for any space-filling pole sequence
`P`, `simplePoleApproxSpace mHat nHat (P n)` converges in the Kuratowski sense to `Set.univ`
($\frac{1}{z}\mathcal{R}\mathcal{H}_\infty$) with respect to `h2MetricSpace`. -/
theorem tendstoSetKuratowski_simplePoleApproxSpace_h2 {P : ℕ → Finset ℂ}
    (hP : IsSpaceFilling P) :
    @TendstoSetKuratowski _ (@UniformSpace.toTopologicalSpace _ h2MetricSpace.toUniformSpace)
      (fun n : ℕ ↦ simplePoleApproxSpace mHat nHat (P n)) Set.univ :=
  tendstoSetKuratowski_univ_of_exists_tendsto (M := h2MetricSpace) fun S ↦ by
    obtain ⟨T, hT_mem, -, hT2, -⟩ := exists_simplePoleApprox_tendsto_zero_of_isSpaceFilling hP S
    exact ⟨T, hT_mem, by simpa only [h2MetricSpace_dist] using hT2⟩

/-- Theorem 2 (`\label{thm:dens}`), $\mathcal{H}_\infty$ metric: for any space-filling pole
sequence `P`, `simplePoleApproxSpace mHat nHat (P n)` converges in the Kuratowski sense to
`Set.univ` ($\frac{1}{z}\mathcal{R}\mathcal{H}_\infty$) with respect to `hInfMetricSpace`. -/
theorem tendstoSetKuratowski_simplePoleApproxSpace_hInf {P : ℕ → Finset ℂ}
    (hP : IsSpaceFilling P) :
    @TendstoSetKuratowski _ (@UniformSpace.toTopologicalSpace _ hInfMetricSpace.toUniformSpace)
      (fun n : ℕ ↦ simplePoleApproxSpace mHat nHat (P n)) Set.univ :=
  tendstoSetKuratowski_univ_of_exists_tendsto (M := hInfMetricSpace) fun S ↦ by
    obtain ⟨T, hT_mem, -, -, hTInf⟩ := exists_simplePoleApprox_tendsto_zero_of_isSpaceFilling hP S
    exact ⟨T, hT_mem, by simpa only [hInfMetricSpace_dist] using hTInf⟩

/-- Theorem 2 (`\label{thm:dens}`, Density in Hardy Space): for any space-filling pole sequence
`P`, the sequence of simple-pole approximation spaces `simplePoleApproxSpace mHat nHat (P n)`
converges in the Kuratowski sense to $\frac{1}{z}\mathcal{R}\mathcal{H}_\infty$ (`Set.univ`)
with respect to both $d_{\mathcal{H}_2}$ (`h2MetricSpace`) and $d_{\mathcal{H}_\infty}$
(`hInfMetricSpace`). -/
theorem tendstoSetKuratowski_simplePoleApproxSpace {P : ℕ → Finset ℂ}
    (hP : IsSpaceFilling P) :
    @TendstoSetKuratowski _ (@UniformSpace.toTopologicalSpace _ h2MetricSpace.toUniformSpace)
      (fun n : ℕ ↦ simplePoleApproxSpace mHat nHat (P n)) Set.univ ∧
    @TendstoSetKuratowski _ (@UniformSpace.toTopologicalSpace _ hInfMetricSpace.toUniformSpace)
      (fun n : ℕ ↦ simplePoleApproxSpace mHat nHat (P n)) Set.univ :=
  ⟨tendstoSetKuratowski_simplePoleApproxSpace_h2 hP,
    tendstoSetKuratowski_simplePoleApproxSpace_hInf hP⟩

end Density

/-! ### 2. Uniform Geometric Convergence Rate (Theorem 3) and Spiral Corollary (Corollary 1) -/

section ConvergenceRate

variable {mHat nHat : Type*} [Fintype mHat] [Fintype nHat]

/-- Theorem 3 (`\label{thm:conv}`, Uniform Convergence Rate): if `P` is a pole sequence with
geometric convergence rate $1 / n^k$ ($k > 0$), then for every
`S : StrictlyProperTransferFun mHat nHat`, there exist constants `cS > 0`, `cS' > 0`, and `N ≥ 1`
such that for all `n ≥ N` there exist conjugate-symmetric simple-pole residues `{G p}_{p ∈ P n}`
giving a real rational transfer function `simplePoleTransferFun (P n) ...` within `cS / n ^ k` in
$\mathcal{H}_2$ and `cS' / n ^ k` in $\mathcal{H}_\infty$. -/
theorem exists_simplePole_convergenceRate {P : ℕ → Finset ℂ} {k : ℝ}
    (hP : GeometricConvergenceRate mHat nHat P k) (S : StrictlyProperTransferFun mHat nHat) :
    ∃ cS > 0, ∃ cS' > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ ⦃n : ℕ⦄, N ≤ n →
      ∃ (hP_disk : (P n : Set ℂ) ⊆ Complex.openUnitDisk)
        (hP_conj : ∀ p ∈ P n, star p ∈ P n) (G : ℂ → Matrix mHat nHat ℂ)
        (hG_conj : ∀ p ∈ P n, G (star p) = (G p).map star),
        distH2 (simplePoleTransferFun (P n) hP_disk hP_conj G hG_conj) S ≤
          cS / (n : ℝ) ^ k ∧
        distHInf (simplePoleTransferFun (P n) hP_disk hP_conj G hG_conj) S ≤
          cS' / (n : ℝ) ^ k := by
  classical
  have hP_seq : IsPoleSequence P := (geometricConvergenceRate_def mHat nHat P k ▸ hP).1
  obtain ⟨ctilde, hctilde_pos, hrate⟩ := (geometricConvergenceRate_def mHat nHat P k ▸ hP).2.2 S
  obtain ⟨rHat, δ, N, hN1, hrHat_pos, hrHat_lt, -, htrunc⟩ :=
    hP.exhibitsGeometricConvergence.exists_truncated_uniform S ∅ (by simp)
  refine ⟨mimoApproxConstH2 S rHat * ctilde,
    mul_pos (mimoApproxConstH2_pos S hrHat_lt) hctilde_pos,
    mimoApproxConstHInf S rHat * ctilde,
    mul_pos (mimoApproxConstHInf_pos S hrHat_lt) hctilde_pos, N, hN1, fun n hn ↦ ?_⟩
  obtain ⟨hP_ball, hA2, hA3, hA4, hD_le, -, -⟩ := htrunc hn
  obtain ⟨hc2_pos, hcInf_pos, hPn_disk, hPn_conj, G', hG'_conj, hd2, hdInf⟩ :=
    exists_simplePoleApprox_of_polesInClosedBall S hP_ball hA2 hA3 hA4
  obtain ⟨-, hP_disk, hP_conj⟩ := (isPoleSequence_def P).mp hP_seq (hN1.trans hn)
  let P_n := (P n).filter fun p ↦ ‖p‖ ≤ rHat
  obtain ⟨G, hG_conj, hT_eq⟩ := exists_simplePoleTransferFun_of_subset
    (Finset.filter_subset _ _) hP_disk ((assumptionA3_def (P n)).mp hP_conj)
    hPn_disk hPn_conj G' hG'_conj
  have hD_rate : poleMaxDist S P_n ≤ ctilde / (n : ℝ) ^ k :=
    hD_le.trans (hrate (hN1.trans hn))
  refine ⟨hP_disk, (assumptionA3_def (P n)).mp hP_conj, G, hG_conj, ?_, ?_⟩
  · rw [hT_eq]
    exact (hd2.trans (mul_le_mul_of_nonneg_left hD_rate hc2_pos.le)).trans_eq
      (mul_div_assoc' _ _ _)
  · rw [hT_eq]
    exact (hdInf.trans (mul_le_mul_of_nonneg_left hD_rate hcInf_pos.le)).trans_eq
      (mul_div_assoc' _ _ _)

/-- Membership form of Theorem 3 (`\label{thm:conv}`) in `simplePoleApproxSpace`. -/
theorem exists_mem_simplePoleApproxSpace_convergenceRate {P : ℕ → Finset ℂ} {k : ℝ}
    (hP : GeometricConvergenceRate mHat nHat P k) (S : StrictlyProperTransferFun mHat nHat) :
    ∃ cS > 0, ∃ cS' > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ ⦃n : ℕ⦄, N ≤ n →
      ∃ T ∈ simplePoleApproxSpace mHat nHat (P n),
        distH2 T S ≤ cS / (n : ℝ) ^ k ∧ distHInf T S ≤ cS' / (n : ℝ) ^ k := by
  obtain ⟨cS, hcS, cS', hcS', N, hN, hbound⟩ := exists_simplePole_convergenceRate hP S
  refine ⟨cS, hcS, cS', hcS', N, hN, fun n hn ↦ ?_⟩
  obtain ⟨hP_disk, hP_conj, G, hG_conj, hd2, hdInf⟩ := hbound hn
  exact ⟨simplePoleTransferFun (P n) hP_disk hP_conj G hG_conj,
    simplePoleTransferFun_mem_simplePoleApproxSpace _ hP_disk hP_conj G hG_conj, hd2, hdInf⟩

/-- Corollary 1 (`\label{cor:spiral}`, Spiral Approximation Convergence Rate): for the Archimedes
spiral pole selection `spiralPoleSet n` ($n \ge 2$), every `S : StrictlyProperTransferFun mHat nHat`
admits constants `cS > 0`, `cS' > 0`, and `N ≥ 2` such that for all `n ≥ N`, there exist
conjugate-symmetric residues `{G p}_{p ∈ spiralPoleSet n}` realizing a `simplePoleTransferFun`
within `cS / n ^ (1 / 2)` in $\mathcal{H}_2$ and `cS' / n ^ (1 / 2)` in $\mathcal{H}_\infty$. -/
theorem exists_spiral_simplePole_convergenceRate (S : StrictlyProperTransferFun mHat nHat) :
    ∃ cS > 0, ∃ cS' > 0, ∃ N : ℕ, 2 ≤ N ∧ ∀ ⦃n : ℕ⦄, N ≤ n →
      ∃ (hP_disk : (spiralPoleSet n : Set ℂ) ⊆ Complex.openUnitDisk)
        (hP_conj : ∀ p ∈ spiralPoleSet n, star p ∈ spiralPoleSet n)
        (G : ℂ → Matrix mHat nHat ℂ)
        (hG_conj : ∀ p ∈ spiralPoleSet n, G (star p) = (G p).map star),
        distH2 (simplePoleTransferFun (spiralPoleSet n) hP_disk hP_conj G hG_conj) S ≤
          cS / (n : ℝ) ^ (1 / 2 : ℝ) ∧
        distHInf (simplePoleTransferFun (spiralPoleSet n) hP_disk hP_conj G hG_conj) S ≤
          cS' / (n : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨cS, hcS, cS', hcS', N, -, hbound⟩ :=
    exists_simplePole_convergenceRate (geometricConvergenceRate_spiralPoleSeq (mHat := mHat)
      (nHat := nHat)) S
  refine ⟨cS, hcS, cS', hcS', max N 2, le_max_right N 2, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_right N 2).trans hn
  simpa only [spiralPoleSeq_of_two_le hn2] using hbound ((le_max_left N 2).trans hn)

/-- Membership form of Corollary 1 (`\label{cor:spiral}`) in `simplePoleApproxSpace`. -/
theorem exists_mem_simplePoleApproxSpace_spiral_convergenceRate
    (S : StrictlyProperTransferFun mHat nHat) :
    ∃ cS > 0, ∃ cS' > 0, ∃ N : ℕ, 2 ≤ N ∧ ∀ ⦃n : ℕ⦄, N ≤ n →
      ∃ T ∈ simplePoleApproxSpace mHat nHat (spiralPoleSet n),
        distH2 T S ≤ cS / (n : ℝ) ^ (1 / 2 : ℝ) ∧
        distHInf T S ≤ cS' / (n : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨cS, hcS, cS', hcS', N, hN, hbound⟩ := exists_spiral_simplePole_convergenceRate S
  refine ⟨cS, hcS, cS', hcS', N, hN, fun n hn ↦ ?_⟩
  obtain ⟨hP_disk, hP_conj, G, hG_conj, hd2, hdInf⟩ := hbound hn
  exact ⟨simplePoleTransferFun (spiralPoleSet n) hP_disk hP_conj G hG_conj,
    simplePoleTransferFun_mem_simplePoleApproxSpace _ hP_disk hP_conj G hG_conj, hd2, hdInf⟩

end ConvergenceRate

end Papers.arxiv_2207_03982
