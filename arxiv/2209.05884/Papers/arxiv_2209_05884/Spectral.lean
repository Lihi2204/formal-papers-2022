module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Francesco Fidaleo, "On the
   Thermodynamics of the q-Particles", arXiv:2209.05884 (v1), https://arxiv.org/abs/2209.05884v1,
   DOI: https://doi.org/10.3390/e24020159. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveTrace
public import PaperLib.Analysis.UnboundedOperator.SpectralCalculus
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CompactResolvent
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis

import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.InnerProductSpace.Schmidt

/-!
# Spectral Decomposition for Nonnegative Self-Adjoint Operators with Compact Resolvent

Establishes the discrete spectral theory used throughout Section 2 and Section 4 of
Ciolli and Fidaleo (*On the Thermodynamics of the $q$-Particles*, `arXiv:2209.05884v1`):
for a nonnegative self-adjoint operator $H : \mathcal{H} \to \mathcal{H}$ with compact
resolvent, $\sigma(H) \subset [0, \infty)$ is purely discrete with finite multiplicities,
no finite accumulation points, a well-defined minimum eigenvalue $\min \sigma(H)$ when
$\mathcal{H}$ is nontrivial, and single-eigenvalue perturbations $H_\varepsilon(x)$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology InnerProductSpace
open scoped LinearPMap ENNReal

namespace Papers.arxiv_2209_05884

section BasicDefs

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- Real part of the spectrum of a linear partial map `H : ℋ →ₗ.[ℂ] ℋ`. -/
@[expose]
def realSpectrum (H : ℋ →ₗ.[ℂ] ℋ) : Set ℝ :=
  Complex.ofReal ⁻¹' H.spectrum

/-- Definitional unfolding of `realSpectrum`. -/
theorem realSpectrum_def (H : ℋ →ₗ.[ℂ] ℋ) :
    realSpectrum H = Complex.ofReal ⁻¹' H.spectrum := rfl

@[simp]
theorem mem_realSpectrum_iff {H : ℋ →ₗ.[ℂ] ℋ} {r : ℝ} :
    r ∈ realSpectrum H ↔ (r : ℂ) ∈ H.spectrum := Iff.rfl

/-- Minimum of the real spectrum $\min \sigma(H)$ (`0` if empty). -/
@[expose]
def minSpectrum (H : ℋ →ₗ.[ℂ] ℋ) : ℝ :=
  sInf (realSpectrum H)

/-- Definitional unfolding of `minSpectrum`. -/
theorem minSpectrum_def (H : ℋ →ₗ.[ℂ] ℋ) :
    minSpectrum H = sInf (realSpectrum H) := rfl

/-- Any eigenvector with real eigenvalue `lam` of a nonnegative operator satisfies `0 ≤ lam`. -/
theorem eigenvalue_nonneg_of_isNonnegative {H : ℋ →ₗ.[ℂ] ℋ} (hH_nn : H.IsNonnegative)
    {v : ℋ} (hv : ‖v‖ = 1) {lam : ℝ}
    (hev : ∃ hk : v ∈ H.domain, H ⟨v, hk⟩ = (lam : ℂ) • v) :
    0 ≤ lam := by
  obtain ⟨hk, heq⟩ := hev
  have hre := hH_nn.re_inner_nonneg ⟨v, hk⟩
  rw [heq, inner_smul_right, inner_self_eq_norm_sq_to_K, hv] at hre
  simpa using hre

/-- Every eigenvalue of `H` belongs to `H.spectrum`. -/
theorem eigenvalue_mem_spectrum {H : ℋ →ₗ.[ℂ] ℋ} {v : ℋ} (hv : v ≠ 0) {c : ℂ}
    (hev : ∃ hk : v ∈ H.domain, H ⟨v, hk⟩ = c • v) : c ∈ H.spectrum := by
  rw [H.mem_spectrum_iff]
  intro hc
  obtain ⟨hk, heq⟩ := hev
  have h := H.resolvent_smul_sub_apply hc ⟨v, hk⟩
  rw [heq, sub_self, map_zero] at h
  exact hv h.symm

end BasicDefs

section SpectralBasics

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Spectral projection $P_{\{\varepsilon\}}$ onto the eigenspace at energy $\varepsilon$. -/
@[expose]
def spectralProj (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (ε : ℝ) : ℋ →L[ℂ] ℋ :=
  (H.realSpectralPVM hH).proj {ε} (measurableSet_singleton ε)

/-- Definitional unfolding of `spectralProj`. -/
theorem spectralProj_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (ε : ℝ) :
    spectralProj H hH ε =
      (H.realSpectralPVM hH).proj {ε} (measurableSet_singleton ε) := rfl

/-- Multiplicity (degeneracy) $g(\varepsilon) = \dim \mathrm{ran}(P_{\{\varepsilon\}})$
of the energy level $\varepsilon$. -/
@[expose]
def multiplicity (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (ε : ℝ) : ℕ :=
  Module.finrank ℂ (spectralProj H hH ε).range

/-- Definitional unfolding of `multiplicity`. -/
theorem multiplicity_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (ε : ℝ) :
    multiplicity H hH ε = Module.finrank ℂ (spectralProj H hH ε).range := rfl

/-- Every self-adjoint operator `H` with compact resolvent and `H.IsNonnegative` admits a
countable orthonormal eigenbasis `(b k)` with nonnegative real eigenvalues `lam k → +∞` along
`cofinite`. -/
theorem exists_eigenbasis_nonneg_of_hasCompactResolvent {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hH_nn : H.IsNonnegative) (hH_cr : H.HasCompactResolvent) :
    ∃ (κ : Type) (b : HilbertBasis κ ℂ ℋ) (lam : κ → ℝ),
      Countable κ ∧
      (∀ k, 0 ≤ lam k) ∧
      Tendsto lam cofinite atTop ∧
      (∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k) := by
  obtain ⟨κ, b, lam, hev⟩ :=
    hH.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hH_cr
  have hlam_nn : ∀ k, 0 ≤ lam k := fun k =>
    eigenvalue_nonneg_of_isNonnegative hH_nn (b.orthonormal.1 k) (hev k)
  have hcomp : IsCompactOperator (H.resolvent (-Complex.I)) :=
    (hH.hasCompactResolvent_iff_isCompactOperator_resolvent (z := -Complex.I) (by simp)).mp hH_cr
  have hnorm_lim : Tendsto (fun k : κ => ‖H.resolvent (-Complex.I) (b k)‖) cofinite (𝓝 0) :=
    Orthonormal.tendsto_norm_apply_cofinite b.orthonormal hcomp
  have hnorm_eq : ∀ k : κ,
      ‖H.resolvent (-Complex.I) (b k)‖ = (Real.sqrt (1 + (lam k) ^ 2))⁻¹ := by
    intro k
    obtain ⟨hk, heq⟩ := hev k
    have hr := H.resolvent_apply_of_apply_eq_smul hH.neg_I_mem_resolventSet ⟨b k, hk⟩ heq
    rw [hr, norm_smul, b.orthonormal.1 k, mul_one, norm_inv]
    have hnormSq : ‖-Complex.I - (lam k : ℂ)‖ = Real.sqrt (1 + (lam k) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.neg_re, Complex.I_re, Complex.ofReal_re,
        Complex.sub_im, Complex.neg_im, Complex.I_im, Complex.ofReal_im, sub_zero]
      congr 1
      ring
    rw [hnormSq]
  have hlim_inv : Tendsto (fun k : κ => (Real.sqrt (1 + (lam k) ^ 2))⁻¹) cofinite (𝓝 0) := by
    simpa only [hnorm_eq] using hnorm_lim
  have hlim_lam : Tendsto lam cofinite atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    set B : ℝ := max R 0
    have hδ_pos : 0 < (Real.sqrt (1 + B ^ 2))⁻¹ := by positivity
    have hev_lt :
        ∀ᶠ k : κ in cofinite, (Real.sqrt (1 + (lam k) ^ 2))⁻¹ < (Real.sqrt (1 + B ^ 2))⁻¹ :=
      hlim_inv.eventually (gt_mem_nhds hδ_pos)
    refine hev_lt.mono fun k hk => ?_
    have hsqrt_gt : Real.sqrt (1 + B ^ 2) < Real.sqrt (1 + (lam k) ^ 2) :=
      (inv_lt_inv₀ (by positivity) (by positivity)).mp hk
    have hsq_gt : B ^ 2 < (lam k) ^ 2 := by
      have h1 := (Real.sqrt_lt_sqrt_iff (by positivity)).mp hsqrt_gt
      linarith
    have hk_gt : B < lam k := by
      by_contra hle
      push Not at hle
      have : (lam k) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (hlam_nn k) hle 2
      linarith
    exact (le_max_left R 0).trans hk_gt.le
  have hκ_count : Countable κ := by
    have hunion : (Set.univ : Set κ) = ⋃ n : ℕ, {k : κ | lam k ≤ n} := by
      ext k
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
      exact exists_nat_ge (lam k)
    have hfin : ∀ n : ℕ, ({k : κ | lam k ≤ n} : Set κ).Finite := by
      intro n
      have hev_gt : ∀ᶠ k : κ in cofinite, (n : ℝ) < lam k :=
        (Filter.tendsto_atTop.mp hlim_lam (n + 1)).mono fun k hk => by linarith
      rw [Filter.eventually_cofinite] at hev_gt
      exact hev_gt.subset fun k hk => by simpa [Set.mem_ofPred_eq] using hk
    have hcount_univ : (Set.univ : Set κ).Countable := by
      rw [hunion]
      exact Set.countable_iUnion fun n => (hfin n).countable
    exact Set.countable_univ_iff.mp hcount_univ
  exact ⟨κ, b, lam, hκ_count, hlam_nn, hlim_lam, hev⟩

/-- For any `R : ℝ`, only finitely many indices `k : κ` satisfy `lam k ≤ R`. -/
theorem finite_eigenbasis_le {κ : Type*} {lam : κ → ℝ} (hlim : Tendsto lam cofinite atTop)
    (R : ℝ) : ({k : κ | lam k ≤ R} : Set κ).Finite := by
  have hev : ∀ᶠ k : κ in cofinite, R < lam k :=
    (Filter.tendsto_atTop.mp hlim (R + 1)).mono fun k hk => by linarith
  rw [Filter.eventually_cofinite] at hev
  exact hev.subset fun k hk => by simpa [Set.mem_ofPred_eq] using hk

/-- For a self-adjoint operator `H` with eigenbasis `(b, lam)` satisfying `lam → +∞` along
`cofinite`, `realSpectrum H = Set.range lam` and `H.spectrum = Complex.ofReal '' Set.range lam`. -/
theorem spectrum_eq_ofReal_range_eigenvalues {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {κ : Type*} (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ} (hlim : Tendsto lam cofinite atTop)
    (hev : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k) :
    H.spectrum = Complex.ofReal '' Set.range lam ∧ realSpectrum H = Set.range lam := by
  have hsub : Complex.ofReal '' Set.range lam ⊆ H.spectrum := by
    rintro z ⟨r, ⟨k, rfl⟩, rfl⟩
    exact eigenvalue_mem_spectrum (b.orthonormal.ne_zero k) (hev k)
  have hsup : H.spectrum ⊆ Complex.ofReal '' Set.range lam := by
    intro z hz
    have hre_z : z.im = 0 := by
      by_contra him
      exact (H.mem_spectrum_iff z).mp hz (hH.mem_resolventSet_of_im_ne_zero him)
    set r : ℝ := z.re
    have hz_eq : (r : ℂ) = z := Complex.ext rfl hre_z.symm
    rw [← hz_eq] at hz ⊢
    refine ⟨r, ?_, rfl⟩
    by_contra hr
    have hfin : ({k : κ | lam k ≤ |r| + 1} : Set κ).Finite := finite_eigenbasis_le hlim (|r| + 1)
    have hgap : ∃ δ > 0, ∀ k : κ, δ ≤ |r - lam k| := by
      by_cases hne : ({k : κ | lam k ≤ |r| + 1} : Set κ).Nonempty
      · set s := hfin.toFinset
        have hs : s.Nonempty := by simpa [s] using hne
        have hpos : ∀ k ∈ s, 0 < |r - lam k| := fun k _ =>
          abs_pos.mpr (sub_ne_zero.mpr fun h => hr ⟨k, h.symm⟩)
        set d : ℝ := s.inf' hs (fun k => |r - lam k|)
        have hd_pos : 0 < d := by
          obtain ⟨k₀, hk₀, hmin⟩ := Finset.exists_mem_eq_inf' hs (fun k => |r - lam k|)
          dsimp only [d]
          rw [hmin]
          exact hpos k₀ hk₀
        refine ⟨min d 1, lt_min hd_pos zero_lt_one, fun k => ?_⟩
        by_cases hk : lam k ≤ |r| + 1
        · have hks : k ∈ s := by simpa [s] using hk
          exact (min_le_left d 1).trans (Finset.inf'_le (fun j => |r - lam j|) hks)
        · push Not at hk
          have h1 : 1 ≤ |r - lam k| := by
            have hr_le : r ≤ |r| := le_abs_self r
            have := abs_sub_comm r (lam k)
            rw [this, abs_of_pos (by linarith)]
            linarith
          exact (min_le_right d 1).trans h1
      · refine ⟨1, zero_lt_one, fun k => ?_⟩
        have hk : |r| + 1 < lam k := by
          by_contra hle
          push Not at hle
          exact hne ⟨k, hle⟩
        have := abs_sub_comm r (lam k)
        rw [this, abs_of_pos (by linarith [le_abs_self r])]
        linarith [le_abs_self r]
    obtain ⟨δ, hδ_pos, hgap⟩ := hgap
    have hproj_zero : (H.realSpectralPVM hH).proj (Metric.ball r δ)
        Metric.isOpen_ball.measurableSet = 0 := by
      ext x
      apply b.repr.injective
      ext k
      rw [HilbertBasis.repr_apply_apply,
        LinearPMap.inner_eigenbasis_realSpectralPVM_proj hH b hev (Metric.ball r δ)
          Metric.isOpen_ball.measurableSet x k]
      have hnot : lam k ∉ Metric.ball r δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
        exact not_lt.mpr (hgap k)
      simp [hnot]
    have hproj_ne : (H.realSpectralPVM hH).proj (Metric.ball r δ)
        Metric.isOpen_ball.measurableSet ≠ 0 :=
      LinearPMap.realSpectralPVM_proj_ne_zero_of_isOpen hH Metric.isOpen_ball
        ⟨r, Metric.mem_ball_self hδ_pos, hz⟩
    exact hproj_ne hproj_zero
  have heq : H.spectrum = Complex.ofReal '' Set.range lam := Set.Subset.antisymm hsup hsub
  refine ⟨heq, ?_⟩
  ext r
  rw [mem_realSpectrum_iff, heq]
  constructor
  · rintro ⟨s, hs, hsr⟩
    rw [Complex.ofReal_injective hsr] at hs
    exact hs
  · intro hr
    exact ⟨r, hr, rfl⟩

/-- The real spectrum of a nonnegative operator is contained in `[0, ∞)`. -/
theorem realSpectrum_subset_nonneg {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_nn : H.IsNonnegative) :
    realSpectrum H ⊆ Set.Ici (0 : ℝ) := by
  intro r hr
  by_contra hr_neg
  have hr_lt : r < 0 := lt_of_not_ge hr_neg
  have hres := hH_nn.neg_ofReal_mem_resolventSet hH (neg_pos.mpr hr_lt)
  rw [← Complex.ofReal_neg, neg_neg] at hres
  exact (H.mem_spectrum_iff (r : ℂ)).mp hr hres

/-- For any `R : ℝ`, the set `{ε ∈ realSpectrum H | ε ≤ R}` is finite. -/
theorem finite_realSpectrum_le {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_nn : H.IsNonnegative) (hH_cr : H.HasCompactResolvent) (R : ℝ) :
    ({ε : ℝ | ε ∈ realSpectrum H ∧ ε ≤ R} : Set ℝ).Finite := by
  obtain ⟨κ, b, lam, -, -, hlim, hev⟩ :=
    exists_eigenbasis_nonneg_of_hasCompactResolvent hH hH_nn hH_cr
  have hspec := (spectrum_eq_ofReal_range_eigenvalues hH b hlim hev).2
  have hfin_k := finite_eigenbasis_le hlim R
  refine (hfin_k.image lam).subset ?_
  intro ε ⟨hε, hεR⟩
  rw [hspec] at hε
  obtain ⟨k, rfl⟩ := hε
  exact ⟨k, hεR, rfl⟩

/-- Every `ε₀ ∈ realSpectrum H` admits an isolating open ball `(ε₀ - δ, ε₀ + δ)` meeting
`realSpectrum H` only at `{ε₀}` (used in Proposition 4.2 of the paper). -/
theorem exists_isolating_ball_realSpectrum {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_nn : H.IsNonnegative) (hH_cr : H.HasCompactResolvent)
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ realSpectrum H) :
    ∃ δ > 0, Metric.ball ε₀ δ ∩ realSpectrum H = {ε₀} := by
  have hfin : ({ε : ℝ | ε ∈ realSpectrum H ∧ ε ≤ |ε₀| + 1} : Set ℝ).Finite :=
    finite_realSpectrum_le hH hH_nn hH_cr (|ε₀| + 1)
  set s : Finset ℝ := hfin.toFinset.erase ε₀
  by_cases hs : s.Nonempty
  · set d : ℝ := s.inf' hs (fun ε => |ε - ε₀|)
    have hd_pos : 0 < d := by
      obtain ⟨ε₁, hε₁s, hmin⟩ := Finset.exists_mem_eq_inf' hs (fun ε => |ε - ε₀|)
      dsimp only [d]
      rw [hmin]
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hε₁s).1)
    refine ⟨min d 1, lt_min hd_pos zero_lt_one, ?_⟩
    ext ε
    constructor
    · rintro ⟨hball, hε⟩
      rw [Metric.mem_ball, Real.dist_eq] at hball
      by_contra hne
      have hε_le : ε ≤ |ε₀| + 1 := by
        have hlt : |ε - ε₀| < 1 := hball.trans_le (min_le_right d 1)
        linarith [(abs_lt.mp hlt).2, le_abs_self ε₀]
      have hmem_s : ε ∈ s := Finset.mem_erase.mpr ⟨hne, hfin.mem_toFinset.mpr ⟨hε, hε_le⟩⟩
      have hd_le : d ≤ |ε - ε₀| := Finset.inf'_le (fun t => |t - ε₀|) hmem_s
      linarith [min_le_left d 1]
    · intro h
      rw [Set.mem_singleton_iff] at h
      subst h
      exact ⟨Metric.mem_ball_self (lt_min hd_pos zero_lt_one), hε₀⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    ext ε
    constructor
    · rintro ⟨hball, hε⟩
      rw [Metric.mem_ball, Real.dist_eq] at hball
      by_contra hne
      have hε_le : ε ≤ |ε₀| + 1 := by linarith [(abs_lt.mp hball).2, le_abs_self ε₀]
      exact hs ⟨ε, Finset.mem_erase.mpr ⟨hne, hfin.mem_toFinset.mpr ⟨hε, hε_le⟩⟩⟩
    · intro h
      rw [Set.mem_singleton_iff] at h
      subst h
      exact ⟨Metric.mem_ball_self zero_lt_one, hε₀⟩

/-- When `ℋ` is nontrivial, `minSpectrum H` is attained in `realSpectrum H`, is nonnegative, and
is a lower bound for every element of `realSpectrum H`. -/
theorem minSpectrum_mem_realSpectrum [Nontrivial ℋ] {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hH_nn : H.IsNonnegative) (hH_cr : H.HasCompactResolvent) :
    minSpectrum H ∈ realSpectrum H := by
  obtain ⟨κ, b, lam, -, -, hlim, hev⟩ :=
    exists_eigenbasis_nonneg_of_hasCompactResolvent hH hH_nn hH_cr
  have hspec := (spectrum_eq_ofReal_range_eigenvalues hH b hlim hev).2
  obtain ⟨v, hv⟩ := exists_ne (0 : ℋ)
  have hκ_ne : Nonempty κ := by
    by_contra h
    have : IsEmpty κ := not_nonempty_iff.mp h
    have hv0 : v = 0 := by
      apply b.repr.injective
      ext k
      exact IsEmpty.elim this k
    exact hv hv0
  obtain ⟨k₀⟩ := hκ_ne
  have hfin : ({ε : ℝ | ε ∈ realSpectrum H ∧ ε ≤ lam k₀} : Set ℝ).Finite :=
    finite_realSpectrum_le hH hH_nn hH_cr (lam k₀)
  have hne_s : hfin.toFinset.Nonempty :=
    ⟨lam k₀, hfin.mem_toFinset.mpr ⟨hspec ▸ ⟨k₀, rfl⟩, le_rfl⟩⟩
  set m : ℝ := hfin.toFinset.min' hne_s
  have hm_mem : m ∈ realSpectrum H := (hfin.mem_toFinset.mp (Finset.min'_mem _ hne_s)).1
  have hm_lb : ∀ ε ∈ realSpectrum H, m ≤ ε := by
    intro ε hε
    by_cases hle : ε ≤ lam k₀
    · exact Finset.min'_le _ _ (hfin.mem_toFinset.mpr ⟨hε, hle⟩)
    · push Not at hle
      have hmk : m ≤ lam k₀ := (hfin.mem_toFinset.mp (Finset.min'_mem _ hne_s)).2
      linarith
  have hm_eq : minSpectrum H = m :=
    le_antisymm (csInf_le ⟨m, hm_lb⟩ hm_mem) (le_csInf ⟨m, hm_mem⟩ hm_lb)
  rwa [hm_eq]

/-- Every element of `realSpectrum H` is at least `minSpectrum H`. -/
theorem minSpectrum_le_of_mem_realSpectrum {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_nn : H.IsNonnegative) {ε : ℝ} (hε : ε ∈ realSpectrum H) :
    minSpectrum H ≤ ε :=
  csInf_le ⟨0, fun _ ht => realSpectrum_subset_nonneg hH hH_nn ht⟩ hε

/-- If `ℋ` is nontrivial and `H` is nonnegative self-adjoint with compact resolvent,
`0 ≤ minSpectrum H`. -/
theorem minSpectrum_nonneg [Nontrivial ℋ] {H : ℋ →ₗ.[ℂ] ℋ}
    (hH : IsSelfAdjoint H) (hH_nn : H.IsNonnegative) (hH_cr : H.HasCompactResolvent) :
    0 ≤ minSpectrum H :=
  realSpectrum_subset_nonneg hH hH_nn (minSpectrum_mem_realSpectrum hH hH_nn hH_cr)

/-- In an eigenbasis `(b, lam)`, `spectralProj H hH ε` acts as a finite orthogonal projection onto
the span of `{b k | lam k = ε}`, equals the finite sum of `rankOne ℂ (b k) (b k)` over
`k ∈ {k | lam k = ε}`, and has `operatorTrace = multiplicity H hH ε`. -/
theorem spectralProj_eq_sum_rankOne {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {κ : Type*} (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ} (hlim : Tendsto lam cofinite atTop)
    (hev : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k) (ε : ℝ) :
    let s : Finset κ := (finite_eigenbasis_le hlim ε).toFinset.filter (fun k => lam k = ε)
    spectralProj H hH ε = ∑ k ∈ s, rankOne ℂ (b k) (b k) ∧
      multiplicity H hH ε = s.card := by
  classical
  intro s
  have hs_mem : ∀ k : κ, k ∈ s ↔ lam k = ε := fun k => by
    simp only [s, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
  have hproj_eq : spectralProj H hH ε = ∑ k ∈ s, rankOne ℂ (b k) (b k) := by
    ext x
    rw [sum_apply]
    have hsum := LinearPMap.hasSum_realSpectralPVM_proj_of_hilbertBasis hH b hev {ε}
      (measurableSet_singleton ε) x
    have hsum_s : (∑ k ∈ s, (rankOne ℂ (b k) (b k)) x) =
        (H.realSpectralPVM hH).proj {ε} (measurableSet_singleton ε) x := by
      rw [← hsum.tsum_eq, tsum_eq_sum (s := s)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkeq : lam k = ε := (hs_mem k).mp hk
        simp [hkeq, rankOne_apply]
      · intro k hk
        have hkne : lam k ≠ ε := by rwa [hs_mem] at hk
        simp [hkne]
    exact hsum_s.symm
  refine ⟨hproj_eq, ?_⟩
  rw [multiplicity_def, hproj_eq]
  set T : ℋ →L[ℂ] ℋ := ∑ k ∈ s, rankOne ℂ (b k) (b k)
  have hrange : T.range = Submodule.span ℂ (Set.range (fun k : s => b k.1)) := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      dsimp only [T]
      simp only [ContinuousLinearMap.coe_coe, sum_apply]
      refine Submodule.sum_mem _ fun k hk => ?_
      rw [rankOne_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
    · rw [Submodule.span_le]
      rintro y ⟨⟨k, hk⟩, rfl⟩
      refine ⟨b k, ?_⟩
      dsimp only [T]
      simp only [ContinuousLinearMap.coe_coe, sum_apply]
      rw [Finset.sum_eq_single k]
      · simp [rankOne_apply, b.orthonormal.1 k]
      · intro j _ hjk
        simp [rankOne_apply, b.orthonormal.2 hjk]
      · intro hnot
        exact (hnot hk).elim
  have hlin : LinearIndependent ℂ (fun k : s => b k.1) :=
    (b.orthonormal.comp _ Subtype.val_injective).linearIndependent
  rw [hrange, finrank_span_eq_card hlin, Fintype.card_coe]

/-- Each eigenspace of `H` is finite-dimensional, and `spectralProj H hH ε` is trace class with
`operatorTrace = multiplicity H hH ε`. -/
theorem spectralProj_trace_eq_multiplicity {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_nn : H.IsNonnegative) (hH_cr : H.HasCompactResolvent) (ε : ℝ) :
    FiniteDimensional ℂ (spectralProj H hH ε).range ∧
      spectralProj H hH ε ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge ℋ
        ℋ).finiteSubmodule ∧
      (spectralProj H hH ε).operatorTrace = (multiplicity H hH ε : ℂ) := by
  obtain ⟨κ, b, lam, -, -, hlim, hev⟩ :=
    exists_eigenbasis_nonneg_of_hasCompactResolvent hH hH_nn hH_cr
  obtain ⟨hproj, hmult⟩ := spectralProj_eq_sum_rankOne hH b hlim hev ε
  set s : Finset κ := (finite_eigenbasis_le hlim ε).toFinset.filter (fun k => lam k = ε)
  have hfin_dim : FiniteDimensional ℂ (spectralProj H hH ε).range := by
    rw [hproj]
    have hrange : (∑ k ∈ s, rankOne ℂ (b k) (b k)).range =
        Submodule.span ℂ (Set.range (fun k : s => b k.1)) := by
      apply le_antisymm
      · rintro y ⟨x, rfl⟩
        simp only [ContinuousLinearMap.coe_coe, sum_apply]
        exact Submodule.sum_mem _ fun k hk => by
          rw [rankOne_apply]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
      · rw [Submodule.span_le]
        rintro y ⟨⟨k, hk⟩, rfl⟩
        refine ⟨b k, ?_⟩
        simp only [ContinuousLinearMap.coe_coe, sum_apply]
        rw [Finset.sum_eq_single k]
        · simp [rankOne_apply, b.orthonormal.1 k]
        · intro j _ hjk
          simp [rankOne_apply, b.orthonormal.2 hjk]
        · intro hnot
          exact (hnot hk).elim
    rw [hrange]
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have htc : spectralProj H hH ε ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge ℋ
      ℋ).finiteSubmodule := by
    rw [hproj]
    exact Submodule.sum_mem _ fun k _ => ContinuousLinearMap.rankOne_mem_traceClass (b k) (b k)
  let b₀ := (exists_hilbertBasis ℂ ℋ).choose_spec.choose
  have hdiag : ∀ k ∈ s, (rankOne ℂ (b k) (b k)).HasSummableDiagonalTrace b₀ :=
    fun k _ => ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
      (ContinuousLinearMap.rankOne_mem_traceClass (b k) (b k)) b₀
  have htr : (spectralProj H hH ε).operatorTrace = (multiplicity H hH ε : ℂ) := by
    rw [hproj, hmult, ContinuousLinearMap.operatorTrace_finset_sum hdiag]
    simp_rw [ContinuousLinearMap.operatorTrace_rankOne, inner_self_eq_norm_sq_to_K]
    simp [b.orthonormal.1]
  exact ⟨hfin_dim, htc, htr⟩

/-- Multiplicity is strictly positive if and only if `ε ∈ realSpectrum H`. -/
theorem multiplicity_pos_iff_mem_realSpectrum {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_nn : H.IsNonnegative) (hH_cr : H.HasCompactResolvent) (ε : ℝ) :
    0 < multiplicity H hH ε ↔ ε ∈ realSpectrum H := by
  obtain ⟨κ, b, lam, -, -, hlim, hev⟩ :=
    exists_eigenbasis_nonneg_of_hasCompactResolvent hH hH_nn hH_cr
  have hspec := (spectrum_eq_ofReal_range_eigenvalues hH b hlim hev).2
  have hmult := (spectralProj_eq_sum_rankOne hH b hlim hev ε).2
  rw [hmult, hspec, Finset.card_pos]
  constructor
  · rintro ⟨k, hk⟩
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hk
    exact ⟨k, hk.2⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp⟩

/-- Range of `spectralProj H hH ε` coincides with the kernel of `H.smulSub (ε : ℂ)` embedded in
`ℋ`. -/
theorem range_spectralProj_eq_ker_smulSub {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_nn : H.IsNonnegative) (hH_cr : H.HasCompactResolvent) (ε : ℝ) :
    ((spectralProj H hH ε).range : Set ℋ) =
      {x : ℋ | ∃ hx : x ∈ H.domain, H ⟨x, hx⟩ = (ε : ℂ) • x} := by
  obtain ⟨κ, b, lam, -, -, hlim, hev⟩ :=
    exists_eigenbasis_nonneg_of_hasCompactResolvent hH hH_nn hH_cr
  obtain ⟨hproj, _⟩ := spectralProj_eq_sum_rankOne hH b hlim hev ε
  set s : Finset κ := (finite_eigenbasis_le hlim ε).toFinset.filter (fun k => lam k = ε)
  have hs_mem : ∀ k : κ, k ∈ s ↔ lam k = ε := fun k => by
    simp only [s, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [hproj]
    simp only [ContinuousLinearMap.coe_coe, sum_apply]
    have hx_dom : (∑ k ∈ s, (rankOne ℂ (b k) (b k)) y) ∈ H.domain := by
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [rankOne_apply]
      exact Submodule.smul_mem _ _ (hev k).1
    refine ⟨hx_dom, ?_⟩
    have hsum_dom : (⟨∑ k ∈ s, (rankOne ℂ (b k) (b k)) y, hx_dom⟩ : H.domain) =
        ∑ k ∈ s.attach, ⟪b k.1, y⟫_ℂ • ⟨b k.1, (hev k.1).1⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [SetLike.val_smul]
      rw [Finset.sum_attach s (fun k => ⟪b k, y⟫_ℂ • b k)]
      simp only [rankOne_apply]
    rw [hsum_dom]
    change H.toFun (∑ k ∈ s.attach, ⟪b k.1, y⟫_ℂ • ⟨b k.1, (hev k.1).1⟩) =
      (ε : ℂ) • ∑ k ∈ s, (rankOne ℂ (b k) (b k)) y
    rw [map_sum, Finset.smul_sum,
      ← Finset.sum_attach s (fun k => (ε : ℂ) • (rankOne ℂ (b k) (b k)) y)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hkeq : lam k.1 = ε := (hs_mem k.1).mp k.2
    have hstep : H.toFun (⟪b k.1, y⟫_ℂ • ⟨b k.1, (hev k.1).1⟩) =
        ⟪b k.1, y⟫_ℂ • H ⟨b k.1, (hev k.1).1⟩ := map_smul H.toFun _ _
    rw [hstep, (hev k.1).2, hkeq, smul_comm, rankOne_apply]
  · rintro ⟨hx, hx_eq⟩
    have hzero : ∀ k : κ, lam k ≠ ε → ⟪b k, x⟫_ℂ = 0 := by
      intro k hk
      obtain ⟨hbk, hbk_eq⟩ := hev k
      have h1 : (lam k : ℂ) * ⟪b k, x⟫_ℂ = (ε : ℂ) * ⟪b k, x⟫_ℂ := by
        have hfa := hH.isFormalAdjoint ⟨b k, hbk⟩ ⟨x, hx⟩
        rw [hbk_eq, hx_eq, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hfa
        exact hfa
      have hsub : ((lam k : ℂ) - (ε : ℂ)) * ⟪b k, x⟫_ℂ = 0 := by linear_combination h1
      rcases mul_eq_zero.mp hsub with hc | hc
      · exact (hk (Complex.ofReal_injective (sub_eq_zero.mp hc))).elim
      · exact hc
    have hx_sum : (spectralProj H hH ε) x = x := by
      have hsub : x = ∑ k ∈ s, ⟪b k, x⟫_ℂ • b k := by
        have hrep := b.hasSum_repr x
        conv_lhs => rw [← hrep.tsum_eq]
        rw [tsum_eq_sum (s := s)]
        · exact Finset.sum_congr rfl fun k _ => by rw [b.repr_apply_apply]
        · intro k hk
          have hkne : lam k ≠ ε := by rwa [hs_mem] at hk
          simp [b.repr_apply_apply, hzero k hkne]
      rw [hproj, sum_apply]
      simp_rw [rankOne_apply]
      exact hsub.symm
    exact ⟨x, hx_sum⟩

/-- Perturbing a single eigenvalue `ε₀` of `H` to `x : ℝ` via
`H_{ε₀}(x) = H + ((x - ε₀) • P_{ε₀})`, matching `main.tex:680`. -/
@[expose]
def perturbEigenvalue (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (ε₀ x : ℝ) :
    ℋ →ₗ.[ℂ] ℋ :=
  H + (((x - ε₀ : ℝ) : ℂ) • spectralProj H hH ε₀).toLinearMap.toPMap ⊤

/-- Definitional unfolding of `perturbEigenvalue`. -/
theorem perturbEigenvalue_def (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (ε₀ x : ℝ) :
    perturbEigenvalue H hH ε₀ x =
      H + (((x - ε₀ : ℝ) : ℂ) • spectralProj H hH ε₀).toLinearMap.toPMap ⊤ := rfl

/-- Domain of `perturbEigenvalue H hH ε₀ x` equals `H.domain`. -/
theorem perturbEigenvalue_domain (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (ε₀ x : ℝ) :
    (perturbEigenvalue H hH ε₀ x).domain = H.domain :=
  inf_top_eq H.domain

/-- Action of `perturbEigenvalue H hH ε₀ x` on an element `u : H.domain`. -/
theorem perturbEigenvalue_apply (H : ℋ →ₗ.[ℂ] ℋ) (hH : IsSelfAdjoint H) (ε₀ x : ℝ)
    (u : H.domain) :
    perturbEigenvalue H hH ε₀ x ⟨(u : ℋ), (perturbEigenvalue_domain H hH ε₀ x).symm ▸ u.2⟩ =
      H u + ((x - ε₀ : ℝ) : ℂ) • spectralProj H hH ε₀ (u : ℋ) := rfl

/-- Self-adjointness of `perturbEigenvalue H hH ε₀ x`. -/
theorem isSelfAdjoint_perturbEigenvalue {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (ε₀ x : ℝ) : IsSelfAdjoint (perturbEigenvalue H hH ε₀ x) := by
  have hP_sa : IsSelfAdjoint (spectralProj H hH ε₀) :=
    (H.realSpectralPVM hH).isSelfAdjoint_proj {ε₀} (measurableSet_singleton ε₀)
  have hB_sa : IsSelfAdjoint (((x - ε₀ : ℝ) : ℂ) • spectralProj H hH ε₀) := by
    change star (((x - ε₀ : ℝ) : ℂ) • spectralProj H hH ε₀) = _
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, hP_sa.star_eq]
  have hess : (perturbEigenvalue H hH ε₀ x).IsEssentiallySelfAdjoint :=
    (LinearPMap.isEssentiallySelfAdjoint_add_bounded_iff H hB_sa).mpr hH.isEssentiallySelfAdjoint
  have hcl : (perturbEigenvalue H hH ε₀ x).IsClosed :=
    (LinearPMap.isClosed_add_toPMap_top_iff H _).mpr hH.isClosed
  rw [← hcl.closure_eq]
  exact hess.isSelfAdjoint_closure

/-- Action of `perturbEigenvalue H hH ε₀ x` on an eigenbasis `(b, lam)`. -/
theorem perturbEigenvalue_eigenbasis {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {κ : Type*} (b : HilbertBasis κ ℂ ℋ) {lam : κ → ℝ}
    (hev : ∀ k, ∃ hk : b k ∈ H.domain, H ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    (ε₀ x : ℝ) (k : κ) :
    ∃ hk : b k ∈ (perturbEigenvalue H hH ε₀ x).domain,
      perturbEigenvalue H hH ε₀ x ⟨b k, hk⟩ =
        ((if lam k = ε₀ then x else lam k : ℝ) : ℂ) • b k := by
  obtain ⟨hk, hbk⟩ := hev k
  have hk' : b k ∈ (perturbEigenvalue H hH ε₀ x).domain :=
    (perturbEigenvalue_domain H hH ε₀ x).symm ▸ hk
  refine ⟨hk', ?_⟩
  rw [perturbEigenvalue_apply H hH ε₀ x ⟨b k, hk⟩, hbk]
  have hproj_bk : spectralProj H hH ε₀ (b k) = if lam k = ε₀ then b k else 0 := by
    rw [spectralProj_def, LinearPMap.realSpectralPVM_eq_eigenbasisPVM hH b hev,
      TauCeti.ProjValMeasure.eigenbasisPVM_proj_basis]
    simp
  rw [hproj_bk]
  split_ifs with h
  · rw [h, ← add_smul]
    congr 1
    push_cast
    ring
  · simp

/-- `perturbEigenvalue H hH ε₀ x` has compact resolvent when `H` has compact resolvent. -/
theorem hasCompactResolvent_perturbEigenvalue {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_cr : H.HasCompactResolvent) (ε₀ x : ℝ) :
    (perturbEigenvalue H hH ε₀ x).HasCompactResolvent := by
  have hP := hH.neg_I_mem_resolventSet
  have hQ := (isSelfAdjoint_perturbEigenvalue hH ε₀ x).neg_I_mem_resolventSet
  set Q := perturbEigenvalue H hH ε₀ x
  set B : ℋ →L[ℂ] ℋ := ((x - ε₀ : ℝ) : ℂ) • spectralProj H hH ε₀
  have hdiff : Q.resolvent (-Complex.I) =
      H.resolvent (-Complex.I) + Q.resolvent (-Complex.I) ∘L B ∘L H.resolvent (-Complex.I) := by
    ext v
    set u : H.domain := ⟨H.resolvent (-Complex.I) v, LinearPMap.resolvent_mem_domain hP v⟩
    have hu_mem : (u : ℋ) ∈ Q.domain := (perturbEigenvalue_domain H hH ε₀ x).symm ▸ u.2
    have h1 : (-Complex.I) • (u : ℋ) - Q ⟨(u : ℋ), hu_mem⟩ = v - B (u : ℋ) := by
      rw [perturbEigenvalue_apply H hH ε₀ x u]
      have hres := LinearPMap.smul_sub_apply_resolvent hP v
      change (-Complex.I) • (u : ℋ) - H u = v at hres
      change (-Complex.I) • (u : ℋ) - (H u + B (u : ℋ)) = v - B (u : ℋ)
      rw [← hres]
      module
    have h2 := congrArg (Q.resolvent (-Complex.I)) h1
    rw [LinearPMap.resolvent_smul_sub_apply hQ ⟨(u : ℋ), hu_mem⟩, map_sub] at h2
    change (u : ℋ) = Q.resolvent (-Complex.I) v - Q.resolvent (-Complex.I) (B (u : ℋ)) at h2
    exact eq_add_of_sub_eq h2.symm
  have hH_comp : IsCompactOperator (H.resolvent (-Complex.I)) :=
    (hH.hasCompactResolvent_iff_isCompactOperator_resolvent (z := -Complex.I) (by simp)).mp hH_cr
  have hQ_comp : IsCompactOperator (Q.resolvent (-Complex.I)) := by
    rw [hdiff]
    exact hH_comp.add ((hH_comp.clm_comp B).clm_comp (Q.resolvent (-Complex.I)))
  have hsaQ : IsSelfAdjoint (perturbEigenvalue H hH ε₀ x) :=
    isSelfAdjoint_perturbEigenvalue hH ε₀ x
  exact (hsaQ.hasCompactResolvent_iff_isCompactOperator_resolvent
    (z := -Complex.I) (by simp)).mpr hQ_comp

/-- For `0 ≤ x`, `perturbEigenvalue H hH ε₀ x` is nonnegative. -/
theorem isNonnegative_perturbEigenvalue {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_nn : H.IsNonnegative) (hH_cr : H.HasCompactResolvent) (ε₀ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (perturbEigenvalue H hH ε₀ x).IsNonnegative := by
  obtain ⟨κ, b, lam, -, hlam_nn, -, hev⟩ :=
    exists_eigenbasis_nonneg_of_hasCompactResolvent hH hH_nn hH_cr
  set Q := perturbEigenvalue H hH ε₀ x
  have hQ_sa : IsSelfAdjoint Q := isSelfAdjoint_perturbEigenvalue hH ε₀ x
  have hQ_ev := perturbEigenvalue_eigenbasis hH b hev ε₀ x
  let lam' : κ → ℝ := fun k => if lam k = ε₀ then x else lam k
  have hQ_pvm : Q.realSpectralPVM hQ_sa = TauCeti.ProjValMeasure.eigenbasisPVM b lam' :=
    LinearPMap.realSpectralPVM_eq_eigenbasisPVM hQ_sa b hQ_ev
  rw [LinearPMap.isNonnegative_iff]
  intro u
  have hu_dom : (u : ℋ) ∈ Q.domain := u.2
  rw [LinearPMap.inner_self_apply_eq_integral_realSpectralPVM hQ_sa u]
  rw [hQ_pvm]
  have : IsFiniteMeasure ((TauCeti.ProjValMeasure.eigenbasisPVM b lam').diag (u : ℋ)) :=
    (TauCeti.ProjValMeasure.eigenbasisPVM b lam').diag_finite (u : ℋ)
  rw [TauCeti.ProjValMeasure.eigenbasisPVM_diag] at *
  have hint : Integrable (fun t : ℝ => (t : ℂ))
      (Measure.sum fun i : κ => (‖⟪b i, (u : ℋ)⟫_ℂ‖ₑ ^ 2) • Measure.dirac (lam' i)) := by
    have hmem := (LinearPMap.mem_domain_iff_integrable_sq_realSpectralPVM hQ_sa (u : ℋ)).mp hu_dom
    rw [hQ_pvm, TauCeti.ProjValMeasure.eigenbasisPVM_diag] at hmem
    have h1 := (integrable_const (1 : ℝ)).add hmem
    have hle : ∀ t : ℝ, ‖(t : ℂ)‖ ≤ 1 + t ^ 2 := fun t => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      nlinarith [sq_nonneg (|t| - 1), sq_abs t]
    exact h1.mono' Complex.continuous_ofReal.aestronglyMeasurable (Eventually.of_forall hle)
  have hre_int : RCLike.re (∫ t : ℝ, (t : ℂ) ∂(Measure.sum fun i : κ =>
      (‖⟪b i, (u : ℋ)⟫_ℂ‖ₑ ^ 2) • Measure.dirac (lam' i))) =
      ∫ t : ℝ, t ∂(Measure.sum fun i : κ =>
        (‖⟪b i, (u : ℋ)⟫_ℂ‖ₑ ^ 2) • Measure.dirac (lam' i)) := by
    have := Complex.reCLM.integral_comp_comm hint
    simpa [RCLike.re_to_complex] using this.symm
  rw [hre_int]
  refine integral_nonneg_of_ae ?_
  change ∀ᵐ t ∂(Measure.sum fun i : κ =>
      (‖⟪b i, (u : ℋ)⟫_ℂ‖ₑ ^ 2) • Measure.dirac (lam' i)), 0 ≤ t
  rw [MeasureTheory.ae_iff, show {a : ℝ | ¬ 0 ≤ a} = (Set.Ici (0 : ℝ))ᶜ from rfl]
  rw [Measure.sum_apply _ measurableSet_Ici.compl]
  refine (tsum_congr fun k => ?_).trans tsum_zero
  have hlam'_nn : 0 ≤ lam' k := by
    dsimp [lam']
    split_ifs <;> [exact hx; exact hlam_nn k]
  simp [hlam'_nn]

end SpectralBasics

end Papers.arxiv_2209_05884
