module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Non-Uniqueness
   Theory in Sampled STFT Phase Retrieval", arXiv:2207.05628, https://arxiv.org/abs/2207.05628,
   DOI: https://doi.org/10.1137/22m1510224. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05628.SpectrogramEquality

/-!
# Real-Valued Windows, Pauli-Type Non-Uniqueness, and Sign-Retrieval Barriers

This module formalizes sampled STFT phase retrieval in the real-valued regime under standard Lean
axioms: the closed real subspace `L²(ℝ^d, ℝ)` in `L²(ℝ^d, ℂ)` and sign-retrieval equivalence
(`f ~ h ↔ f = h ∨ f = -h`), Pauli-type non-uniqueness on separable lattices, the Hermitian
real-valuedness criterion for `𝒱_Λ^{-J}(φ)`, sign-retrieval counterexamples on `Λ × ℝ^d`, separable
lattices, and rational lattices `L ℤ^{2d}` (`L ∈ GL_{2d}(ℚ)`), and infinite-dimensional real cones
inside `𝒩_ℝ(g, ℒ)`.

## Main declarations

* `Papers.«arxiv-2207.05628».realLpSubspace`, `mem_realLpSubspace_iff_ae_im_eq_zero`,
  `lpPhaseEquiv_iff_eq_or_eq_neg_of_mem_realLpSubspace`: `L²(ℝ^d, ℝ)` and sign retrieval.
* `Papers.«arxiv-2207.05628».pauli_partners_of_mem_reciprocalLattice`,
  `exists_pauli_partners_of_isSeparablePhaseLattice`: explicit and unconditional Pauli partners.
* `Papers.«arxiv-2207.05628».metaplecticSeries_symplecticNegJ_mem_realLpSubspace_of_hasSum`,
  `metaplecticSeries_symplecticNegJ_mem_realLpSubspace_of_finitelySupported`,
  `metaplecticSeries_symplecticNegJ_mem_realLpSubspace_of_periodization_memLp_top`: Hermitian
  real-valuedness criteria in `𝒱_Λ^{-J}(φ)`.
* `Papers.«arxiv-2207.05628».exists_real_counterexamples_of_lattice_prod_univ_or_isSeparable`,
  `exists_real_counterexamples_phaseLatticeOfRat`: sign-retrieval barriers.
* `Papers.«arxiv-2207.05628».realNonUniquenessSet`, `realNonUniquenessClass`,
  `realCounterexampleCone`, `not_isInfiniteDimCone_realCounterexampleCone_zero`,
  `isInfiniteDimCone_and_subset_realCounterexampleCone`,
  `exists_isInfiniteDimCone_subset_realNonUniquenessSet`: `𝒩_ℝ(g, ℒ)` and real cones.

## Source correspondence

Corresponds to `arXiv:2207.05628` (`main.tex`): Section 1.2
(`\label{thm:start3}`, `\label{thm:intro:sign_retrieval}`, `\label{thm:start5}`,
`\label{thm:real_cone}`), Section 2.1 (line 339), and Section 3.5 (`\label{sec:separability}`,
`\label{prop:r_valuedness_condition}`, `\label{thm:r_valued_counterexamples}`, lines 1151–1195).
-/

public section
noncomputable section

namespace Papers.arxiv_2207_05628

open MeasureTheory Filter Topology Set Module Matrix
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace ComplexConjugate

/-! ### 1. Real-valued subspace `L²(ℝ^d, ℝ)` and sign-retrieval equivalence -/

section RealLpSubspace

variable {d : ℕ}

/-- Real-valued signal space `L²(ℝ^d, ℝ)` realized as `{f ∈ L²(ℝ^d, ℂ) | conj f = f}`. -/
def realLpSubspace (d : ℕ) :
    Submodule ℝ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) where
  carrier := {f | Gabor.euclidConjLp f = f}
  zero_mem' := Gabor.euclidConjLp_zero
  add_mem' {f g} hf hg := by change Gabor.euclidConjLp _ = _; rw [Gabor.euclidConjLp_add, hf, hg]
  smul_mem' r {f} hf := by
    change Gabor.euclidConjLp (r • f) = r • f
    have hr : star (algebraMap ℝ ℂ r) = algebraMap ℝ ℂ r := Complex.conj_ofReal r
    rw [← algebraMap_smul ℂ r f, Gabor.euclidConjLp_smul, hr, hf]
theorem mem_realLpSubspace_def (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (f ∈ realLpSubspace d) = (Gabor.euclidConjLp f = f) := by rfl
@[simp, grind =] theorem mem_realLpSubspace_iff_conj_eq
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} :
    f ∈ realLpSubspace d ↔ Gabor.euclidConjLp f = f := by rfl

/-- Membership in `realLpSubspace d` is equivalent to a.e. vanishing imaginary part. -/
theorem mem_realLpSubspace_iff_ae_im_eq_zero
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} :
    f ∈ realLpSubspace d ↔ ∀ᵐ t ∂volume, ((f : EuclideanSpace ℝ (Fin d) → ℂ) t).im = 0 := by
  rw [mem_realLpSubspace_iff_conj_eq, Lp.ext_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [Gabor.coeFn_euclidConjLp f, h] with t hc he
    exact Complex.conj_eq_iff_im.mp (hc.symm.trans he)
  · filter_upwards [Gabor.coeFn_euclidConjLp f, h] with t hc hi
    exact hc.trans (Complex.conj_eq_iff_im.mpr hi)

/-- Coordinate reflection preserves `realLpSubspace d`. -/
theorem reflect_mem_realLpSubspace
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : f ∈ realLpSubspace d) :
    Gabor.euclidReflectLp f ∈ realLpSubspace d := by
  rw [mem_realLpSubspace_iff_conj_eq, Gabor.euclidConjLp_euclidReflectLp,
    mem_realLpSubspace_iff_conj_eq.mp hf]

/-- Euclidean translation preserves `realLpSubspace d`. -/
theorem translate_mem_realLpSubspace (τ : EuclideanSpace ℝ (Fin d))
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : f ∈ realLpSubspace d) :
    Gabor.euclidTranslateLp τ f ∈ realLpSubspace d := by
  rw [mem_realLpSubspace_iff_conj_eq, Gabor.euclidConjLp_euclidTranslateLp,
    mem_realLpSubspace_iff_conj_eq.mp hf]

/-- `realLpSubspace d` is topologically closed in `L²(ℝ^d, ℂ)`. -/
theorem isClosed_realLpSubspace (d : ℕ) :
    IsClosed (realLpSubspace d : Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) :=
  isClosed_eq Gabor.continuous_euclidConjLp continuous_id

private lemma reflect_ne_zero {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : f ≠ 0) : Gabor.euclidReflectLp f ≠ 0 :=
  fun h0 ↦ hf (Gabor.euclidReflectLp.injective (h0.trans (map_zero _).symm))

private lemma ae_norm_euclidConjLp (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ t ∂volume, ‖(Gabor.euclidConjLp f : EuclideanSpace ℝ (Fin d) → ℂ) t‖ =
      ‖(f : EuclideanSpace ℝ (Fin d) → ℂ) t‖ := by
  filter_upwards [Gabor.coeFn_euclidConjLp f] with t ht; rw [ht, norm_star]

private lemma volume_unitCubeIco_ne_top (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (MeasureTheory.unitCubeIco d) ≠ ⊤ := by
  rw [MeasureTheory.volume_unitCubeIco]; exact ENNReal.one_ne_top

private def unitCubeRealWindow (d : ℕ) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  indicatorConstLp 2 (MeasureTheory.measurableSet_unitCubeIco d) (volume_unitCubeIco_ne_top d) 1

private lemma unitCubeRealWindow_mem_realLpSubspace (d : ℕ) :
    unitCubeRealWindow d ∈ realLpSubspace d := by
  rw [mem_realLpSubspace_iff_ae_im_eq_zero]; dsimp only [unitCubeRealWindow]
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasureTheory.measurableSet_unitCubeIco d)
    (hμs := volume_unitCubeIco_ne_top d) (c := (1 : ℂ))] with t ht
  rw [ht]; by_cases hmem : t ∈ MeasureTheory.unitCubeIco d <;> simp [hmem]

private lemma unitCubeRealWindow_ne_zero (d : ℕ) : unitCubeRealWindow d ≠ 0 := fun h0 ↦ by
  have hint := integral_indicatorConstLp (p := 2) (MeasureTheory.measurableSet_unitCubeIco d)
    (volume_unitCubeIco_ne_top d) (1 : ℂ)
  change (∫ x : EuclideanSpace ℝ (Fin d), (unitCubeRealWindow d : _ → ℂ) x) = _ at hint
  have hzero : (∫ x : EuclideanSpace ℝ (Fin d),
      ((0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : _ → ℂ) x) = 0 :=
    (integral_congr_ae (Lp.coeFn_zero ℂ 2 volume)).trans (by simp)
  rw [h0, hzero, Measure.real, MeasureTheory.volume_unitCubeIco, ENNReal.toReal_one,
    one_smul] at hint; exact one_ne_zero hint.symm

/-- Sign-retrieval equivalence on `L²(ℝ^d, ℝ)`: `f ~ h ↔ f = h ∨ f = -h`. -/
theorem lpPhaseEquiv_iff_eq_or_eq_neg_of_mem_realLpSubspace
    {f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : f ∈ realLpSubspace d) (hh : h ∈ realLpSubspace d) :
    Gabor.LpPhaseEquiv f h ↔ f = h ∨ f = -h := by
  refine ⟨fun hpe ↦ ?_, fun hfh ↦ hfh.elim (fun e ↦ e ▸ Gabor.lpPhaseEquiv_refl f) fun e ↦
    e ▸ Gabor.lpPhaseEquiv_iff.mpr ⟨Real.pi, by rw [mul_comm, Complex.exp_pi_mul_I, neg_one_smul]⟩⟩
  obtain ⟨θ, hθ⟩ := Gabor.lpPhaseEquiv_iff.mp hpe
  by_cases hh0 : h = 0
  · subst hh0; rw [smul_zero] at hθ; exact Or.inl hθ
  · let z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have hz_norm : ‖z‖ = 1 := by dsimp [z]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
    have hconj := congrArg Gabor.euclidConjLp hθ
    rw [mem_realLpSubspace_iff_conj_eq.mp hf, Gabor.euclidConjLp_smul,
      mem_realLpSubspace_iff_conj_eq.mp hh] at hconj
    have hsub : (z - star z) • h = 0 := by rw [sub_smul, ← hθ, ← hconj, sub_self]
    have hz_re : z = (z.re : ℂ) := Complex.ext rfl <| Complex.conj_eq_iff_im.mp
      (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hh0)).symm
    have habs : |z.re| = 1 := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hz_re]; exact hz_norm
    rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp habs with h1 | hneg1
    · left; rw [hθ]; change z • h = h; rw [hz_re, h1, Complex.ofReal_one, one_smul]
    · right; rw [hθ]; change z • h = -h
      rw [hz_re, hneg1, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]

/-- Sign-factor form of `lpPhaseEquiv_iff_eq_or_eq_neg_of_mem_realLpSubspace` via `ν ∈ {1, -1}`. -/
theorem lpPhaseEquiv_iff_exists_sign_smul_of_mem_realLpSubspace
    {f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : f ∈ realLpSubspace d) (hh : h ∈ realLpSubspace d) :
    Gabor.LpPhaseEquiv f h ↔ ∃ ν ∈ ({1, -1} : Set ℝ), f = ν • h := by
  rw [lpPhaseEquiv_iff_eq_or_eq_neg_of_mem_realLpSubspace hf hh]
  refine ⟨fun hfh ↦ hfh.elim (fun e ↦ ⟨1, by simp, e.trans (one_smul ℝ h).symm⟩)
    (fun e ↦ ⟨-1, by simp, e.trans (neg_one_smul ℝ h).symm⟩), fun ⟨ν, hν, hEq⟩ ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hν with rfl | hneg
  · exact Or.inl (hEq.trans (one_smul ℝ h))
  · exact Or.inr (hEq.trans (by rw [Set.mem_singleton_iff.mp hneg, neg_one_smul]))

end RealLpSubspace

/-! ### 2. Pauli-type non-uniqueness on separable lattices -/

section PauliNonUniqueness

variable {d : ℕ}

private lemma neg_ne_self_of_ne_zero {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) : -v ≠ v :=
  fun heq ↦ hv ((smul_eq_zero.mp (by rw [two_smul, ← neg_eq_iff_add_eq_zero.mp heq] :
    (2 : ℝ) • v = 0)).resolve_left two_ne_zero)

/-- Explicit Pauli-partner construction from `0 ≠ lam ∈ reciprocalLattice ℬ`: for nonzero
`g ∈ realLpSubspace d`, `f₁ = T_{-lam} R g + i T_{lam} R g` and
`f₂ = T_{-lam} R g - i T_{lam} R g` satisfy `f₁ ∈ 𝒱_{ℬ^*}(R g)`, `f₂ = conj f₁`, `|f₁| = |f₂|`
a.e., equal spectrogram moduli on `ℝ^d × ℬ`, and `f₁ ≁ f₂`. -/
theorem pauli_partners_of_mem_reciprocalLattice
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hg_real : g ∈ realLpSubspace d) (hg_ne : g ≠ 0) {ℬ : Set (EuclideanSpace ℝ (Fin d))}
    (hℬ : IsEuclidLattice ℬ) {lam : EuclideanSpace ℝ (Fin d)}
    (hlam : lam ∈ reciprocalLattice ℬ) (hlam_ne : lam ≠ 0) :
    let f₁ := Gabor.euclidTranslateLp (-lam) (Gabor.euclidReflectLp g) +
      Complex.I • Gabor.euclidTranslateLp lam (Gabor.euclidReflectLp g)
    let f₂ := Gabor.euclidTranslateLp (-lam) (Gabor.euclidReflectLp g) -
      Complex.I • Gabor.euclidTranslateLp lam (Gabor.euclidReflectLp g)
    f₁ ∈ shiftInvariantSpace (reciprocalLattice ℬ) (Gabor.euclidReflectLp g) ∧
      f₂ = Gabor.euclidConjLp f₁ ∧
      (∀ᵐ t ∂volume,
        ‖(f₁ : EuclideanSpace ℝ (Fin d) → ℂ) t‖ = ‖(f₂ : EuclideanSpace ℝ (Fin d) → ℂ) t‖) ∧
      (∀ z ∈ Set.univ ×ˢ ℬ, ‖Gabor.euclidStft g f₁ z.1 z.2‖ = ‖Gabor.euclidStft g f₂ z.1 z.2‖) ∧
      ¬ Gabor.LpPhaseEquiv f₁ f₂ := by
  dsimp only; let Λ := reciprocalLattice ℬ
  let p_neg : ↥Λ := ⟨-lam, neg_mem_of_isEuclidLattice (isEuclidLattice_reciprocalLattice hℬ) hlam⟩
  let p_pos : ↥Λ := ⟨lam, hlam⟩
  have hs_neg := single_mem_finitelySupportedSeqSet p_neg 1
  have hs_pos := single_mem_finitelySupportedSeqSet p_pos Complex.I
  let c : lp (fun _ : ↥Λ ↦ ℂ) 2 :=
    lp.single (E := fun _ : ↥Λ ↦ ℂ) 2 p_neg 1 + lp.single (E := fun _ : ↥Λ ↦ ℂ) 2 p_pos Complex.I
  have hc_fin : c ∈ finitelySupportedSeqSet Λ := add_mem_finitelySupportedSeqSet hs_neg hs_pos
  let φ := Gabor.euclidReflectLp g
  have hφ_real : φ ∈ realLpSubspace d := reflect_mem_realLpSubspace hg_real
  have hφ_ne : φ ≠ 0 := reflect_ne_zero hg_ne
  have hf₁_eq : Gabor.euclidTranslateLp (-lam) φ + Complex.I • Gabor.euclidTranslateLp lam φ =
      metaplecticSeries 1 Λ φ c := by
    rw [metaplecticSeries_add_of_finitelySupported 1 φ hs_neg hs_pos, metaplecticSeries_single,
      metaplecticSeries_single, metaplecticTranslate_one, metaplecticTranslate_one, one_smul]
  have hf₂_eq : Gabor.euclidTranslateLp (-lam) φ - Complex.I • Gabor.euclidTranslateLp lam φ =
      metaplecticConjSeries 1 Λ φ c := by
    rw [metaplecticConjSeries_add_of_finitelySupported 1 φ hs_neg hs_pos,
      metaplecticConjSeries_single, metaplecticConjSeries_single, metaplecticTranslate_one,
      metaplecticTranslate_one, star_one, one_smul, Complex.star_def, Complex.conj_I, neg_smul,
      ← sub_eq_add_neg]
  have hconj : Gabor.euclidTranslateLp (-lam) φ - Complex.I • Gabor.euclidTranslateLp lam φ =
      Gabor.euclidConjLp
        (Gabor.euclidTranslateLp (-lam) φ + Complex.I • Gabor.euclidTranslateLp lam φ) := by
    rw [Gabor.euclidConjLp_add, Gabor.euclidConjLp_smul,
      mem_realLpSubspace_iff_conj_eq.mp (translate_mem_realLpSubspace (-lam) hφ_real),
      mem_realLpSubspace_iff_conj_eq.mp (translate_mem_realLpSubspace lam hφ_real),
      Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hp_ne : p_neg ≠ p_pos := fun h ↦ neg_ne_self_of_ne_zero hlam_ne (congrArg Subtype.val h)
  have hc_nc : c ∈ nonCollinearSeqSet Λ := by
    rw [mem_nonCollinearSeqSet_iff]; rintro ⟨α, hα⟩
    obtain ⟨r₁, hr₁⟩ := hα p_neg; obtain ⟨r₂, hr₂⟩ := hα p_pos
    have h1 : c p_neg = 1 := by simp [c, lp.single_apply, Pi.single_eq_of_ne hp_ne]
    have h2 : c p_pos = Complex.I := by simp [c, lp.single_apply, Pi.single_eq_of_ne hp_ne.symm]
    rw [h1] at hr₁; rw [h2, eq_inv_of_mul_eq_one_left hr₁.symm] at hr₂
    simpa using congrArg Complex.im hr₂
  refine ⟨by rw [← metaplecticShiftInvariantSpace_one, hf₁_eq]
             exact metaplecticSeries_mem_metaplecticShiftInvariantSpace_of_finitelySupported 1 φ
               hc_fin, hconj, ?_, ?_, by
      rw [hf₁_eq, hf₂_eq]
      exact (not_lpPhaseEquiv_metaplecticSeries_iff_of_finitelySupported 1 Λ hφ_ne hc_fin).mpr
        hc_nc⟩
  · filter_upwards [ae_norm_euclidConjLp
      (Gabor.euclidTranslateLp (-lam) φ + Complex.I • Gabor.euclidTranslateLp lam φ)] with t ht
    rw [hconj, ht]
  · intro z hz; rw [hf₁_eq, hf₂_eq]
    exact norm_stft_metaplecticSeries_eq_of_finitelySupported g 1 Λ hc_fin
      ⟨z, by rwa [reciprocalLattice_reciprocalLattice hℬ],
        by rw [Submonoid.coe_one, phaseMatrixAct_one]⟩

/-- Pauli-type non-uniqueness on separable lattices for arbitrary `g ∈ realLpSubspace d` (`0 < d`):
there exist `f₁, f₂ ∈ L²(ℝ^d, ℂ)` with equal spectrogram moduli on `ℒ`, equal pointwise moduli a.e.,
and `¬ Gabor.LpPhaseEquiv f₁ f₂`. -/
theorem exists_pauli_partners_of_isSeparablePhaseLattice (hd : 0 < d)
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hg : g ∈ realLpSubspace d)
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : IsSeparablePhaseLattice ℒ) :
    ∃ f₁ f₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ z ∈ ℒ, ‖Gabor.euclidStft g f₁ z.1 z.2‖ = ‖Gabor.euclidStft g f₂ z.1 z.2‖) ∧
      (∀ᵐ t ∂volume,
        ‖(f₁ : EuclideanSpace ℝ (Fin d) → ℂ) t‖ = ‖(f₂ : EuclideanSpace ℝ (Fin d) → ℂ) t‖) ∧
      ¬ Gabor.LpPhaseEquiv f₁ f₂ := by
  obtain ⟨𝒜, ℬ, _, hℬ, rfl⟩ := hℒ
  obtain ⟨lam, hlam, hlam_ne⟩ :=
    exists_mem_ne_zero_of_isEuclidLattice hd (isEuclidLattice_reciprocalLattice hℬ)
  by_cases hg_ne : g = 0
  · subst hg_ne; obtain ⟨-, -, hmod, -, hnot⟩ := pauli_partners_of_mem_reciprocalLattice
      (unitCubeRealWindow_mem_realLpSubspace d) (unitCubeRealWindow_ne_zero d) hℬ hlam hlam_ne
    exact ⟨_, _, fun z _ ↦ by simp, hmod, hnot⟩
  · obtain ⟨-, -, hmod, hstft, hnot⟩ :=
      pauli_partners_of_mem_reciprocalLattice hg hg_ne hℬ hlam hlam_ne
    exact ⟨_, _, fun z hz ↦ hstft z ⟨Set.mem_univ z.1, hz.2⟩, hmod, hnot⟩

end PauliNonUniqueness

/-! ### 3. Real-valuedness criterion for `-J` metaplectic series -/

section RealValuednessCriterion

variable {d : ℕ}

/-- Any convergent `-J` metaplectic series over a Euclidean lattice `Λ` with `φ ∈ realLpSubspace d`
and `c ∈ hermitianSeqSet Λ` has sum in `realLpSubspace d`. -/
theorem metaplecticSeries_symplecticNegJ_mem_realLpSubspace_of_hasSum
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsEuclidLattice Λ)
    {φ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hφ : φ ∈ realLpSubspace d)
    {c : lp (fun _ : ↥Λ ↦ ℂ) 2} (hc : c ∈ hermitianSeqSet Λ)
    (hf : HasSum (fun x : ↥Λ ↦ c x • metaplecticTranslate (Gabor.symplecticNegJ d) x.1 φ) f) :
    f ∈ realLpSubspace d := by
  rw [mem_realLpSubspace_iff_conj_eq]
  let conjHom : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →+
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ⟨⟨Gabor.euclidConjLp, Gabor.euclidConjLp_zero⟩, Gabor.euclidConjLp_add⟩
  have hconj_sum := hf.map conjHom Gabor.continuous_euclidConjLp
  have hterm : (fun x : ↥Λ ↦ conjHom (c x • metaplecticTranslate (Gabor.symplecticNegJ d) x.1 φ)) =
      (fun y : ↥Λ ↦ c y • metaplecticTranslate (Gabor.symplecticNegJ d) y.1 φ) ∘
        latticeNegEquiv hΛ := funext fun x ↦ by
    have hcx := mem_hermitianSeqSet_iff.mp hc x (latticeNegEquiv hΛ x) (coe_latticeNegEquiv hΛ x)
    change Gabor.euclidConjLp (c x • metaplecticTranslate (Gabor.symplecticNegJ d) x.1 φ) = _
    simp only [Function.comp_apply, metaplecticTranslate_symplecticNegJ, Gabor.euclidConjLp_smul,
      Gabor.euclidConjLp_euclidModulateLp, mem_realLpSubspace_iff_conj_eq.mp hφ,
      coe_latticeNegEquiv, ← hcx]
  rw [Function.comp_def, hterm] at hconj_sum
  exact ((latticeNegEquiv hΛ).hasSum_iff.mp hconj_sum).unique hf

/-- Finitely supported real-valuedness criterion for `metaplecticSeries (-J) Λ φ c`. -/
theorem metaplecticSeries_symplecticNegJ_mem_realLpSubspace_of_finitelySupported
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsEuclidLattice Λ)
    {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hφ : φ ∈ realLpSubspace d)
    {c : lp (fun _ : ↥Λ ↦ ℂ) 2} (hc : c ∈ finitelySupportedSeqSet Λ ∩ hermitianSeqSet Λ) :
    metaplecticSeries (Gabor.symplecticNegJ d) Λ φ c ∈ realLpSubspace d :=
  metaplecticSeries_symplecticNegJ_mem_realLpSubspace_of_hasSum hΛ hφ hc.2
    (hasSum_metaplecticSeries_of_finitelySupported (Gabor.symplecticNegJ d) φ hc.1)

private lemma metaplecticConjSeries_symplecticNegJ_mem_realLpSubspace
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsEuclidLattice Λ)
    {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hφ : φ ∈ realLpSubspace d)
    {c : lp (fun _ : ↥Λ ↦ ℂ) 2} (hc : c ∈ finitelySupportedSeqSet Λ ∩ hermitianSeqSet Λ) :
    metaplecticConjSeries (Gabor.symplecticNegJ d) Λ φ c ∈ realLpSubspace d := by
  rw [metaplecticConjSeries_eq_metaplecticSeries_lpConj]
  exact metaplecticSeries_symplecticNegJ_mem_realLpSubspace_of_finitelySupported hΛ hφ
    ⟨lpConj_mem_finitelySupportedSeqSet_iff.mpr hc.1, lpConj_mem_hermitianSeqSet_iff.mpr hc.2⟩

/-- Square-summable real-valuedness criterion when `𝔭_{Λ^*}[𝓕⁻¹ φ] ∈ L^∞(ℝ^d)` and
`c ∈ hermitianSeqSet Λ`. -/
theorem metaplecticSeries_symplecticNegJ_mem_realLpSubspace_of_periodization_memLp_top
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsEuclidLattice Λ)
    {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hφ : φ ∈ realLpSubspace d)
    (hmem : MemLp (periodization (reciprocalLattice Λ)
      ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm φ)) ∞ volume)
    {c : lp (fun _ : ↥Λ ↦ ℂ) 2} (hc : c ∈ hermitianSeqSet Λ) :
    metaplecticSeries (Gabor.symplecticNegJ d) Λ φ c ∈ realLpSubspace d := by
  obtain ⟨_, _, _, hsumm⟩ := exists_pos_isBesselFamily_metaplecticTranslate (Gabor.symplecticNegJ d)
    hΛ (by rwa [Gabor.metaplecticOp_symplecticNegJ])
  rw [metaplecticSeries_def]
  exact metaplecticSeries_symplecticNegJ_mem_realLpSubspace_of_hasSum hΛ hφ hc (hsumm c).hasSum

/-- Fundamental-domain real-valuedness criterion on `matrixLattice M`. -/
theorem metaplecticSeries_symplecticNegJ_mem_realLpSubspace_of_periodization_memLp_top_matrixLattice
    (M : Matrix.GeneralLinearGroup (Fin d) ℝ)
    {φ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hφ : φ ∈ realLpSubspace d)
    (hmem : MemLp (periodization (reciprocalLattice (matrixLattice M))
      ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm φ)) ∞
      (volume.restrict (fundamentalDomain (dualMatrix M))))
    {c : lp (fun _ : ↥(matrixLattice M) ↦ ℂ) 2} (hc : c ∈ hermitianSeqSet (matrixLattice M)) :
    metaplecticSeries (Gabor.symplecticNegJ d) (matrixLattice M) φ c ∈ realLpSubspace d :=
  metaplecticSeries_symplecticNegJ_mem_realLpSubspace_of_periodization_memLp_top
    (isEuclidLattice_matrixLattice M) hφ
    ((memLp_top_periodization_restrict_fundamentalDomain_iff
      (reciprocalLattice_matrixLattice M).symm _).mp hmem) hc

end RealValuednessCriterion

/-! ### 4. Failure of sign retrieval on `Λ × ℝ^d`, separable lattices, and rational lattices -/

section SignRetrievalCounterexamples

variable {d : ℕ}

private lemma real_pair_of_mem_seq_cone
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hg : g ∈ realLpSubspace d) (hg_ne : g ≠ 0) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) {c : lp (fun _ : ↥(reciprocalLattice Λ) ↦ ℂ) 2}
    (hc : c ∈ finitelySupportedSeqSet (reciprocalLattice Λ) ∩
      nonCollinearSeqSet (reciprocalLattice Λ) ∩ hermitianSeqSet (reciprocalLattice Λ)) :
    let f₁ := metaplecticSeries (Gabor.symplecticNegJ d) (reciprocalLattice Λ)
      (Gabor.euclidReflectLp g) c
    let f₂ := metaplecticConjSeries (Gabor.symplecticNegJ d) (reciprocalLattice Λ)
      (Gabor.euclidReflectLp g) c
    f₁ ∈ realLpSubspace d ∧ f₂ ∈ realLpSubspace d ∧ ¬ Gabor.LpPhaseEquiv f₁ f₂ ∧
      ∀ z ∈ Λ ×ˢ Set.univ, ‖Gabor.euclidStft g f₁ z.1 z.2‖ = ‖Gabor.euclidStft g f₂ z.1 z.2‖ := by
  have hΛ_dual : IsEuclidLattice (reciprocalLattice Λ) := isEuclidLattice_reciprocalLattice hΛ
  refine ⟨metaplecticSeries_symplecticNegJ_mem_realLpSubspace_of_finitelySupported hΛ_dual
      (reflect_mem_realLpSubspace hg) ⟨hc.1.1, hc.2⟩,
    metaplecticConjSeries_symplecticNegJ_mem_realLpSubspace hΛ_dual
      (reflect_mem_realLpSubspace hg) ⟨hc.1.1, hc.2⟩,
    (not_lpPhaseEquiv_metaplecticSeries_iff_of_finitelySupported (Gabor.symplecticNegJ d)
      (reciprocalLattice Λ) (reflect_ne_zero hg_ne) hc.1.1).mpr hc.1.2,
    fun z hz ↦ norm_stft_metaplecticSeries_eq_of_finitelySupported g (Gabor.symplecticNegJ d)
      (reciprocalLattice Λ) hc.1.1 (by rwa [Gabor.coe_symplecticNegJ,
        reciprocalLattice_reciprocalLattice hΛ, image_phaseMatrixAct_neg_J_univ_prod])⟩

/-- Real counterexamples on `ℒ ⊆ Λ × ℝ^d` for `0 < d` and arbitrary `g ∈ realLpSubspace d`. -/
theorem exists_real_counterexamples_of_subset_lattice_prod_univ (hd : 0 < d)
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hg : g ∈ realLpSubspace d)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsEuclidLattice Λ)
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} (hℒ : ℒ ⊆ Λ ×ˢ Set.univ) :
    ∃ f₁ ∈ realLpSubspace d, ∃ f₂ ∈ realLpSubspace d,
      (∀ z ∈ ℒ, ‖Gabor.euclidStft g f₁ z.1 z.2‖ = ‖Gabor.euclidStft g f₂ z.1 z.2‖) ∧
      ¬ Gabor.LpPhaseEquiv f₁ f₂ := by
  obtain ⟨⟨c, hc⟩, -⟩ := nonempty_and_isInfiniteDimCone_finitelySupported_nonCollinear_hermitian
    hd (isEuclidLattice_reciprocalLattice hΛ)
  by_cases hg0 : g = 0
  · subst hg0; obtain ⟨hf₁, hf₂, hnot, -⟩ := real_pair_of_mem_seq_cone
      (unitCubeRealWindow_mem_realLpSubspace d) (unitCubeRealWindow_ne_zero d) hΛ hc
    exact ⟨_, hf₁, _, hf₂, fun z _ ↦ by simp, hnot⟩
  · obtain ⟨hf₁, hf₂, hnot, hstft⟩ := real_pair_of_mem_seq_cone hg hg0 hΛ hc
    exact ⟨_, hf₁, _, hf₂, fun z hz ↦ hstft z (hℒ hz), hnot⟩

/-- Non-uniqueness in `L²(ℝ^d, ℝ)` on `Λ × ℝ^d` or separable lattices (`0 < d`). -/
theorem exists_real_counterexamples_of_lattice_prod_univ_or_isSeparable (hd : 0 < d)
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hg : g ∈ realLpSubspace d)
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : (∃ Λ : Set (EuclideanSpace ℝ (Fin d)), IsEuclidLattice Λ ∧ ℒ = Λ ×ˢ Set.univ) ∨
      IsSeparablePhaseLattice ℒ) :
    ∃ f₁ ∈ realLpSubspace d, ∃ f₂ ∈ realLpSubspace d,
      (∀ z ∈ ℒ, ‖Gabor.euclidStft g f₁ z.1 z.2‖ = ‖Gabor.euclidStft g f₂ z.1 z.2‖) ∧
      ¬ Gabor.LpPhaseEquiv f₁ f₂ := by
  rcases hℒ with ⟨Λ, hΛ, rfl⟩ | ⟨𝒜, ℬ, h𝒜, _, rfl⟩
  · exact exists_real_counterexamples_of_subset_lattice_prod_univ hd hg hΛ Subset.rfl
  · exact exists_real_counterexamples_of_subset_lattice_prod_univ hd hg h𝒜
      (Set.prod_mono Subset.rfl (Set.subset_univ ℬ))

/-- Sign-retrieval form yielding `f₁ ≠ f₂` and `f₁ ≠ -f₂` in `L²(ℝ^d, ℝ)`. -/
theorem exists_real_sign_counterexamples_of_lattice_prod_univ_or_isSeparable (hd : 0 < d)
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hg : g ∈ realLpSubspace d)
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : (∃ Λ : Set (EuclideanSpace ℝ (Fin d)), IsEuclidLattice Λ ∧ ℒ = Λ ×ˢ Set.univ) ∨
      IsSeparablePhaseLattice ℒ) :
    ∃ f₁ ∈ realLpSubspace d, ∃ f₂ ∈ realLpSubspace d,
      (∀ z ∈ ℒ, ‖Gabor.euclidStft g f₁ z.1 z.2‖ = ‖Gabor.euclidStft g f₂ z.1 z.2‖) ∧
      f₁ ≠ f₂ ∧ f₁ ≠ -f₂ := by
  obtain ⟨f₁, hf₁, f₂, hf₂, hstft, hnot⟩ :=
    exists_real_counterexamples_of_lattice_prod_univ_or_isSeparable hd hg hℒ
  exact ⟨f₁, hf₁, f₂, hf₂, hstft, not_or.mp
    (mt (lpPhaseEquiv_iff_eq_or_eq_neg_of_mem_realLpSubspace hf₁ hf₂).mpr hnot)⟩

/-- Sign-retrieval failure on `phaseLatticeOfRat L` (`0 < d`, `L ∈ GL_{2d}(ℚ)`). -/
theorem exists_real_counterexamples_phaseLatticeOfRat (hd : 0 < d)
    (L : Matrix.GeneralLinearGroup (Fin d ⊕ Fin d) ℚ)
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hg : g ∈ realLpSubspace d) :
    ∃ f₁ ∈ realLpSubspace d, ∃ f₂ ∈ realLpSubspace d,
      (∀ z ∈ phaseLatticeOfRat L,
        ‖Gabor.euclidStft g f₁ z.1 z.2‖ = ‖Gabor.euclidStft g f₂ z.1 z.2‖) ∧
      ¬ Gabor.LpPhaseEquiv f₁ f₂ := by
  obtain ⟨𝒟, _, hsep, hsub⟩ := exists_rectangular_superset_of_rat L
  obtain ⟨f₁, hf₁, f₂, hf₂, hstft, hnot⟩ :=
    exists_real_counterexamples_of_lattice_prod_univ_or_isSeparable hd hg (Or.inr hsep)
  exact ⟨f₁, hf₁, f₂, hf₂, fun z hz ↦ hstft z (hsub hz), hnot⟩

end SignRetrievalCounterexamples

/-! ### 5. Real non-uniqueness class `𝒩_ℝ(g, ℒ)` and infinite-dimensional real cones -/

section RealNonUniquenessCone

variable {d : ℕ}

/-- Ambient real non-uniqueness set `𝒩_ℝ(g, ℒ) ⊆ L²(ℝ^d, ℂ)`. -/
def realNonUniquenessSet (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  {f ∈ realLpSubspace d | ∃ h ∈ realLpSubspace d, ¬ Gabor.LpPhaseEquiv h f ∧
    ∀ z ∈ ℒ, ‖Gabor.euclidStft g f z.1 z.2‖ = ‖Gabor.euclidStft g h z.1 z.2‖}
theorem realNonUniquenessSet_def (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    realNonUniquenessSet g ℒ = {f ∈ realLpSubspace d | ∃ h ∈ realLpSubspace d,
      ¬ Gabor.LpPhaseEquiv h f ∧
        ∀ z ∈ ℒ, ‖Gabor.euclidStft g f z.1 z.2‖ = ‖Gabor.euclidStft g h z.1 z.2‖} := by rfl
@[simp, grind =] theorem mem_realNonUniquenessSet_iff
    {g f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} :
    f ∈ realNonUniquenessSet g ℒ ↔ f ∈ realLpSubspace d ∧ ∃ h ∈ realLpSubspace d,
      ¬ Gabor.LpPhaseEquiv h f ∧
        ∀ z ∈ ℒ, ‖Gabor.euclidStft g f z.1 z.2‖ = ‖Gabor.euclidStft g h z.1 z.2‖ := by rfl

/-- Subspace-typed real non-uniqueness class `𝒩_ℝ(g, ℒ) ⊆ ↥(realLpSubspace d)`. -/
def realNonUniquenessClass (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : Set ↥(realLpSubspace d) :=
  {f : ↥(realLpSubspace d) | ∃ h : ↥(realLpSubspace d), ¬ Gabor.LpPhaseEquiv h.1 f.1 ∧
    ∀ z ∈ ℒ, ‖Gabor.euclidStft g f.1 z.1 z.2‖ = ‖Gabor.euclidStft g h.1 z.1 z.2‖}
theorem realNonUniquenessClass_def (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    realNonUniquenessClass g ℒ = {f : ↥(realLpSubspace d) | ∃ h : ↥(realLpSubspace d),
      ¬ Gabor.LpPhaseEquiv h.1 f.1 ∧
        ∀ z ∈ ℒ, ‖Gabor.euclidStft g f.1 z.1 z.2‖ = ‖Gabor.euclidStft g h.1 z.1 z.2‖} := by rfl
@[simp, grind =] theorem mem_realNonUniquenessClass_iff
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} {f : ↥(realLpSubspace d)} :
    f ∈ realNonUniquenessClass g ℒ ↔ ∃ h : ↥(realLpSubspace d), ¬ Gabor.LpPhaseEquiv h.1 f.1 ∧
      ∀ z ∈ ℒ, ‖Gabor.euclidStft g f.1 z.1 z.2‖ = ‖Gabor.euclidStft g h.1 z.1 z.2‖ := by rfl

/-- Bridge between `realNonUniquenessClass g ℒ` and `realNonUniquenessSet g ℒ`. -/
theorem mem_realNonUniquenessClass_iff_coe_mem
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} (f : ↥(realLpSubspace d)) :
    f ∈ realNonUniquenessClass g ℒ ↔ f.1 ∈ realNonUniquenessSet g ℒ := by
  simp only [mem_realNonUniquenessClass_iff, mem_realNonUniquenessSet_iff, f.2, true_and]
  exact ⟨fun ⟨h, hne, hs⟩ ↦ ⟨h.1, h.2, hne, hs⟩, fun ⟨h, hh, hne, hs⟩ ↦ ⟨⟨h, hh⟩, hne, hs⟩⟩

/-- Subtype image of `realNonUniquenessClass g ℒ` equals `realNonUniquenessSet g ℒ`. -/
theorem image_subtype_realNonUniquenessClass
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    (realLpSubspace d).subtype '' realNonUniquenessClass g ℒ = realNonUniquenessSet g ℒ := by
  ext f; simp only [Set.mem_image, Submodule.coe_subtype]
  exact ⟨fun ⟨x, hx, hxf⟩ ↦ hxf ▸ (mem_realNonUniquenessClass_iff_coe_mem x).mp hx,
    fun hf ↦ ⟨⟨f, hf.1⟩, (mem_realNonUniquenessClass_iff_coe_mem ⟨f, hf.1⟩).mpr hf, rfl⟩⟩

/-- `realNonUniquenessSet g ℒ = ∅` iff samples on `ℒ` determine `realLpSubspace d` up to sign. -/
theorem realNonUniquenessSet_eq_empty_iff
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} :
    realNonUniquenessSet g ℒ = ∅ ↔ ∀ f ∈ realLpSubspace d, ∀ h ∈ realLpSubspace d,
      (∀ z ∈ ℒ, ‖Gabor.euclidStft g f z.1 z.2‖ = ‖Gabor.euclidStft g h z.1 z.2‖) →
        (f = h ∨ f = -h) := by
  rw [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun hempty f hf h hh hstft ↦ ?_, fun huniq f ⟨hf, h, hh, hne, hstft⟩ ↦ ?_⟩
  · rw [← lpPhaseEquiv_iff_eq_or_eq_neg_of_mem_realLpSubspace hf hh]
    by_contra hnot; exact hempty f ⟨hf, h, hh, mt Gabor.LpPhaseEquiv.symm hnot, hstft⟩
  · exact hne ((lpPhaseEquiv_iff_eq_or_eq_neg_of_mem_realLpSubspace hf hh).mpr
      (huniq f hf h hh hstft)).symm

/-- `realNonUniquenessClass g ℒ = ∅` iff samples on `ℒ` fix `↥(realLpSubspace d)` up to sign. -/
theorem realNonUniquenessClass_eq_empty_iff
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} :
    realNonUniquenessClass g ℒ = ∅ ↔ ∀ f h : ↥(realLpSubspace d),
      (∀ z ∈ ℒ, ‖Gabor.euclidStft g f.1 z.1 z.2‖ = ‖Gabor.euclidStft g h.1 z.1 z.2‖) →
        (f = h ∨ f = -h) := by
  rw [← Set.image_eq_empty (f := (realLpSubspace d).subtype), image_subtype_realNonUniquenessClass,
    realNonUniquenessSet_eq_empty_iff]
  exact ⟨fun h f h' hs ↦ (h f.1 f.2 h'.1 h'.2 hs).imp Subtype.ext Subtype.ext,
    fun h f hf h' hh' hs ↦
      (h ⟨f, hf⟩ ⟨h', hh'⟩ hs).imp (congrArg Subtype.val) (congrArg Subtype.val)⟩

/-- Explicit `-J` modulation synthesis cone over `c₀₀(Λ^*) ∩ ℓ²_𝒪(Λ^*) ∩ ℓ²_ℋ(Λ^*)`. -/
def realCounterexampleCone (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  (fun c : lp (fun _ : ↥(reciprocalLattice Λ) ↦ ℂ) 2 ↦
    metaplecticSeries (Gabor.symplecticNegJ d) (reciprocalLattice Λ) (Gabor.euclidReflectLp g) c) ''
    (finitelySupportedSeqSet (reciprocalLattice Λ) ∩
      nonCollinearSeqSet (reciprocalLattice Λ) ∩ hermitianSeqSet (reciprocalLattice Λ))
theorem realCounterexampleCone_def (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    realCounterexampleCone g Λ = (fun c : lp (fun _ : ↥(reciprocalLattice Λ) ↦ ℂ) 2 ↦
      metaplecticSeries (Gabor.symplecticNegJ d) (reciprocalLattice Λ)
        (Gabor.euclidReflectLp g) c) ''
      (finitelySupportedSeqSet (reciprocalLattice Λ) ∩
        nonCollinearSeqSet (reciprocalLattice Λ) ∩ hermitianSeqSet (reciprocalLattice Λ)) := by rfl

/-- Set-comprehension representation of `realCounterexampleCone g Λ` inside `𝒱_{Λ^*}^{-J}(R g)`. -/
theorem realCounterexampleCone_eq_sep (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    realCounterexampleCone g Λ =
      {f ∈ metaplecticShiftInvariantSpace (Gabor.symplecticNegJ d) (reciprocalLattice Λ)
          (Gabor.euclidReflectLp g) |
        ∃ c ∈ finitelySupportedSeqSet (reciprocalLattice Λ) ∩
            nonCollinearSeqSet (reciprocalLattice Λ) ∩ hermitianSeqSet (reciprocalLattice Λ),
          f = metaplecticSeries (Gabor.symplecticNegJ d) (reciprocalLattice Λ)
            (Gabor.euclidReflectLp g) c} := by
  ext f; rw [realCounterexampleCone_def, Set.mem_image]
  exact ⟨fun ⟨c, hc, hfc⟩ ↦ ⟨hfc ▸
      metaplecticSeries_mem_metaplecticShiftInvariantSpace_of_finitelySupported
        (Gabor.symplecticNegJ d) (Gabor.euclidReflectLp g) hc.1.1, c, hc, hfc.symm⟩,
    fun ⟨_, c, hc, hfc⟩ ↦ ⟨c, hc, hfc.symm⟩⟩

/-- Pullback of `realCounterexampleCone g Λ` to `↥(realLpSubspace d)`. -/
def realCounterexampleSubspaceCone (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) : Set ↥(realLpSubspace d) :=
  (realLpSubspace d).subtype ⁻¹' realCounterexampleCone g Λ
theorem realCounterexampleSubspaceCone_def
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    realCounterexampleSubspaceCone g Λ =
      (realLpSubspace d).subtype ⁻¹' realCounterexampleCone g Λ := by rfl

/-- When `g = 0`, `realCounterexampleCone 0 Λ` is contained in `⊥`. -/
theorem realCounterexampleCone_zero_subset_bot (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    realCounterexampleCone (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) Λ ⊆
      ((⊥ : Submodule ℝ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) :
        Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) := by
  rw [realCounterexampleCone_def]; rintro _ ⟨c, _, rfl⟩; simp

/-- Counterexample at `g = 0`: `realCounterexampleCone 0 Λ` is not an infinite-dimensional cone. -/
theorem not_isInfiniteDimCone_realCounterexampleCone_zero (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    ¬ IsInfiniteDimCone ℝ
      (realCounterexampleCone (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) Λ) :=
  fun h ↦ ((isInfiniteDimCone_iff ℝ).mp h).2 ⊥ inferInstance
    (realCounterexampleCone_zero_subset_bot Λ)

/-- Subspace counterexample at `g = 0`: `realCounterexampleSubspaceCone 0 Λ` is not infinite-dim. -/
theorem not_isInfiniteDimCone_realCounterexampleSubspaceCone_zero
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    ¬ IsInfiniteDimCone ℝ (realCounterexampleSubspaceCone
      (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) Λ) := fun h ↦ by
  refine ((isInfiniteDimCone_iff ℝ).mp h).2 ⊥ inferInstance ?_
  rw [realCounterexampleSubspaceCone_def]
  exact fun _ hx ↦ Subtype.ext (realCounterexampleCone_zero_subset_bot Λ hx)

/-- Genuine-carrier counterexample (`d = 1`, `g = 0`) refuting infinite-dimensionality of `C`. -/
theorem exists_isEuclidLattice_not_isInfiniteDimCone_realCounterexampleCone_zero :
    ∃ (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))))
      (Λ : Set (EuclideanSpace ℝ (Fin 1)))
      (ℒ : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))),
      g ∈ realLpSubspace 1 ∧ IsEuclidLattice Λ ∧ ℒ ⊆ Λ ×ˢ Set.univ ∧
        ¬ IsInfiniteDimCone ℝ (realCounterexampleCone g Λ) :=
  ⟨0, scaledIntLattice 1 1, scaledIntLattice 1 1 ×ˢ Set.univ, (realLpSubspace 1).zero_mem,
    isEuclidLattice_scaledIntLattice 1 one_ne_zero, Subset.rfl,
    not_isInfiniteDimCone_realCounterexampleCone_zero _⟩

private lemma isInfiniteDimCone_preimage_subtype {V : Type*} [AddCommGroup V] [Module ℝ V]
    {W : Submodule ℝ V} {C : Set V} (hsub : C ⊆ (W : Set V)) (hC : IsInfiniteDimCone ℝ C) :
    IsInfiniteDimCone ℝ (W.subtype ⁻¹' C) := by
  rw [isInfiniteDimCone_iff] at hC ⊢
  refine ⟨isPositiveCone_iff.mpr fun x hx κ hκ ↦ isPositiveCone_iff.mp hC.1 x.1 hx κ hκ,
    fun U hU hCU ↦ ?_⟩
  have : Module.Finite ℝ U := hU
  exact hC.2 (U.map W.subtype) (Module.Finite.map U W.subtype)
    fun v hv ↦ ⟨⟨v, hsub hv⟩, hCU hv, rfl⟩

/-- Repaired explicit real-cone theorem (`g ≠ 0`): `realCounterexampleCone g Λ` is an
infinite-dimensional real cone inside `realNonUniquenessSet g ℒ`. -/
theorem isInfiniteDimCone_and_subset_realCounterexampleCone (hd : 0 < d)
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hg_real : g ∈ realLpSubspace d) (hg_ne : g ≠ 0) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : ℒ ⊆ Λ ×ˢ Set.univ) :
    IsInfiniteDimCone ℝ (realCounterexampleCone g Λ) ∧
      realCounterexampleCone g Λ ⊆ realNonUniquenessSet g ℒ := by
  rw [realCounterexampleCone_def]
  obtain ⟨_, hseq_cone⟩ := nonempty_and_isInfiniteDimCone_finitelySupported_nonCollinear_hermitian
    hd (isEuclidLattice_reciprocalLattice hΛ)
  refine ⟨isInfiniteDimCone_real_image_metaplecticSeries (Gabor.symplecticNegJ d)
      (reciprocalLattice Λ) (reflect_ne_zero hg_ne) (fun _ hc ↦ hc.1.1) hseq_cone, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨hf₁, hf₂, hnot, hs⟩ := real_pair_of_mem_seq_cone hg_real hg_ne hΛ hc
  exact ⟨hf₁, _, hf₂, mt Gabor.LpPhaseEquiv.symm hnot, fun z hz ↦ hs z (hℒ hz)⟩

/-- Subtype image of `realCounterexampleSubspaceCone g Λ` equals `realCounterexampleCone g Λ`. -/
theorem image_subtype_realCounterexampleSubspaceCone
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hg_real : g ∈ realLpSubspace d)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsEuclidLattice Λ) :
    (realLpSubspace d).subtype '' realCounterexampleSubspaceCone g Λ =
      realCounterexampleCone g Λ := by
  ext f; rw [realCounterexampleSubspaceCone_def, realCounterexampleCone_def]
  simp only [Set.mem_image, Set.mem_preimage, Submodule.coe_subtype]
  refine ⟨fun ⟨x, hx, hxf⟩ ↦ hxf ▸ hx, fun ⟨c, hc, hfc⟩ ↦ hfc ▸ ⟨⟨_,
    metaplecticSeries_symplecticNegJ_mem_realLpSubspace_of_finitelySupported
      (isEuclidLattice_reciprocalLattice hΛ) (reflect_mem_realLpSubspace hg_real) ⟨hc.1.1, hc.2⟩⟩,
    ⟨c, hc, rfl⟩, rfl⟩⟩

/-- Subspace form of the repaired explicit real-cone theorem (`g ≠ 0`). -/
theorem isInfiniteDimCone_and_subset_realCounterexampleSubspaceCone (hd : 0 < d)
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hg_real : g ∈ realLpSubspace d) (hg_ne : g ≠ 0) {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsEuclidLattice Λ) {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hℒ : ℒ ⊆ Λ ×ˢ Set.univ) :
    IsInfiniteDimCone ℝ (realCounterexampleSubspaceCone g Λ) ∧
      realCounterexampleSubspaceCone g Λ ⊆ realNonUniquenessClass g ℒ := by
  obtain ⟨hcone, hsub⟩ := isInfiniteDimCone_and_subset_realCounterexampleCone hd hg_real hg_ne hΛ hℒ
  rw [realCounterexampleSubspaceCone_def]
  exact ⟨isInfiniteDimCone_preimage_subtype (fun _ hf ↦ (hsub hf).1) hcone,
    fun x hx ↦ (mem_realNonUniquenessClass_iff_coe_mem x).mpr (hsub hx)⟩

/-- Unconditional infinite-dimensional real cone in `realNonUniquenessSet g ℒ` (`0 < d`). -/
theorem exists_isInfiniteDimCone_subset_realNonUniquenessSet (hd : 0 < d)
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hg_real : g ∈ realLpSubspace d)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsEuclidLattice Λ)
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} (hℒ : ℒ ⊆ Λ ×ˢ Set.univ) :
    ∃ C : Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      IsInfiniteDimCone ℝ C ∧ C ⊆ realNonUniquenessSet g ℒ := by
  by_cases hg_ne : g = 0
  · subst hg_ne; obtain ⟨hcone, hsub⟩ := isInfiniteDimCone_and_subset_realCounterexampleCone hd
      (unitCubeRealWindow_mem_realLpSubspace d) (unitCubeRealWindow_ne_zero d) hΛ hℒ
    refine ⟨realCounterexampleCone (unitCubeRealWindow d) Λ, hcone, fun f hf ↦ ?_⟩
    obtain ⟨hf_real, h, hh_real, hnot, -⟩ := hsub hf
    exact ⟨hf_real, h, hh_real, hnot, fun z _ ↦ by simp⟩
  · exact ⟨realCounterexampleCone g Λ,
      isInfiniteDimCone_and_subset_realCounterexampleCone hd hg_real hg_ne hΛ hℒ⟩

/-- Unconditional infinite-dimensional real cone in `realNonUniquenessClass g ℒ` (`0 < d`). -/
theorem exists_isInfiniteDimCone_subset_realNonUniquenessClass (hd : 0 < d)
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hg_real : g ∈ realLpSubspace d)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsEuclidLattice Λ)
    {ℒ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} (hℒ : ℒ ⊆ Λ ×ˢ Set.univ) :
    ∃ C : Set ↥(realLpSubspace d), IsInfiniteDimCone ℝ C ∧ C ⊆ realNonUniquenessClass g ℒ := by
  obtain ⟨C, hcone, hsub⟩ := exists_isInfiniteDimCone_subset_realNonUniquenessSet hd hg_real hΛ hℒ
  exact ⟨(realLpSubspace d).subtype ⁻¹' C,
    isInfiniteDimCone_preimage_subtype (fun _ hf ↦ (hsub hf).1) hcone,
    fun x hx ↦ (mem_realNonUniquenessClass_iff_coe_mem x).mpr (hsub hx)⟩

end RealNonUniquenessCone

end Papers.arxiv_2207_05628
