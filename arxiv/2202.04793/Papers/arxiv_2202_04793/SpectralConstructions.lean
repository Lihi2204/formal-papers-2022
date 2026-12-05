module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhifan Ye, Zhengchun Zhou, Pingzhi Fan,
   Zilong Liu, Xianfu Lei, Xiaohu Tang, "Low Ambiguity Zone: Theoretical Bounds and
   Doppler-Resilient Sequence Design in Integrated Sensing and Communication Systems",
   arXiv:2202.04793 (v1), https://arxiv.org/abs/2202.04793. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import Papers.arxiv_2202_04793.AmbiguityZone
public import Papers.arxiv_2202_04793.SpectralBounds

/-!
# Spectrally-Constrained Sequence Constructions

This module formalizes the optimal spectrally-constrained sequence (SCS) constructions from cyclic
difference sets and orthogonal unimodular sequence families from `arXiv:2202.04793v1`
(Section VI and Appendix D), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_04793.cyclicDiffCount`,
  `Papers.arxiv_2202_04793.card_image_add_inter_eq_cyclicDiffCount`,
  `Papers.arxiv_2202_04793.cyclicDiffCount_eq_card_filter_sub`,
  `Papers.arxiv_2202_04793.isDifferenceSet_zmod_iff`, and
  `Papers.arxiv_2202_04793.norm_sum_stdAddChar_sq_of_isDifferenceSet`: the cyclic difference
  function $d_{\mathcal{D}}(\varepsilon) = |(\varepsilon + \mathcal{D}) \cap \mathcal{D}|$,
  bridge to `Finset.IsDifferenceSet N n d` in $\mathrm{ZMod}\, N$, and the squared magnitude
  $n - d$ of nontrivial character sums over a difference set.
* `Papers.arxiv_2202_04793.diffSetFreqSeq`, `Papers.arxiv_2202_04793.diffSetTimeSeq`,
  `Papers.arxiv_2202_04793.norm_periodicAutoAmbiguity_diffSetTimeSeq`,
  `Papers.arxiv_2202_04793.diffSetTimeSeq_achieves_scs_global_autoAmbiguity_bound`, and
  `Papers.arxiv_2202_04793.scs_global_autoAmbiguity_bound_tight_of_isDifferenceSet`:
  frequency- and time-domain sequences constructed from an $(N, n, 1)$ cyclic difference set,
  their three-valued periodic auto-ambiguity magnitude distribution, and exact attainment of the
  Theorem 3 global auto-ambiguity lower bound for spectrally-constrained sequences.
* `Papers.arxiv_2202_04793.IsOrthogonalUnimodularFamily`,
  `Papers.arxiv_2202_04793.combFreqSeq`, `Papers.arxiv_2202_04793.combTimeFamily`,
  `Papers.arxiv_2202_04793.combForbiddenSet`,
  `Papers.arxiv_2202_04793.periodicCrossAmbiguity_combTimeFamily_of_dvd`,
  `Papers.arxiv_2202_04793.norm_periodicCrossAmbiguity_combTimeFamily`,
  `Papers.arxiv_2202_04793.isZeroAmbiguityZone_combTimeFamily`,
  `Papers.arxiv_2202_04793.injective_combTimeFamily`, and
  `Papers.arxiv_2202_04793.combTimeFamily_achieves_scs_zaz_bound`: interleaved comb-spectrum
  spectrally-constrained sequence families, their Eq. (70) piecewise cross-ambiguity formula,
  and attainment of the Theorem 2 ZAZ bound on $(-1, 1) \times (-k, k)$.

## Source correspondence

* Section VI, lines 792–797: `cyclicDiffCount`, `card_image_add_inter_eq_cyclicDiffCount`,
  `cyclicDiffCount_eq_card_filter_sub`, `isDifferenceSet_zmod_iff`,
  `norm_sum_stdAddChar_sq_of_isDifferenceSet`.
* Section VI, Construction 3, Eqs. (66)–(67): `diffSetFreqSeq`, `diffSetTimeSeq`,
  `isSpectrallyConstrainedDual_diffSetFreqSeq`, `isSpectrallyConstrainedSeq_diffSetTimeSeq`.
* Section VI, Lemma 4, Eq. (68) and Appendix D, Eqs. (87)–(89):
  `norm_periodicAutoAmbiguity_diffSetTimeSeq`.
* Section VI, Theorem 9: `isGlobalAutoAmbiguityBounded_diffSetTimeSeq`,
  `autoAmbiguityMax_diffSetTimeSeq`, `diffSetTimeSeq_achieves_scs_global_autoAmbiguity_bound`,
  `scs_global_autoAmbiguity_bound_tight_of_isDifferenceSet`.
* Section VI, Construction 4, Eqs. (69)–(71): `IsOrthogonalUnimodularFamily`, `combFreqSeq`,
  `combTimeFamily`, `combForbiddenSet`, `card_combForbiddenSet`,
  `isSpectrallyConstrainedFamily_combTimeFamily`,
  `periodicCrossAmbiguity_combTimeFamily_of_dvd`,
  `periodicCrossAmbiguity_combTimeFamily_eq_zero_of_not_dvd`,
  `norm_periodicCrossAmbiguity_combTimeFamily`,
  `periodicCrossAmbiguity_combTimeFamily_zero_zero`,
  `periodicCrossAmbiguity_combTimeFamily_zero_zero_of_ne`,
  `isZeroAmbiguityZone_combTimeFamily`, `rectZoneArea_combTimeFamily`,
  `injective_combTimeFamily`, `combTimeFamily_achieves_scs_zaz_bound`.

## Formalization Notes

See `README.md#formalization-notes` for Construction 4's proof
(`JSAC1570751880_final.tex:867-871`). (`norm_periodicCrossAmbiguity_combTimeFamily` gives the
exact piecewise formula over all $\tau$.)
-/

@[expose] public section

namespace Papers.arxiv_2202_04793

open Complex BigOperators

/-! ### Private Additive Character and Norm Helpers -/

private lemma star_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar (N := N) x : ℂ) = ZMod.stdAddChar (N := N) (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj, Complex.star_def]

private lemma norm_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    ‖(ZMod.stdAddChar (N := N) x : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

private lemma stdAddChar_mul_star {N : ℕ} [NeZero N] (x y : ZMod N) :
    (ZMod.stdAddChar (N := N) x : ℂ) * star (ZMod.stdAddChar (N := N) y : ℂ) =
      ZMod.stdAddChar (N := N) (x - y) := by
  rw [star_stdAddChar, ← AddChar.map_add_eq_mul, sub_eq_add_neg]

private lemma sum_stdAddChar_mul {N : ℕ} [NeZero N] (b : ZMod N) :
    ∑ x : ZMod N, (ZMod.stdAddChar (N := N) (x * b) : ℂ) =
      if b = 0 then (N : ℂ) else 0 := by
  have h := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar N)
  simpa [ZMod.card] using h

private lemma mul_star_self_eq_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-! ### 1. Cyclic Difference Sets in `ZMod N` -/

/-- The cyclic difference count $d_{\mathcal{D}}(\varepsilon) = |(\varepsilon + \mathcal{D}) \cap
\mathcal{D}| = |\{f \in \mathcal{D} \mid f - \varepsilon \in \mathcal{D}\}|$ of a subset
$\mathcal{D} \subseteq \mathrm{ZMod}\, N$ at shift $\varepsilon \in \mathrm{ZMod}\, N$. -/
def cyclicDiffCount {N : ℕ} (D : Finset (ZMod N)) (ε : ZMod N) : ℕ :=
  (D.filter (fun f : ZMod N ↦ f - ε ∈ D)).card

/-- Unfolding lemma for `cyclicDiffCount`. -/
theorem cyclicDiffCount_def {N : ℕ} (D : Finset (ZMod N)) (ε : ZMod N) :
    cyclicDiffCount D ε = (D.filter (fun f : ZMod N ↦ f - ε ∈ D)).card := rfl

/-- The cyclic difference count `cyclicDiffCount D ε` coincides with the translated-intersection
cardinality $|(\varepsilon + \mathcal{D}) \cap \mathcal{D}|$. -/
theorem card_image_add_inter_eq_cyclicDiffCount {N : ℕ} (D : Finset (ZMod N)) (ε : ZMod N) :
    ((D.image (ε + ·)) ∩ D).card = cyclicDiffCount D ε := by
  rw [cyclicDiffCount_def]
  congr 1
  ext f
  simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨g, hg, rfl⟩, hf⟩
    simpa [add_sub_cancel_left] using ⟨hf, hg⟩
  · rintro ⟨hf, hsub⟩
    exact ⟨⟨f - ε, hsub, add_sub_cancel ε f⟩, hf⟩

/-- The cyclic difference count `cyclicDiffCount D ε` equals the number of ordered pairs
$(p_1, p_2) \in \mathcal{D} \times \mathcal{D}$ with $p_1 - p_2 = \varepsilon$. -/
theorem cyclicDiffCount_eq_card_filter_sub {N : ℕ} (D : Finset (ZMod N)) (ε : ZMod N) :
    cyclicDiffCount D ε = ((D ×ˢ D).filter (fun p : ZMod N × ZMod N ↦ p.1 - p.2 = ε)).card := by
  rw [cyclicDiffCount_def]
  refine Finset.card_bij (fun f _ ↦ (f, f - ε)) ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter] at hf ⊢
    exact ⟨Finset.mem_product.mpr hf, by simp⟩
  · intro f₁ _ f₂ _ h
    exact congrArg Prod.fst h
  · rintro ⟨f₁, f₂⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    have hf2 : f₂ = f₁ - ε := by
      rw [← hp.2]
      ring
    subst hf2
    exact ⟨f₁, Finset.mem_filter.mpr hp.1, rfl⟩

/-- Equivalence between `Finset.IsDifferenceSet N n d D` and the cyclic difference count
characterization $|D| = n \land \forall \varepsilon \ne 0,\, d_{\mathcal{D}}(\varepsilon) = d$. -/
theorem isDifferenceSet_zmod_iff {N n d : ℕ} [NeZero N] (D : Finset (ZMod N)) :
    D.IsDifferenceSet N n d ↔ D.card = n ∧ ∀ ε : ZMod N, ε ≠ 0 → cyclicDiffCount D ε = d := by
  simp only [Finset.isDifferenceSet_iff, Fintype.card_eq_nat_card, Nat.card_zmod, true_and,
    cyclicDiffCount_eq_card_filter_sub]

/-- At zero shift $\varepsilon = 0$, the cyclic difference count equals $|\mathcal{D}|$. -/
@[simp]
theorem cyclicDiffCount_zero {N : ℕ} (D : Finset (ZMod N)) :
    cyclicDiffCount D 0 = D.card := by
  rw [cyclicDiffCount_def]
  congr 1
  exact Finset.filter_true_of_mem fun f hf ↦ by simpa using hf

/-- The sum of cyclic difference counts $d_{\mathcal{D}}(\varepsilon)$ over all
$\varepsilon \in \mathrm{ZMod}\, N$ equals $|\mathcal{D}|^2$. -/
theorem sum_cyclicDiffCount {N : ℕ} [NeZero N] (D : Finset (ZMod N)) :
    ∑ ε : ZMod N, cyclicDiffCount D ε = D.card * D.card := by
  simp_rw [cyclicDiffCount_def, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ f : ZMod N,
      (∑ ε : ZMod N, if f - ε ∈ D then 1 else 0) = D.card := fun f ↦ by
    have hbij :
        (∑ ε : ZMod N, if f - ε ∈ D then 1 else 0) =
          ∑ g : ZMod N, if g ∈ D then 1 else 0 :=
      Fintype.sum_equiv (Equiv.subLeft f) _ _ fun _ ↦ rfl
    rw [hbij, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp_rw [hinner, Finset.sum_const, smul_eq_mul]

private lemma norm_sum_stdAddChar_sq_eq_sum_cyclicDiffCount {N : ℕ} [NeZero N]
    (D : Finset (ZMod N)) (τ : ZMod N) :
    ((‖∑ f ∈ D, (ZMod.stdAddChar (N := N) (-(f * τ)) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ ε : ZMod N, (cyclicDiffCount D ε : ℂ) *
        (ZMod.stdAddChar (N := N) (-(ε * τ)) : ℂ) := by
  rw [← mul_star_self_eq_norm_sq, star_sum, Finset.sum_mul]
  have hexpand :
      (∑ f₁ ∈ D, (ZMod.stdAddChar (N := N) (-(f₁ * τ)) : ℂ) *
          ∑ f₂ ∈ D, star (ZMod.stdAddChar (N := N) (-(f₂ * τ)) : ℂ)) =
        ∑ f₁ ∈ D, ∑ ε : ZMod N,
          if f₁ - ε ∈ D then (ZMod.stdAddChar (N := N) (-(ε * τ)) : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun f₁ _ ↦ ?_
    rw [Finset.mul_sum]
    have hstep1 :
        (∑ f₂ ∈ D, (ZMod.stdAddChar (N := N) (-(f₁ * τ)) : ℂ) *
            star (ZMod.stdAddChar (N := N) (-(f₂ * τ)) : ℂ)) =
          ∑ f₂ : ZMod N,
            if f₂ ∈ D then (ZMod.stdAddChar (N := N) (-((f₁ - f₂) * τ)) : ℂ) else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun f₂ _ ↦ ?_
      rw [stdAddChar_mul_star]
      exact congrArg (fun x : ZMod N ↦ (ZMod.stdAddChar (N := N) x : ℂ)) (by ring)
    rw [hstep1]
    refine Fintype.sum_equiv (Equiv.subLeft f₁) _ _ fun f₂ ↦ ?_
    simp [Equiv.subLeft_apply]
  rw [hexpand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, cyclicDiffCount_def]

/-- For an $(N, n, d)$ difference set $\mathcal{D} \subseteq \mathrm{ZMod}\, N$ and any
nonzero shift $\tau \ne 0$ in $\mathrm{ZMod}\, N$, the squared magnitude of the character sum
$\sum_{f \in \mathcal{D}} e^{-j 2\pi f \tau / N}$ equals $n - d$. -/
theorem norm_sum_stdAddChar_sq_of_isDifferenceSet {N n d : ℕ} [NeZero N]
    {D : Finset (ZMod N)} (hD : D.IsDifferenceSet N n d)
    {τ : ZMod N} (hτ : τ ≠ 0) :
    ‖∑ f ∈ D, (ZMod.stdAddChar (N := N) (-(f * τ)) : ℂ)‖ ^ 2 = (n : ℝ) - (d : ℝ) := by
  have hDc := (isDifferenceSet_zmod_iff D).mp hD
  apply Complex.ofReal_injective
  rw [norm_sum_stdAddChar_sq_eq_sum_cyclicDiffCount, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_natCast]
  have hcoeff : ∀ ε : ZMod N,
      (cyclicDiffCount D ε : ℂ) =
        (d : ℂ) + if ε = 0 then ((n : ℂ) - (d : ℂ)) else 0 := fun ε ↦ by
    by_cases hε : ε = 0
    · subst hε; simp [hDc.1]
    · simp [hε, hDc.2 ε hε]
  simp_rw [hcoeff, add_mul, Finset.sum_add_distrib]
  have hsum1 :
      (∑ ε : ZMod N, (d : ℂ) * (ZMod.stdAddChar (N := N) (-(ε * τ)) : ℂ)) = 0 := by
    rw [← Finset.mul_sum]
    have hrew :
        (∑ ε : ZMod N, (ZMod.stdAddChar (N := N) (-(ε * τ)) : ℂ)) =
          ∑ ε : ZMod N, (ZMod.stdAddChar (N := N) (ε * (-τ)) : ℂ) :=
      Finset.sum_congr rfl fun ε _ ↦ by rw [mul_neg]
    rw [hrew, sum_stdAddChar_mul (-τ)]
    simp [hτ]
  have hsum2 :
      (∑ ε : ZMod N,
        (if ε = 0 then (n : ℂ) - (d : ℂ) else 0) *
          (ZMod.stdAddChar (N := N) (-(ε * τ)) : ℂ)) = (n : ℂ) - (d : ℂ) := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
       zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one]
  rw [hsum1, hsum2, zero_add]

/-! ### 2. Construction 3, Lemma 4, and Theorem 9: Optimal SCS from a Cyclic Difference Set -/

/-- Frequency-domain sequence $C(f)$ associated with a subset
$\mathcal{D} \subseteq \mathrm{ZMod}\, N$ of size $n$:
$C(f) = \sqrt{N / n}\, (-1)^{f.\mathrm{val}}$ for $f \in \mathcal{D}$ and $0$ otherwise. -/
noncomputable def diffSetFreqSeq {N : ℕ} (D : Finset (ZMod N)) (n : ℕ) (f : ZMod N) : ℂ :=
  if f ∈ D then (Real.sqrt ((N : ℝ) / (n : ℝ)) : ℂ) * ((-1 : ℂ) ^ f.val) else 0

/-- Unfolding lemma for `diffSetFreqSeq`. -/
theorem diffSetFreqSeq_def {N : ℕ} (D : Finset (ZMod N)) (n : ℕ) (f : ZMod N) :
    diffSetFreqSeq D n f =
      if f ∈ D then (Real.sqrt ((N : ℝ) / (n : ℝ)) : ℂ) * ((-1 : ℂ) ^ f.val) else 0 := rfl

/-- Time-domain dual sequence $c(t) = \mathrm{IDFT}(C)(t)$ associated with a subset
$\mathcal{D} \subseteq \mathrm{ZMod}\, N$ of size $n$. -/
noncomputable def diffSetTimeSeq {N : ℕ} [NeZero N] (D : Finset (ZMod N)) (n : ℕ) :
    ZMod N → ℂ :=
  unitaryIdft (diffSetFreqSeq D n)

/-- Unfolding lemma for `diffSetTimeSeq`. -/
theorem diffSetTimeSeq_def {N : ℕ} [NeZero N] (D : Finset (ZMod N)) (n : ℕ) :
    diffSetTimeSeq D n = unitaryIdft (diffSetFreqSeq D n) := rfl

/-- The unitary DFT of `diffSetTimeSeq D n` recovers `diffSetFreqSeq D n`. -/
@[simp]
theorem unitaryDft_diffSetTimeSeq {N : ℕ} [NeZero N] (D : Finset (ZMod N)) (n : ℕ) :
    unitaryDft (diffSetTimeSeq D n) = diffSetFreqSeq D n := by
  ext f
  exact unitaryDft_unitaryIdft (diffSetFreqSeq D n) f

/-- Pointwise norm of `diffSetFreqSeq D n f`: $\sqrt{N / n}$ on $\mathcal{D}$ and $0$ outside. -/
theorem norm_diffSetFreqSeq {N : ℕ} (D : Finset (ZMod N)) (n : ℕ) (f : ZMod N) :
    ‖diffSetFreqSeq D n f‖ = if f ∈ D then Real.sqrt ((N : ℝ) / (n : ℝ)) else 0 := by
  rw [diffSetFreqSeq_def]
  split_ifs
  · rw [norm_mul, Complex.norm_real, norm_pow, norm_neg, norm_one, one_pow, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  · exact norm_zero

/-- Pointwise squared norm of `diffSetFreqSeq D n f`: $N / n$ on $\mathcal{D}$ and $0$ outside. -/
theorem norm_diffSetFreqSeq_sq {N : ℕ} (D : Finset (ZMod N)) (n : ℕ) (f : ZMod N) :
    ‖diffSetFreqSeq D n f‖ ^ 2 = if f ∈ D then (N : ℝ) / (n : ℝ) else 0 := by
  rw [norm_diffSetFreqSeq]
  split_ifs
  · exact Real.sq_sqrt (div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg n))
  · norm_num

private lemma sub_card_compl {N : ℕ} [NeZero N] (D : Finset (ZMod N)) :
    N - Dᶜ.card = D.card := by
  have hle : D.card ≤ N := by
    simpa [ZMod.card] using D.card_le_univ
  rw [Finset.card_compl, ZMod.card]
  omega

/-- When $|\mathcal{D}| = n$, `diffSetFreqSeq D n` is a spectrally-constrained frequency-domain
dual sequence with forbidden carrier set $\Omega = \mathcal{D}^c$. -/
theorem isSpectrallyConstrainedDual_diffSetFreqSeq {N n : ℕ} [NeZero N]
    {D : Finset (ZMod N)} (hcard : D.card = n) :
    IsSpectrallyConstrainedDual Dᶜ (diffSetFreqSeq D n) := by
  intro f
  rw [norm_diffSetFreqSeq_sq, sub_card_compl, hcard]
  simp

/-- When $|\mathcal{D}| = n$, `diffSetTimeSeq D n` is a spectrally-constrained sequence with
forbidden carrier set $\Omega = \mathcal{D}^c$. -/
theorem isSpectrallyConstrainedSeq_diffSetTimeSeq {N n : ℕ} [NeZero N]
    {D : Finset (ZMod N)} (hcard : D.card = n) :
    IsSpectrallyConstrainedSeq Dᶜ (diffSetTimeSeq D n) := by
  rw [isSpectrallyConstrainedSeq_def, unitaryDft_diffSetTimeSeq]
  exact isSpectrallyConstrainedDual_diffSetFreqSeq hcard

/-- Three-valued periodic auto-ambiguity magnitude distribution of the time-domain sequence
`diffSetTimeSeq D n` constructed from an $(N, n, 1)$ cyclic difference set $\mathcal{D} \subseteq
\mathrm{ZMod}\, N$:
$\|AF_c(\tau, \nu)\| = N$ at $(\tau, \nu) = (0, 0)$, $N \sqrt{n - 1} / n$ when $\tau \ne 0$ and
$\nu = 0$, and $N / n$ when $\nu \ne 0$. -/
theorem norm_periodicAutoAmbiguity_diffSetTimeSeq
    {N n : ℕ} [NeZero N] {D : Finset (ZMod N)}
    (hD : D.IsDifferenceSet N n 1) (hn : 0 < n) (τ ν : ZMod N) :
    ‖periodicAutoAmbiguity (diffSetTimeSeq D n) τ ν‖ =
      if τ = 0 ∧ ν = 0 then (N : ℝ)
      else if τ ≠ 0 ∧ ν = 0 then (N : ℝ) * Real.sqrt ((n : ℝ) - 1) / (n : ℝ)
      else (N : ℝ) / (n : ℝ) := by
  by_cases hν : ν = 0
  · subst hν
    by_cases hτ : τ = 0
    · subst hτ
      simp only [and_self, ↓reduceIte]
      have hcard_compl : Dᶜ.card < N := by
        have hsub := sub_card_compl D
        rw [hD.card] at hsub
        have hNpos : 0 < N := NeZero.pos N
        omega
      have hC := isSpectrallyConstrainedDual_diffSetFreqSeq hD.card
      rw [diffSetTimeSeq_def, hC.periodicAutoAmbiguity_unitaryIdft_zero_zero hcard_compl,
        Complex.norm_natCast]
    · simp only [hτ, false_and, ↓reduceIte, ne_eq, not_false_eq_true, and_self]
      rw [diffSetTimeSeq_def, periodicAutoAmbiguity_def, periodicCrossAmbiguity_unitaryIdft]
      have hsum :
          (∑ f : ZMod N,
            diffSetFreqSeq D n (f - 0) * star (diffSetFreqSeq D n f) *
              (ZMod.stdAddChar (N := N) (-(f * τ)) : ℂ)) =
            (((N : ℝ) / (n : ℝ) : ℝ) : ℂ) *
              ∑ f ∈ D, (ZMod.stdAddChar (N := N) (-(f * τ)) : ℂ) := by
        simp only [sub_zero]
        have hterm : ∀ f : ZMod N,
            diffSetFreqSeq D n f * star (diffSetFreqSeq D n f) *
              (ZMod.stdAddChar (N := N) (-(f * τ)) : ℂ) =
              if f ∈ D then
                (((N : ℝ) / (n : ℝ) : ℝ) : ℂ) * (ZMod.stdAddChar (N := N) (-(f * τ)) : ℂ)
              else 0 := fun f ↦ by
          rw [mul_star_self_eq_norm_sq, norm_diffSetFreqSeq_sq]
          split_ifs <;> simp
        simp_rw [hterm]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
      rw [hsum, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg n))]
      have hchar :
          ‖∑ f ∈ D, (ZMod.stdAddChar (N := N) (-(f * τ)) : ℂ)‖ =
            Real.sqrt ((n : ℝ) - 1) := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_sum_stdAddChar_sq_of_isDifferenceSet hD hτ,
          Nat.cast_one]
      rw [hchar, div_mul_eq_mul_div]
  · simp only [hν, and_false, ↓reduceIte]
    rw [diffSetTimeSeq_def, periodicAutoAmbiguity_def, periodicCrossAmbiguity_unitaryIdft]
    have hcard1 : (D.filter (fun f : ZMod N ↦ f - ν ∈ D)).card = 1 :=
      (isDifferenceSet_zmod_iff D).mp hD |>.2 ν hν
    obtain ⟨f₀, hf₀⟩ := Finset.card_eq_one.mp hcard1
    have hf₀_mem : f₀ ∈ D.filter (fun f : ZMod N ↦ f - ν ∈ D) := by
      rw [hf₀]; exact Finset.mem_singleton_self f₀
    rw [Finset.mem_filter] at hf₀_mem
    have hsum_eq :
        (∑ f : ZMod N,
          diffSetFreqSeq D n (f - ν) * star (diffSetFreqSeq D n f) *
            (ZMod.stdAddChar (N := N) (-(f * τ)) : ℂ)) =
          diffSetFreqSeq D n (f₀ - ν) * star (diffSetFreqSeq D n f₀) *
            (ZMod.stdAddChar (N := N) (-(f₀ * τ)) : ℂ) := by
      rw [← Finset.sum_subset (Finset.subset_univ (D.filter (fun f : ZMod N ↦ f - ν ∈ D)))]
      · rw [hf₀, Finset.sum_singleton]
      · intro f _ hf
        rw [Finset.mem_filter, not_and_or] at hf
        rcases hf with hfD | hfνD
        · simp [diffSetFreqSeq_def, hfD]
        · simp [diffSetFreqSeq_def, hfνD]
    rw [hsum_eq, norm_mul, norm_mul, norm_star, norm_stdAddChar, mul_one,
      norm_diffSetFreqSeq, norm_diffSetFreqSeq]
    simp only [hf₀_mem.2, hf₀_mem.1, ↓reduceIte]
    exact Real.mul_self_sqrt (div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg n))

/-- Any $(N, n, 1)$ cyclic difference set with $1 < N$ has size $n \ge 2$. -/
theorem two_le_of_isDifferenceSet_one_lt {N n : ℕ} [NeZero N]
    {D : Finset (ZMod N)} (hD : D.IsDifferenceSet N n 1) (hN : 1 < N) :
    2 ≤ n := by
  have hmul := hD.mul_sub_one_eq
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ k => omega

/-- The singleton family consisting of `diffSetTimeSeq D n` for an $(N, n, 1)$ cyclic difference
set with $1 < N$ has global periodic auto-ambiguity sidelobes bounded by
$N \sqrt{n - 1} / n$. -/
theorem isGlobalAutoAmbiguityBounded_diffSetTimeSeq
    {N n : ℕ} [NeZero N] {D : Finset (ZMod N)}
    (hD : D.IsDifferenceSet N n 1) (hN : 1 < N) :
    IsGlobalAutoAmbiguityBounded (fun _ : Fin 1 ↦ diffSetTimeSeq D n)
      ((N : ℝ) * Real.sqrt ((n : ℝ) - 1) / (n : ℝ)) := by
  have hn2 : 2 ≤ n := two_le_of_isDifferenceSet_one_lt hD hN
  have hn : 0 < n := by omega
  refine ⟨by positivity, fun _ τ ν hne ↦ ?_⟩
  rw [norm_periodicAutoAmbiguity_diffSetTimeSeq hD hn τ ν]
  have hnot0 : ¬ (τ = 0 ∧ ν = 0) := by
    rintro ⟨rfl, rfl⟩; exact hne rfl
  simp only [hnot0, ↓reduceIte]
  split_ifs
  · exact le_rfl
  · have h1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      exact Real.one_le_sqrt.mpr (by linarith)
    calc
      (N : ℝ) / (n : ℝ) = (N : ℝ) * 1 / (n : ℝ) := by ring
      _ ≤ (N : ℝ) * Real.sqrt ((n : ℝ) - 1) / (n : ℝ) := by
        gcongr

private lemma autoAmbiguityMax_le_of_isGlobalAutoAmbiguityBounded {N M : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} {θA : ℝ} (h : IsGlobalAutoAmbiguityBounded u θA) :
    autoAmbiguityMax u ≤ θA := by
  rw [autoAmbiguityMax_def, ← Real.coe_toNNReal θA h.1, NNReal.coe_le_coe]
  refine Finset.sup_le fun x hx ↦ ?_
  rw [Finset.mem_product, Finset.mem_filter] at hx
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h.1]
  exact h.2 x.1 x.2.1 x.2.2 hx.2.2

/-- The maximum periodic auto-ambiguity sidelobe magnitude `autoAmbiguityMax` of the singleton
family `fun _ : Fin 1 ↦ diffSetTimeSeq D n` equals $N \sqrt{n - 1} / n$ whenever $\mathcal{D}$ is
an $(N, n, 1)$ cyclic difference set with $1 < N$. -/
theorem autoAmbiguityMax_diffSetTimeSeq
    {N n : ℕ} [NeZero N] {D : Finset (ZMod N)}
    (hD : D.IsDifferenceSet N n 1) (hN : 1 < N) :
    autoAmbiguityMax (fun _ : Fin 1 ↦ diffSetTimeSeq D n) =
      (N : ℝ) * Real.sqrt ((n : ℝ) - 1) / (n : ℝ) := by
  have hn2 : 2 ≤ n := two_le_of_isDifferenceSet_one_lt hD hN
  have hn : 0 < n := by omega
  have hbound := isGlobalAutoAmbiguityBounded_diffSetTimeSeq hD hN
  apply le_antisymm (autoAmbiguityMax_le_of_isGlobalAutoAmbiguityBounded hbound)
  have : Fact (1 < N) := ⟨hN⟩
  have h10 : ((1 : ZMod N), (0 : ZMod N)) ≠ (0, 0) := by
    intro h
    exact one_ne_zero (Prod.ext_iff.mp h).1
  have hle := norm_periodicAutoAmbiguity_le_autoAmbiguityMax
    (fun _ : Fin 1 ↦ diffSetTimeSeq D n) 0 h10
  have hval := norm_periodicAutoAmbiguity_diffSetTimeSeq hD hn (1 : ZMod N) 0
  simp only [one_ne_zero, false_and, ↓reduceIte, ne_eq, not_false_eq_true, and_self] at hval
  linarith

/-- The time-domain dual sequence `diffSetTimeSeq D n` achieves the global auto-ambiguity lower
bound for spectrally-constrained sequences with forbidden carrier set $\Omega = \mathcal{D}^c$
($L = N - |\Omega| = n$) with exact equality. -/
theorem diffSetTimeSeq_achieves_scs_global_autoAmbiguity_bound
    {N n : ℕ} [NeZero N] {D : Finset (ZMod N)}
    (hD : D.IsDifferenceSet N n 1) (hN : 1 < N) :
    autoAmbiguityMax (fun _ : Fin 1 ↦ diffSetTimeSeq D n) =
      max ((N : ℝ) * Real.sqrt (((N : ℝ) - ((N - Dᶜ.card : ℕ) : ℝ)) /
            (((N - Dᶜ.card : ℕ) : ℝ) * ((N : ℝ) - 1))))
          ((N : ℝ) * Real.sqrt ((((N - Dᶜ.card : ℕ) : ℝ) - 1) /
            (((N - Dᶜ.card : ℕ) : ℝ) * ((N : ℝ) - 1)))) := by
  have hn2 : 2 ≤ n := two_le_of_isDifferenceSet_one_lt hD hN
  have hmul : n * (n - 1) = N - 1 := by
    simpa using hD.mul_sub_one_eq
  have hN_sub_n : N - n = (n - 1) * (n - 1) := by
    have h1 : n * (n - 1) = (n - 1) * (n - 1) + (n - 1) := by
      cases n with
      | zero => omega
      | succ m => simp [Nat.add_mul]
    omega
  rw [autoAmbiguityMax_diffSetTimeSeq hD hN, sub_card_compl, hD.card]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 0 < n - 1 := by omega
    exact_mod_cast this
  have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hn1_pos
  have hN1_cast : (N : ℝ) - 1 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
    have h1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← h1]
    exact_mod_cast hmul.symm
  have hN_sub_cast : (N : ℝ) - (n : ℝ) = ((n - 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) := by
    have hn_le : n ≤ N := by
      simpa [ZMod.card, hD.card] using D.card_le_univ
    have h1 : ((N - n : ℕ) : ℝ) = (N : ℝ) - (n : ℝ) := by rw [Nat.cast_sub hn_le]
    rw [← h1]
    exact_mod_cast hN_sub_n
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hfrac1 :
      ((N : ℝ) - (n : ℝ)) / ((n : ℝ) * ((N : ℝ) - 1)) =
        ((n : ℝ) - 1) / ((n : ℝ) ^ 2) := by
    rw [hN_sub_cast, hN1_cast]
    calc
      ((n - 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) / ((n : ℝ) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ)))
        = (((n - 1 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ)) / (((n : ℝ) ^ 2) * ((n - 1 : ℕ) : ℝ)) := by ring
      _ = ((n - 1 : ℕ) : ℝ) / ((n : ℝ) ^ 2) := mul_div_mul_right _ _ hn1_ne
      _ = ((n : ℝ) - 1) / ((n : ℝ) ^ 2) := by rw [hn1_cast]
  have hfrac2 :
      ((n : ℝ) - 1) / ((n : ℝ) * ((N : ℝ) - 1)) = 1 / ((n : ℝ) ^ 2) := by
    rw [hN1_cast, ← hn1_cast]
    calc
      ((n - 1 : ℕ) : ℝ) / ((n : ℝ) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ)))
        = (1 * ((n - 1 : ℕ) : ℝ)) / (((n : ℝ) ^ 2) * ((n - 1 : ℕ) : ℝ)) := by ring
      _ = 1 / ((n : ℝ) ^ 2) := mul_div_mul_right _ _ hn1_ne
  have hsqrt1 :
      Real.sqrt (((N : ℝ) - (n : ℝ)) / ((n : ℝ) * ((N : ℝ) - 1))) =
        Real.sqrt ((n : ℝ) - 1) / (n : ℝ) := by
    rw [hfrac1, Real.sqrt_div (by linarith [hn1_cast, hn1_pos]),
      Real.sqrt_sq (Nat.cast_nonneg n)]
  have hsqrt2 :
      Real.sqrt (((n : ℝ) - 1) / ((n : ℝ) * ((N : ℝ) - 1))) = 1 / (n : ℝ) := by
    rw [hfrac2, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (Nat.cast_nonneg n)]
  rw [hsqrt1, hsqrt2, ← mul_div_assoc, mul_one_div]
  symm
  apply max_eq_left
  have h1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    exact Real.one_le_sqrt.mpr (by linarith)
  calc
    (N : ℝ) / (n : ℝ) = (N : ℝ) * 1 / (n : ℝ) := by ring
    _ ≤ (N : ℝ) * Real.sqrt ((n : ℝ) - 1) / (n : ℝ) := by gcongr

/-- Global auto-ambiguity optimality tie (`scs_autoAmbiguityMax_lower_bound`):
`fun _ : Fin 1 ↦ diffSetTimeSeq D n` is an SCS family with forbidden set `Dᶜ` whose
`autoAmbiguityMax` equals the global SCS lower bound for any SCS family sharing `Dᶜ`. -/
theorem scs_global_autoAmbiguity_bound_tight_of_isDifferenceSet
    {N n : ℕ} [NeZero N] {D : Finset (ZMod N)}
    (hD : D.IsDifferenceSet N n 1) (hN : 1 < N) :
    IsSpectrallyConstrainedFamily Dᶜ (fun _ : Fin 1 ↦ diffSetTimeSeq D n) ∧
      Dᶜ.card < N ∧
      autoAmbiguityMax (fun _ : Fin 1 ↦ diffSetTimeSeq D n) =
        max ((N : ℝ) * Real.sqrt (((N : ℝ) - ((N - Dᶜ.card : ℕ) : ℝ)) /
              (((N - Dᶜ.card : ℕ) : ℝ) * ((N : ℝ) - 1))))
            ((N : ℝ) * Real.sqrt ((((N - Dᶜ.card : ℕ) : ℝ) - 1) /
              (((N - Dᶜ.card : ℕ) : ℝ) * ((N : ℝ) - 1)))) ∧
      (∀ (M : ℕ) (c : Fin M → ZMod N → ℂ),
        1 ≤ M → IsSpectrallyConstrainedFamily Dᶜ c →
          autoAmbiguityMax (fun _ : Fin 1 ↦ diffSetTimeSeq D n) ≤ autoAmbiguityMax c) := by
  have hn2 : 2 ≤ n := two_le_of_isDifferenceSet_one_lt hD hN
  have hD_compl : Dᶜ.card < N := by
    have hsub := sub_card_compl D
    rw [hD.card] at hsub
    omega
  have heq := diffSetTimeSeq_achieves_scs_global_autoAmbiguity_bound hD hN
  refine ⟨fun _ ↦ isSpectrallyConstrainedSeq_diffSetTimeSeq hD.card, hD_compl, heq, ?_⟩
  intro M c hM hc
  rw [heq]
  exact scs_autoAmbiguityMax_lower_bound hc hD_compl hM hN

/-! ### 3. Construction 4: Optimal Comb-Spectrum SCS Family with Zero Ambiguity Zone -/

/-- A family of $M$ length-$N$ sequences $O : \mathrm{Fin}\, M \to \mathrm{ZMod}\, N \to
\mathbb{C}$ is an orthogonal unimodular family if every sequence in the family is unimodular and
any two distinct sequences have zero inner product ($R_{O_i, O_j}(0) = 0$). -/
def IsOrthogonalUnimodularFamily {N M : ℕ} [NeZero N]
    (O : Fin M → ZMod N → ℂ) : Prop :=
  IsUnimodularFamily O ∧
  ∀ i j : Fin M, i ≠ j → periodicCrossCorrSeq (O i) (O j) 0 = 0

/-- Unfolding lemma for `IsOrthogonalUnimodularFamily`. -/
theorem isOrthogonalUnimodularFamily_def {N M : ℕ} [NeZero N]
    (O : Fin M → ZMod N → ℂ) :
    IsOrthogonalUnimodularFamily O ↔
      IsUnimodularFamily O ∧
      ∀ i j : Fin M, i ≠ j → periodicCrossCorrSeq (O i) (O j) 0 = 0 := Iff.rfl

/-- Comb-spectrum frequency sequence family $T_i : \mathrm{ZMod}\, (k N) \to \mathbb{C}$
interleaved from a period-$N$ family $O$:
$T_i(f) = \sqrt{k}\, O_i(f / k)$ if $k \mid f.\mathrm{val}$ and $0$ otherwise. -/
noncomputable def combFreqSeq {k N M : ℕ}
    (O : Fin M → ZMod N → ℂ) (i : Fin M) (f : ZMod (k * N)) : ℂ :=
  if k ∣ f.val then (Real.sqrt (k : ℝ) : ℂ) * O i ((f.val / k : ℕ) : ZMod N) else 0

/-- Unfolding lemma for `combFreqSeq`. -/
theorem combFreqSeq_def {k N M : ℕ}
    (O : Fin M → ZMod N → ℂ) (i : Fin M) (f : ZMod (k * N)) :
    combFreqSeq O i f =
      if k ∣ f.val then (Real.sqrt (k : ℝ) : ℂ) * O i ((f.val / k : ℕ) : ZMod N) else 0 := rfl

/-- Time-domain dual sequence family $t_i = \mathrm{IDFT}(T_i)$ of period $k N$ interleaved from a
period-$N$ family $O$. -/
noncomputable def combTimeFamily {k N M : ℕ} [NeZero k] [NeZero N]
    (O : Fin M → ZMod N → ℂ) (i : Fin M) : ZMod (k * N) → ℂ :=
  unitaryIdft (combFreqSeq (k := k) O i)

/-- Unfolding lemma for `combTimeFamily`. -/
theorem combTimeFamily_def {k N M : ℕ} [NeZero k] [NeZero N]
    (O : Fin M → ZMod N → ℂ) (i : Fin M) :
    combTimeFamily (k := k) O i = unitaryIdft (combFreqSeq (k := k) O i) := rfl

/-- The unitary DFT of `combTimeFamily O i` recovers `combFreqSeq O i`. -/
@[simp]
theorem unitaryDft_combTimeFamily {k N M : ℕ} [NeZero k] [NeZero N]
    (O : Fin M → ZMod N → ℂ) (i : Fin M) :
    unitaryDft (combTimeFamily (k := k) O i) = combFreqSeq (k := k) O i := by
  ext f
  exact unitaryDft_unitaryIdft (combFreqSeq (k := k) O i) f

/-- The forbidden carrier set $\Omega = \{f \in \mathrm{ZMod}\, (k N) \mid k \nmid f.\mathrm{val}\}$
of the comb-spectrum construction. -/
def combForbiddenSet (k N : ℕ) [NeZero k] [NeZero N] : Finset (ZMod (k * N)) :=
  Finset.univ.filter (fun f : ZMod (k * N) ↦ ¬ k ∣ f.val)

/-- Unfolding lemma for `combForbiddenSet`. -/
theorem combForbiddenSet_def (k N : ℕ) [NeZero k] [NeZero N] :
    combForbiddenSet k N =
      Finset.univ.filter (fun f : ZMod (k * N) ↦ ¬ k ∣ f.val) := rfl

private lemma val_natCast_mul_val {k N : ℕ} [NeZero k] [NeZero N] (g : ZMod N) :
    (((k * g.val : ℕ) : ZMod (k * N))).val = k * g.val := by
  apply ZMod.val_natCast_of_lt
  exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt g) (NeZero.pos k)

private lemma div_val_natCast_mul_val {k N : ℕ} [NeZero k] [NeZero N] (g : ZMod N) :
    (((((k * g.val : ℕ) : ZMod (k * N))).val / k : ℕ) : ZMod N) = g := by
  rw [val_natCast_mul_val, Nat.mul_div_right _ (NeZero.pos k), ZMod.natCast_zmod_val]

private lemma sum_filter_dvd_val {k N : ℕ} [NeZero k] [NeZero N] {α : Type*}
    [AddCommMonoid α] (F : ZMod (k * N) → α) :
    ∑ f ∈ Finset.univ.filter (fun f : ZMod (k * N) ↦ k ∣ f.val), F f =
      ∑ g : ZMod N, F ((k * g.val : ℕ) : ZMod (k * N)) := by
  symm
  refine Finset.sum_nbij (fun g : ZMod N ↦ ((k * g.val : ℕ) : ZMod (k * N))) ?_ ?_ ?_ ?_
  · intro g _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [val_natCast_mul_val]
    exact dvd_mul_right k g.val
  · intro g₁ _ g₂ _ h
    have h' := congrArg (fun f : ZMod (k * N) ↦ ((f.val / k : ℕ) : ZMod N)) h
    simpa only [div_val_natCast_mul_val] using h'
  · intro f hf
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hlt : f.val / k < N :=
      (Nat.div_lt_iff_lt_mul (NeZero.pos k)).mpr (by linarith [ZMod.val_lt f, mul_comm k N])
    refine ⟨((f.val / k : ℕ) : ZMod N), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    dsimp only
    rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel' hf, ZMod.natCast_zmod_val]
  · intro _ _
    rfl

private lemma card_filter_dvd_val (k N : ℕ) [NeZero k] [NeZero N] :
    (Finset.univ.filter (fun f : ZMod (k * N) ↦ k ∣ f.val)).card = N := by
  rw [Finset.card_eq_sum_ones, sum_filter_dvd_val, Finset.sum_const, Finset.card_univ,
    ZMod.card, smul_eq_mul, mul_one]

/-- The forbidden carrier set `combForbiddenSet k N` has cardinality $k N - N$. -/
theorem card_combForbiddenSet (k N : ℕ) [NeZero k] [NeZero N] :
    (combForbiddenSet k N).card = k * N - N := by
  have hcompl :
      (combForbiddenSet k N)ᶜ =
        Finset.univ.filter (fun f : ZMod (k * N) ↦ k ∣ f.val) := by
    ext f; simp [combForbiddenSet]
  have hcard := congrArg Finset.card hcompl
  rw [Finset.card_compl, ZMod.card, card_filter_dvd_val] at hcard
  have hle : (combForbiddenSet k N).card ≤ k * N := by
    simpa [ZMod.card] using (combForbiddenSet k N).card_le_univ
  omega

/-- If $O$ is a unimodular sequence family, then each `combFreqSeq O i` is a spectrally-constrained
frequency-domain dual sequence with forbidden carrier set `combForbiddenSet k N`. -/
theorem isSpectrallyConstrainedDual_combFreqSeq {k N M : ℕ} [NeZero k] [NeZero N]
    {O : Fin M → ZMod N → ℂ} (hO : IsUnimodularFamily O) (i : Fin M) :
    IsSpectrallyConstrainedDual (combForbiddenSet k N) (combFreqSeq (k := k) O i) := by
  intro f
  have hNle : N ≤ k * N := Nat.le_mul_of_pos_left N (NeZero.pos k)
  have hsub : k * N - (combForbiddenSet k N).card = N := by
    rw [card_combForbiddenSet]; omega
  rw [hsub, combFreqSeq_def, combForbiddenSet_def]
  by_cases hdvd : k ∣ f.val
  · simp only [hdvd, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, not_true_eq_false,
      and_false, not_false_eq_true]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      hO i ((f.val / k : ℕ) : ZMod N), mul_one, Real.sq_sqrt (Nat.cast_nonneg k)]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [Nat.cast_mul, mul_div_cancel_right₀ (k : ℝ) hN0]
  · simp [hdvd]

/-- If $O$ is a unimodular sequence family, then `combTimeFamily O` is a spectrally-constrained
sequence family with common forbidden carrier set `combForbiddenSet k N`. -/
theorem isSpectrallyConstrainedFamily_combTimeFamily {k N M : ℕ} [NeZero k] [NeZero N]
    {O : Fin M → ZMod N → ℂ} (hO : IsUnimodularFamily O) :
    IsSpectrallyConstrainedFamily (combForbiddenSet k N) (combTimeFamily (k := k) O) := by
  intro i
  rw [isSpectrallyConstrainedSeq_def, unitaryDft_combTimeFamily]
  exact isSpectrallyConstrainedDual_combFreqSeq hO i

/-- Exact evaluation when $k \mid \nu.\mathrm{val}$ in $\mathrm{ZMod}\, (k N)$:
the periodic cross-ambiguity $AF_{t_i, t_j}(\tau, \nu)$ reduces to a period-$N$ frequency-domain
sum scaled by $k$. -/
theorem periodicCrossAmbiguity_combTimeFamily_of_dvd
    {k N M : ℕ} [NeZero k] [NeZero N]
    (O : Fin M → ZMod N → ℂ) (i j : Fin M) (τ : ZMod (k * N))
    {ν : ZMod (k * N)} (hν : k ∣ ν.val) :
    periodicCrossAmbiguity (combTimeFamily (k := k) O i)
      (combTimeFamily (k := k) O j) τ ν =
      (k : ℂ) * ∑ g : ZMod N,
        O i (g - ((ν.val / k : ℕ) : ZMod N)) * star (O j g) *
          (ZMod.stdAddChar (N := N) (-(g * (τ.val : ZMod N))) : ℂ) := by
  rw [combTimeFamily_def, combTimeFamily_def, periodicCrossAmbiguity_unitaryIdft]
  let m : ZMod N := ((ν.val / k : ℕ) : ZMod N)
  have hm_lt : ν.val / k < N :=
    (Nat.div_lt_iff_lt_mul (NeZero.pos k)).mpr (by linarith [ZMod.val_lt ν, mul_comm k N])
  have hm_val : m.val = ν.val / k := ZMod.val_natCast_of_lt hm_lt
  have hν_eq : ν = ((k * m.val : ℕ) : ZMod (k * N)) := by
    rw [hm_val, Nat.mul_div_cancel' hν, ZMod.natCast_zmod_val]
  have hsub_eq : ∀ g : ZMod N,
      ((k * g.val : ℕ) : ZMod (k * N)) - ν = ((k * (g - m).val : ℕ) : ZMod (k * N)) := by
    intro g
    rw [hν_eq, sub_eq_iff_eq_add]
    have hZ : ((g - m).val : ZMod N) + (m.val : ZMod N) = (g.val : ZMod N) := by
      simp only [ZMod.natCast_zmod_val]; ring
    have hNdvd : (N : ℤ) ∣ (((((g - m).val : ℤ) + (m.val : ℤ)) - (g.val : ℤ))) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
      push_cast
      rw [hZ, sub_self]
    have hkN_dvd : ((k * N : ℕ) : ℤ) ∣
        ((k : ℤ) * ((g - m).val : ℤ) + (k : ℤ) * (m.val : ℤ) - (k : ℤ) * (g.val : ℤ)) := by
      rw [Nat.cast_mul, show (k : ℤ) * ((g - m).val : ℤ) + (k : ℤ) * (m.val : ℤ) -
          (k : ℤ) * (g.val : ℤ) = (k : ℤ) * (((g - m).val : ℤ) + (m.val : ℤ) - (g.val : ℤ)) by
        ring]
      exact mul_dvd_mul_left (k : ℤ) hNdvd
    have hz : (((((k * (g - m).val : ℕ) : ℤ) + ((k * m.val : ℕ) : ℤ)) -
        ((k * g.val : ℕ) : ℤ) : ℤ) : ZMod (k * N)) = 0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (k * N)).mpr
      push_cast
      exact hkN_dvd
    push_cast at hz ⊢
    exact (sub_eq_zero.mp hz).symm
  have hfilter :
      (∑ f : ZMod (k * N),
        combFreqSeq (k := k) O i (f - ν) * star (combFreqSeq (k := k) O j f) *
          (ZMod.stdAddChar (N := k * N) (-(f * τ)) : ℂ)) =
      ∑ f ∈ Finset.univ.filter (fun f : ZMod (k * N) ↦ k ∣ f.val),
        combFreqSeq (k := k) O i (f - ν) * star (combFreqSeq (k := k) O j f) *
          (ZMod.stdAddChar (N := k * N) (-(f * τ)) : ℂ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    split_ifs with hdvd
    · rfl
    · simp [combFreqSeq_def, hdvd]
  rw [hfilter, sum_filter_dvd_val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [hsub_eq g, combFreqSeq_def, combFreqSeq_def, val_natCast_mul_val, val_natCast_mul_val]
  simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_right _ (NeZero.pos k), ZMod.natCast_zmod_val,
    star_mul', Complex.star_def, Complex.conj_ofReal]
  have hsqrt : (Real.sqrt (k : ℝ) : ℂ) * (Real.sqrt (k : ℝ) : ℂ) = (k : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg k)
  have hchar :
      (ZMod.stdAddChar (N := k * N) (-(((k * g.val : ℕ) : ZMod (k * N)) * τ)) : ℂ) =
        (ZMod.stdAddChar (N := N) (-(g * (τ.val : ZMod N))) : ℂ) := by
    have harg1 : -(((k * g.val : ℕ) : ZMod (k * N)) * τ) =
        ((-((k : ℤ) * (g.val : ℤ) * (τ.val : ℤ)) : ℤ) : ZMod (k * N)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val τ]
      push_cast; ring
    have harg2 : -(g * (τ.val : ZMod N)) =
        ((-((g.val : ℤ) * (τ.val : ℤ)) : ℤ) : ZMod N) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val g]
      push_cast; ring
    rw [harg1, harg2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
    congr 1
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    push_cast
    field_simp
  rw [hchar]
  calc
    (Real.sqrt (k : ℝ) : ℂ) * O i (g - m) *
        ((Real.sqrt (k : ℝ) : ℂ) * (starRingEnd ℂ) (O j g)) *
        (ZMod.stdAddChar (N := N) (-(g * (τ.val : ZMod N))) : ℂ)
      = ((Real.sqrt (k : ℝ) : ℂ) * (Real.sqrt (k : ℝ) : ℂ)) *
          (O i (g - m) * star (O j g) *
            (ZMod.stdAddChar (N := N) (-(g * (τ.val : ZMod N))) : ℂ)) := by
        rw [Complex.star_def]; ring
    _ = (k : ℂ) * (O i (g - m) * star (O j g) *
          (ZMod.stdAddChar (N := N) (-(g * (τ.val : ZMod N))) : ℂ)) := by
        rw [hsqrt]

/-- Whenever $k \nmid \nu.\mathrm{val}$ in $\mathrm{ZMod}\, (k N)$, the periodic cross-ambiguity
$AF_{t_i, t_j}(\tau, \nu)$ of `combTimeFamily O` vanishes for all $i, j$ and all time shifts
$\tau$. -/
theorem periodicCrossAmbiguity_combTimeFamily_eq_zero_of_not_dvd
    {k N M : ℕ} [NeZero k] [NeZero N]
    (O : Fin M → ZMod N → ℂ) (i j : Fin M) (τ : ZMod (k * N))
    {ν : ZMod (k * N)} (hν : ¬ k ∣ ν.val) :
    periodicCrossAmbiguity (combTimeFamily (k := k) O i)
      (combTimeFamily (k := k) O j) τ ν = 0 := by
  rw [combTimeFamily_def, combTimeFamily_def, periodicCrossAmbiguity_unitaryIdft]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  by_cases hf : k ∣ f.val
  · have hnot : ¬ k ∣ (f - ν).val := by
      intro hfν
      have hval : f.val = ((f - ν).val + ν.val) % (k * N) := by
        rw [← ZMod.val_add, sub_add_cancel]
      rw [hval, Nat.dvd_mod_iff (dvd_mul_right k N)] at hf
      exact hν ((Nat.dvd_add_right hfν).mp hf)
    simp [combFreqSeq_def, hnot]
  · simp [combFreqSeq_def, hf]

/-- Complete piecewise magnitude formula for `combTimeFamily O`:
$\|AF_{t_i, t_j}(\tau, \nu)\| = k \left\| \sum_{f=0}^{N-1} O_i(f - \nu/k) O_j^*(f)
\omega_N^{-f \tau} \right\|$ when $k \mid \nu.\mathrm{val}$, and $0$ otherwise. -/
theorem norm_periodicCrossAmbiguity_combTimeFamily
    {k N M : ℕ} [NeZero k] [NeZero N]
    (O : Fin M → ZMod N → ℂ) (i j : Fin M) (τ ν : ZMod (k * N)) :
    ‖periodicCrossAmbiguity (combTimeFamily (k := k) O i)
        (combTimeFamily (k := k) O j) τ ν‖ =
      if k ∣ ν.val then
        ‖(k : ℂ) * ∑ g : ZMod N,
          O i (g - ((ν.val / k : ℕ) : ZMod N)) * star (O j g) *
            (ZMod.stdAddChar (N := N) (-(g * (τ.val : ZMod N))) : ℂ)‖
      else 0 := by
  by_cases hν : k ∣ ν.val
  · rw [ite_eq_left hν, periodicCrossAmbiguity_combTimeFamily_of_dvd O i j τ hν]
  · rw [ite_eq_right hν, periodicCrossAmbiguity_combTimeFamily_eq_zero_of_not_dvd O i j τ hν,
      norm_zero]

/-- At the origin $(\tau, \nu) = (0, 0)$, the periodic cross-ambiguity of `combTimeFamily O i`
and `combTimeFamily O j` equals $k \, R_{O_i, O_j}(0)$. -/
theorem periodicCrossAmbiguity_combTimeFamily_zero_zero
    {k N M : ℕ} [NeZero k] [NeZero N]
    (O : Fin M → ZMod N → ℂ) (i j : Fin M) :
    periodicCrossAmbiguity (combTimeFamily (k := k) O i)
      (combTimeFamily (k := k) O j) 0 0 =
      (k : ℂ) * periodicCrossCorrSeq (O i) (O j) 0 := by
  rw [combTimeFamily_def, combTimeFamily_def, periodicCrossAmbiguity_unitaryIdft]
  simp only [sub_zero, mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one]
  have hterm : ∀ f : ZMod (k * N),
      combFreqSeq (k := k) O i f * star (combFreqSeq (k := k) O j f) =
        if k ∣ f.val then
          (k : ℂ) * (O i ((f.val / k : ℕ) : ZMod N) * star (O j ((f.val / k : ℕ) : ZMod N)))
        else 0 := fun f ↦ by
    rw [combFreqSeq_def, combFreqSeq_def]
    split_ifs with hdvd
    · simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      have hsqrt : (Real.sqrt (k : ℝ) : ℂ) * (Real.sqrt (k : ℝ) : ℂ) = (k : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg k)
      calc
        (Real.sqrt (k : ℝ) : ℂ) * O i ((f.val / k : ℕ) : ZMod N) *
            ((Real.sqrt (k : ℝ) : ℂ) * (starRingEnd ℂ) (O j ((f.val / k : ℕ) : ZMod N)))
          = ((Real.sqrt (k : ℝ) : ℂ) * (Real.sqrt (k : ℝ) : ℂ)) *
              (O i ((f.val / k : ℕ) : ZMod N) * star (O j ((f.val / k : ℕ) : ZMod N))) := by
            rw [Complex.star_def]; ring
        _ = (k : ℂ) * (O i ((f.val / k : ℕ) : ZMod N) * star (O j ((f.val / k : ℕ) : ZMod N))) := by
            rw [hsqrt]
    · simp
  simp_rw [hterm, ← Finset.sum_filter]
  rw [sum_filter_dvd_val]
  simp_rw [div_val_natCast_mul_val, ← Finset.mul_sum, periodicCrossCorrSeq_def, add_zero]

/-- If $O$ is an orthogonal unimodular family and $i \ne j$, then the periodic cross-ambiguity
$AF_{t_i, t_j}(0, 0)$ of `combTimeFamily O` vanishes at the origin $(0, 0)$. -/
theorem periodicCrossAmbiguity_combTimeFamily_zero_zero_of_ne
    {k N M : ℕ} [NeZero k] [NeZero N]
    {O : Fin M → ZMod N → ℂ} (hO : IsOrthogonalUnimodularFamily O)
    {i j : Fin M} (hij : i ≠ j) :
    periodicCrossAmbiguity (combTimeFamily (k := k) O i)
      (combTimeFamily (k := k) O j) 0 0 = 0 := by
  rw [periodicCrossAmbiguity_combTimeFamily_zero_zero, hO.2 i j hij, mul_zero]

private lemma not_dvd_val_intCast_of_mem_Ioo {k N : ℕ} [NeZero k] [NeZero N]
    {ν : ℤ} (h1 : -(k : ℤ) < ν) (h2 : ν < (k : ℤ)) (h0 : ν ≠ 0) :
    ¬ k ∣ ((ν : ZMod (k * N))).val := by
  have hkpos : 0 < k := NeZero.pos k
  have hNpos : 0 < N := NeZero.pos N
  have hk_le : k ≤ k * N := Nat.le_mul_of_pos_right k hNpos
  rcases lt_trichotomy ν 0 with hneg | rfl | hpos
  · set m : ℕ := (-ν).toNat
    have hm_pos : 0 < m := by omega
    have hm_lt : m < k := by omega
    have hm_le : m ≤ k * N := le_trans (le_of_lt hm_lt) hk_le
    have hcast : (ν : ZMod (k * N)) = ((k * N - m : ℕ) : ZMod (k * N)) := by
      have hν_eq : ν = -(m : ℤ) := by omega
      rw [hν_eq, Nat.cast_sub hm_le, ZMod.natCast_self, zero_sub, Int.cast_neg, Int.cast_natCast]
    rw [hcast, ZMod.val_natCast_of_lt (by omega)]
    intro hdvd
    have hdvd_m : k ∣ m := (Nat.dvd_sub_iff_right hm_le (dvd_mul_right k N)).mp hdvd
    exact Nat.not_dvd_of_pos_of_lt hm_pos hm_lt hdvd_m
  · exact (h0 rfl).elim
  · set m : ℕ := ν.toNat
    have hm_pos : 0 < m := by omega
    have hm_lt : m < k := by omega
    have hcast : (ν : ZMod (k * N)) = (m : ZMod (k * N)) := by
      have hν_eq : ν = (m : ℤ) := by omega
      rw [hν_eq, Int.cast_natCast]
    rw [hcast, ZMod.val_natCast_of_lt (lt_of_lt_of_le hm_lt hk_le)]
    exact Nat.not_dvd_of_pos_of_lt hm_pos hm_lt

/-- If $O$ is an orthogonal unimodular sequence family, then the comb-spectrum sequence family
`combTimeFamily O` has periodic zero ambiguity zone `rectZone 1 k`
($= (-1, 1) \times (-k, k)$). -/
theorem isZeroAmbiguityZone_combTimeFamily {k N M : ℕ} [NeZero k] [NeZero N]
    {O : Fin M → ZMod N → ℂ} (hO : IsOrthogonalUnimodularFamily O) :
    IsZeroAmbiguityZone (combTimeFamily (k := k) O) (rectZone 1 k) := by
  rw [isZeroAmbiguityZone_iff]
  refine ⟨?_, ?_⟩
  · rintro i ⟨τ, ν⟩ hp hp0
    rw [mem_rectZone] at hp
    have hτ0 : τ = 0 := by omega
    subst hτ0
    have hν0 : ν ≠ 0 := fun h ↦ hp0 (Prod.ext rfl h)
    rw [periodicAutoAmbiguity_def]
    simpa using periodicCrossAmbiguity_combTimeFamily_eq_zero_of_not_dvd O i i 0
      (not_dvd_val_intCast_of_mem_Ioo hp.2.2.1 hp.2.2.2 hν0)
  · rintro i j hij ⟨τ, ν⟩ hp
    rw [mem_rectZone] at hp
    have hτ0 : τ = 0 := by omega
    subst hτ0
    by_cases hν0 : ν = 0
    · subst hν0
      simpa using periodicCrossAmbiguity_combTimeFamily_zero_zero_of_ne (k := k) hO hij
    · simpa using periodicCrossAmbiguity_combTimeFamily_eq_zero_of_not_dvd O i j 0
        (not_dvd_val_intCast_of_mem_Ioo hp.2.2.1 hp.2.2.2 hν0)

/-- Whenever $O$ is an orthogonal unimodular sequence family, all $M$ time-domain sequences in
`combTimeFamily O` are pairwise distinct. -/
theorem injective_combTimeFamily {k N M : ℕ} [NeZero k] [NeZero N]
    {O : Fin M → ZMod N → ℂ} (hO : IsOrthogonalUnimodularFamily O) :
    Function.Injective (combTimeFamily (k := k) O) := by
  have hk_pos : 0 < k := NeZero.pos k
  have h0 : ((0 : ℤ), (0 : ℤ)) ∈ rectZone 1 k := by
    rw [mem_rectZone]; dsimp; omega
  have hcard : (combForbiddenSet k N).card < k * N := by
    rw [card_combForbiddenSet]
    have hN_pos : 0 < N := NeZero.pos N
    have hle : N ≤ k * N := Nat.le_mul_of_pos_left N hk_pos
    omega
  exact (isZeroAmbiguityZone_combTimeFamily (k := k) hO).injective_of_isSpectrallyConstrainedFamily
    (isSpectrallyConstrainedFamily_combTimeFamily hO.1) hcard h0

/-- For an orthogonal unimodular family $O$ of size $M = N$, the zero ambiguity zone `rectZone 1 k`
of `combTimeFamily O` has geometric area $4 k = 4 (k N) / N$, achieving the spectrally-constrained
ZAZ area bound with equality. -/
theorem rectZoneArea_combTimeFamily (k N : ℕ) [NeZero N] :
    rectZoneArea 1 k = 4 * (k * N) / N ∧ rectZoneArea 1 k = 4 * k := by
  refine ⟨?_, by simp [rectZoneArea_def]⟩
  rw [rectZoneArea_def, mul_one, ← mul_assoc, Nat.mul_div_cancel _ (NeZero.pos N)]

/-- Optimality tie for `combTimeFamily (k := k) O` with respect to the spectrally-constrained ZAZ
bounds (`scs_zaz_mul_le`, `scs_zaz_rectZoneArea_le`): for an orthogonal unimodular family $O$ of
size $N$, `combTimeFamily (k := k) O` is an SCS family with ZAZ `rectZone 1 k` satisfying
`N * 1 * k = k * N` and `rectZoneArea 1 k = 4 * k`, achieving the ZAZ upper bound with equality. -/
theorem combTimeFamily_achieves_scs_zaz_bound {k N : ℕ} [NeZero k] [NeZero N]
    {O : Fin N → ZMod N → ℂ} (hO : IsOrthogonalUnimodularFamily O) :
    IsSpectrallyConstrainedFamily (combForbiddenSet k N) (combTimeFamily (k := k) O) ∧
      IsZeroAmbiguityZone (combTimeFamily (k := k) O) (rectZone 1 k) ∧
      N * 1 * k = k * N ∧
      (rectZoneArea 1 k : ℝ) = 4 * ((k * N : ℕ) : ℝ) / (N : ℝ) ∧
      (∀ Zx' Zy' : ℕ, 1 ≤ Zx' → 1 ≤ Zy' →
        IsZeroAmbiguityZone (combTimeFamily (k := k) O) (rectZone Zx' Zy') →
          N * Zx' * Zy' ≤ k * N ∧
            (rectZoneArea Zx' Zy' : ℝ) ≤ 4 * ((k * N : ℕ) : ℝ) / (N : ℝ)) := by
  have hk_pos : 0 < k := NeZero.pos k
  have hN_pos : 0 < N := NeZero.pos N
  have hc := isSpectrallyConstrainedFamily_combTimeFamily (k := k) hO.1
  have hΩ : (combForbiddenSet k N).card < k * N := by
    rw [card_combForbiddenSet]
    have hle : N ≤ k * N := Nat.le_mul_of_pos_left N hk_pos
    omega
  refine ⟨hc, isZeroAmbiguityZone_combTimeFamily (k := k) hO, by ring, ?_, ?_⟩
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [rectZoneArea_def, mul_one]
    push_cast
    field_simp
  · intro Zx' Zy' hZx hZy hZAZ
    exact ⟨scs_zaz_mul_le hc hΩ hN_pos hZx hZy hZAZ,
      scs_zaz_rectZoneArea_le hc hΩ hN_pos hZx hZy hZAZ⟩

end Papers.arxiv_2202_04793
