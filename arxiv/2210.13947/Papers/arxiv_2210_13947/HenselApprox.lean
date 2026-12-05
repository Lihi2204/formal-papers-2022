module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Movasati, "Computing the lines of a
   smooth cubic surface", arXiv:2210.13947, https://arxiv.org/abs/2210.13947, DOI:
   https://doi.org/10.4310/arkiv.2025.v63.n2.a7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13947.PeriodFunctional

/-!
# Formal Hensel Lifting of the 27 Fermat Line Parameters

Formalization under standard Lean axioms of Hensel's lemma for the deformation of the 27 Fermat
lines `\eqref{CarolinePilar}` over
`SeriesRing := MvPowerSeries CubicExponent (CyclotomicField 6 ℚ)`:

- `henselSubstVar k u` parametrizes the deformed line `x₀ = (ζ₁ + u₀) X₀ + u₁ X₁`,
  `x_m = X₀`, `x_n = u₂ X₀ + (ζ₂ + u₃) X₁`, `x_l = X₁`;
- `henselApprox k n` constructs recursive Hensel approximations modulo total `t`-degree `> n`;
- `henselParam k` passes to the unique formal power-series limit solving all four cubic residual
  equations `henselResidual k (henselParam k) j = 0` with vanishing constant terms.

## Main declarations

- `Papers.«arxiv-2210.13947».henselSubstVar`, `Papers.«arxiv-2210.13947».henselResidual`,
  `Papers.«arxiv-2210.13947».henselDiag`, `Papers.«arxiv-2210.13947».henselApprox`,
  `Papers.«arxiv-2210.13947».henselParam`.
- `Papers.«arxiv-2210.13947».constantCoeff_henselParam`,
  `Papers.«arxiv-2210.13947».henselResidual_henselParam`.

## Source correspondence

In `main.tex` (Section 2, proof of Theorem `\ref{main}`):

- Existence of the unique formal line deformation `\P^1_{k, t}` in `(T, 0)`: `henselApprox`,
  `henselParam`, `constantCoeff_henselParam`, `henselResidual_henselParam`.
-/

@[expose] public section

namespace Papers.arxiv_2210_13947

section HenselLift

/-- Coordinate substitution sending `(x₀, x_m, x_n, x_l)` to the deformed pencil
`((ζ₁ + u₀) X₀ + u₁ X₁, X₀, u₂ X₀ + (ζ₂ + u₃) X₁, X₁)` in `SeriesRing[X₀, X₁]`. -/
noncomputable def henselSubstVar (k : FermatLineIndex) (u : Fin 4 → SeriesRing) (s : Fin 4) :
    MvPolynomial (Fin 2) SeriesRing :=
  match k.perm.symm s with
  | 0 => MvPolynomial.C (MvPowerSeries.C k.ζ₁ + u 0) * MvPolynomial.X 0 +
      MvPolynomial.C (u 1) * MvPolynomial.X 1
  | 1 => MvPolynomial.X 0
  | 2 => MvPolynomial.C (u 2) * MvPolynomial.X 0 +
      MvPolynomial.C (MvPowerSeries.C k.ζ₂ + u 3) * MvPolynomial.X 1
  | 3 => MvPolynomial.X 1

/-- Formula for `henselSubstVar k u 0`. -/
theorem henselSubstVar_zero (k : FermatLineIndex) (u : Fin 4 → SeriesRing) :
    henselSubstVar k u 0 =
      MvPolynomial.C (MvPowerSeries.C k.ζ₁ + u 0) * MvPolynomial.X 0 +
        MvPolynomial.C (u 1) * MvPolynomial.X 1 := by
  have h : k.perm.symm 0 = 0 := k.perm.symm_apply_eq.mpr k.perm_zero.symm
  simp [henselSubstVar, h]

/-- Formula for `henselSubstVar k u k.mCoord`. -/
theorem henselSubstVar_mCoord (k : FermatLineIndex) (u : Fin 4 → SeriesRing) :
    henselSubstVar k u k.mCoord = MvPolynomial.X 0 := by
  have h : k.perm.symm k.mCoord = 1 := k.perm.symm_apply_eq.mpr k.perm_one.symm
  simp [henselSubstVar, h]

/-- Formula for `henselSubstVar k u k.nCoord`. -/
theorem henselSubstVar_nCoord (k : FermatLineIndex) (u : Fin 4 → SeriesRing) :
    henselSubstVar k u k.nCoord =
      MvPolynomial.C (u 2) * MvPolynomial.X 0 +
        MvPolynomial.C (MvPowerSeries.C k.ζ₂ + u 3) * MvPolynomial.X 1 := by
  have h : k.perm.symm k.nCoord = 2 := k.perm.symm_apply_eq.mpr k.perm_two.symm
  simp [henselSubstVar, h]

/-- Formula for `henselSubstVar k u k.lCoord`. -/
theorem henselSubstVar_lCoord (k : FermatLineIndex) (u : Fin 4 → SeriesRing) :
    henselSubstVar k u k.lCoord = MvPolynomial.X 1 := by
  have h : k.perm.symm k.lCoord = 3 := k.perm.symm_apply_eq.mpr k.perm_three.symm
  simp [henselSubstVar, h]

/-- The 4 cubic binary coefficients of `cubicSeriesPoly` restricted via `henselSubstVar k u`. -/
noncomputable def henselResidual (k : FermatLineIndex) (u : Fin 4 → SeriesRing) (j : Fin 4) :
    SeriesRing :=
  (MvPolynomial.aeval (henselSubstVar k u) cubicSeriesPoly).coeff
    (Finsupp.single 0 (3 - j.val) + Finsupp.single 1 j.val)

/-- Diagonal Jacobian entry `3 ζ₁²` or `3 ζ₂²` of the Hensel linearization at coordinate `j`. -/
noncomputable def henselDiag (k : FermatLineIndex) (j : Fin 4) : CyclotomicField 6 ℚ :=
  match j with
  | 0 => 3 * k.ζ₁ ^ 2
  | 1 => 3 * k.ζ₁ ^ 2
  | 2 => 3 * k.ζ₂ ^ 2
  | 3 => 3 * k.ζ₂ ^ 2

private lemma henselDiag_ne_zero (k : FermatLineIndex) (j : Fin 4) : henselDiag k j ≠ 0 := by
  fin_cases j
  · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 k.ζ₁_ne_zero)
  · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 k.ζ₁_ne_zero)
  · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 k.ζ₂_ne_zero)
  · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 k.ζ₂_ne_zero)

private def AgreeUpTo (n : ℕ) (f g : SeriesRing) : Prop :=
  ∀ a : CubicExponent →₀ ℕ, a.degree ≤ n → MvPowerSeries.coeff a f = MvPowerSeries.coeff a g

private lemma agreeUpTo_refl (n : ℕ) (f : SeriesRing) : AgreeUpTo n f f := fun _ _ ↦ rfl

private lemma agreeUpTo_symm {n : ℕ} {f g : SeriesRing} (h : AgreeUpTo n f g) :
    AgreeUpTo n g f := fun a ha ↦ (h a ha).symm

private lemma agreeUpTo_mono {m n : ℕ} (hmn : m ≤ n) {f g : SeriesRing}
    (h : AgreeUpTo n f g) : AgreeUpTo m f g := fun a ha ↦ h a (ha.trans hmn)

private lemma agreeUpTo_trans {n : ℕ} {f g h : SeriesRing}
    (hfg : AgreeUpTo n f g) (hgh : AgreeUpTo n g h) : AgreeUpTo n f h :=
  fun a ha ↦ (hfg a ha).trans (hgh a ha)

private lemma agreeUpTo_add {n : ℕ} {f f' g g' : SeriesRing}
    (hf : AgreeUpTo n f f') (hg : AgreeUpTo n g g') : AgreeUpTo n (f + g) (f' + g') :=
  fun a ha ↦ by simp [hf a ha, hg a ha]

private lemma agreeUpTo_sub {n : ℕ} {f f' g g' : SeriesRing}
    (hf : AgreeUpTo n f f') (hg : AgreeUpTo n g g') : AgreeUpTo n (f - g) (f' - g') :=
  fun a ha ↦ by simp [hf a ha, hg a ha]

private lemma agreeUpTo_C_mul {n : ℕ} (c : CyclotomicField 6 ℚ) {f f' : SeriesRing}
    (hf : AgreeUpTo n f f') : AgreeUpTo n (MvPowerSeries.C c * f) (MvPowerSeries.C c * f') :=
  fun a ha ↦ by simp [MvPowerSeries.coeff_C_mul, hf a ha]

private lemma agreeUpTo_sum {ι : Type*} (s : Finset ι) {n : ℕ} (f g : ι → SeriesRing)
    (h : ∀ i ∈ s, AgreeUpTo n (f i) (g i)) : AgreeUpTo n (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  fun a ha ↦ by
    simp only [map_sum]
    exact Finset.sum_congr rfl fun i hi ↦ h i hi a ha

private lemma agreeUpTo_mul {n : ℕ} {f f' g g' : SeriesRing}
    (hf : AgreeUpTo n f f') (hg : AgreeUpTo n g g') : AgreeUpTo n (f * g) (f' * g') := by
  classical
  intro a ha
  simp only [MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpq : p.1.degree + p.2.degree = a.degree := by
    rw [← map_add, Finset.mem_antidiagonal.mp hp]
  rw [hf p.1 (by omega), hg p.2 (by omega)]

private lemma agreeUpTo_mul_zero_of_constantCoeff_zero {n : ℕ} {f g : SeriesRing}
    (hf0 : MvPowerSeries.constantCoeff f = 0) (hg0 : MvPowerSeries.constantCoeff g = 0)
    (hg : AgreeUpTo n g 0) : AgreeUpTo (n + 1) (f * g) 0 := by
  classical
  intro a ha
  rw [map_zero, MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hpq : p.1.degree + p.2.degree = a.degree := by
    rw [← map_add, Finset.mem_antidiagonal.mp hp]
  by_cases hp1 : p.1 = 0
  · rw [hp1, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hf0, zero_mul]
  · by_cases hp2 : p.2 = 0
    · rw [hp2, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hg0, mul_zero]
    · obtain ⟨α, hα⟩ := Finsupp.ne_iff.mp hp1
      have hpos : 0 < p.1.degree := by
        have hle := Finset.single_le_sum (f := fun x ↦ p.1 x) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hα)
        have hα1 : 1 ≤ p.1 α := Nat.pos_of_ne_zero hα
        rw [Finsupp.degree_apply]; omega
      rw [hg p.2 (by omega), map_zero, mul_zero]

private lemma agreeUpTo_X_mul {n : ℕ} (α : CubicExponent) {f f' : SeriesRing}
    (hf : AgreeUpTo n f f') :
    AgreeUpTo (n + 1) (MvPowerSeries.X α * f) (MvPowerSeries.X α * f') := by
  intro a ha
  have hX : (MvPowerSeries.X α : SeriesRing) =
      MvPowerSeries.monomial (Finsupp.single α (1 : ℕ)) 1 := rfl
  rw [hX, MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_monomial_mul]
  split_ifs with hle
  · have hdeg : (a - Finsupp.single α (1 : ℕ)).degree ≤ n := by
      have hsub : (a - Finsupp.single α (1 : ℕ)) + Finsupp.single α (1 : ℕ) = a :=
        tsub_add_cancel_of_le hle
      have h := congrArg Finsupp.degree hsub
      rw [map_add, Finsupp.degree_single] at h; omega
    rw [one_mul, one_mul, hf _ hdeg]
  · rfl

private def PolyAgree (n : ℕ) (p q : MvPolynomial (Fin 2) SeriesRing) : Prop :=
  ∀ m : Fin 2 →₀ ℕ, AgreeUpTo n (p.coeff m) (q.coeff m)

private def PolyConstZero (p : MvPolynomial (Fin 2) SeriesRing) : Prop :=
  ∀ m : Fin 2 →₀ ℕ, MvPowerSeries.constantCoeff (p.coeff m) = 0

private lemma polyAgree_refl (n : ℕ) (p : MvPolynomial (Fin 2) SeriesRing) :
    PolyAgree n p p := fun _ ↦ agreeUpTo_refl n _

private lemma polyAgree_add {n : ℕ} {p p' q q' : MvPolynomial (Fin 2) SeriesRing}
    (hp : PolyAgree n p p') (hq : PolyAgree n q q') : PolyAgree n (p + q) (p' + q') :=
  fun m ↦ by simpa only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply] using
    agreeUpTo_add (hp m) (hq m)

private lemma polyAgree_sub {n : ℕ} {p p' q q' : MvPolynomial (Fin 2) SeriesRing}
    (hp : PolyAgree n p p') (hq : PolyAgree n q q') : PolyAgree n (p - q) (p' - q') :=
  fun m ↦ by simpa only [MvPolynomial.coeff_sub] using agreeUpTo_sub (hp m) (hq m)

private lemma polyAgree_sum {ι : Type*} (s : Finset ι) {n : ℕ}
    (f g : ι → MvPolynomial (Fin 2) SeriesRing)
    (h : ∀ i ∈ s, PolyAgree n (f i) (g i)) : PolyAgree n (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  fun m ↦ by
    simp only [MvPolynomial.coeff_sum]
    exact agreeUpTo_sum s _ _ fun i hi ↦ h i hi m

private lemma polyAgree_mul {n : ℕ} {p p' q q' : MvPolynomial (Fin 2) SeriesRing}
    (hp : PolyAgree n p p') (hq : PolyAgree n q q') : PolyAgree n (p * q) (p' * q') := by
  classical
  intro m
  simp only [MvPolynomial.coeff_mul]
  exact agreeUpTo_sum _ _ _ fun x _ ↦ agreeUpTo_mul (hp x.1) (hq x.2)

private lemma polyConstZero_add {p q : MvPolynomial (Fin 2) SeriesRing}
    (hp : PolyConstZero p) (hq : PolyConstZero q) : PolyConstZero (p + q) := by
  intro m
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, map_add, hp m, hq m,
    add_zero]

private lemma polyConstZero_mul_left {p : MvPolynomial (Fin 2) SeriesRing}
    (hp : PolyConstZero p) (q : MvPolynomial (Fin 2) SeriesRing) : PolyConstZero (p * q) := by
  classical
  intro m
  rw [MvPolynomial.coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rw [map_mul, hp x.1, zero_mul]

private lemma polyAgree_mul_zero_of_polyConstZero {n : ℕ}
    {p q : MvPolynomial (Fin 2) SeriesRing}
    (hp0 : PolyConstZero p) (hq0 : PolyConstZero q) (hq : PolyAgree n q 0) :
    PolyAgree (n + 1) (p * q) 0 := by
  classical
  intro m
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, MvPolynomial.coeff_mul]
  simpa using agreeUpTo_sum (Finset.antidiagonal m) _ (fun _ ↦ (0 : SeriesRing)) fun x _ ↦
    agreeUpTo_mul_zero_of_constantCoeff_zero (hp0 x.1) (hq0 x.2) (by simpa using hq x.2)

private lemma polyAgree_C_X_mul {n : ℕ} (α : CubicExponent)
    {p q : MvPolynomial (Fin 2) SeriesRing} (hp : PolyAgree n p q) :
    PolyAgree (n + 1)
      (MvPolynomial.C (MvPowerSeries.X α) * p)
      (MvPolynomial.C (MvPowerSeries.X α) * q) := by
  intro m
  simp only [MvPolynomial.coeff_C_mul]
  exact agreeUpTo_X_mul α (hp m)

private lemma polyAgree_aeval {n : ℕ} {g g' : Fin 4 → MvPolynomial (Fin 2) SeriesRing}
    (hg : ∀ s, PolyAgree n (g s) (g' s)) (p : MvPolynomial (Fin 4) SeriesRing) :
    PolyAgree n (MvPolynomial.aeval g p) (MvPolynomial.aeval g' p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]; exact polyAgree_refl n _
  | add p q hp hq => simp only [map_add]; exact polyAgree_add hp hq
  | mul_X p s hp => simp only [map_mul, MvPolynomial.aeval_X]; exact polyAgree_mul hp (hg s)

private lemma henselResidual_zero (k : FermatLineIndex) (j : Fin 4) :
    MvPowerSeries.constantCoeff (henselResidual k 0 j) = 0 := by
  have hev : ∀ s : Fin 4,
      MvPolynomial.map MvPowerSeries.constantCoeff (henselSubstVar k 0 s) =
        match k.perm.symm s with
        | 0 => MvPolynomial.C k.ζ₁ * MvPolynomial.X 0
        | 1 => MvPolynomial.X 0
        | 2 => MvPolynomial.C k.ζ₂ * MvPolynomial.X 1
        | 3 => MvPolynomial.X 1 := fun s ↦ by
    rcases fin4_coords_cases k s with rfl | rfl | rfl | rfl
    · have h0 : k.perm.symm 0 = 0 := k.perm.symm_apply_eq.mpr k.perm_zero.symm
      rw [henselSubstVar_zero, h0]; simp
    · have h1 : k.perm.symm k.mCoord = 1 := k.perm.symm_apply_eq.mpr k.perm_one.symm
      rw [henselSubstVar_mCoord, h1]; simp
    · have h2 : k.perm.symm k.nCoord = 2 := k.perm.symm_apply_eq.mpr k.perm_two.symm
      rw [henselSubstVar_nCoord, h2]; simp
    · have h3 : k.perm.symm k.lCoord = 3 := k.perm.symm_apply_eq.mpr k.perm_three.symm
      rw [henselSubstVar_lCoord, h3]; simp
  have hB : MvPolynomial.map MvPowerSeries.constantCoeff
      (MvPolynomial.aeval (henselSubstVar k 0) cubicSeriesPoly) = 0 := by
    have hme := MvPolynomial.map_eval₂ MvPowerSeries.constantCoeff
      (henselSubstVar k 0) cubicSeriesPoly
    have hcubic : MvPolynomial.map MvPowerSeries.constantCoeff cubicSeriesPoly =
        MvPolynomial.fermatPoly 3 4 := by
      rw [cubicSeriesPoly_def, cubicFamilyPoly_def]
      simp [map_sub, map_sum, MvPolynomial.fermatPoly_def]
    change MvPolynomial.map MvPowerSeries.constantCoeff
      (MvPolynomial.eval₂ MvPolynomial.C (henselSubstVar k 0) cubicSeriesPoly) = 0
    rw [hme, hcubic]
    change MvPolynomial.aeval
        (fun s ↦ MvPolynomial.map MvPowerSeries.constantCoeff (henselSubstVar k 0 s))
        (MvPolynomial.fermatPoly 3 4 : MvPolynomial (Fin 4) (CyclotomicField 6 ℚ)) = 0
    have hsum :
        MvPolynomial.aeval
            (fun s ↦ MvPolynomial.map MvPowerSeries.constantCoeff (henselSubstVar k 0 s))
            (MvPolynomial.fermatPoly 3 4 : MvPolynomial (Fin 4) (CyclotomicField 6 ℚ)) =
          (MvPolynomial.C k.ζ₁ * MvPolynomial.X 0) ^ 3 + MvPolynomial.X 0 ^ 3 +
            ((MvPolynomial.C k.ζ₂ * MvPolynomial.X 1) ^ 3 + MvPolynomial.X 1 ^ 3) := by
      rw [MvPolynomial.fermatPoly_def, map_sum]
      simp_rw [map_pow, MvPolynomial.aeval_X]
      rw [← Fintype.sum_equiv k.perm
        (fun i ↦ MvPolynomial.map MvPowerSeries.constantCoeff
          (henselSubstVar k 0 (k.perm i)) ^ 3)
        (fun s ↦ MvPolynomial.map MvPowerSeries.constantCoeff
          (henselSubstVar k 0 s) ^ 3) (fun _ ↦ rfl), Fin.sum_univ_four]
      simp [FermatLineIndex.perm_zero, FermatLineIndex.perm_one, FermatLineIndex.perm_two,
        FermatLineIndex.perm_three, hev 0, hev k.mCoord, hev k.nCoord, hev k.lCoord,
        k.perm.symm_apply_eq.mpr k.perm_zero.symm,
        k.perm.symm_apply_eq.mpr k.perm_one.symm,
        k.perm.symm_apply_eq.mpr k.perm_two.symm,
        k.perm.symm_apply_eq.mpr k.perm_three.symm]
      ring
    rw [hsum, mul_pow, mul_pow, ← map_pow, ← map_pow, k.ζ₁_pow_three, k.ζ₂_pow_three]
    simp
  have hc := congrArg
    (fun p : MvPolynomial (Fin 2) (CyclotomicField 6 ℚ) ↦
      p.coeff (Finsupp.single 0 (3 - j.val) + Finsupp.single 1 j.val)) hB
  simpa [henselResidual, MvPolynomial.coeff_map] using hc

private lemma coeff_C_mul_X_sub {i : Fin 2} (r : SeriesRing)
    (hr : MvPowerSeries.constantCoeff r = 0) :
    PolyConstZero (MvPolynomial.C r * MvPolynomial.X i) := fun m ↦ by
  classical
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  split_ifs <;> simp [hr]

private lemma henselResidual_step_agree {k : FermatLineIndex} {n : ℕ}
    {u u' : Fin 4 → SeriesRing}
    (hu0 : ∀ i, MvPowerSeries.constantCoeff (u i) = 0)
    (hu0' : ∀ i, MvPowerSeries.constantCoeff (u' i) = 0)
    (hagree : ∀ i, AgreeUpTo n (u i) (u' i)) (j : Fin 4) :
    AgreeUpTo (n + 1) (henselResidual k u' j)
      (henselResidual k u j + MvPowerSeries.C (henselDiag k j) * (u' j - u j)) := by
  let diff (i : Fin 4) : SeriesRing := u' i - u i
  have hdiff0 (i : Fin 4) : MvPowerSeries.constantCoeff (diff i) = 0 := by
    simp [diff, hu0', hu0]
  have hdiff_ag (i : Fin 4) : AgreeUpTo n (diff i) 0 := fun a ha ↦ by
    rw [map_sub, map_zero, hagree i a ha, sub_self]
  let A₀ := henselSubstVar k u 0
  let Aₙ := henselSubstVar k u k.nCoord
  let B₀ : MvPolynomial (Fin 2) SeriesRing :=
    MvPolynomial.C (MvPowerSeries.C k.ζ₁) * MvPolynomial.X 0
  let Bₙ : MvPolynomial (Fin 2) SeriesRing :=
    MvPolynomial.C (MvPowerSeries.C k.ζ₂) * MvPolynomial.X 1
  let Δ₀ : MvPolynomial (Fin 2) SeriesRing :=
    MvPolynomial.C (diff 0) * MvPolynomial.X 0 + MvPolynomial.C (diff 1) * MvPolynomial.X 1
  let Δₙ : MvPolynomial (Fin 2) SeriesRing :=
    MvPolynomial.C (diff 2) * MvPolynomial.X 0 + MvPolynomial.C (diff 3) * MvPolynomial.X 1
  have heq_f0 : henselSubstVar k u' 0 = A₀ + Δ₀ := by
    rw [henselSubstVar_zero, show A₀ = henselSubstVar k u 0 from rfl, henselSubstVar_zero]
    simp only [Δ₀, diff, map_sub, map_add]; ring
  have heq_fn : henselSubstVar k u' k.nCoord = Aₙ + Δₙ := by
    rw [henselSubstVar_nCoord, show Aₙ = henselSubstVar k u k.nCoord from rfl,
      henselSubstVar_nCoord]
    simp only [Δₙ, diff, map_sub, map_add]; ring
  have hcz_AB0 : PolyConstZero (A₀ - B₀) := by
    have heq : A₀ - B₀ =
        MvPolynomial.C (u 0) * MvPolynomial.X 0 + MvPolynomial.C (u 1) * MvPolynomial.X 1 := by
      simp only [A₀, B₀, henselSubstVar_zero, map_add]; ring
    rw [heq]
    exact polyConstZero_add (coeff_C_mul_X_sub _ (hu0 0)) (coeff_C_mul_X_sub _ (hu0 1))
  have hcz_ABn : PolyConstZero (Aₙ - Bₙ) := by
    have heq : Aₙ - Bₙ =
        MvPolynomial.C (u 2) * MvPolynomial.X 0 + MvPolynomial.C (u 3) * MvPolynomial.X 1 := by
      simp only [Aₙ, Bₙ, henselSubstVar_nCoord, map_add]; ring
    rw [heq]
    exact polyConstZero_add (coeff_C_mul_X_sub _ (hu0 2)) (coeff_C_mul_X_sub _ (hu0 3))
  have hcz_Δ₀ : PolyConstZero Δ₀ :=
    polyConstZero_add (coeff_C_mul_X_sub _ (hdiff0 0)) (coeff_C_mul_X_sub _ (hdiff0 1))
  have hcz_Δₙ : PolyConstZero Δₙ :=
    polyConstZero_add (coeff_C_mul_X_sub _ (hdiff0 2)) (coeff_C_mul_X_sub _ (hdiff0 3))
  have hpa_zero_C (i : Fin 2) (r : SeriesRing) (hr : AgreeUpTo n r 0) :
      PolyAgree n (MvPolynomial.C r * MvPolynomial.X i) 0 := by
    classical
    intro m
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X]
    split_ifs
    · simpa using hr
    · simp [agreeUpTo_refl]
  have hpa_Δ₀ : PolyAgree n Δ₀ 0 := by
    simpa only [add_zero] using
      polyAgree_add (hpa_zero_C 0 (diff 0) (hdiff_ag 0)) (hpa_zero_C 1 (diff 1) (hdiff_ag 1))
  have hpa_Δₙ : PolyAgree n Δₙ 0 := by
    simpa only [add_zero] using
      polyAgree_add (hpa_zero_C 0 (diff 2) (hdiff_ag 2)) (hpa_zero_C 1 (diff 3) (hdiff_ag 3))
  have hcube_poly (A B Δ : MvPolynomial (Fin 2) SeriesRing)
      (hAB : PolyConstZero (A - B)) (hΔ : PolyConstZero Δ) (hΔag : PolyAgree n Δ 0) :
      PolyAgree (n + 1) ((A + Δ) ^ 3 - A ^ 3 - 3 * B ^ 2 * Δ) 0 := by
    have hid : (A + Δ) ^ 3 - A ^ 3 - 3 * B ^ 2 * Δ =
        (3 * (A + B) * (A - B)) * Δ + 3 * A * (Δ * Δ) + Δ * (Δ * Δ) := by ring
    rw [hid]
    have hcz_prod : PolyConstZero (3 * (A + B) * (A - B)) := by
      rw [mul_comm (3 * (A + B)) (A - B)]
      exact polyConstZero_mul_left hAB (3 * (A + B))
    have ht1 : PolyAgree (n + 1) ((3 * (A + B) * (A - B)) * Δ) 0 :=
      polyAgree_mul_zero_of_polyConstZero hcz_prod hΔ hΔag
    have hΔ2 : PolyAgree (n + 1) (Δ * Δ) 0 := polyAgree_mul_zero_of_polyConstZero hΔ hΔ hΔag
    have ht2 : PolyAgree (n + 1) (3 * A * (Δ * Δ)) 0 := by
      simpa only [mul_zero] using polyAgree_mul (polyAgree_refl (n + 1) (3 * A)) hΔ2
    have ht3 : PolyAgree (n + 1) (Δ * (Δ * Δ)) 0 := by
      simpa only [mul_zero] using polyAgree_mul (polyAgree_refl (n + 1) Δ) hΔ2
    simpa only [add_zero] using polyAgree_add (polyAgree_add ht1 ht2) ht3
  have hferm_ag :
      PolyAgree (n + 1)
        (MvPolynomial.aeval (henselSubstVar k u')
            (MvPolynomial.fermatPoly 3 4 : MvPolynomial (Fin 4) SeriesRing) -
          MvPolynomial.aeval (henselSubstVar k u)
            (MvPolynomial.fermatPoly 3 4 : MvPolynomial (Fin 4) SeriesRing) -
          (3 * B₀ ^ 2 * Δ₀ + 3 * Bₙ ^ 2 * Δₙ)) 0 := by
    have hsum_f (w : Fin 4 → SeriesRing) :
        MvPolynomial.aeval (henselSubstVar k w)
            (MvPolynomial.fermatPoly 3 4 : MvPolynomial (Fin 4) SeriesRing) =
          henselSubstVar k w 0 ^ 3 + MvPolynomial.X 0 ^ 3 +
            (henselSubstVar k w k.nCoord ^ 3 + MvPolynomial.X 1 ^ 3) := by
      rw [MvPolynomial.fermatPoly_def, map_sum]
      simp_rw [map_pow, MvPolynomial.aeval_X]
      rw [← Fintype.sum_equiv k.perm
        (fun i ↦ henselSubstVar k w (k.perm i) ^ 3)
        (fun s ↦ henselSubstVar k w s ^ 3) (fun _ ↦ rfl), Fin.sum_univ_four]
      simp only [FermatLineIndex.perm_zero, FermatLineIndex.perm_one, FermatLineIndex.perm_two,
        FermatLineIndex.perm_three, henselSubstVar_mCoord, henselSubstVar_lCoord, add_assoc]
    rw [hsum_f u', hsum_f u, heq_f0, heq_fn]
    have hrew :
        (A₀ + Δ₀) ^ 3 + MvPolynomial.X 0 ^ 3 + ((Aₙ + Δₙ) ^ 3 + MvPolynomial.X 1 ^ 3) -
            (A₀ ^ 3 + MvPolynomial.X 0 ^ 3 + (Aₙ ^ 3 + MvPolynomial.X 1 ^ 3)) -
            (3 * B₀ ^ 2 * Δ₀ + 3 * Bₙ ^ 2 * Δₙ) =
          ((A₀ + Δ₀) ^ 3 - A₀ ^ 3 - 3 * B₀ ^ 2 * Δ₀) +
            ((Aₙ + Δₙ) ^ 3 - Aₙ ^ 3 - 3 * Bₙ ^ 2 * Δₙ) := by ring
    rw [hrew]
    simpa only [add_zero] using
      polyAgree_add (hcube_poly A₀ B₀ Δ₀ hcz_AB0 hcz_Δ₀ hpa_Δ₀)
        (hcube_poly Aₙ Bₙ Δₙ hcz_ABn hcz_Δₙ hpa_Δₙ)
  have hvar_ag (s : Fin 4) : PolyAgree n (henselSubstVar k u' s) (henselSubstVar k u s) := by
    rcases fin4_coords_cases k s with rfl | rfl | rfl | rfl
    · rw [heq_f0]
      simpa only [add_zero] using polyAgree_add (polyAgree_refl n A₀) hpa_Δ₀
    · rw [henselSubstVar_mCoord, henselSubstVar_mCoord]; exact polyAgree_refl n _
    · rw [heq_fn]
      simpa only [add_zero] using polyAgree_add (polyAgree_refl n Aₙ) hpa_Δₙ
    · rw [henselSubstVar_lCoord, henselSubstVar_lCoord]; exact polyAgree_refl n _
  have ht_ag :
      PolyAgree (n + 1)
        (∑ α : CubicExponent,
            MvPolynomial.C (MvPowerSeries.X α) *
              (MvPolynomial.aeval (henselSubstVar k u')
                  (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) (1 : SeriesRing)) -
                MvPolynomial.aeval (henselSubstVar k u)
                  (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) (1 : SeriesRing))))
        0 := by
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset CubicExponent))]
    refine polyAgree_sum Finset.univ _ _ fun α _ ↦ ?_
    have hsub_ag : PolyAgree n
        (MvPolynomial.aeval (henselSubstVar k u')
            (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) (1 : SeriesRing)) -
          MvPolynomial.aeval (henselSubstVar k u)
            (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) (1 : SeriesRing))) 0 := by
      have h1 := polyAgree_aeval hvar_ag
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) (1 : SeriesRing))
      simpa only [sub_self] using polyAgree_sub h1
        (polyAgree_refl n (MvPolynomial.aeval (henselSubstVar k u)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) (1 : SeriesRing))))
    simpa only [mul_zero] using polyAgree_C_X_mul α hsub_ag
  have htot_ag :
      PolyAgree (n + 1)
        (MvPolynomial.aeval (henselSubstVar k u') cubicSeriesPoly -
          MvPolynomial.aeval (henselSubstVar k u) cubicSeriesPoly -
          (3 * B₀ ^ 2 * Δ₀ + 3 * Bₙ ^ 2 * Δₙ)) 0 := by
    have hS (w : Fin 4 → SeriesRing) :
        MvPolynomial.aeval (henselSubstVar k w) cubicSeriesPoly =
          MvPolynomial.aeval (henselSubstVar k w)
              (MvPolynomial.fermatPoly 3 4 : MvPolynomial (Fin 4) SeriesRing) -
            ∑ α : CubicExponent,
              MvPolynomial.C (MvPowerSeries.X α) *
                MvPolynomial.aeval (henselSubstVar k w)
                  (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) (1 : SeriesRing)) := by
      rw [cubicSeriesPoly_def, cubicFamilyPoly_def, map_sub, map_sum]
      simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    have hsplit :
        MvPolynomial.aeval (henselSubstVar k u') cubicSeriesPoly -
            MvPolynomial.aeval (henselSubstVar k u) cubicSeriesPoly -
            (3 * B₀ ^ 2 * Δ₀ + 3 * Bₙ ^ 2 * Δₙ) =
          (MvPolynomial.aeval (henselSubstVar k u')
                (MvPolynomial.fermatPoly 3 4 : MvPolynomial (Fin 4) SeriesRing) -
              MvPolynomial.aeval (henselSubstVar k u)
                (MvPolynomial.fermatPoly 3 4 : MvPolynomial (Fin 4) SeriesRing) -
              (3 * B₀ ^ 2 * Δ₀ + 3 * Bₙ ^ 2 * Δₙ)) -
            (∑ α : CubicExponent,
              MvPolynomial.C (MvPowerSeries.X α) *
                (MvPolynomial.aeval (henselSubstVar k u')
                    (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1) (1 : SeriesRing)) -
                  MvPolynomial.aeval (henselSubstVar k u)
                    (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.1)
                      (1 : SeriesRing)))) := by
      rw [hS u', hS u]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    simpa only [sub_zero] using polyAgree_sub hferm_ag ht_ag
  have hlin_coeff :
      (3 * B₀ ^ 2 * Δ₀ + 3 * Bₙ ^ 2 * Δₙ).coeff
          (Finsupp.single 0 (3 - j.val) + Finsupp.single 1 j.val) =
        MvPowerSeries.C (henselDiag k j) * (u' j - u j) := by
    have hmon_eq :
        3 * B₀ ^ 2 * Δ₀ + 3 * Bₙ ^ 2 * Δₙ =
          MvPolynomial.monomial (Finsupp.single 0 3 + Finsupp.single 1 0)
              (MvPowerSeries.C (3 * k.ζ₁ ^ 2) * diff 0) +
            MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1)
              (MvPowerSeries.C (3 * k.ζ₁ ^ 2) * diff 1) +
            MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 2)
              (MvPowerSeries.C (3 * k.ζ₂ ^ 2) * diff 2) +
            MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 3)
              (MvPowerSeries.C (3 * k.ζ₂ ^ 2) * diff 3) := by
      simp only [B₀, Bₙ, Δ₀, Δₙ]
      have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) SeriesRing) ^ 3 =
          MvPolynomial.monomial (Finsupp.single 0 3 + Finsupp.single 1 0) 1 := by
        simp [MvPolynomial.X_pow_eq_monomial]
      have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) SeriesRing) ^ 2 * MvPolynomial.X 1 =
          MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 := by
        rw [← pow_one (MvPolynomial.X 1 : MvPolynomial (Fin 2) SeriesRing),
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul]
      have h2 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) SeriesRing) * MvPolynomial.X 1 ^ 2 =
          MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 := by
        rw [← pow_one (MvPolynomial.X 0 : MvPolynomial (Fin 2) SeriesRing),
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul]
      have h3 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) SeriesRing) ^ 3 =
          MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 3) 1 := by
        simp [MvPolynomial.X_pow_eq_monomial]
      have hterm (m : Fin 2 →₀ ℕ) (r : SeriesRing) :
          MvPolynomial.C r * MvPolynomial.monomial m (1 : SeriesRing) =
            MvPolynomial.monomial m r := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      calc (3 : MvPolynomial (Fin 2) SeriesRing) *
              (MvPolynomial.C (MvPowerSeries.C k.ζ₁) * MvPolynomial.X 0) ^ 2 *
              (MvPolynomial.C (diff 0) * MvPolynomial.X 0 +
                MvPolynomial.C (diff 1) * MvPolynomial.X 1) +
            3 * (MvPolynomial.C (MvPowerSeries.C k.ζ₂) * MvPolynomial.X 1) ^ 2 *
              (MvPolynomial.C (diff 2) * MvPolynomial.X 0 +
                MvPolynomial.C (diff 3) * MvPolynomial.X 1)
          = MvPolynomial.C (MvPowerSeries.C (3 * k.ζ₁ ^ 2) * diff 0) *
                ((MvPolynomial.X 0 : MvPolynomial (Fin 2) SeriesRing) ^ 3) +
              MvPolynomial.C (MvPowerSeries.C (3 * k.ζ₁ ^ 2) * diff 1) *
                ((MvPolynomial.X 0 : MvPolynomial (Fin 2) SeriesRing) ^ 2 * MvPolynomial.X 1) +
              MvPolynomial.C (MvPowerSeries.C (3 * k.ζ₂ ^ 2) * diff 2) *
                ((MvPolynomial.X 0 : MvPolynomial (Fin 2) SeriesRing) * MvPolynomial.X 1 ^ 2) +
              MvPolynomial.C (MvPowerSeries.C (3 * k.ζ₂ ^ 2) * diff 3) *
                ((MvPolynomial.X 1 : MvPolynomial (Fin 2) SeriesRing) ^ 3) := by
              simp only [map_mul, map_pow, map_ofNat]; ring
        _ = _ := by rw [h0, h1, h2, h3, hterm, hterm, hterm, hterm]
    rw [hmon_eq]
    have hcoeff_m (a b a' b' : ℕ) (r : SeriesRing) :
        (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) r).coeff
            (Finsupp.single 0 a' + Finsupp.single 1 b') =
          if a = a' ∧ b = b' then r else 0 := by
      classical
      rw [MvPolynomial.coeff_monomial]
      have hiff :
          (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b =
            Finsupp.single 0 a' + Finsupp.single 1 b') ↔ (a = a' ∧ b = b') := by
        constructor
        · intro heq
          have h0 := DFunLike.congr_fun heq 0
          have h1 := DFunLike.congr_fun heq 1
          exact ⟨by simpa using h0, by simpa using h1⟩
        · rintro ⟨rfl, rfl⟩; rfl
      simp [hiff]
    fin_cases j <;>
      (simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hcoeff_m,
        henselDiag, diff]; norm_num)
  have hc := htot_ag (Finsupp.single 0 (3 - j.val) + Finsupp.single 1 j.val)
  intro a ha
  have hc0 := hc a ha
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, hlin_coeff,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, map_zero, map_sub, map_sub,
    sub_eq_zero, sub_eq_iff_eq_add] at hc0
  rw [map_add, add_comm]
  exact hc0

/-- `n`-th Hensel approximation `u^{(n)}` of the line-deformation parameters in `SeriesRing`. -/
noncomputable def henselApprox (k : FermatLineIndex) : ℕ → Fin 4 → SeriesRing
  | 0 => 0
  | n + 1 => fun j ↦ henselApprox k n j -
      MvPowerSeries.C (henselDiag k j)⁻¹ * henselResidual k (henselApprox k n) j

private lemma henselApprox_succ (k : FermatLineIndex) (n : ℕ) (j : Fin 4) :
    henselApprox k (n + 1) j = henselApprox k n j -
      MvPowerSeries.C (henselDiag k j)⁻¹ * henselResidual k (henselApprox k n) j := rfl

private lemma henselApprox_invariant (k : FermatLineIndex) :
    ∀ n : ℕ, (∀ i, MvPowerSeries.constantCoeff (henselApprox k n i) = 0) ∧
      (∀ j, AgreeUpTo n (henselResidual k (henselApprox k n) j) 0)
  | 0 => ⟨fun _ ↦ by simp [henselApprox], fun j a ha ↦ by
      have ha0 : a = 0 := by
        ext α
        rw [Finsupp.coe_zero, Pi.zero_apply, ← Nat.le_zero]
        have hle : a α ≤ a.degree := by
          by_cases hmem : α ∈ a.support
          · rw [Finsupp.degree_apply]
            exact Finset.single_le_sum (f := fun x ↦ a x) (fun _ _ ↦ Nat.zero_le _) hmem
          · simp [Finsupp.notMem_support_iff.mp hmem]
        exact hle.trans ha
      rw [ha0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
      change MvPowerSeries.constantCoeff (henselResidual k 0 j) = MvPowerSeries.constantCoeff 0
      rw [map_zero, henselResidual_zero]⟩
  | n + 1 => by
    obtain ⟨hu0, hres⟩ := henselApprox_invariant k n
    have hu0' : ∀ i, MvPowerSeries.constantCoeff (henselApprox k (n + 1) i) = 0 := fun i ↦ by
      have hres0 : MvPowerSeries.constantCoeff (henselResidual k (henselApprox k n) i) = 0 := by
        have h0 := hres i 0 (Nat.zero_le n)
        rwa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_zero] at h0
      rw [henselApprox_succ, map_sub, map_mul, hu0 i, hres0, mul_zero, sub_zero]
    have hagree : ∀ i, AgreeUpTo n (henselApprox k n i) (henselApprox k (n + 1) i) := fun i ↦ by
      have hzero : AgreeUpTo n
          (MvPowerSeries.C (henselDiag k i)⁻¹ * henselResidual k (henselApprox k n) i) 0 := by
        simpa only [mul_zero] using agreeUpTo_C_mul (henselDiag k i)⁻¹ (hres i)
      intro a ha
      rw [henselApprox_succ, map_sub, hzero a ha, map_zero, sub_zero]
    refine ⟨hu0', fun j ↦ ?_⟩
    have hstep := henselResidual_step_agree (k := k) hu0 hu0' hagree j
    have hcancel : henselResidual k (henselApprox k n) j +
        MvPowerSeries.C (henselDiag k j) *
          (henselApprox k (n + 1) j - henselApprox k n j) = 0 := by
      have hsub : henselApprox k (n + 1) j - henselApprox k n j =
          -(MvPowerSeries.C (henselDiag k j)⁻¹ * henselResidual k (henselApprox k n) j) := by
        rw [henselApprox_succ]; ring
      rw [hsub, mul_neg, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (henselDiag_ne_zero k j),
        map_one, one_mul, add_neg_cancel]
    rwa [hcancel] at hstep

private lemma henselApprox_agree_succ (k : FermatLineIndex) (n : ℕ) (i : Fin 4) :
    AgreeUpTo n (henselApprox k n i) (henselApprox k (n + 1) i) := by
  have hres := (henselApprox_invariant k n).2 i
  have hzero : AgreeUpTo n
      (MvPowerSeries.C (henselDiag k i)⁻¹ * henselResidual k (henselApprox k n) i) 0 := by
    simpa only [mul_zero] using agreeUpTo_C_mul (henselDiag k i)⁻¹ hres
  intro a ha
  rw [henselApprox_succ, map_sub, hzero a ha, map_zero, sub_zero]

private lemma henselApprox_agree_of_le (k : FermatLineIndex) {m n : ℕ} (hmn : m ≤ n)
    (i : Fin 4) : AgreeUpTo m (henselApprox k m i) (henselApprox k n i) := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; exact agreeUpTo_refl 0 _
  | succ n ih =>
    by_cases hle : m ≤ n
    · exact agreeUpTo_trans (ih hle) (agreeUpTo_mono hle (henselApprox_agree_succ k n i))
    · have hm : m = n + 1 := by omega
      subst hm; exact agreeUpTo_refl _ _

/-- Unique formal Hensel parameters `u_j ∈ ℚ(ζ₆)[[t]]` (`j = 0, 1, 2, 3`) deforming the
Fermat line `k`. -/
noncomputable def henselParam (k : FermatLineIndex) (i : Fin 4) : SeriesRing :=
  fun a ↦ MvPowerSeries.coeff a (henselApprox k a.degree i)

/-- Every `henselParam k i` has vanishing constant term `t = 0`. -/
@[simp]
theorem constantCoeff_henselParam (k : FermatLineIndex) (i : Fin 4) :
    MvPowerSeries.constantCoeff (henselParam k i) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact (henselApprox_invariant k 0).1 i

private lemma agreeUpTo_henselParam (k : FermatLineIndex) (n : ℕ) (i : Fin 4) :
    AgreeUpTo n (henselApprox k n i) (henselParam k i) := fun a ha ↦ by
  have hle := henselApprox_agree_of_le k ha i a le_rfl
  exact hle.symm

/-- `henselParam k` solves all four residual equations `henselResidual k (henselParam k) j = 0`. -/
theorem henselResidual_henselParam (k : FermatLineIndex) (j : Fin 4) :
    henselResidual k (henselParam k) j = 0 := by
  ext a
  rw [map_zero]
  set n := a.degree
  have hvar : ∀ s : Fin 4,
      PolyAgree n (henselSubstVar k (henselApprox k n) s)
        (henselSubstVar k (henselParam k) s) := fun s ↦ by
    rcases fin4_coords_cases k s with rfl | rfl | rfl | rfl
    · rw [henselSubstVar_zero, henselSubstVar_zero]
      exact polyAgree_add
        (polyAgree_mul (fun m ↦ by
          classical
          rw [MvPolynomial.coeff_C, MvPolynomial.coeff_C]
          split_ifs
          · exact agreeUpTo_add (agreeUpTo_refl _ _) (agreeUpTo_henselParam k n 0)
          · exact agreeUpTo_refl _ _) (polyAgree_refl n _))
        (polyAgree_mul (fun m ↦ by
          classical
          rw [MvPolynomial.coeff_C, MvPolynomial.coeff_C]
          split_ifs
          · exact agreeUpTo_henselParam k n 1
          · exact agreeUpTo_refl _ _) (polyAgree_refl n _))
    · rw [henselSubstVar_mCoord, henselSubstVar_mCoord]; exact polyAgree_refl n _
    · rw [henselSubstVar_nCoord, henselSubstVar_nCoord]
      exact polyAgree_add
        (polyAgree_mul (fun m ↦ by
          classical
          rw [MvPolynomial.coeff_C, MvPolynomial.coeff_C]
          split_ifs
          · exact agreeUpTo_henselParam k n 2
          · exact agreeUpTo_refl _ _) (polyAgree_refl n _))
        (polyAgree_mul (fun m ↦ by
          classical
          rw [MvPolynomial.coeff_C, MvPolynomial.coeff_C]
          split_ifs
          · exact agreeUpTo_add (agreeUpTo_refl _ _) (agreeUpTo_henselParam k n 3)
          · exact agreeUpTo_refl _ _) (polyAgree_refl n _))
    · rw [henselSubstVar_lCoord, henselSubstVar_lCoord]; exact polyAgree_refl n _
  have hag := polyAgree_aeval hvar cubicSeriesPoly
    (Finsupp.single 0 (3 - j.val) + Finsupp.single 1 j.val) a le_rfl
  have h0 := (henselApprox_invariant k n).2 j a le_rfl
  rw [henselResidual, ← hag, ← henselResidual, h0, map_zero]

end HenselLift

end Papers.arxiv_2210_13947
