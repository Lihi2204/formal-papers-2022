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

public import Papers.arxiv_2210_13947.HenselApprox

/-!
# Formal Line-Splitting Factorization of the Universal Cubic Family

Formalization under standard Lean axioms of the adapted formal coordinate system
`(f₁Series k, f₂Series k, x_m, x_l)` over `SeriesRing`, proving the exact formal ideal-membership
factorization

`cubicSeriesPoly = f₁Series k * g₁Series k + f₂Series k * g₂Series k`

with homogeneous linear forms `f₁Series k, f₂Series k` and homogeneous quadrics
`g₁Series k, g₂Series k`.

## Main declarations

- `Papers.«arxiv-2210.13947».f₁Series`, `Papers.«arxiv-2210.13947».f₂Series`,
  `Papers.«arxiv-2210.13947».g₁Series`, `Papers.«arxiv-2210.13947».g₂Series`,
  `Papers.«arxiv-2210.13947».isHomogeneous_f₁Series`,
  `Papers.«arxiv-2210.13947».isHomogeneous_f₂Series`,
  `Papers.«arxiv-2210.13947».isHomogeneous_g₁Series`,
  `Papers.«arxiv-2210.13947».isHomogeneous_g₂Series`,
  `Papers.«arxiv-2210.13947».cubicSeriesPoly_eq_line_split`.

## Source correspondence

In `main.tex` (Section 2, proof of Theorem `\ref{main}`):

- Formal line equations `f₁, f₂` and cubic splitting `F_t = f₁ g₁ + f₂ g₂` over `ℚ(ζ₆)[[t]]`:
  `f₁Series`, `f₂Series`, `g₁Series`, `g₂Series`, `cubicSeriesPoly_eq_line_split`.
-/

@[expose] public section

namespace Papers.arxiv_2210_13947

section HenselLineSplit

/-- Deformed first linear equation
`f₁Series k = x₀ - (ζ₁ + u₀) x_m - u₁ x_l ∈ SeriesRing[x]`. -/
noncomputable def f₁Series (k : FermatLineIndex) : MvPolynomial (Fin 4) SeriesRing :=
  MvPolynomial.X 0 -
    MvPolynomial.C (MvPowerSeries.C k.ζ₁ + henselParam k 0) * MvPolynomial.X k.mCoord -
    MvPolynomial.C (henselParam k 1) * MvPolynomial.X k.lCoord

/-- Deformed second linear equation
`f₂Series k = x_n - u₂ x_m - (ζ₂ + u₃) x_l ∈ SeriesRing[x]`. -/
noncomputable def f₂Series (k : FermatLineIndex) : MvPolynomial (Fin 4) SeriesRing :=
  MvPolynomial.X k.nCoord -
    MvPolynomial.C (henselParam k 2) * MvPolynomial.X k.mCoord -
    MvPolynomial.C (MvPowerSeries.C k.ζ₂ + henselParam k 3) * MvPolynomial.X k.lCoord

private lemma isHomogeneous_C_mul_X_series (c : SeriesRing) (i : Fin 4) :
    (MvPolynomial.C c * MvPolynomial.X i : MvPolynomial (Fin 4) SeriesRing).IsHomogeneous 1 := by
  simpa using
    (MvPolynomial.isHomogeneous_C (Fin 4) c).mul (MvPolynomial.isHomogeneous_X SeriesRing i)

/-- `f₁Series k` is homogeneous of degree `1`. -/
theorem isHomogeneous_f₁Series (k : FermatLineIndex) : (f₁Series k).IsHomogeneous 1 :=
  ((MvPolynomial.isHomogeneous_X SeriesRing 0).sub
    (isHomogeneous_C_mul_X_series _ k.mCoord)).sub
    (isHomogeneous_C_mul_X_series _ k.lCoord)

/-- `f₂Series k` is homogeneous of degree `1`. -/
theorem isHomogeneous_f₂Series (k : FermatLineIndex) : (f₂Series k).IsHomogeneous 1 :=
  ((MvPolynomial.isHomogeneous_X SeriesRing k.nCoord).sub
    (isHomogeneous_C_mul_X_series _ k.mCoord)).sub
    (isHomogeneous_C_mul_X_series _ k.lCoord)

/-- Adapted linear basis `(f₁Series k, f₂Series k, x_m, x_l)` sending `Y_r` to `x`-coordinates. -/
noncomputable def toYVar (k : FermatLineIndex) : Fin 4 → MvPolynomial (Fin 4) SeriesRing
  | 0 => f₁Series k
  | 1 => f₂Series k
  | 2 => MvPolynomial.X k.mCoord
  | 3 => MvPolynomial.X k.lCoord

/-- Inverse coordinate substitution sending `x_s` to `(Y₀, Y₁, Y₂, Y₃)`-coordinates. -/
noncomputable def toXVar (k : FermatLineIndex) (s : Fin 4) :
    MvPolynomial (Fin 4) SeriesRing :=
  match k.perm.symm s with
  | 0 => MvPolynomial.X 0 +
      MvPolynomial.C (MvPowerSeries.C k.ζ₁ + henselParam k 0) * MvPolynomial.X 2 +
      MvPolynomial.C (henselParam k 1) * MvPolynomial.X 3
  | 1 => MvPolynomial.X 2
  | 2 => MvPolynomial.X 1 +
      MvPolynomial.C (henselParam k 2) * MvPolynomial.X 2 +
      MvPolynomial.C (MvPowerSeries.C k.ζ₂ + henselParam k 3) * MvPolynomial.X 3
  | 3 => MvPolynomial.X 3

/-- `SeriesRing`-algebra automorphism switching between `Y = (f₁, f₂, x_m, x_l)` and `x`. -/
noncomputable def coordEquivSeries (k : FermatLineIndex) :
    MvPolynomial (Fin 4) SeriesRing ≃ₐ[SeriesRing] MvPolynomial (Fin 4) SeriesRing :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval (toYVar k)) (MvPolynomial.aeval (toXVar k))
    (by
      apply MvPolynomial.algHom_ext; intro s
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.id_apply]
      rcases fin4_coords_cases k s with rfl | rfl | rfl | rfl
      · have h0 : k.perm.symm 0 = 0 := k.perm.symm_apply_eq.mpr k.perm_zero.symm
        simp [toXVar, h0, toYVar, f₁Series]; ring
      · have h1 : k.perm.symm k.mCoord = 1 := k.perm.symm_apply_eq.mpr k.perm_one.symm
        simp [toXVar, h1, toYVar]
      · have h2 : k.perm.symm k.nCoord = 2 := k.perm.symm_apply_eq.mpr k.perm_two.symm
        simp [toXVar, h2, toYVar, f₂Series]; ring
      · have h3 : k.perm.symm k.lCoord = 3 := k.perm.symm_apply_eq.mpr k.perm_three.symm
        simp [toXVar, h3, toYVar])
    (by
      apply MvPolynomial.algHom_ext; intro r
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.id_apply]
      have h0 : k.perm.symm 0 = 0 := k.perm.symm_apply_eq.mpr k.perm_zero.symm
      have h1 : k.perm.symm k.mCoord = 1 := k.perm.symm_apply_eq.mpr k.perm_one.symm
      have h2 : k.perm.symm k.nCoord = 2 := k.perm.symm_apply_eq.mpr k.perm_two.symm
      have h3 : k.perm.symm k.lCoord = 3 := k.perm.symm_apply_eq.mpr k.perm_three.symm
      fin_cases r
      · simp [toYVar, f₁Series, toXVar, h0, h1, h3]; ring
      · simp [toYVar, f₂Series, toXVar, h2, h1, h3]; ring
      · simp [toYVar, toXVar, h1]
      · simp [toYVar, toXVar, h3])

private lemma mem_span_X0_X1_deg3_series {P : MvPolynomial (Fin 4) SeriesRing}
    (hP : P.IsHomogeneous 3)
    (hproj : MvPolynomial.aeval
      ![0, 0, (MvPolynomial.X 0 : MvPolynomial (Fin 2) SeriesRing), MvPolynomial.X 1] P = 0) :
    ∃ Q₀ Q₁ : MvPolynomial (Fin 4) SeriesRing,
      Q₀.IsHomogeneous 2 ∧ Q₁.IsHomogeneous 2 ∧
        P = MvPolynomial.X 0 * Q₀ + MvPolynomial.X 1 * Q₁ := by
  classical
  let π : MvPolynomial (Fin 4) SeriesRing →ₐ[SeriesRing] MvPolynomial (Fin 2) SeriesRing :=
    MvPolynomial.aeval ![0, 0, MvPolynomial.X 0, MvPolynomial.X 1]
  have hvan : ∀ m ∈ P.support, 0 < m 0 ∨ 0 < m 1 := by
    intro m hm; by_contra hboth; simp only [not_or, not_lt, Nat.le_zero] at hboth
    let m₂ : Fin 2 →₀ ℕ := Finsupp.single 0 (m 2) + Finsupp.single 1 (m 3)
    have hπ_zero : ∀ s : Fin 4 →₀ ℕ, s 0 = 0 → s 1 = 0 →
        π (MvPolynomial.monomial s (P.coeff s)) =
          MvPolynomial.monomial (Finsupp.single 0 (s 2) + Finsupp.single 1 (s 3))
            (P.coeff s) := fun s hs0 hs1 ↦ by
      simp only [π, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
      rw [Finset.prod_subset (Finset.subset_univ s.support)
        (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi])]
      simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, hs0, hs1,
        pow_zero, one_mul]
      change MvPolynomial.C (P.coeff s) *
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) SeriesRing) ^ s 2 *
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) SeriesRing) ^ s 3) = _
      rw [← mul_assoc, MvPolynomial.C_mul_X_pow_eq_monomial,
        ← one_mul ((MvPolynomial.X 1 : MvPolynomial (Fin 2) SeriesRing) ^ s 3),
        ← MvPolynomial.C_1, MvPolynomial.C_mul_X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one]
    have hcoeff : (π P).coeff m₂ = P.coeff m := by
      conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single m]
      · rw [hπ_zero m hboth.1 hboth.2, MvPolynomial.coeff_monomial, ite_eq_left rfl]
      · intro s _ hs; by_cases hs01 : s 0 = 0 ∧ s 1 = 0
        · rw [hπ_zero s hs01.1 hs01.2, MvPolynomial.coeff_monomial]
          refine ite_eq_right fun hEq ↦ hs (Finsupp.ext fun i ↦ ?_)
          fin_cases i <;>
            [exact hs01.1.trans hboth.1.symm; exact hs01.2.trans hboth.2.symm;
             simpa [m₂, Finsupp.single_apply] using DFunLike.congr_fun hEq 0;
             simpa [m₂, Finsupp.single_apply] using DFunLike.congr_fun hEq 1]
        · have hπs : π (MvPolynomial.monomial s (P.coeff s)) = 0 := by
            simp only [π, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
            rw [Finset.prod_subset (Finset.subset_univ s.support)
              (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi])]
            rw [not_and_or] at hs01
            rcases hs01 with h0 | h1
            · simp [Fin.prod_univ_four, zero_pow h0]
            · simp [Fin.prod_univ_four, zero_pow h1]
          simp [hπs]
      · intro hm'; exact absurd hm hm'
    have hcoeff0 : (π P).coeff m₂ = 0 := by rw [hproj]; rfl
    rw [hcoeff0] at hcoeff; exact (MvPolynomial.mem_support_iff.mp hm) hcoeff.symm
  let s₀ := P.support.filter fun m : Fin 4 →₀ ℕ ↦ 0 < m 0
  let s₁ := P.support.filter fun m : Fin 4 →₀ ℕ ↦ m 0 = 0 ∧ 0 < m 1
  have hhom_sub : ∀ (idx : Fin 4) (s : Finset (Fin 4 →₀ ℕ))
      (hs : ∀ m ∈ s, m ∈ P.support ∧ 1 ≤ m idx),
      (∑ m ∈ s, MvPolynomial.monomial (m - Finsupp.single idx 1) (P.coeff m)).IsHomogeneous 2 :=
    fun idx s hs ↦ MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦
      MvPolynomial.isHomogeneous_monomial _ (by
        obtain ⟨hmp, h1⟩ := hs m hm
        have hdeg : m.degree = 3 := by
          rw [Finsupp.degree_eq_weight_one]; exact hP (MvPolynomial.mem_support_iff.mp hmp)
        have hadd : (m - Finsupp.single idx 1) + Finsupp.single idx 1 = m :=
          Finsupp.ext fun i ↦ by by_cases hi : i = idx <;> simp [hi]; omega
        have := congrArg Finsupp.degree hadd; rw [map_add, Finsupp.degree_single] at this; omega)
  refine ⟨_, _, hhom_sub 0 s₀ fun m hm ↦ Finset.mem_filter.mp hm,
    hhom_sub 1 s₁ fun m hm ↦ ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2.2⟩, ?_⟩
  have hmul_sub : ∀ (idx : Fin 4) (s : Finset (Fin 4 →₀ ℕ)) (hs : ∀ m ∈ s, 1 ≤ m idx),
      MvPolynomial.X idx *
          ∑ m ∈ s, MvPolynomial.monomial (m - Finsupp.single idx 1) (P.coeff m) =
        ∑ m ∈ s, MvPolynomial.monomial m (P.coeff m) := fun idx s hs ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_; have h1 := hs m hm
    rw [← pow_one (MvPolynomial.X idx), MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun e ↦ MvPolynomial.monomial e (P.coeff m))
      (Finsupp.ext fun i ↦ by by_cases hi : i = idx <;> simp [hi]; omega)
  rw [hmul_sub 0 s₀ fun m hm ↦ (Finset.mem_filter.mp hm).2,
    hmul_sub 1 s₁ fun m hm ↦ (Finset.mem_filter.mp hm).2.2,
    ← Finset.sum_union (Finset.disjoint_filter.mpr fun m _ h1 h2 ↦ Nat.ne_of_gt h1 h2.1)]
  have hun : s₀ ∪ s₁ = P.support := by
    ext m; simp only [s₀, s₁, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hm ↦ ?_⟩
    rcases hvan m hm with h0 | h1
    · exact Or.inl ⟨hm, h0⟩
    · by_cases h0 : m 0 = 0
      · exact Or.inr ⟨hm, h0, h1⟩
      · exact Or.inl ⟨hm, Nat.pos_of_ne_zero h0⟩
  rw [hun]; exact P.as_sum

/-- Existence of homogeneous degree-`2` cofactors in the adapted `Y`-coordinates. -/
theorem exists_ySplit_cubicSeriesPoly (k : FermatLineIndex) :
    ∃ G₁ G₂ : MvPolynomial (Fin 4) SeriesRing,
      G₁.IsHomogeneous 2 ∧ G₂.IsHomogeneous 2 ∧
        (coordEquivSeries k).symm cubicSeriesPoly =
          MvPolynomial.X 0 * G₁ + MvPolynomial.X 1 * G₂ := by
  have hcubic3 : (cubicSeriesPoly : MvPolynomial (Fin 4) SeriesRing).IsHomogeneous 3 :=
    isHomogeneous_cubicFamilyPoly MvPowerSeries.X
  have htoX_hom : ∀ s : Fin 4, (toXVar k s).IsHomogeneous 1 := fun s ↦ by
    rcases fin4_coords_cases k s with rfl | rfl | rfl | rfl
    · have h0 : k.perm.symm 0 = 0 := k.perm.symm_apply_eq.mpr k.perm_zero.symm
      rw [toXVar, h0]
      exact ((MvPolynomial.isHomogeneous_X SeriesRing 0).add
        (isHomogeneous_C_mul_X_series _ 2)).add (isHomogeneous_C_mul_X_series _ 3)
    · have h1 : k.perm.symm k.mCoord = 1 := k.perm.symm_apply_eq.mpr k.perm_one.symm
      rw [toXVar, h1]; exact MvPolynomial.isHomogeneous_X SeriesRing 2
    · have h2 : k.perm.symm k.nCoord = 2 := k.perm.symm_apply_eq.mpr k.perm_two.symm
      rw [toXVar, h2]
      exact ((MvPolynomial.isHomogeneous_X SeriesRing 1).add
        (isHomogeneous_C_mul_X_series _ 2)).add (isHomogeneous_C_mul_X_series _ 3)
    · have h3 : k.perm.symm k.lCoord = 3 := k.perm.symm_apply_eq.mpr k.perm_three.symm
      rw [toXVar, h3]; exact MvPolynomial.isHomogeneous_X SeriesRing 3
  have hP3 : ((coordEquivSeries k).symm cubicSeriesPoly).IsHomogeneous 3 := by
    change (MvPolynomial.aeval (toXVar k) cubicSeriesPoly).IsHomogeneous 3
    simpa [one_mul] using hcubic3.aeval (toXVar k) htoX_hom
  let π : MvPolynomial (Fin 4) SeriesRing →ₐ[SeriesRing] MvPolynomial (Fin 2) SeriesRing :=
    MvPolynomial.aeval ![0, 0, MvPolynomial.X 0, MvPolynomial.X 1]
  have hπ2 : π (MvPolynomial.X 2) = MvPolynomial.X 0 := MvPolynomial.aeval_X _ 2
  have hπ3 : π (MvPolynomial.X 3) = MvPolynomial.X 1 := MvPolynomial.aeval_X _ 3
  have hcomp : π.comp ((coordEquivSeries k).symm.toAlgHom) =
      MvPolynomial.aeval (henselSubstVar k (henselParam k)) := by
    apply MvPolynomial.algHom_ext; intro s
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    change π (MvPolynomial.aeval (toXVar k) (MvPolynomial.X s : MvPolynomial (Fin 4) SeriesRing)) =
      henselSubstVar k (henselParam k) s
    rw [MvPolynomial.aeval_X]
    rcases fin4_coords_cases k s with rfl | rfl | rfl | rfl
    · have h0 : k.perm.symm 0 = 0 := k.perm.symm_apply_eq.mpr k.perm_zero.symm
      rw [toXVar, h0, henselSubstVar_zero]
      simp [π]
    · have h1 : k.perm.symm k.mCoord = 1 := k.perm.symm_apply_eq.mpr k.perm_one.symm
      rw [toXVar, h1, henselSubstVar_mCoord, hπ2]
    · have h2 : k.perm.symm k.nCoord = 2 := k.perm.symm_apply_eq.mpr k.perm_two.symm
      rw [toXVar, h2, henselSubstVar_nCoord]
      simp [π]
    · have h3 : k.perm.symm k.lCoord = 3 := k.perm.symm_apply_eq.mpr k.perm_three.symm
      rw [toXVar, h3, henselSubstVar_lCoord, hπ3]
  have hπP : π ((coordEquivSeries k).symm cubicSeriesPoly) = 0 := by
    have heq := congrArg (fun f : MvPolynomial (Fin 4) SeriesRing →ₐ[SeriesRing] _ ↦
      f cubicSeriesPoly) hcomp
    have hC_X (c : SeriesRing) (i : Fin 2) :
        (MvPolynomial.C c * MvPolynomial.X i :
          MvPolynomial (Fin 2) SeriesRing).IsHomogeneous 1 := by
      simpa using
        (MvPolynomial.isHomogeneous_C (Fin 2) c).mul (MvPolynomial.isHomogeneous_X SeriesRing i)
    have hsubst_hom :
        ∀ s : Fin 4, (henselSubstVar k (henselParam k) s).IsHomogeneous 1 := fun s ↦ by
      rcases fin4_coords_cases k s with rfl | rfl | rfl | rfl
      · rw [henselSubstVar_zero]
        exact (hC_X _ 0).add (hC_X _ 1)
      · rw [henselSubstVar_mCoord]; exact MvPolynomial.isHomogeneous_X SeriesRing 0
      · rw [henselSubstVar_nCoord]
        exact (hC_X _ 0).add (hC_X _ 1)
      · rw [henselSubstVar_lCoord]; exact MvPolynomial.isHomogeneous_X SeriesRing 1
    have hdeg3 :
        (MvPolynomial.aeval (henselSubstVar k (henselParam k)) cubicSeriesPoly).IsHomogeneous 3 :=
      by simpa [one_mul] using hcubic3.aeval _ hsubst_hom
    change (π.comp (coordEquivSeries k).symm.toAlgHom) cubicSeriesPoly = 0
    rw [heq]
    apply MvPolynomial.ext; intro m
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hm : m.degree = 3
    · have hm_sum : m 0 + m 1 = 3 := by
        have hsum : m.degree = ∑ i : Fin 2, m i := by
          rw [Finsupp.degree_apply,
            Finset.sum_subset (Finset.subset_univ m.support)
              (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)]
        rw [hsum, Fin.sum_univ_two] at hm
        exact hm
      have hj : m 1 < 4 := by omega
      let j : Fin 4 := ⟨m 1, hj⟩
      have hm_eq : m = Finsupp.single 0 (3 - j.val) + Finsupp.single 1 j.val := by
        ext i; fin_cases i
        · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]; dsimp [j]; omega
        · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]; dsimp [j]; omega
      rw [hm_eq]
      exact henselResidual_henselParam k j
    · by_contra hne
      apply hm
      rw [Finsupp.degree_eq_weight_one]
      exact hdeg3 hne
  exact mem_span_X0_X1_deg3_series hP3 hπP

/-- First Hensel-lifted quadratic cofactor `g₁Series k ∈ SeriesRing[x]₂` in
`cubicSeriesPoly = f₁Series k * g₁Series k + f₂Series k * g₂Series k`. -/
noncomputable def g₁Series (k : FermatLineIndex) : MvPolynomial (Fin 4) SeriesRing :=
  coordEquivSeries k (exists_ySplit_cubicSeriesPoly k).choose

/-- Second Hensel-lifted quadratic cofactor `g₂Series k ∈ SeriesRing[x]₂` in
`cubicSeriesPoly = f₁Series k * g₁Series k + f₂Series k * g₂Series k`. -/
noncomputable def g₂Series (k : FermatLineIndex) : MvPolynomial (Fin 4) SeriesRing :=
  coordEquivSeries k (exists_ySplit_cubicSeriesPoly k).choose_spec.choose

private lemma isHomogeneous_coordEquivSeries (k : FermatLineIndex) {d : ℕ}
    {p : MvPolynomial (Fin 4) SeriesRing} (hp : p.IsHomogeneous d) :
    (coordEquivSeries k p).IsHomogeneous d := by
  have htoY_hom : ∀ r : Fin 4, (toYVar k r).IsHomogeneous 1 := fun r ↦ by
    fin_cases r
    · exact isHomogeneous_f₁Series k
    · exact isHomogeneous_f₂Series k
    · exact MvPolynomial.isHomogeneous_X SeriesRing k.mCoord
    · exact MvPolynomial.isHomogeneous_X SeriesRing k.lCoord
  change (MvPolynomial.aeval (toYVar k) p).IsHomogeneous d
  simpa [one_mul] using hp.aeval (toYVar k) htoY_hom

/-- `g₁Series k` is homogeneous of degree `2`. -/
theorem isHomogeneous_g₁Series (k : FermatLineIndex) : (g₁Series k).IsHomogeneous 2 :=
  isHomogeneous_coordEquivSeries k (exists_ySplit_cubicSeriesPoly k).choose_spec.choose_spec.1

/-- `g₂Series k` is homogeneous of degree `2`. -/
theorem isHomogeneous_g₂Series (k : FermatLineIndex) : (g₂Series k).IsHomogeneous 2 :=
  isHomogeneous_coordEquivSeries k (exists_ySplit_cubicSeriesPoly k).choose_spec.choose_spec.2.1

/-- Exact formal line-splitting identity in `SeriesRing[x]`:
`cubicSeriesPoly = f₁Series k * g₁Series k + f₂Series k * g₂Series k`. -/
theorem cubicSeriesPoly_eq_line_split (k : FermatLineIndex) :
    cubicSeriesPoly = f₁Series k * g₁Series k + f₂Series k * g₂Series k := by
  have hsplit := (exists_ySplit_cubicSeriesPoly k).choose_spec.choose_spec.2.2
  have hcomp := congrArg (coordEquivSeries k) hsplit
  have h0 : coordEquivSeries k (MvPolynomial.X 0) = f₁Series k := by
    change MvPolynomial.aeval (toYVar k) (MvPolynomial.X 0) = f₁Series k
    simp [toYVar]
  have h1 : coordEquivSeries k (MvPolynomial.X 1) = f₂Series k := by
    change MvPolynomial.aeval (toYVar k) (MvPolynomial.X 1) = f₂Series k
    simp [toYVar]
  rw [g₁Series, g₂Series]
  simpa only [AlgEquiv.apply_symm_apply, map_add, map_mul, h0, h1] using hcomp

end HenselLineSplit

end Papers.arxiv_2210_13947
