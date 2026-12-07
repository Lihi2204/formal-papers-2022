module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wayne A. Johnson, "Exponential Hilbert series
and hierarchical log-linear models", arXiv:2211.03765 (v2), https://arxiv.org/abs/2211.03765v2.
Original paper copyright (c) 2022 Wayne A. Johnson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.RingTheory.MvPowerSeries.ExpLog
public import PaperLib.RingTheory.StanleyReisner.Defs
public import PaperLib.RingTheory.StanleyReisner.EVector
public import PaperLib.RingTheory.StanleyReisner.FVector

/-!
# Exponential Hilbert Series and Multigraded Stanley–Reisner Rings

This module formalizes the algebraic and formal power series constructions of Section 3 of
Wayne A. Johnson's *Exponential Hilbert series and hierarchical log-linear models*
(`arXiv:2211.03765v2`), building on the combinatorial `e`-polynomial and `e`-vector infrastructure
in `PaperLib.RingTheory.StanleyReisner.EVector`:

1. **$\mathbb{N}^\iota$-multigraded Stanley–Reisner face ring**:
   `stanleyReisnerGradedPiece` defines $M_{\mathbf{a}} \subseteq R[\Gamma]$ spanned by
   $\overline{\mathbf{x}^{\mathbf{a}}}$, spanning $R[\Gamma]$
   (`iSup_stanleyReisnerGradedPiece_eq_top`) supremum-independently
   (`iSupIndep_stanleyReisnerGradedPiece`) with $\dim_{\mathbb{k}} M_{\mathbf{a}} = 1$ if
   $\mathrm{supp}(\mathbf{a}) \in \Gamma$ and $0$ otherwise (`finrank_stanleyReisnerGradedPiece`).
2. **Formal coarse and fine exponential Hilbert series**:
   `coarseExpHilbertSeries` defines $E(\Gamma; \mathbf{x}) = \sum_{\mathbf{a}} \dim_{\mathbb{C}}
   (M_{\mathbf{a}}) \mathbf{x}^{\mathbf{a}} / \mathbf{a}!$, and `fineExpHilbertSeries`
   specializes $x_i \mapsto t$ via `MvPowerSeries.subst`, proving
   `coarseExpHilbertSeries_eq_sum_faces`, `fineExpHilbertSeries_eq_sum_faces`,
   `fineExpHilbertSeries_eq_sum_faceDim`, and the `e`-vector expansion
   `fineExpHilbertSeries_eq_sum_eCoeff` (Equation `(3.1)`).

## Main declarations

- `Papers.arxiv_2211_03765.stanleyReisnerGradedPiece`,
  `Papers.arxiv_2211_03765.stanleyReisnerGradedPiece_def`,
  `Papers.arxiv_2211_03765.instModuleFiniteStanleyReisnerGradedPiece`,
  `Papers.arxiv_2211_03765.one_mem_stanleyReisnerGradedPiece_zero`,
  `Papers.arxiv_2211_03765.mul_mem_stanleyReisnerGradedPiece`,
  `Papers.arxiv_2211_03765.stanleyReisnerGradedPiece_eq_bot_of_notMem`,
  `Papers.arxiv_2211_03765.iSup_stanleyReisnerGradedPiece_eq_top`,
  `Papers.arxiv_2211_03765.iSupIndep_stanleyReisnerGradedPiece`,
  `Papers.arxiv_2211_03765.finrank_stanleyReisnerGradedPiece_of_mem`,
  `Papers.arxiv_2211_03765.finrank_stanleyReisnerGradedPiece_of_notMem`,
  `Papers.arxiv_2211_03765.finrank_stanleyReisnerGradedPiece`.
- `Papers.arxiv_2211_03765.coarseExpHilbertSeries`,
  `Papers.arxiv_2211_03765.coarseExpHilbertSeries_def`,
  `Papers.arxiv_2211_03765.coeff_coarseExpHilbertSeries`,
  `Papers.arxiv_2211_03765.coeff_coarseExpHilbertSeries_of_mem`,
  `Papers.arxiv_2211_03765.coeff_coarseExpHilbertSeries_of_notMem`,
  `Papers.arxiv_2211_03765.constantCoeff_coarseExpHilbertSeries`,
  `Papers.arxiv_2211_03765.hasSubst_const_X`,
  `Papers.arxiv_2211_03765.fineExpHilbertSeries`,
  `Papers.arxiv_2211_03765.fineExpHilbertSeries_def`,
  `Papers.arxiv_2211_03765.coeff_fineExpHilbertSeries`,
  `Papers.arxiv_2211_03765.coarseExpHilbertSeries_eq_sum_faces`,
  `Papers.arxiv_2211_03765.fineExpHilbertSeries_eq_sum_faces`,
  `Papers.arxiv_2211_03765.fineExpHilbertSeries_eq_sum_faceDim`,
  `Papers.arxiv_2211_03765.fineExpHilbertSeries_eq_sum_eCoeff`.

## Source correspondence

- `arXiv:2211.03765v2`, Section 3 ($\mathbb{N}^m$-graded Stanley–Reisner ring $SR_\Gamma$):
  `stanleyReisnerGradedPiece`, `iSup_stanleyReisnerGradedPiece_eq_top`,
  `iSupIndep_stanleyReisnerGradedPiece`, `finrank_stanleyReisnerGradedPiece`.
- `arXiv:2211.03765v2`, Section 3 (coarse and fine exponential Hilbert series and Equation `(3.1)`):
  `coarseExpHilbertSeries`, `fineExpHilbertSeries`, `coarseExpHilbertSeries_eq_sum_faces`,
  `fineExpHilbertSeries_eq_sum_faces`, `fineExpHilbertSeries_eq_sum_faceDim`,
  `fineExpHilbertSeries_eq_sum_eCoeff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_03765

open AbstractSimplicialComplex

section StanleyReisnerGrading
variable {ι : Type*}

/-- The `a`-th finely graded `R`-submodule component `M_a` of `Γ.StanleyReisnerRing R` for
`a : ι →₀ ℕ`, spanned by `stanleyReisnerMk R Γ.faceIdeal (monomial a 1)`. -/
noncomputable def stanleyReisnerGradedPiece (R : Type*) [CommRing R]
    (Γ : AbstractSimplicialComplex ι) (a : ι →₀ ℕ) : Submodule R (Γ.StanleyReisnerRing R) :=
  Submodule.span R {MvPolynomial.stanleyReisnerMk R Γ.faceIdeal (MvPolynomial.monomial a 1)}

/-- Unfolding formula for `stanleyReisnerGradedPiece`. -/
theorem stanleyReisnerGradedPiece_def (R : Type*) [CommRing R]
    (Γ : AbstractSimplicialComplex ι) (a : ι →₀ ℕ) :
    stanleyReisnerGradedPiece R Γ a = Submodule.span R
      {MvPolynomial.stanleyReisnerMk R Γ.faceIdeal (MvPolynomial.monomial a 1)} := by
  rfl

/-- Every finely graded piece `stanleyReisnerGradedPiece R Γ a` is finitely generated over `R`. -/
instance instModuleFiniteStanleyReisnerGradedPiece (R : Type*) [CommRing R]
    (Γ : AbstractSimplicialComplex ι) (a : ι →₀ ℕ) :
    Module.Finite R (stanleyReisnerGradedPiece R Γ a) :=
  Module.Finite.span_of_finite R (Set.finite_singleton _)

/-- The multiplicative identity `1` of `Γ.StanleyReisnerRing R` belongs to `M_0`. -/
theorem one_mem_stanleyReisnerGradedPiece_zero (R : Type*) [CommRing R]
    (Γ : AbstractSimplicialComplex ι) :
    (1 : Γ.StanleyReisnerRing R) ∈ stanleyReisnerGradedPiece R Γ 0 := by
  rw [stanleyReisnerGradedPiece_def, MvPolynomial.monomial_zero', map_one, map_one]
  exact Submodule.subset_span rfl

/-- Graded multiplication compatibility: multiplying elements of `M_a` and `M_b` lands in
`M_{a + b}`. -/
theorem mul_mem_stanleyReisnerGradedPiece {R : Type*} [CommRing R]
    {Γ : AbstractSimplicialComplex ι} {a b : ι →₀ ℕ} {x y : Γ.StanleyReisnerRing R}
    (hx : x ∈ stanleyReisnerGradedPiece R Γ a) (hy : y ∈ stanleyReisnerGradedPiece R Γ b) :
    x * y ∈ stanleyReisnerGradedPiece R Γ (a + b) := by
  rw [stanleyReisnerGradedPiece_def, Submodule.mem_span_singleton] at hx hy ⊢
  obtain ⟨r, rfl⟩ := hx; obtain ⟨s, rfl⟩ := hy
  exact ⟨r * s, by rw [smul_mul_smul_comm, ← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]⟩

/-- When `(a.support : Set ι) ∉ Γ.faceIdeal`, `stanleyReisnerGradedPiece R Γ a = ⊥`. -/
theorem stanleyReisnerGradedPiece_eq_bot_of_notMem (R : Type*) [CommRing R]
    {Γ : AbstractSimplicialComplex ι} {a : ι →₀ ℕ} (ha : (a.support : Set ι) ∉ Γ.faceIdeal) :
    stanleyReisnerGradedPiece R Γ a = ⊥ := by
  have hmk : MvPolynomial.stanleyReisnerMk R Γ.faceIdeal (MvPolynomial.monomial a 1) = 0 := by
    rw [MvPolynomial.stanleyReisnerMk_eq_zero_iff, MvPolynomial.mem_stanleyReisnerIdeal_iff]
    exact fun m hm ↦ (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)) ▸ ha
  rw [stanleyReisnerGradedPiece_def, hmk, Submodule.span_zero_singleton]

/-- The finely graded pieces `stanleyReisnerGradedPiece R Γ a` span `Γ.StanleyReisnerRing R`. -/
theorem iSup_stanleyReisnerGradedPiece_eq_top (R : Type*) [CommRing R]
    (Γ : AbstractSimplicialComplex ι) :
    (⨆ a : ι →₀ ℕ, stanleyReisnerGradedPiece R Γ a) = ⊤ := by
  rw [eq_top_iff]; rintro x -
  obtain ⟨f, rfl⟩ := MvPolynomial.stanleyReisnerMk_surjective R Γ.faceIdeal x
  rw [f.as_sum, map_sum]; refine Submodule.sum_mem _ fun a _ ↦ ?_
  rw [show MvPolynomial.monomial a (f.coeff a) = f.coeff a • MvPolynomial.monomial a 1 by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
  exact Submodule.mem_iSup_of_mem a
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))

/-- The finely graded pieces `stanleyReisnerGradedPiece R Γ` are supremum-independent over any
commutative ring `R`, proved via `MvPolynomial.stanleyReisnerMonomialBasis`. -/
theorem iSupIndep_stanleyReisnerGradedPiece (R : Type*) [CommRing R]
    (Γ : AbstractSimplicialComplex ι) :
    iSupIndep (stanleyReisnerGradedPiece R Γ) := by
  classical
  rw [iSupIndep_def]; intro a
  by_cases ha : (a.support : Set ι) ∈ Γ.faceIdeal
  · let m₀ : {m : ι →₀ ℕ // (m.support : Set ι) ∈ Γ.faceIdeal} := ⟨a, ha⟩
    let φ : Γ.StanleyReisnerRing R →ₗ[R] R :=
      (Finsupp.lapply m₀) ∘ₗ
        (MvPolynomial.stanleyReisnerMonomialBasis R Γ.faceIdeal).repr.toLinearMap
    have hker : (⨆ (b : ι →₀ ℕ) (_ : b ≠ a), stanleyReisnerGradedPiece R Γ b) ≤
        LinearMap.ker φ := iSup₂_le fun b hba ↦ by
      rw [stanleyReisnerGradedPiece_def, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      change (MvPolynomial.stanleyReisnerMonomialBasis R Γ.faceIdeal).repr
        (MvPolynomial.stanleyReisnerMk R Γ.faceIdeal (MvPolynomial.monomial b 1)) m₀ = 0
      rw [MvPolynomial.stanleyReisnerMonomialBasis_repr_mk_apply, MvPolynomial.coeff_monomial,
        ite_eq_right_iff.mpr fun h ↦ absurd h hba]
    rw [Submodule.disjoint_def]; intro x hxa hxsup
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxa
    have hφx : φ (c • MvPolynomial.stanleyReisnerMk R Γ.faceIdeal (MvPolynomial.monomial a 1)) =
        0 := LinearMap.mem_ker.mp (hker hxsup)
    have hφ1 : φ (MvPolynomial.stanleyReisnerMk R Γ.faceIdeal (MvPolynomial.monomial a 1)) = 1 := by
      change (MvPolynomial.stanleyReisnerMonomialBasis R Γ.faceIdeal).repr
        (MvPolynomial.stanleyReisnerMk R Γ.faceIdeal (MvPolynomial.monomial a 1)) m₀ = 1
      rw [MvPolynomial.stanleyReisnerMonomialBasis_repr_mk_apply, MvPolynomial.coeff_monomial,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [map_smul, hφ1, smul_eq_mul, mul_one] at hφx; rw [hφx, zero_smul]
  · rw [stanleyReisnerGradedPiece_eq_bot_of_notMem R ha]; exact disjoint_bot_left

/-- When `(a.support : Set ι) ∈ Γ.faceIdeal`, `stanleyReisnerGradedPiece 𝕜 Γ a` has dimension
`1`. -/
theorem finrank_stanleyReisnerGradedPiece_of_mem (𝕜 : Type*) [Field 𝕜]
    {Γ : AbstractSimplicialComplex ι} {a : ι →₀ ℕ} (ha : (a.support : Set ι) ∈ Γ.faceIdeal) :
    Module.finrank 𝕜 (stanleyReisnerGradedPiece 𝕜 Γ a) = 1 := by
  rw [stanleyReisnerGradedPiece_def]; refine finrank_span_singleton ?_
  rw [← MvPolynomial.stanleyReisnerMonomialBasis_apply 𝕜 Γ.faceIdeal ⟨a, ha⟩]
  exact (MvPolynomial.stanleyReisnerMonomialBasis 𝕜 Γ.faceIdeal).ne_zero ⟨a, ha⟩

/-- When `(a.support : Set ι) ∉ Γ.faceIdeal`, `stanleyReisnerGradedPiece 𝕜 Γ a` has dimension
`0`. -/
theorem finrank_stanleyReisnerGradedPiece_of_notMem (𝕜 : Type*) [Field 𝕜]
    {Γ : AbstractSimplicialComplex ι} {a : ι →₀ ℕ} (ha : (a.support : Set ι) ∉ Γ.faceIdeal) :
    Module.finrank 𝕜 (stanleyReisnerGradedPiece 𝕜 Γ a) = 0 := by
  rw [stanleyReisnerGradedPiece_eq_bot_of_notMem 𝕜 ha, finrank_bot]

/-- Over any field `𝕜`, `Module.finrank 𝕜 (stanleyReisnerGradedPiece 𝕜 Γ a)` equals `1` when
`(a.support : Set ι) ∈ Γ.faceIdeal` and `0` otherwise. -/
theorem finrank_stanleyReisnerGradedPiece (𝕜 : Type*) [Field 𝕜]
    (Γ : AbstractSimplicialComplex ι) (a : ι →₀ ℕ) :
    Module.finrank 𝕜 (stanleyReisnerGradedPiece 𝕜 Γ a) =
      (have := Classical.decPred (· ∈ Γ.faceIdeal)
       if (a.support : Set ι) ∈ Γ.faceIdeal then 1 else 0) := by
  let _ := Classical.decPred (· ∈ Γ.faceIdeal); split_ifs with ha
  · exact finrank_stanleyReisnerGradedPiece_of_mem 𝕜 ha
  · exact finrank_stanleyReisnerGradedPiece_of_notMem 𝕜 ha

end StanleyReisnerGrading

section FormalExpHilbertSeries
variable {ι : Type*}

/-- The **coarse exponential Hilbert series** `E(Γ; x)` of `Γ` over a commutative `ℚ`-algebra `R`,
defined by `∑_{a : ι →₀ ℕ} dim_ℂ(M_a) x^a / a!` where `a! = ∏ i ∈ a.support, (a i)!`. -/
noncomputable def coarseExpHilbertSeries (R : Type*) [CommRing R] [Algebra ℚ R]
    (Γ : AbstractSimplicialComplex ι) : MvPowerSeries ι R :=
  fun a ↦ algebraMap ℚ R ((Module.finrank ℂ (stanleyReisnerGradedPiece ℂ Γ a) : ℚ) /
    (∏ i ∈ a.support, (a i).factorial : ℚ))

/-- Unfolding formula for `coarseExpHilbertSeries`. -/
theorem coarseExpHilbertSeries_def (R : Type*) [CommRing R] [Algebra ℚ R]
    (Γ : AbstractSimplicialComplex ι) :
    coarseExpHilbertSeries R Γ = fun a ↦ algebraMap ℚ R
      ((Module.finrank ℂ (stanleyReisnerGradedPiece ℂ Γ a) : ℚ) /
        (∏ i ∈ a.support, (a i).factorial : ℚ)) := by
  rfl

/-- Coefficient formula for `coarseExpHilbertSeries R Γ`. -/
@[simp, grind =] theorem coeff_coarseExpHilbertSeries (R : Type*) [CommRing R] [Algebra ℚ R]
    (Γ : AbstractSimplicialComplex ι) (a : ι →₀ ℕ) :
    MvPowerSeries.coeff a (coarseExpHilbertSeries R Γ) =
      algebraMap ℚ R ((Module.finrank ℂ (stanleyReisnerGradedPiece ℂ Γ a) : ℚ) /
        (∏ i ∈ a.support, (a i).factorial : ℚ)) := by
  rfl

/-- When `(a.support : Set ι) ∈ Γ.faceIdeal`, the `a`-coefficient of `coarseExpHilbertSeries R Γ`
equals `1 / ∏ i ∈ a.support, (a i)!`. -/
theorem coeff_coarseExpHilbertSeries_of_mem (R : Type*) [CommRing R] [Algebra ℚ R]
    {Γ : AbstractSimplicialComplex ι} {a : ι →₀ ℕ} (ha : (a.support : Set ι) ∈ Γ.faceIdeal) :
    MvPowerSeries.coeff a (coarseExpHilbertSeries R Γ) =
      algebraMap ℚ R (1 / (∏ i ∈ a.support, (a i).factorial : ℚ)) := by
  rw [coeff_coarseExpHilbertSeries, finrank_stanleyReisnerGradedPiece_of_mem ℂ ha, Nat.cast_one]

/-- When `(a.support : Set ι) ∉ Γ.faceIdeal`, the `a`-coefficient of `coarseExpHilbertSeries R Γ`
vanishes. -/
theorem coeff_coarseExpHilbertSeries_of_notMem (R : Type*) [CommRing R] [Algebra ℚ R]
    {Γ : AbstractSimplicialComplex ι} {a : ι →₀ ℕ} (ha : (a.support : Set ι) ∉ Γ.faceIdeal) :
    MvPowerSeries.coeff a (coarseExpHilbertSeries R Γ) = 0 := by
  rw [coeff_coarseExpHilbertSeries, finrank_stanleyReisnerGradedPiece_of_notMem ℂ ha,
    Nat.cast_zero, zero_div, map_zero]

/-- The constant coefficient of `coarseExpHilbertSeries R Γ` is `1`. -/
@[simp, grind =] theorem constantCoeff_coarseExpHilbertSeries (R : Type*) [CommRing R] [Algebra ℚ R]
    (Γ : AbstractSimplicialComplex ι) :
    MvPowerSeries.constantCoeff (coarseExpHilbertSeries R Γ) = 1 := by
  have h0 : (((0 : ι →₀ ℕ).support : Finset ι) : Set ι) ∈ Γ.faceIdeal := by
    rw [Finsupp.support_zero, Finset.coe_empty]
    exact Γ.toPreAbstractSimplicialComplex.empty_mem_faceIdeal
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_coarseExpHilbertSeries_of_mem R h0]; simp

/-- On `[Finite ι]`, `fun _ : ι ↦ PowerSeries.X` satisfies `MvPowerSeries.HasSubst`. -/
theorem hasSubst_const_X (R : Type*) [CommRing R] [Finite ι] :
    MvPowerSeries.HasSubst (fun _ : ι ↦ (PowerSeries.X : PowerSeries R)) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ PowerSeries.constantCoeff_X

/-- The **fine exponential Hilbert series** `E(Γ; t)` of `Γ`, obtained by substituting
`x_i ↦ t` (`PowerSeries.X`) into `coarseExpHilbertSeries R Γ`. -/
noncomputable def fineExpHilbertSeries (R : Type*) [CommRing R] [Algebra ℚ R]
    (Γ : AbstractSimplicialComplex ι) : PowerSeries R :=
  MvPowerSeries.subst (fun _ : ι ↦ (PowerSeries.X : PowerSeries R)) (coarseExpHilbertSeries R Γ)

/-- Unfolding formula for `fineExpHilbertSeries`. -/
theorem fineExpHilbertSeries_def (R : Type*) [CommRing R] [Algebra ℚ R]
    (Γ : AbstractSimplicialComplex ι) :
    fineExpHilbertSeries R Γ = MvPowerSeries.subst (fun _ : ι ↦ (PowerSeries.X : PowerSeries R))
      (coarseExpHilbertSeries R Γ) := by
  rfl

/-- The `n`-th coefficient of `fineExpHilbertSeries R Γ` sums the `a`-th coefficients of
`coarseExpHilbertSeries R Γ` over all multi-indices `a : ι →₀ ℕ` of total degree `n`. -/
theorem coeff_fineExpHilbertSeries (R : Type*) [CommRing R] [Algebra ℚ R] [Finite ι]
    (Γ : AbstractSimplicialComplex ι) (n : ℕ) :
    PowerSeries.coeff n (fineExpHilbertSeries R Γ) =
      ∑ a ∈ (Finsupp.finite_of_degree_eq (σ := ι) n).toFinset,
        MvPowerSeries.coeff a (coarseExpHilbertSeries R Γ) := by
  rw [fineExpHilbertSeries_def, PowerSeries.coeff, MvPowerSeries.coeff_subst (hasSubst_const_X R)]
  have hcoeff (a : ι →₀ ℕ) :
      MvPowerSeries.coeff (Finsupp.single () n)
        (a.prod fun _ k ↦ (PowerSeries.X : PowerSeries R) ^ k) =
      if n = (a.sum fun _ k ↦ k) then 1 else 0 := by
    rw [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]; exact PowerSeries.coeff_X_pow n _
  simp_rw [hcoeff]
  rw [finsum_eq_sum_of_support_subset _ (s := (Finsupp.finite_of_degree_eq (σ := ι) n).toFinset)]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hdeg : (a.sum fun _ k ↦ k) = n := (Finsupp.finite_of_degree_eq n).mem_toFinset.mp ha
    simp [hdeg]
  · intro a ha; rw [Function.mem_support] at ha
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.degree_apply]
    change (a.sum fun _ k ↦ k) = n; by_contra hne; exact ha (by simp [Ne.symm hne])

private theorem coeff_formalExp_X_sub_one {R : Type*} [CommRing R] [Algebra ℚ R] [DecidableEq ι]
    (f : ι) (b : ι →₀ ℕ) :
    MvPowerSeries.coeff b (MvPowerSeries.formalExp (MvPowerSeries.X f : MvPowerSeries ι R) - 1) =
      if b.support = {f} then algebraMap ℚ R (1 / ((b f).factorial : ℚ)) else 0 := by
  by_cases hb0 : b = 0
  · subst hb0
    rw [map_sub, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.constantCoeff_formalExp (MvPowerSeries.constantCoeff_X f),
      MvPowerSeries.constantCoeff_one, sub_self, Finsupp.support_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.singleton_ne_empty f).symm]
  · rw [map_sub, MvPowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h hb0, sub_zero,
      MvPowerSeries.formalExp_def, PowerSeries.coeff_subst_single, PowerSeries.coeff_exp]
    have hiff : (b = Finsupp.single f (b f)) ↔ b.support = {f} :=
      ⟨fun h ↦ by
          rw [h, Finsupp.support_single f fun h0 ↦ hb0 (by rw [h, h0, Finsupp.single_zero])],
        fun h ↦ Finsupp.ext fun j ↦ by
          by_cases hj : j = f; · subst hj; simp
          · rw [Finsupp.notMem_support_iff.mp (by simp [h, hj]),
              Finsupp.single_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Ne.symm hj)]⟩
    by_cases hs : b.support = {f}
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hs) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hs h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (mt hiff.mp hs),
        ite_eq_right_iff.mpr fun h ↦ absurd h hs]

private theorem coeff_prod_formalExp_X_sub_one {R : Type*} [CommRing R] [Algebra ℚ R]
    [DecidableEq ι] (F : Finset ι) (a : ι →₀ ℕ) :
    MvPowerSeries.coeff a
        (∏ f ∈ F, (MvPowerSeries.formalExp (MvPowerSeries.X f : MvPowerSeries ι R) - 1)) =
      if a.support = F then
        algebraMap ℚ R (1 / (∏ i ∈ a.support, (a i).factorial : ℚ))
      else 0 := by
  induction F using Finset.induction generalizing a with
  | empty =>
    by_cases ha0 : a = 0; · subst ha0; simp
    · rw [Finset.prod_empty, MvPowerSeries.coeff_one,
        ite_eq_right_iff.mpr fun h ↦ absurd h ha0,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finsupp.support_eq_empty.not.mpr ha0)]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, MvPowerSeries.coeff_mul]
    by_cases ha : a.support = insert x s
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h]
      let b₀ : ι →₀ ℕ := Finsupp.single x (a x); let c₀ : ι →₀ ℕ := a - b₀
      have hax : a x ≠ 0 := Finsupp.mem_support_iff.mp (ha ▸ Finset.mem_insert_self x s)
      have hb₀_le : b₀ ≤ a := fun j ↦ by
        by_cases hj : j = x; · subst hj; simp [b₀]
        · simp [b₀, Ne.symm hj]
      have hb₀_supp : b₀.support = {x} := Finsupp.support_single x hax
      have hc₀_supp : c₀.support = s := by
        ext j; simp only [Finsupp.mem_support_iff, c₀, b₀, Finsupp.tsub_apply]
        by_cases hj : j = x; · subst hj; simp [hx]
        · rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Ne.symm hj),
            Nat.sub_zero, ← Finsupp.mem_support_iff, ha, Finset.mem_insert, or_iff_right hj]
      rw [Finset.sum_eq_single (b₀, c₀)]
      · rw [coeff_formalExp_X_sub_one, ih, ite_eq_left_iff.mpr fun h ↦ absurd hb₀_supp h,
          ite_eq_left_iff.mpr fun h ↦ absurd hc₀_supp h,
          show (b₀, c₀).1 x = a x by simp [b₀], show (b₀, c₀).2 = c₀ from rfl, hc₀_supp, ha,
          Finset.prod_insert hx, ← map_mul, one_div_mul_one_div]
        congr 2; congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjx : j ≠ x := fun h ↦ hx (h ▸ hj); simp [c₀, b₀, Ne.symm hjx]
      · intro p hp hpne; rw [Finset.mem_antidiagonal] at hp; rw [coeff_formalExp_X_sub_one, ih]
        split_ifs with hp1 hp2
        · exfalso; apply hpne
          have hp2x : p.2 x = 0 := Finsupp.notMem_support_iff.mp (hp2 ▸ hx)
          have hp1x : p.1 x = a x := by simpa [hp2x] using DFunLike.congr_fun hp x
          have hp1_eq : p.1 = b₀ := Finsupp.ext fun j ↦ by
            by_cases hj : j = x; · subst hj; simp [b₀, hp1x]
            · rw [Finsupp.notMem_support_iff.mp (by simp [hp1, hj])]; simp [b₀, Ne.symm hj]
          refine Prod.ext hp1_eq (Finsupp.ext fun j ↦ ?_)
          have h := DFunLike.congr_fun hp j; rw [hp1_eq] at h
          simp only [Finsupp.add_apply] at h; simp only [c₀, Finsupp.tsub_apply]; omega
        all_goals simp
      · exact fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le hb₀_le)) hnot
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]; refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp; rw [coeff_formalExp_X_sub_one, ih]
      split_ifs with hp1 hp2
      · exfalso; apply ha; rw [← hp, Finsupp.support_add_eq, hp1, hp2, Finset.singleton_union]
        rw [hp1, hp2, Finset.disjoint_singleton_left]; exact hx
      all_goals simp

/-- **Coarse exponential Hilbert series face-sum formula**:
`E(Γ; x) = ∑ F ∈ Γ.faceIdeal.ofSetLowerSet.facesFinset, ∏ f ∈ F, (formalExp (X f) - 1)`. -/
theorem coarseExpHilbertSeries_eq_sum_faces (R : Type*) [CommRing R] [Algebra ℚ R] [Fintype ι]
    (Γ : AbstractSimplicialComplex ι) :
    coarseExpHilbertSeries R Γ =
      ∑ F ∈ Γ.faceIdeal.ofSetLowerSet.facesFinset,
        ∏ f ∈ F, (MvPowerSeries.formalExp (MvPowerSeries.X f) - 1) := by
  classical
  ext a; rw [map_sum]; simp_rw [coeff_prod_formalExp_X_sub_one]
  by_cases ha : (a.support : Set ι) ∈ Γ.faceIdeal
  · rw [coeff_coarseExpHilbertSeries_of_mem R ha, Finset.sum_eq_single a.support]
    · simp
    · exact fun _ _ hFa ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hFa.symm
    · exact fun hnot ↦
        absurd (LowerSet.mem_facesFinset.mpr (LowerSet.mem_ofSetLowerSet.mpr ha)) hnot
  · rw [coeff_coarseExpHilbertSeries_of_notMem R ha]; symm
    refine Finset.sum_eq_zero fun F hF ↦ ite_eq_right_iff.mpr fun hsupp ↦ absurd ?_ ha
    rw [hsupp]; exact LowerSet.mem_ofSetLowerSet.mp (LowerSet.mem_facesFinset.mp hF)

/-- **Fine exponential Hilbert series face-sum formula**:
`E(Γ; t) = ∑ F ∈ Γ.faceIdeal.ofSetLowerSet.facesFinset, (PowerSeries.exp R - 1) ^ F.card`. -/
theorem fineExpHilbertSeries_eq_sum_faces (R : Type*) [CommRing R] [Algebra ℚ R] [Fintype ι]
    (Γ : AbstractSimplicialComplex ι) :
    fineExpHilbertSeries R Γ =
      ∑ F ∈ Γ.faceIdeal.ofSetLowerSet.facesFinset, (PowerSeries.exp R - 1) ^ F.card := by
  rw [fineExpHilbertSeries_def,
    ← MvPowerSeries.substAlgHom_apply (R := R) (hasSubst_const_X R (ι := ι)),
    coarseExpHilbertSeries_eq_sum_faces R Γ, map_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [map_prod, Finset.prod_eq_pow_card]; intro f _
  rw [map_sub, map_one, MvPowerSeries.coe_substAlgHom,
    MvPowerSeries.subst_formalExp (hasSubst_const_X R) (PowerSeries.HasSubst.X f),
    MvPowerSeries.subst_X (hasSubst_const_X R), MvPowerSeries.formalExp_def, PowerSeries.X_subst]

/-- Fine exponential Hilbert series written in terms of `faceDim F + 1`:
`E(Γ; t) = ∑ F ∈ Γ.faceIdeal.ofSetLowerSet.facesFinset, (exp R - 1) ^ (faceDim F + 1).toNat`. -/
theorem fineExpHilbertSeries_eq_sum_faceDim (R : Type*) [CommRing R] [Algebra ℚ R] [Fintype ι]
    (Γ : AbstractSimplicialComplex ι) :
    fineExpHilbertSeries R Γ = ∑ F ∈ Γ.faceIdeal.ofSetLowerSet.facesFinset,
      (PowerSeries.exp R - 1) ^ (faceDim F + 1).toNat := by
  rw [fineExpHilbertSeries_eq_sum_faces]
  exact Finset.sum_congr rfl fun F _ ↦ by rw [faceDim_add_one, Int.toNat_natCast]

/-- **Formal polynomial-in-`exp` expansion of the fine exponential Hilbert series** (Equation
`(3.1)`): `E(Γ; t) = ∑ k ∈ Finset.range (Γ.maxFaceCard + 1), E_k (PowerSeries.exp R) ^ k`. -/
theorem fineExpHilbertSeries_eq_sum_eCoeff (R : Type*) [CommRing R] [Algebra ℚ R] [Fintype ι]
    (Γ : AbstractSimplicialComplex ι) :
    fineExpHilbertSeries R Γ = ∑ k ∈ Finset.range (Γ.maxFaceCard + 1),
      algebraMap ℤ (PowerSeries R) (Γ.eCoeff k) * (PowerSeries.exp R) ^ k := by
  let ψ : Polynomial ℤ →+* PowerSeries R :=
    Polynomial.eval₂RingHom (algebraMap ℤ (PowerSeries R)) (PowerSeries.exp R)
  have hψX : ψ Polynomial.X = PowerSeries.exp R := Polynomial.eval₂_X _ _
  have hψC : ∀ z : ℤ, ψ (Polynomial.C z) = algebraMap ℤ (PowerSeries R) z :=
    fun z ↦ Polynomial.eval₂_C _ _
  have hlhs : ψ Γ.ePolynomial = fineExpHilbertSeries R Γ := by
    rw [fineExpHilbertSeries_eq_sum_faces, LowerSet.sum_facesFinset_eq_sum_range_of_card_le
        (fun F hF ↦ Γ.card_le_maxFaceCard hF) (fun i ↦ (PowerSeries.exp R - 1) ^ i),
      ePolynomial_def, LowerSet.ePolynomial_def, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, hψC, map_pow, map_sub, hψX, map_one, nsmul_eq_mul, map_natCast]
  rw [← hlhs, congrArg ψ Γ.ePolynomial_eq_sum_eCoeff, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, hψC, map_pow, hψX]

end FormalExpHilbertSeries

end Papers.arxiv_2211_03765
end
