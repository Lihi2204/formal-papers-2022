module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Kariane Calta and Lauren L. Rose, "Determinantal Conditions for Modules of Generalized Splines",
   arXiv:2208.13062 (v1), https://arxiv.org/abs/2208.13062 (DOI: 10.1142/s0219498824502360).
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2208_13062.Defs

import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-!
# Determinantal Conditions for Modules of Generalized Splines

Determinantal basis criteria for submodules of $R^n$ and generalized spline modules $R_{(G,A)}$,
Cramer's lemma for family matrices, GCD-domain divisibility lemmas, edge-label lcm divisibility,
and the main determinantal basis characterization for pairwise relatively prime edge labels over a
GCD domain, from Section 4 of Kariane Calta and Lauren L. Rose, *Determinantal Conditions for
Modules of Generalized Splines* (arXiv:2208.13062).

## Main declarations

* `Papers.arxiv_2208_13062.familyMatrix_eq_mul_toMatrix`,
  `Papers.arxiv_2208_13062.familyDet_eq_mul_toMatrix_det`,
  `Papers.arxiv_2208_13062.familyDet_dvd_of_isBasisFamily`: change-of-basis factorization of
  family matrices and divisibility of family determinants by any basis determinant.
* `Papers.arxiv_2208_13062.familyDet_ne_zero_of_linearIndependent`,
  `Papers.arxiv_2208_13062.familyDet_ne_zero_of_isBasisFamily`,
  `Papers.arxiv_2208_13062.isBasisFamily_iff_exists_unit_mul_familyDet`,
  `Papers.arxiv_2208_13062.isBasisFamily_iff_associated_familyDet`: determinantal characterization
  of bases of a free rank-$n$ submodule of $R^n$ over an integral domain.
* `Papers.arxiv_2208_13062.isBasisFamily_iff_exists_unit_mul_prod_leadingTerm`,
  `Papers.arxiv_2208_13062.isBasisFamily_splineModule_iff_exists_unit_mul_prod_leadingTerm`:
  specialization to submodules and spline modules admitting a flow-up class basis.
* `Papers.arxiv_2208_13062.smul_mem_span_of_familyDet_eq`,
  `Papers.arxiv_2208_13062.familyDet_smul_mem_span`,
  `Papers.arxiv_2208_13062.familyDet_smul_mem_span_self`: Cramer-type containment
  $Q R^n \subseteq \mathrm{span}(B)$.
* `Papers.arxiv_2208_13062.isBasisFamily_of_dvd_familyDet`,
  `Papers.arxiv_2208_13062.isBasisFamily_splineModule_of_dvd_familyDet`,
  `Papers.arxiv_2208_13062.isBasisFamily_splineModule_of_dvd_familyDet_of_ne_zero`: sufficient
  determinantal criterion for an $n$-element family to form a basis.
* `Papers.arxiv_2208_13062.associated_gcd_mul_right`,
  `Papers.arxiv_2208_13062.dvd_mul_iff_dvd_mul_gcd`,
  `Papers.arxiv_2208_13062.dvd_of_dvd_mul_left_of_isRelPrime`,
  `Papers.arxiv_2208_13062.pairwise_isRelPrime_pow`,
  `Papers.arxiv_2208_13062.isUnit_of_dvd_prod_erase`: GCD-domain divisibility and coprimality
  lemmas.
* `Papers.arxiv_2208_13062.edgeLabel_dvd_familyDet`,
  `Papers.arxiv_2208_13062.lcm_edgeLabel_dvd_familyDet`,
  `Papers.arxiv_2208_13062.exists_lcm_edgeLabel_dvd_familyDet`,
  `Papers.arxiv_2208_13062.associated_lcm_edgeLabelProd`,
  `Papers.arxiv_2208_13062.prod_edgeLabel_dvd_familyDet`: divisibility of every spline family
  determinant by each edge label, their least common multiple, and (when pairwise relatively prime)
  their product.
* `Papers.arxiv_2208_13062.isBasisFamily_splineModule_iff_exists_unit_mul_edgeLabelProd`,
  `Papers.arxiv_2208_13062.moduleFree_splineModule_of_exists_det_eq_unit_mul_edgeLabelProd`,
  `Papers.arxiv_2208_13062.moduleFree_splineModule_iff_exists_det_eq_unit_mul_edgeLabelProd`: main
  determinantal basis and freeness criteria over a GCD domain when edge labels are nonzero and
  pairwise relatively prime.

## Source correspondence

* Section 4 (Determinants, `main.tex`, lines 481–724):
  - Theorem 4.2: `familyDet_ne_zero_of_isBasisFamily`,
    `isBasisFamily_iff_exists_unit_mul_familyDet`, `isBasisFamily_iff_associated_familyDet`.
  - Corollary 4.3: `isBasisFamily_iff_exists_unit_mul_prod_leadingTerm`,
    `isBasisFamily_splineModule_iff_exists_unit_mul_prod_leadingTerm`.
  - Lemma 4.4: `smul_mem_span_of_familyDet_eq`, `familyDet_smul_mem_span`,
    `familyDet_smul_mem_span_self`.
  - Theorem 4.5: `isBasisFamily_of_dvd_familyDet`,
    `isBasisFamily_splineModule_of_dvd_familyDet`,
    `isBasisFamily_splineModule_of_dvd_familyDet_of_ne_zero`.
  - Lemma 4.8: `associated_gcd_mul_right`, `dvd_mul_iff_dvd_mul_gcd`.
  - Lemma 4.9: `dvd_of_dvd_mul_left_of_isRelPrime`.
  - Lemma 4.10 (powers of pairwise relatively prime elements): `pairwise_isRelPrime_pow`.
  - Theorem 4.11: `edgeLabel_dvd_familyDet`, `lcm_edgeLabel_dvd_familyDet`,
    `exists_lcm_edgeLabel_dvd_familyDet`, `associated_lcm_edgeLabelProd`,
    `prod_edgeLabel_dvd_familyDet`.
  - Proposition 4.12 (partial converse): `familyDet_dvd_of_isBasisFamily`.
  - Lemma 4.13: `isUnit_of_dvd_prod_erase`.
  - Theorem 4.14 (`\label{relprime}`; also stated in Section 1, line 341):
    `isBasisFamily_splineModule_iff_exists_unit_mul_edgeLabelProd`,
    `moduleFree_splineModule_of_exists_det_eq_unit_mul_edgeLabelProd`,
    `moduleFree_splineModule_iff_exists_det_eq_unit_mul_edgeLabelProd`.

## Formalization Notes

* In Theorem 4.2 (`main.tex`, lines 497–501) and Proposition 4.12 (lines 663–667), the column
  change-of-basis identity is written with left multiplication $C = A B$ instead of right
  multiplication $C = B A$ (with $A_{j,k}$ the coefficient of $B_j$ in $C_k$), and the proof of
  Theorem 4.2 refers to "a basis for $R^n$" where "a basis for $M$" is intended.
* In Theorem 4.5 (`main.tex`, line 565) and Theorem 4.14 (line 711), $Q \neq 0$ is used without
  explicitly assuming that all edge labels are nonzero; if any edge label vanishes, every spline
  family has determinant $0$ and $Q = 0$ fails to certify a basis. Our submodule statement
  `isBasisFamily_of_dvd_familyDet` states $Q \neq 0$ explicitly, and our spline statements
  `isBasisFamily_splineModule_of_dvd_familyDet` and
  `isBasisFamily_splineModule_iff_exists_unit_mul_edgeLabelProd` state `∀ e : G.edgeSet, A e ≠ 0`
  explicitly.
* In Lemma 4.8 (`main.tex`, line 620), the final equality omits the factor $x$ on the left-hand
  side, and the cancellation step $g x y \mid a x \implies g y \mid a$ requires $x \neq 0$ (the
  case $x = 0$ holds directly).
* In Theorem 4.14 (`main.tex`, line 711), the proof deduces $s \mid \hat{a}_i$ from
  $s \mid Q_{a_i}^{n-1}$ for all $i$ before applying Lemma 4.13; in our proof we instead apply
  `pairwise_isRelPrime_pow` to obtain pairwise relative primality of $a_i^{n-1}$ and then apply
  `isUnit_of_dvd_prod_erase` directly to $s \mid \prod_{e' \neq e} A(e')^{n-1}$. Also, the
  converse direction (line 712) is written for $\det(\mathcal{B}) = Q$ and extends directly to
  $\det(\mathcal{B}) = u Q$ for any unit $u$.
-/

@[expose] public section

namespace Papers.arxiv_2208_13062

/-! ### 1. Basis determinants, change of basis, and flow-up specializations -/

section BasisDeterminant

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Relative to a basis family $B : \mathrm{Fin}\,n \to M$ of a submodule $M \subseteq R^n$, the
family matrix of any $C : \mathrm{Fin}\,n \to M$ factors on the right by the change-of-basis
matrix `hB.toBasis.toMatrix C`. -/
theorem familyMatrix_eq_mul_toMatrix {M : Submodule R (Fin n → R)} {B : Fin n → M}
    (hB : Module.IsBasisFamily R B) (C : Fin n → M) :
    familyMatrix C = familyMatrix B * hB.toBasis.toMatrix C := by
  rw [familyMatrix_def, familyMatrix_def, ← ofFamily_mul]
  congr 1
  funext k
  have hk : ∑ j : Fin n, hB.toBasis.toMatrix C j k • B j = C k := by
    simpa [Module.Basis.toMatrix_apply, hB.toBasis_apply] using hB.toBasis.sum_repr (C k)
  simpa using (congrArg Subtype.val hk).symm

/-- Relative to a basis family $B : \mathrm{Fin}\,n \to M$ of a submodule $M \subseteq R^n$, the
family determinant of any $C : \mathrm{Fin}\,n \to M$ equals the product of $\det(B)$ and the
determinant of the change-of-basis matrix `hB.toBasis.toMatrix C`. -/
theorem familyDet_eq_mul_toMatrix_det {M : Submodule R (Fin n → R)} {B : Fin n → M}
    (hB : Module.IsBasisFamily R B) (C : Fin n → M) :
    familyDet C = familyDet B * (hB.toBasis.toMatrix C).det := by
  rw [familyDet_def, familyDet_def, familyMatrix_eq_mul_toMatrix hB C, Matrix.det_mul]

/-- If $B : \mathrm{Fin}\,n \to M$ is a basis family of a submodule $M \subseteq R^n$ over a
commutative ring $R$, then $\det(B)$ divides $\det(C)$ for every $C : \mathrm{Fin}\,n \to M$. -/
theorem familyDet_dvd_of_isBasisFamily {M : Submodule R (Fin n → R)} {B : Fin n → M}
    (hB : Module.IsBasisFamily R B) (C : Fin n → M) :
    familyDet B ∣ familyDet C :=
  ⟨(hB.toBasis.toMatrix C).det, familyDet_eq_mul_toMatrix_det hB C⟩

/-- Over an integral domain $R$, any linearly independent family $B : \mathrm{Fin}\,n \to M$ in a
submodule $M \subseteq R^n$ has nonzero family determinant. -/
theorem familyDet_ne_zero_of_linearIndependent [IsDomain R] {M : Submodule R (Fin n → R)}
    {B : Fin n → M} (hB : LinearIndependent R B) :
    familyDet B ≠ 0 := by
  intro hdet
  rw [familyDet_def, familyMatrix_def] at hdet
  obtain ⟨v, hv, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [ofFamily_mulVec] at hmul
  have hsum : ∑ j : Fin n, v j • B j = 0 := Subtype.ext (by simpa using hmul)
  exact hv (funext fun j ↦ Fintype.linearIndependent_iff.mp hB v hsum j)

/-- Over an integral domain $R$, any basis family $B : \mathrm{Fin}\,n \to M$ of a submodule
$M \subseteq R^n$ has nonzero family determinant. -/
theorem familyDet_ne_zero_of_isBasisFamily [IsDomain R] {M : Submodule R (Fin n → R)}
    {B : Fin n → M} (hB : Module.IsBasisFamily R B) :
    familyDet B ≠ 0 :=
  familyDet_ne_zero_of_linearIndependent hB.linearIndependent

/-- Over an integral domain $R$, given a basis family $B : \mathrm{Fin}\,n \to M$ of a submodule
$M \subseteq R^n$, another family $C : \mathrm{Fin}\,n \to M$ is a basis family if and only if
$\det(C) = u \det(B)$ for some unit $u \in R^\times$. -/
theorem isBasisFamily_iff_exists_unit_mul_familyDet [IsDomain R] {M : Submodule R (Fin n → R)}
    {B : Fin n → M} (hB : Module.IsBasisFamily R B) (C : Fin n → M) :
    Module.IsBasisFamily R C ↔
      ∃ u : Rˣ, familyDet C = (u : R) * familyDet B := by
  rw [hB.toBasis.isBasisFamily_iff_isUnit_toMatrix_det C]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rw [familyDet_eq_mul_toMatrix_det hB C, ← hu, mul_comm]
  · rintro ⟨u, hu⟩
    have hmul : (hB.toBasis.toMatrix C).det * familyDet B =
        (u : R) * familyDet B := by
      rw [mul_comm, ← familyDet_eq_mul_toMatrix_det hB C, hu]
    have hdet : (hB.toBasis.toMatrix C).det = (u : R) :=
      mul_right_cancel₀ (familyDet_ne_zero_of_isBasisFamily hB) hmul
    rw [hdet]
    exact u.isUnit

/-- Over an integral domain $R$, given a basis family $B : \mathrm{Fin}\,n \to M$ of a submodule
$M \subseteq R^n$, another family $C : \mathrm{Fin}\,n \to M$ is a basis family if and only if
$\det(C)$ and $\det(B)$ are associated in $R$. -/
theorem isBasisFamily_iff_associated_familyDet [IsDomain R] {M : Submodule R (Fin n → R)}
    {B : Fin n → M} (hB : Module.IsBasisFamily R B) (C : Fin n → M) :
    Module.IsBasisFamily R C ↔ Associated (familyDet C) (familyDet B) := by
  rw [isBasisFamily_iff_exists_unit_mul_familyDet hB C]
  constructor
  · rintro ⟨u, hu⟩
    exact Associated.symm ⟨u, by rw [mul_comm, hu]⟩
  · rintro ⟨u, hu⟩
    refine ⟨u⁻¹, ?_⟩
    calc
      familyDet C = (u⁻¹ : Rˣ) * (familyDet C * u) := by
        rw [mul_left_comm, Units.inv_mul, mul_one]
      _ = ((u⁻¹ : Rˣ) : R) * familyDet B := by rw [hu]

/-- Over an integral domain $R$, if $B : \mathrm{Fin}\,n \to M$ is a flow-up class basis of a
submodule $M \subseteq R^n$, then $C : \mathrm{Fin}\,n \to M$ is a basis family if and only if
$\det(C)$ is a unit multiple of the product of the leading terms $(B_i)_i$. -/
theorem isBasisFamily_iff_exists_unit_mul_prod_leadingTerm [IsDomain R]
    {M : Submodule R (Fin n → R)} {B : Fin n → M} (hB : IsFlowUpBasis M B) (C : Fin n → M) :
    Module.IsBasisFamily R C ↔
      ∃ u : Rˣ, familyDet C = (u : R) * ∏ i : Fin n, (B i : Fin n → R) i := by
  rw [isBasisFamily_iff_exists_unit_mul_familyDet hB.isBasisFamily C,
    familyDet_eq_prod_of_mem_flowUpClass hB.mem_flowUpClass]

/-- Over an integral domain $R$, if $B : \mathrm{Fin}\,n \to R_{(G,A)}$ is a flow-up class basis
of a generalized spline module, then $C : \mathrm{Fin}\,n \to R_{(G,A)}$ is a basis family if and
only if $\det(C)$ is a unit multiple of the product of the leading terms $(B_i)_i$. -/
theorem isBasisFamily_splineModule_iff_exists_unit_mul_prod_leadingTerm [IsDomain R]
    {G : SimpleGraph (Fin n)} {A : G.edgeSet → R}
    {B : Fin n → splineModule G A} (hB : IsFlowUpBasis (splineModule G A) B)
    (C : Fin n → splineModule G A) :
    Module.IsBasisFamily R C ↔
      ∃ u : Rˣ, familyDet C = (u : R) * ∏ i : Fin n, (B i : Fin n → R) i :=
  isBasisFamily_iff_exists_unit_mul_prod_leadingTerm hB C

end BasisDeterminant

/-! ### 2. Cramer's lemma and the general determinantal basis criterion -/

section CramerAndDetCriterion

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Over any commutative ring $R$, if $B : \mathrm{Fin}\,n \to R^n$ has family matrix determinant
$Q$, then $Q \cdot v \in \mathrm{span}_R(\mathrm{range}\,B)$ for every $v \in R^n$. -/
theorem smul_mem_span_of_familyDet_eq {B : Fin n → (Fin n → R)} {Q : R}
    (hQ : (ofFamily B).det = Q) (v : Fin n → R) :
    Q • v ∈ Submodule.span R (Set.range B) := by
  let x : Fin n → R := (Matrix.adjugate (ofFamily B)).mulVec v
  have hx : ∑ j : Fin n, x j • B j = Q • v := by
    rw [← ofFamily_mulVec, Matrix.mulVec_mulVec, Matrix.mul_adjugate, hQ,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [← hx]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Over any commutative ring $R$, for any family $B : \mathrm{Fin}\,n \to M$ in a submodule
$M \subseteq R^n$ and any $v \in R^n$, $\det(B) \cdot v$ lies in the $R$-span of the underlying
vectors of $B$ in $R^n$. -/
theorem familyDet_smul_mem_span {M : Submodule R (Fin n → R)} (B : Fin n → M) (v : Fin n → R) :
    familyDet B • v ∈ Submodule.span R (Set.range fun j ↦ (B j : Fin n → R)) :=
  smul_mem_span_of_familyDet_eq (by rw [familyDet_def, familyMatrix_def]) v

/-- Over any commutative ring $R$, for any family $B : \mathrm{Fin}\,n \to M$ in a submodule
$M \subseteq R^n$ and any $F \in M$, $\det(B) \cdot F \in \mathrm{span}_R(\mathrm{range}\,B)$
inside $M$. -/
theorem familyDet_smul_mem_span_self {M : Submodule R (Fin n → R)} (B : Fin n → M) (F : M) :
    familyDet B • F ∈ Submodule.span R (Set.range B) := by
  let x : Fin n → R := (Matrix.adjugate (familyMatrix B)).mulVec (F : Fin n → R)
  have hx : ∑ j : Fin n, x j • B j = familyDet B • F := by
    apply Subtype.ext
    have hmul :
        (ofFamily fun j ↦ (B j : Fin n → R)).mulVec x =
          familyDet B • (F : Fin n → R) := by
      rw [← familyMatrix_def, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
        ← familyDet_def, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [ofFamily_mulVec] at hmul
    simpa using hmul
  rw [← hx]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma familyMatrix_update {M : Submodule R (Fin n → R)} (B : Fin n → M) (i : Fin n)
    (F : M) :
    familyMatrix (Function.update B i F) =
      (familyMatrix B).updateCol i (F : Fin n → R) := by
  ext k j
  by_cases hji : j = i
  · subst hji
    simp [familyMatrix_apply]
  · simp [familyMatrix_apply, hji]

/-- Over an integral domain $R$, if a nonzero element $Q \in R$ divides $\det(C)$ for every family
$C : \mathrm{Fin}\,n \to M$ in a submodule $M \subseteq R^n$, then any family
$B : \mathrm{Fin}\,n \to M$ with $\det(B) = Q$ is an $R$-basis family of $M$. -/
theorem isBasisFamily_of_dvd_familyDet [IsDomain R] {M : Submodule R (Fin n → R)} {Q : R}
    (hQ : Q ≠ 0) (hdvd : ∀ C : Fin n → M, Q ∣ familyDet C)
    {B : Fin n → M} (hB : familyDet B = Q) :
    Module.IsBasisFamily R B := by
  rw [Module.isBasisFamily_iff]
  refine ⟨?_, ?_⟩
  · have hdet : (familyMatrix B).det ≠ 0 := by
      rw [← familyDet_def, hB]
      exact hQ
    have hcols : LinearIndependent R (familyMatrix B).col :=
      Matrix.linearIndependent_cols_of_det_ne_zero hdet
    have hcomp : M.subtype ∘ B = (familyMatrix B).col := by
      funext j k
      exact (familyMatrix_apply B k j).symm
    exact LinearIndependent.of_comp M.subtype (hcomp.symm ▸ hcols)
  · rw [Submodule.eq_top_iff']
    intro F
    have hQF : Q • F ∈ Submodule.span R (Set.range B) := by
      rw [← hB]
      exact familyDet_smul_mem_span_self B F
    obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hQF
    have hdiv : ∀ i : Fin n, Q ∣ s i := by
      intro i
      have hcol :
          (Q • (F : Fin n → R)) = fun k ↦ ∑ j : Fin n, s j • familyMatrix B k j := by
        funext k
        have hk := congrArg (fun x : M ↦ (x : Fin n → R) k) hs.symm
        simpa [familyMatrix_apply] using hk
      have h1 :
          ((familyMatrix B).updateCol i (Q • (F : Fin n → R))).det = s i * Q := by
        rw [hcol, Matrix.det_updateCol_sum, smul_eq_mul, ← familyDet_def, hB]
      have h2 :
          ((familyMatrix B).updateCol i (Q • (F : Fin n → R))).det =
            Q * familyDet (Function.update B i F) := by
        rw [Matrix.det_updateCol_smul, ← familyMatrix_update, ← familyDet_def]
      obtain ⟨r, hr⟩ := hdvd (Function.update B i F)
      refine ⟨r, ?_⟩
      have heq : s i * Q = (Q * r) * Q := by
        calc
          s i * Q = Q * familyDet (Function.update B i F) := h1.symm.trans h2
          _ = Q * (Q * r) := by rw [hr]
          _ = (Q * r) * Q := by ring
      exact mul_right_cancel₀ hQ heq
    choose r hr using hdiv
    have hF : ∑ i : Fin n, r i • B i = F := by
      have hmul : Q • ∑ i : Fin n, r i • B i = Q • F := by
        rw [Finset.smul_sum, ← hs]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hr i, mul_smul]
      apply Subtype.ext
      funext k
      have hk := congrArg (fun x : M ↦ (x : Fin n → R) k) hmul
      simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at hk
      exact mul_left_cancel₀ hQ hk
    rw [← hF]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Over an integral domain $R$, if every edge label of $(G, A)$ is nonzero and $Q \in R$ divides
$\det(C)$ for every family $C : \mathrm{Fin}\,n \to R_{(G,A)}$, then any family
$B : \mathrm{Fin}\,n \to R_{(G,A)}$ with $\det(B) = Q$ is an $R$-basis family of $R_{(G,A)}$. -/
theorem isBasisFamily_splineModule_of_dvd_familyDet [IsDomain R]
    {G : SimpleGraph (Fin n)} {A : G.edgeSet → R} (hA : ∀ e : G.edgeSet, A e ≠ 0) {Q : R}
    (hdvd : ∀ C : Fin n → splineModule G A, Q ∣ familyDet C)
    {B : Fin n → splineModule G A} (hB : familyDet B = Q) :
    Module.IsBasisFamily R B := by
  let P : R := edgeLabelProd G A
  let C₀ : Fin n → splineModule G A := fun j ↦
    ⟨Pi.single j P, by
      rw [mem_splineModule_iff]
      intro u v huv
      have hdiv : A ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ∣ P :=
        edgeLabel_dvd_edgeLabelProd G A ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
      by_cases hu : u = j <;> by_cases hv : v = j
      · simp [hu, hv]
      · simpa [hu, hv] using hdiv
      · simpa [hu, hv] using hdiv.neg_right
      · simp [hu, hv]⟩
  have hmat : familyMatrix C₀ = Matrix.diagonal (fun _ : Fin n ↦ P) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [familyMatrix_apply, C₀]
    · simp [familyMatrix_apply, C₀, hij]
  have hdetC₀ : familyDet C₀ = P ^ n := by
    rw [familyDet_def, hmat, Matrix.det_diagonal]
    simp
  have hQ : Q ≠ 0 := by
    intro h0
    have hP0 : P ^ n = 0 := zero_dvd_iff.mp (h0 ▸ hdetC₀ ▸ hdvd C₀)
    exact pow_ne_zero n (edgeLabelProd_ne_zero G A hA) hP0
  exact isBasisFamily_of_dvd_familyDet hQ hdvd hB

/-- Over an integral domain $R$, if a nonzero element $Q \in R$ divides $\det(C)$ for
every family $C : \mathrm{Fin}\,n \to R_{(G,A)}$, then any family
$B : \mathrm{Fin}\,n \to R_{(G,A)}$ with $\det(B) = Q$ is an $R$-basis family of
$R_{(G,A)}$. -/
theorem isBasisFamily_splineModule_of_dvd_familyDet_of_ne_zero [IsDomain R]
    {G : SimpleGraph (Fin n)} {A : G.edgeSet → R} {Q : R} (hQ : Q ≠ 0)
    (hdvd : ∀ C : Fin n → splineModule G A, Q ∣ familyDet C)
    {B : Fin n → splineModule G A} (hB : familyDet B = Q) :
    Module.IsBasisFamily R B :=
  isBasisFamily_of_dvd_familyDet hQ hdvd hB

end CramerAndDetCriterion

/-! ### 3. GCD-domain divisibility and coprimality lemmas -/

section GCDLemmas

/-- In a `GCDMonoid`, $\gcd(a x, b x)$ is associated to $x \gcd(a, b)$. -/
theorem associated_gcd_mul_right {R : Type*} [CommMonoidWithZero R] [GCDMonoid R] (a b x : R) :
    Associated (GCDMonoid.gcd (a * x) (b * x)) (x * GCDMonoid.gcd a b) := by
  simpa only [mul_comm] using gcd_mul_right' x a b

variable {R : Type*} [CommMonoidWithZero R] [IsGCDMonoid R]

/-- Data-free scaling property of greatest common divisors in an `IsGCDMonoid`: if $g$ is a gcd of
$a$ and $b$, then $x g$ is a gcd of $a x$ and $b x$. -/
theorem dvd_mul_iff_dvd_mul_gcd {a b g : R} (hg : ∀ d : R, d ∣ a ∧ d ∣ b ↔ d ∣ g) (x d : R) :
    d ∣ a * x ∧ d ∣ b * x ↔ d ∣ x * g := by
  rcases ‹IsGCDMonoid R› with ⟨_⟩
  have hg_assoc : Associated (GCDMonoid.gcd a b) g :=
    associated_of_dvd_dvd
      ((hg (GCDMonoid.gcd a b)).mp ⟨GCDMonoid.gcd_dvd_left a b, GCDMonoid.gcd_dvd_right a b⟩)
      (GCDMonoid.dvd_gcd ((hg g).mpr dvd_rfl).1 ((hg g).mpr dvd_rfl).2)
  have hx_assoc : Associated (GCDMonoid.gcd (a * x) (b * x)) (x * g) :=
    (associated_gcd_mul_right a b x).trans (Associated.mul_left x hg_assoc)
  rw [← dvd_gcd_iff]
  exact hx_assoc.dvd_iff_dvd_right

/-- Euclid's lemma in an `IsGCDMonoid`: if $a \mid b c$ and $a, b$ are relatively prime, then
$a \mid c$. -/
theorem dvd_of_dvd_mul_left_of_isRelPrime {a b c : R} (habc : a ∣ b * c) (hab : IsRelPrime a b) :
    a ∣ c :=
  hab.dvd_of_dvd_mul_left habc

/-- In an `IsGCDMonoid`, the $m$-th powers of pairwise relatively prime elements are pairwise
relatively prime for any $m \in \mathbb{N}$. -/
theorem pairwise_isRelPrime_pow {ι : Type*} {a : ι → R}
    (hcop : Pairwise fun i j : ι ↦ IsRelPrime (a i) (a j)) (m : ℕ) :
    Pairwise fun i j : ι ↦ IsRelPrime (a i ^ m) (a j ^ m) :=
  fun _ _ hij ↦ (hcop hij).pow

private lemma isUnit_of_dvd_prod_erase_finset {ι : Type*} [DecidableEq ι] {a : ι → R}
    {S : Finset ι} (hS : S.Nonempty) (hcop : (S : Set ι).Pairwise fun i j ↦ IsRelPrime (a i) (a j))
    {s : R} (hs : ∀ i ∈ S, s ∣ ∏ j ∈ S.erase i, a j) :
    IsUnit s := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert x T hx ih =>
    by_cases hT : T.Nonempty
    · have hsT : s ∣ ∏ j ∈ T, a j := by
        simpa [Finset.erase_insert hx] using hs x (Finset.mem_insert_self x T)
      have haxT : IsRelPrime (a x) (∏ j ∈ T, a j) := by
        refine IsRelPrime.prod_right fun j hj ↦ ?_
        have hxj : x ≠ j := fun h ↦ hx (h ▸ hj)
        exact hcop (Finset.mem_insert_self x T) (Finset.mem_insert_of_mem hj) hxj
      have hsax : IsRelPrime s (a x) := (haxT.of_dvd_right hsT).symm
      refine ih hT (hcop.mono (by simp)) fun i hi ↦ ?_
      have hxi : x ≠ i := fun h ↦ hx (h ▸ hi)
      have hsi : s ∣ a x * ∏ j ∈ T.erase i, a j := by
        have hmem : i ∈ insert x T := Finset.mem_insert_of_mem hi
        have herase : (insert x T).erase i = insert x (T.erase i) :=
          Finset.erase_insert_of_ne hxi
        have hxerase : x ∉ T.erase i := fun h ↦ hx (Finset.mem_of_mem_erase h)
        have hprod := hs i hmem
        rwa [herase, Finset.prod_insert hxerase] at hprod
      exact hsax.dvd_of_dvd_mul_left hsi
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      have hs1 : s ∣ 1 := by
        simpa using hs x (Finset.mem_singleton_self x)
      exact isUnit_of_dvd_one hs1

/-- In an `IsGCDMonoid`, if $a : \iota \to R$ is a nonempty finite family of pairwise relatively
prime elements and $s \in R$ divides $\prod_{j \ne i} a_j$ for every $i \in \iota$, then $s$ is a
unit. -/
theorem isUnit_of_dvd_prod_erase {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] {a : ι → R}
    (hcop : Pairwise fun i j : ι ↦ IsRelPrime (a i) (a j)) {s : R}
    (hs : ∀ i : ι, s ∣ ∏ j ∈ Finset.univ.erase i, a j) :
    IsUnit s :=
  isUnit_of_dvd_prod_erase_finset Finset.univ_nonempty (hcop.set_pairwise _) fun i _ ↦ hs i

end GCDLemmas

/-! ### 4. Edge-label divisibility and the relatively prime basis criterion -/

section EdgeLabelDivisibility

/-- Over any commutative ring $R$, every edge label $A(e)$ of $(G, A)$ divides $\det(C)$ for every
family $C : \mathrm{Fin}\,n \to R_{(G,A)}$ of generalized splines. -/
theorem edgeLabel_dvd_familyDet {R : Type*} [CommRing R] {n : ℕ} {G : SimpleGraph (Fin n)}
    {A : G.edgeSet → R} (C : Fin n → splineModule G A) (e : G.edgeSet) :
    A e ∣ familyDet C := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeSet.mp hs
    have hne : u ≠ v := G.ne_of_adj huv
    have hdiv : ∀ j : Fin n, A ⟨s(u, v), hs⟩ ∣ (C j : Fin n → R) u - (C j : Fin n → R) v :=
      fun j ↦ (mem_splineModule_iff.mp (C j).2) u v huv
    choose q hq using hdiv
    let M : Matrix (Fin n) (Fin n) R := familyMatrix C
    have hrow : M u + (-1 : R) • M v = A ⟨s(u, v), hs⟩ • q := by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul, ← sub_eq_add_neg,
        M, familyMatrix_apply]
      exact hq j
    refine ⟨(M.updateRow u q).det, ?_⟩
    rw [familyDet_def, ← Matrix.det_updateRow_add_smul_self M hne (-1), hrow,
      Matrix.det_updateRow_smul]

/-- In a `NormalizedGCDMonoid` commutative ring $R$, the least common multiple of all edge labels
of $(G, A)$ divides $\det(C)$ for every family $C : \mathrm{Fin}\,n \to R_{(G,A)}$ of generalized
splines. -/
theorem lcm_edgeLabel_dvd_familyDet {R : Type*} [CommRing R] [NormalizedGCDMonoid R] {n : ℕ}
    {G : SimpleGraph (Fin n)} {A : G.edgeSet → R} [Fintype G.edgeSet]
    (C : Fin n → splineModule G A) :
    Finset.univ.lcm A ∣ familyDet C :=
  Finset.lcm_dvd fun e _ ↦ edgeLabel_dvd_familyDet C e

/-- Data-free GCD-monoid formulation of edge-label lcm divisibility: in any commutative ring $R$
with `IsGCDMonoid R`, there exists a least common multiple $Q$ of the edge labels of $(G, A)$ that
divides $\det(C)$ for every family $C : \mathrm{Fin}\,n \to R_{(G,A)}$. -/
theorem exists_lcm_edgeLabel_dvd_familyDet {R : Type*} [CommRing R] [IsGCDMonoid R] {n : ℕ}
    (G : SimpleGraph (Fin n)) (A : G.edgeSet → R) :
    ∃ Q : R,
      (∀ e : G.edgeSet, A e ∣ Q) ∧
      (∀ d : R, (∀ e : G.edgeSet, A e ∣ d) → Q ∣ d) ∧
      ∀ C : Fin n → splineModule G A, Q ∣ familyDet C := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rcases (inferInstance : Nonempty (NormalizedGCDMonoid R)) with ⟨_⟩
  refine ⟨Finset.univ.lcm A, fun e ↦ Finset.dvd_lcm (Finset.mem_univ e),
    fun d hd ↦ Finset.lcm_dvd fun e _ ↦ hd e, fun C ↦ lcm_edgeLabel_dvd_familyDet C⟩

/-- In a `NormalizedGCDMonoid`, when the edge labels of $(G, A)$ are pairwise relatively prime,
their least common multiple is associated to `edgeLabelProd`. -/
theorem associated_lcm_edgeLabelProd {R V : Type*} [CommMonoidWithZero R] [NormalizedGCDMonoid R]
    (G : SimpleGraph V) (A : G.edgeSet → R) [Fintype G.edgeSet]
    (hcop : Pairwise fun e₁ e₂ : G.edgeSet ↦ IsRelPrime (A e₁) (A e₂)) :
    Associated (Finset.univ.lcm A) (edgeLabelProd G A) := by
  rw [edgeLabelProd_eq_prod_of_fintype G A]
  exact Finset.associated_lcm_prod (hcop.set_pairwise _)

/-- In a commutative ring $R$ with `IsGCDMonoid R`, if the edge labels of $(G, A)$ are pairwise
relatively prime, then their product `edgeLabelProd` divides $\det(C)$ for every family
$C : \mathrm{Fin}\,n \to R_{(G,A)}$ of generalized splines. -/
theorem prod_edgeLabel_dvd_familyDet {R : Type*} [CommRing R] [IsGCDMonoid R] {n : ℕ}
    {G : SimpleGraph (Fin n)} {A : G.edgeSet → R}
    (hcop : Pairwise fun e₁ e₂ : G.edgeSet ↦ IsRelPrime (A e₁) (A e₂))
    (C : Fin n → splineModule G A) :
    edgeLabelProd G A ∣ familyDet C := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [edgeLabelProd_eq_prod_of_fintype G A]
  exact Fintype.prod_dvd_of_isRelPrime hcop fun e ↦ edgeLabel_dvd_familyDet C e

end EdgeLabelDivisibility

section RelPrimeMainTheorem

variable {R : Type*} [CommRing R]

private lemma exists_det_eq_mul_erase_pow {n : ℕ} (G : SimpleGraph (Fin n)) (A : G.edgeSet → R)
    [Fintype G.edgeSet] [DecidableEq G.edgeSet] (e : G.edgeSet) :
    ∃ D : Fin n → splineModule G A,
      familyDet D =
        edgeLabelProd G A * (∏ e' ∈ Finset.univ.erase e, A e') ^ (n - 1) := by
  rcases e with ⟨es, hes⟩
  induction es using Sym2.ind with
  | _ u v =>
    let e₀ : G.edgeSet := ⟨s(u, v), hes⟩
    have huv : G.Adj u v := G.mem_edgeSet.mp hes
    have hne : u ≠ v := G.ne_of_adj huv
    let Q : R := edgeLabelProd G A
    let Qe : R := ∏ e' ∈ Finset.univ.erase e₀, A e'
    have hQe_dvd : ∀ e' : G.edgeSet, e' ≠ e₀ → A e' ∣ Qe :=
      fun e' he' ↦ Finset.dvd_prod_of_mem A (Finset.mem_erase.mpr ⟨he', Finset.mem_univ e'⟩)
    let raw : Fin n → (Fin n → R) := fun j w ↦
      if j = u then (if w = u ∨ w = v then Qe else 0)
      else if j = v then (if w = v then Q else 0)
      else (if w = j then Qe else 0)
    have hmem : ∀ j : Fin n, raw j ∈ splineModule G A := by
      intro j
      rw [mem_splineModule_iff]
      intro w₁ w₂ hw
      let e' : G.edgeSet := ⟨s(w₁, w₂), G.mem_edgeSet.mpr hw⟩
      by_cases hju : j = u
      · by_cases he' : e' = e₀
        · have hs : s(w₁, w₂) = s(u, v) := congrArg Subtype.val he'
          rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [raw, hju]
        · have hdiv : A ⟨s(w₁, w₂), G.mem_edgeSet.mpr hw⟩ ∣ Qe := hQe_dvd e' he'
          by_cases h1 : w₁ = u ∨ w₁ = v <;> by_cases h2 : w₂ = u ∨ w₂ = v
          · simp [raw, hju, h1, h2]
          · simpa [raw, hju, h1, h2] using hdiv
          · simpa [raw, hju, h1, h2] using hdiv.neg_right
          · simp [raw, hju, h1, h2]
      · by_cases hjv : j = v
        · have hdiv : A ⟨s(w₁, w₂), G.mem_edgeSet.mpr hw⟩ ∣ Q :=
            edgeLabel_dvd_edgeLabelProd G A e'
          by_cases h1 : w₁ = v <;> by_cases h2 : w₂ = v
          · simp [raw, hjv, h1, h2]
          · simpa [raw, hjv, hne.symm, h1, h2] using hdiv
          · simpa [raw, hjv, hne.symm, h1, h2] using hdiv.neg_right
          · simp [raw, hjv, hne.symm, h1, h2]
        · by_cases he' : e' = e₀
          · have hs : s(w₁, w₂) = s(u, v) := congrArg Subtype.val he'
            rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp [raw, hju, hjv, Ne.symm hju, Ne.symm hjv]
          · have hdiv : A ⟨s(w₁, w₂), G.mem_edgeSet.mpr hw⟩ ∣ Qe := hQe_dvd e' he'
            by_cases h1 : w₁ = j <;> by_cases h2 : w₂ = j
            · simp [raw, hju, hjv, h1, h2]
            · simpa [raw, hju, hjv, h1, h2] using hdiv
            · simpa [raw, hju, hjv, h1, h2] using hdiv.neg_right
            · simp [raw, hju, hjv, h1, h2]
    let D : Fin n → splineModule G A := fun j ↦ ⟨raw j, hmem j⟩
    refine ⟨D, ?_⟩
    let d : Fin n → R := fun x ↦ if x = v then Q else Qe
    have hmat : familyMatrix D = Matrix.transvection v u (1 : R) * Matrix.diagonal d := by
      ext i j
      rw [familyMatrix_apply]
      by_cases hiv : i = v
      · rw [hiv, Matrix.transvection_mul_apply_same, one_mul]
        by_cases hju : j = u
        · simp [D, raw, d, hju, hne, hne.symm]
        · by_cases hjv : j = v
          · simp [D, raw, d, hjv, hne, hne.symm]
          · simp [D, raw, d, hju, hjv, Ne.symm hjv, Ne.symm hju]
      · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hiv]
        by_cases hju : j = u
        · by_cases hiu : i = u
          · simp [D, raw, d, hju, hiu, hne]
          · simp [D, raw, d, hju, hiu, hiv]
        · by_cases hjv : j = v
          · simp [D, raw, d, hjv, hiv, hne.symm]
          · by_cases hij : i = j
            · simp [D, raw, d, hju, hjv, hij]
            · simp [D, raw, d, hju, hjv, hij]
    rw [familyDet_def, hmat, Matrix.det_mul,
      Matrix.det_transvection_of_ne v u hne.symm 1, one_mul, Matrix.det_diagonal]
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ v)]
    have hdv : d v = Q := by simp [d]
    have hprod_erase : ∏ x ∈ Finset.univ.erase v, d x = Qe ^ (n - 1) := by
      have hcongr : ∏ x ∈ Finset.univ.erase v, d x = ∏ _x ∈ Finset.univ.erase v, Qe := by
        refine Finset.prod_congr rfl fun x hx ↦ ?_
        simp [d, (Finset.mem_erase.mp hx).1]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_fin]
    rw [hdv, hprod_erase]

/-- Over a GCD domain $R$, if $(G, A)$ is an edge-labeled graph on $\mathrm{Fin}\,n$ whose edge
labels are nonzero and pairwise relatively prime, then a family $B : \mathrm{Fin}\,n \to R_{(G,A)}$
is an $R$-basis family of $R_{(G,A)}$ if and only if $\det(B) = u \prod_{e} A(e)$ for some unit
$u \in R^\times$. -/
theorem isBasisFamily_splineModule_iff_exists_unit_mul_edgeLabelProd [IsDomain R] [IsGCDMonoid R]
    {n : ℕ} {G : SimpleGraph (Fin n)} {A : G.edgeSet → R} (hA : ∀ e : G.edgeSet, A e ≠ 0)
    (hcop : Pairwise fun e₁ e₂ : G.edgeSet ↦ IsRelPrime (A e₁) (A e₂))
    (B : Fin n → splineModule G A) :
    Module.IsBasisFamily R B ↔
      ∃ u : Rˣ, familyDet B = (u : R) * edgeLabelProd G A := by
  constructor
  · intro hB
    obtain ⟨s, hs⟩ := prod_edgeLabel_dvd_familyDet hcop B
    have hs_unit : IsUnit s := by
      by_cases hemp : IsEmpty G.edgeSet
      · have hQ1 : edgeLabelProd G A = 1 := by
          rw [edgeLabelProd_def]
          exact finprod_of_isEmpty _
        let E : Fin n → splineModule G A := fun j ↦
          ⟨Pi.single j (1 : R), by
            rw [mem_splineModule_iff]
            intro u v huv
            exact hemp.elim ⟨s(u, v), G.mem_edgeSet.mpr huv⟩⟩
        have hmatE : familyMatrix E = 1 := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp [familyMatrix_apply, E]
          · simp [familyMatrix_apply, E, hij]
        have hdetE : familyDet E = 1 := by
          rw [familyDet_def, hmatE, Matrix.det_one]
        have hdvd1 : familyDet B ∣ 1 :=
          hdetE ▸ familyDet_dvd_of_isBasisFamily hB E
        rw [hs, hQ1, one_mul] at hdvd1
        exact isUnit_of_dvd_one hdvd1
      · classical
        have hne : Nonempty G.edgeSet := not_isEmpty_iff.mp hemp
        let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
        have hQne : edgeLabelProd G A ≠ 0 := edgeLabelProd_ne_zero G A hA
        have hs_dvd : ∀ e : G.edgeSet, s ∣ ∏ e' ∈ Finset.univ.erase e, A e' ^ (n - 1) := by
          intro e
          obtain ⟨D, hD⟩ := exists_det_eq_mul_erase_pow G A e
          have hBD : familyDet B ∣ familyDet D :=
            familyDet_dvd_of_isBasisFamily hB D
          rw [hs, hD, mul_dvd_mul_iff_left hQne, ← Finset.prod_pow] at hBD
          exact hBD
        exact isUnit_of_dvd_prod_erase (pairwise_isRelPrime_pow hcop (n - 1)) hs_dvd
    obtain ⟨u, rfl⟩ := hs_unit
    exact ⟨u, by rw [hs, mul_comm]⟩
  · rintro ⟨u, hu⟩
    have hQne : (u : R) * edgeLabelProd G A ≠ 0 :=
      mul_ne_zero u.ne_zero (edgeLabelProd_ne_zero G A hA)
    have hdvd : ∀ C : Fin n → splineModule G A,
        (u : R) * edgeLabelProd G A ∣ familyDet C :=
      fun C ↦ u.isUnit.mul_left_dvd.mpr (prod_edgeLabel_dvd_familyDet hcop C)
    exact isBasisFamily_of_dvd_familyDet hQne hdvd hu

/-- Over a GCD domain $R$, if $(G, A)$ has nonzero pairwise relatively prime edge labels and admits
a spline family $B : \mathrm{Fin}\,n \to R_{(G,A)}$ whose determinant is a unit multiple of
`edgeLabelProd`, then $R_{(G,A)}$ is a free $R$-module. -/
theorem moduleFree_splineModule_of_exists_det_eq_unit_mul_edgeLabelProd [IsDomain R]
    [IsGCDMonoid R] {n : ℕ} {G : SimpleGraph (Fin n)} {A : G.edgeSet → R}
    (hA : ∀ e : G.edgeSet, A e ≠ 0)
    (hcop : Pairwise fun e₁ e₂ : G.edgeSet ↦ IsRelPrime (A e₁) (A e₂))
    (hB : ∃ (B : Fin n → splineModule G A) (u : Rˣ),
      familyDet B = (u : R) * edgeLabelProd G A) :
    Module.Free R (splineModule G A) := by
  obtain ⟨B, u, hu⟩ := hB
  have hbasis : Module.IsBasisFamily R B :=
    (isBasisFamily_splineModule_iff_exists_unit_mul_edgeLabelProd hA hcop B).mpr ⟨u, hu⟩
  exact Module.Free.of_basis hbasis.toBasis

/-- Over a GCD domain $R$, if $(G, A)$ has nonzero pairwise relatively prime edge labels, then
$R_{(G,A)}$ is a free $R$-module if and only if there exists a spline family
$B : \mathrm{Fin}\,n \to R_{(G,A)}$ whose determinant is a unit multiple of `edgeLabelProd`. -/
theorem moduleFree_splineModule_iff_exists_det_eq_unit_mul_edgeLabelProd [IsDomain R]
    [IsGCDMonoid R] {n : ℕ} {G : SimpleGraph (Fin n)} {A : G.edgeSet → R}
    (hA : ∀ e : G.edgeSet, A e ≠ 0)
    (hcop : Pairwise fun e₁ e₂ : G.edgeSet ↦ IsRelPrime (A e₁) (A e₂)) :
    Module.Free R (splineModule G A) ↔
      ∃ (B : Fin n → splineModule G A) (u : Rˣ),
        familyDet B = (u : R) * edgeLabelProd G A := by
  constructor
  · intro hfree
    let ι := Module.Free.ChooseBasisIndex R (splineModule G A)
    let b := Module.Free.chooseBasis R (splineModule G A)
    have hrank_le : Cardinal.mk ι ≤ Module.rank R (Fin n → R) :=
      (b.linearIndependent.map' (splineModule G A).subtype
        (Submodule.ker_subtype _)).cardinal_le_rank
    rw [rank_fun', Fintype.card_fin] at hrank_le
    have hfin : Finite ι :=
      Cardinal.lt_aleph0_iff_finite.mp (hrank_le.trans_lt Cardinal.natCast_lt_aleph0)
    let _ : Fintype ι := Fintype.ofFinite ι
    rw [Cardinal.mk_fintype, Nat.cast_le] at hrank_le
    let P : R := edgeLabelProd G A
    have hP : P ≠ 0 := edgeLabelProd_ne_zero G A hA
    let v : Fin n → splineModule G A := fun j ↦
      ⟨Pi.single j P, by
        rw [mem_splineModule_iff]
        intro u w huw
        have hdiv : A ⟨s(u, w), G.mem_edgeSet.mpr huw⟩ ∣ P :=
          edgeLabel_dvd_edgeLabelProd G A ⟨s(u, w), G.mem_edgeSet.mpr huw⟩
        by_cases hu : u = j <;> by_cases hw : w = j
        · simp [hu, hw]
        · simpa [hu, hw] using hdiv
        · simpa [hu, hw] using hdiv.neg_right
        · simp [hu, hw]⟩
    have hv : LinearIndependent R v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hj := congrArg (fun x : splineModule G A ↦ (x : Fin n → R) j) hc
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, v] at hj
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne' hkj])
        (fun hjmem ↦ absurd (Finset.mem_univ j) hjmem), Pi.single_eq_same] at hj
      exact (mul_eq_zero.mp hj).resolve_right hP
    have hrank_ge := hv.cardinal_lift_le_rank
    rw [← b.mk_eq_rank'', Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_fin,
      Cardinal.lift_natCast, Cardinal.lift_natCast, Nat.cast_le] at hrank_ge
    have hcard : Fintype.card ι = n := le_antisymm hrank_le hrank_ge
    let e : Fin n ≃ ι := (finCongr hcard.symm).trans (Fintype.equivFin ι).symm
    exact ⟨b ∘ e,
      (isBasisFamily_splineModule_iff_exists_unit_mul_edgeLabelProd hA hcop (b ∘ e)).mp
        ((Module.isBasisFamily_comp_equiv_iff e b).mpr b.isBasisFamily)⟩
  · exact moduleFree_splineModule_of_exists_det_eq_unit_mul_edgeLabelProd hA hcop

end RelPrimeMainTheorem

end Papers.arxiv_2208_13062
