module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ying Zhao, "Skew constacyclic codes over a class of finite commutative semisimple rings",
arXiv:2205.08964 (v1, 2022), https://arxiv.org/abs/2205.08964.
Original paper copyright (c) 2022 Ying Zhao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2205_08964.RingAutomorphisms
public import Papers.arxiv_2205_08964.RingCodeDecomposition
public import Papers.arxiv_2205_08964.SkewConstacyclicDualOverField

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Characterization of Skew Constacyclic Codes over Product Rings

Formalization of Section 4 (`CodeoverR.tex`, lines 307–442) of Ying Zhao's *"Skew constacyclic
codes over a class of finite commutative semisimple rings"* (`arXiv:2205.08964v1`), covering
the skew polynomial quotient isomorphism over rings, Euclidean duals of skew constacyclic codes
over rings, and the complete structural and dual characterization for automorphisms in $G_1$
(Section 4.1, Special case one).

## Main declarations & source correspondence

* **Skew polynomial quotient isomorphism over rings (`CodeoverR.tex`, Definition 4.1 and
  Theorem 4.2, lines 309–334)**:
  `Papers.arxiv_2205_08964.natDegree_X_pow_sub_C_ring`,
  `Papers.arxiv_2205_08964.X_pow_sub_C_ring_ne_zero`,
  `Papers.arxiv_2205_08964.monic_X_pow_sub_C_ring`,
  `Papers.arxiv_2205_08964.isUnit_leadingCoeff_X_pow_sub_C_ring`,
  `Papers.arxiv_2205_08964.ringSkewPoly_existsUnique_div_mod`,
  `Papers.arxiv_2205_08964.sum_monomial_coeff_range_ring`,
  `Papers.arxiv_2205_08964.sum_monomial_coeff_fin_ring`,
  `Papers.arxiv_2205_08964.natDegree_sum_fin_lt_ring`,
  `Papers.arxiv_2205_08964.ringSkewQuotEquiv`,
  `Papers.arxiv_2205_08964.ringSkewQuotEquiv_apply`,
  `Papers.arxiv_2205_08964.ringSkewQuotEquiv_symm_mk`,
  `Papers.arxiv_2205_08964.ringSkewQuotEquiv_skewConstacyclicShift`,
  `Papers.arxiv_2205_08964.isSkewConstacyclicCode_iff_exists_submodule_ring`.
* **Euclidean duals over rings (`CodeoverR.tex`, Theorem 4.3 and Remark 4.1, lines 338–348)**:
  `Papers.arxiv_2205_08964.isSkewConstacyclicCode_euclideanDual_of_finite`,
  `Papers.arxiv_2205_08964.isSkewConstacyclicCode_euclideanDual_ring`.
* **Special case one: component decomposition for $\theta \in G_1$ (`CodeoverR.tex`, Section 4.1,
  Theorem 4.4, lines 353–388)**:
  `Papers.arxiv_2205_08964.ringIdemp_eq_single`,
  `Papers.arxiv_2205_08964.ringAut_ringIdemp_of_mem_G1`,
  `Papers.arxiv_2205_08964.ringAut_apply_of_mem_G1`,
  `Papers.arxiv_2205_08964.skewConstacyclicShift_apply_col_of_mem_G1`,
  `Papers.arxiv_2205_08964.isSkewConstacyclicCode_assembleCode_iff_of_mem_G1`,
  `Papers.arxiv_2205_08964.isSkewConstacyclicCode_iff_forall_componentCode_of_mem_G1`.
* **Skew polynomial generators, right divisibility, and cardinality (`CodeoverR.tex`, Section 4.1,
  Theorem 4.5, lines 394–423)**:
  `Papers.arxiv_2205_08964.embedSkewPolyComponent`,
  `Papers.arxiv_2205_08964.embedSkewPolyComponent_def`,
  `Papers.arxiv_2205_08964.coeff_embedSkewPolyComponent`,
  `Papers.arxiv_2205_08964.embedSkewPolyComponent_zero`,
  `Papers.arxiv_2205_08964.embedSkewPolyComponent_add`,
  `Papers.arxiv_2205_08964.embedSkewPolyComponent_neg`,
  `Papers.arxiv_2205_08964.embedSkewPolyComponent_sub`,
  `Papers.arxiv_2205_08964.embedSkewPolyComponent_smul`,
  `Papers.arxiv_2205_08964.embedSkewPolyComponentLinearMap`,
  `Papers.arxiv_2205_08964.embedSkewPolyComponentLinearMap_apply`,
  `Papers.arxiv_2205_08964.embedSkewPolyComponent_sum`,
  `Papers.arxiv_2205_08964.embedSkewPolyComponent_C`,
  `Papers.arxiv_2205_08964.embedSkewPolyComponent_one`,
  `Papers.arxiv_2205_08964.embedSkewPolyComponent_monomial`,
  `Papers.arxiv_2205_08964.embedSkewPolyComponent_mul_of_mem_G1`,
  `Papers.arxiv_2205_08964.embedSkewPolyComponent_mul_ne_of_mem_G1`,
  `Papers.arxiv_2205_08964.span_range_embedSkewPolyComponent_eq_span_sum`,
  `Papers.arxiv_2205_08964.skewCode_eq_span_range_genSkewPoly_of_mem_G1`,
  `Papers.arxiv_2205_08964.skewCode_eq_span_sum_genSkewPoly_of_mem_G1`,
  `Papers.arxiv_2205_08964.rightDvd_sum_genSkewPoly_of_mem_G1`,
  `Papers.arxiv_2205_08964.card_eq_prod_componentCode`,
  `Papers.arxiv_2205_08964.card_of_isSkewConstacyclicCode_of_mem_G1`.
* **Duals in Special case one and erratum (`CodeoverR.tex`, Section 4.1, Corollary 4.6,
  lines 430–436)**:
  `Papers.arxiv_2205_08964.isSkewConstacyclicCode_componentCode_euclideanDual_of_mem_G1`,
  `Papers.arxiv_2205_08964.card_euclideanDual_of_isSkewConstacyclicCode_of_mem_G1`,
  `Papers.arxiv_2205_08964.dual_of_isSkewConstacyclicCode_of_mem_G1`,
  `Papers.arxiv_2205_08964.erratum_case1_dual_lambda_counterexample`.

## Formalization Notes

* `CodeoverR.tex`, Section 4.1, Corollary 4.6, line 431 (`arXiv:2205.08964v1`) states that each
  component dual $C_j^\perp$ is a $\psi_j$-$\lambda_j$-cyclic code over $F_q$ rather than
  $\psi_j$-$\lambda_j^{-1}$-cyclic (whereas lines 433–434 write
  $\langle x^n - \lambda^{-1} \rangle$). An explicit counterexample over
  $\mathbb{F}_7 \times \mathbb{F}_7$ with $n = 2$, $\theta = \mathrm{id}$, and $\lambda = (2, 2)$
  is formalized in `erratum_case1_dual_lambda_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2205_08964

open Finset Matrix TauCeti TauCeti.OreExtension

/-! ### 1. Skew polynomial quotient isomorphism over rings -/

section RingQuotient

/-- Degree of `X ^ n - C lam` in `R[x; θ]` over a nontrivial ring `R` when `n ≠ 0`. -/
theorem natDegree_X_pow_sub_C_ring {R : Type*} [Ring R] [Nontrivial R] (θ : R ≃+* R)
    (n : ℕ) [NeZero n] (lam : R) :
    ((X : SkewPoly R θ) ^ n - OreExtension.C lam).natDegree = n := by
  refine le_antisymm ((natDegree_sub_le _ _).trans (max_le (natDegree_X_pow n).le (by simp)))
    (le_natDegree_of_ne_zero ?_)
  rw [coeff_sub, X_pow_eq_monomial, coeff_monomial, coeff_C]; simp [(NeZero.pos n).ne']

/-- `X ^ n - C lam` is nonzero in `R[x; θ]` over a nontrivial ring `R` when `n ≠ 0`. -/
theorem X_pow_sub_C_ring_ne_zero {R : Type*} [Ring R] [Nontrivial R] (θ : R ≃+* R)
    (n : ℕ) [NeZero n] (lam : R) :
    (X : SkewPoly R θ) ^ n - OreExtension.C lam ≠ 0 := by
  intro h; have hc := congrArg (fun p : SkewPoly R θ ↦ coeff p n) h
  rw [coeff_sub, X_pow_eq_monomial, coeff_monomial, coeff_C, coeff_zero] at hc
  simp [(NeZero.pos n).ne'] at hc

/-- `X ^ n - C lam` is monic in `R[x; θ]` over a nontrivial ring `R` when `n ≠ 0`. -/
theorem monic_X_pow_sub_C_ring {R : Type*} [Ring R] [Nontrivial R] (θ : R ≃+* R)
    (n : ℕ) [NeZero n] (lam : R) :
    ((X : SkewPoly R θ) ^ n - OreExtension.C lam).Monic := by
  rw [monic_iff, leadingCoeff_def, natDegree_X_pow_sub_C_ring, coeff_sub, X_pow_eq_monomial,
    coeff_monomial, coeff_C]
  simp [(NeZero.pos n).ne']

/-- The leading coefficient of `X ^ n - C lam` in `R[x; θ]` is a unit (`1`). -/
theorem isUnit_leadingCoeff_X_pow_sub_C_ring {R : Type*} [Ring R] [Nontrivial R]
    (θ : R ≃+* R) (n : ℕ) [NeZero n] (lam : R) :
    IsUnit ((X : SkewPoly R θ) ^ n - OreExtension.C lam).leadingCoeff := by
  rw [monic_iff.mp (monic_X_pow_sub_C_ring θ n lam)]; exact isUnit_one

/-- Right Euclidean division by a monic skew polynomial in `R[x; θ]` over a ring `R`. -/
theorem ringSkewPoly_existsUnique_div_mod {R : Type*} [Ring R] (θ : R ≃+* R)
    (f g : SkewPoly R θ) (hg : g.Monic) :
    ∃! qr : SkewPoly R θ × SkewPoly R θ,
      f = qr.1 * g + qr.2 ∧ (qr.2 = 0 ∨ qr.2.natDegree < g.natDegree) :=
  existsUnique_div_mod_of_isUnit_leadingCoeff hg.isUnit_leadingCoeff f

/-- Expansion of a skew polynomial of degree at most `d` over a ring `R` as a sum of monomials. -/
theorem sum_monomial_coeff_range_ring {R : Type*} [Ring R] (θ : R ≃+* R)
    {p : SkewPoly R θ} {d : ℕ} (hp : p = 0 ∨ p.natDegree ≤ d) :
    (∑ i ∈ Finset.range (d + 1), monomial i (p.coeff i)) = p := by
  ext m; rw [finsetSum_coeff]
  by_cases hm : m < d + 1
  · rw [Finset.sum_eq_single m
      (fun i _ him ↦ by rw [coeff_monomial]; split_ifs with h <;> [exact absurd h him; rfl])
      (fun hmem ↦ absurd (Finset.mem_range.mpr hm) hmem)]; simp
  · rw [Finset.sum_eq_zero fun i hi ↦ by
      rw [coeff_monomial]; have hi' := Finset.mem_range.mp hi; split_ifs with h <;> [omega; rfl]]
    rcases hp with rfl | hdeg
    · simp
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Expansion of a skew polynomial of degree strictly less than `n` over `Fin n`. -/
theorem sum_monomial_coeff_fin_ring {R : Type*} [Ring R] (θ : R ≃+* R) (n : ℕ)
    {p : SkewPoly R θ} (hp : p = 0 ∨ p.natDegree < n) :
    (∑ i : Fin n, monomial (σ := ringEquivToIntAlgHom θ) (δ := 0) (i : ℕ) (p.coeff i.1)) = p := by
  rcases n with _ | m
  · rcases hp with rfl | hlt <;> [simp; omega]
  · rw [Fin.sum_univ_eq_sum_range (fun i ↦ monomial (i : ℕ) (p.coeff i))]
    exact sum_monomial_coeff_range_ring θ (hp.imp_right fun h ↦ by omega)

/-- A finite sum of monomials of degree `< n` has natural degree `< n`. -/
theorem natDegree_sum_fin_lt_ring {R : Type*} [Ring R] (θ : R ≃+* R)
    (n : ℕ) [NeZero n] (v : Fin n → R) :
    (∑ i : Fin n, monomial (σ := ringEquivToIntAlgHom θ) (δ := 0) (i : ℕ) (v i)).natDegree <
      n := by
  refine lt_of_le_of_lt (natDegree_le_iff.mpr fun j hj ↦ ?_)
    (Nat.sub_lt (NeZero.pos n) Nat.one_pos)
  rw [finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [coeff_monomial]; split_ifs with h <;> [omega; rfl]

/-- The `R`-linear isomorphism `Φ : R^n ≃ₗ[R] R[x; θ] / ⟨x^n - λ⟩` over a nontrivial commutative
ring `R`, defined via right Euclidean remainder `modByUnit`. -/
noncomputable def ringSkewQuotEquiv (R : Type*) [CommRing R] [Nontrivial R] (θ : R ≃+* R)
    (n : ℕ) [NeZero n] (lam : R) : (Fin n → R) ≃ₗ[R] SkewQuot R θ n lam :=
  let q : SkewPoly R θ := (X : SkewPoly R θ) ^ n - OreExtension.C lam
  let hq_unit : IsUnit q.leadingCoeff := isUnit_leadingCoeff_X_pow_sub_C_ring θ n lam
  have hmod_congr : ∀ p₁ p₂ : SkewPoly R θ,
      p₁ - p₂ ∈ Ideal.span ({q} : Set (SkewPoly R θ)) →
      modByUnit p₁ hq_unit = modByUnit p₂ hq_unit := by
    intro p₁ p₂ hmem; obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hmem
    have hp₁ : p₁ = (divByUnit p₂ hq_unit + s) * q + modByUnit p₂ hq_unit := by
      rw [add_mul, add_assoc, add_comm (s * q), ← add_assoc,
        divByUnit_mul_add_modByUnit p₂ hq_unit, hs, add_sub_cancel]
    exact (eq_divByUnit_and_modByUnit_of_eq hq_unit hp₁
      (modByUnit_eq_zero_or_natDegree_lt p₂ hq_unit)).2.symm
  { toFun := fun v ↦ Submodule.Quotient.mk (∑ i : Fin n, monomial (i : ℕ) (v i))
    invFun := fun x ↦ Quotient.liftOn' x
      (fun p : SkewPoly R θ ↦ fun i : Fin n ↦ (modByUnit p hq_unit).coeff (i : ℕ))
      (fun p₁ p₂ hrel ↦ funext fun i ↦ congrArg (fun p : SkewPoly R θ ↦ p.coeff (i : ℕ))
        (hmod_congr p₁ p₂ ((Submodule.quotientRel_def _).mp hrel)))
    map_add' := fun u v ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]; rfl
    map_smul' := fun a v ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [← Submodule.Quotient.mk_smul, Finset.smul_sum]
      exact congrArg Submodule.Quotient.mk
        (Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_C_mul, C_mul_monomial])
    left_inv := fun v ↦ by
      dsimp only; let f : SkewPoly R θ := ∑ i : Fin n, monomial (i : ℕ) (v i)
      have hf_deg : f.natDegree < q.natDegree := by
        rw [natDegree_X_pow_sub_C_ring]; exact natDegree_sum_fin_lt_ring θ n v
      have hmod_f : modByUnit f hq_unit = f :=
        (eq_divByUnit_and_modByUnit_of_eq hq_unit
          (by simp [f] : f = (0 : SkewPoly R θ) * q + f) (Or.inr hf_deg)).2.symm
      ext i; change (modByUnit f hq_unit).coeff (i : ℕ) = v i
      rw [hmod_f, finsetSum_coeff, Finset.sum_eq_single i
        (fun j _ hji ↦ by
          rw [coeff_monomial]; split_ifs with h <;> [exact absurd (Fin.ext h) hji; rfl])
        (fun hmem ↦ absurd (Finset.mem_univ i) hmem)]; simp
    right_inv := fun x ↦ by
      obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      have hrem_lt : modByUnit p hq_unit = 0 ∨ (modByUnit p hq_unit).natDegree < n := by
        simpa [q, natDegree_X_pow_sub_C_ring] using modByUnit_eq_zero_or_natDegree_lt p hq_unit
      change Submodule.Quotient.mk
        (∑ i : Fin n, monomial (i : ℕ) ((modByUnit p hq_unit).coeff (i : ℕ))) =
        Submodule.Quotient.mk p
      rw [sum_monomial_coeff_fin_ring θ n hrem_lt, Submodule.Quotient.eq,
        show modByUnit p hq_unit - p = -(divByUnit p hq_unit * q) from
          eq_neg_of_add_eq_zero_left (by
            rw [sub_add_eq_add_sub, add_comm, divByUnit_mul_add_modByUnit p hq_unit, sub_self])]
      exact (Ideal.span ({q} : Set (SkewPoly R θ))).neg_mem
        (Ideal.mem_span_singleton'.mpr ⟨divByUnit p hq_unit, rfl⟩) }

/-- Explicit quotient-representative evaluation of `ringSkewQuotEquiv`. -/
@[simp, grind =]
theorem ringSkewQuotEquiv_apply (R : Type*) [CommRing R] [Nontrivial R] (θ : R ≃+* R)
    (n : ℕ) [NeZero n] (lam : R) (v : Fin n → R) :
    ringSkewQuotEquiv R θ n lam v =
      Submodule.Quotient.mk (∑ i : Fin n, monomial (i : ℕ) (v i)) :=
  rfl

/-- Explicit inverse evaluation of `ringSkewQuotEquiv` on a quotient coset via `modByUnit`. -/
@[simp]
theorem ringSkewQuotEquiv_symm_mk (R : Type*) [CommRing R] [Nontrivial R] (θ : R ≃+* R)
    (n : ℕ) [NeZero n] (lam : R) (p : SkewPoly R θ) (i : Fin n) :
    (ringSkewQuotEquiv R θ n lam).symm (Submodule.Quotient.mk p) i =
      (modByUnit p (isUnit_leadingCoeff_X_pow_sub_C_ring θ n lam)).coeff (i : ℕ) :=
  rfl

/-- Applying `skewConstacyclicShift` corresponds under `ringSkewQuotEquiv` to left multiplication
by `X` in `R[x; θ] / ⟨x^n - λ⟩`. -/
theorem ringSkewQuotEquiv_skewConstacyclicShift (R : Type*) [CommRing R] [Nontrivial R]
    (θ : R ≃+* R) (n : ℕ) [NeZero n] (lam : R) (v : Fin n → R) :
    ringSkewQuotEquiv R θ n lam (skewConstacyclicShift R n θ lam v) =
      (X : SkewPoly R θ) • ringSkewQuotEquiv R θ n lam v := by
  rcases n with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · rw [ringSkewQuotEquiv_apply, ringSkewQuotEquiv_apply, ← Submodule.Quotient.mk_smul,
      smul_eq_mul, Finset.mul_sum, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [skewConstacyclicShift_apply, Fin.val_zero, ↓reduceIte, cyclicShiftPerm_symm_zero,
      RingEquiv.coe_toRingHom, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      cyclicShiftPerm_symm_succ, Fin.val_castSucc, X_mul_monomial, SigmaDerivation.coe_zero,
      Pi.zero_apply, map_zero, add_zero, ringEquivToIntAlgHom_apply, Fin.val_last]
    rw [Submodule.Quotient.eq]
    have hdiff :
        (monomial (σ := ringEquivToIntAlgHom θ) (δ := 0) 0 (lam * θ (v (Fin.last m))) +
          ∑ x : Fin m, monomial ((x : ℕ) + 1) (θ (v x.castSucc))) -
        ((∑ x : Fin m, monomial ((x : ℕ) + 1) (θ (v x.castSucc))) +
          monomial (m + 1) (θ (v (Fin.last m)))) =
        -(OreExtension.C (θ (v (Fin.last m))) *
          ((X : SkewPoly R θ) ^ (m + 1) - OreExtension.C lam)) := by
      rw [mul_sub, C_mul_X_pow_eq_monomial, ← C_mul, ← monomial_zero_left, mul_comm _ lam]; abel
    rw [hdiff]
    exact (Ideal.span ({(X : SkewPoly R θ) ^ (m + 1) - OreExtension.C lam} :
      Set (SkewPoly R θ))).neg_mem
      (Ideal.mem_span_singleton'.mpr ⟨OreExtension.C (θ (v (Fin.last m))), rfl⟩)

/-- A linear code `C` of length `n` over a nontrivial commutative ring `R` is `θ`-`λ`-cyclic if
and only if its image `Φ(C)` in `R[x; θ] / ⟨x^n - λ⟩` is a left `R[x; θ]`-submodule. -/
theorem isSkewConstacyclicCode_iff_exists_submodule_ring {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} [NeZero n] (θ : R ≃+* R) (lam : Rˣ) (C : LinearCode R (Fin n)) :
    IsSkewConstacyclicCode θ lam C ↔
      ∃ M : Submodule (SkewPoly R θ) (SkewQuot R θ n (lam : R)),
        M.restrictScalars R = C.map (ringSkewQuotEquiv R θ n (lam : R)).toLinearMap := by
  let φ := ringSkewQuotEquiv R θ n (lam : R)
  constructor
  · intro hC
    have hsmul : ∀ p : SkewPoly R θ, ∀ x ∈ C.map φ.toLinearMap, p • x ∈ C.map φ.toLinearMap := by
      intro p; induction p using induction_on_mul with
      | C a =>
        rintro _ ⟨v, hv, rfl⟩; change OreExtension.C a • φ v ∈ C.map φ.toLinearMap
        rw [ringSkewQuotEquiv_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul,
          ← smul_eq_C_mul, Submodule.Quotient.mk_smul, ← ringSkewQuotEquiv_apply, ← map_smul]
        exact ⟨a • v, C.smul_mem a hv, rfl⟩
      | X =>
        rintro _ ⟨v, hv, rfl⟩; change (X : SkewPoly R θ) • φ v ∈ C.map φ.toLinearMap
        rw [← ringSkewQuotEquiv_skewConstacyclicShift]
        exact ⟨skewConstacyclicShift R n θ (lam : R) v, hC v hv, rfl⟩
      | add p q ihp ihq =>
        intro x hx; rw [add_smul]; exact (C.map φ.toLinearMap).add_mem (ihp x hx) (ihq x hx)
      | mul p q ihp ihq =>
        intro x hx; rw [mul_smul]; exact ihp (q • x) (ihq x hx)
    exact ⟨{
      carrier := C.map φ.toLinearMap
      zero_mem' := (C.map _).zero_mem
      add_mem' := (C.map _).add_mem
      smul_mem' := hsmul
    }, rfl⟩
  · rintro ⟨M, hM⟩ v hv
    have hvM : φ v ∈ M := by change φ v ∈ M.restrictScalars R; rw [hM]; exact ⟨v, hv, rfl⟩
    have hXv : (X : SkewPoly R θ) • φ v ∈ C.map φ.toLinearMap := by
      rw [← hM]; exact M.smul_mem X hvM
    rw [← ringSkewQuotEquiv_skewConstacyclicShift] at hXv
    obtain ⟨w, hw, hweq⟩ := hXv; exact φ.injective hweq ▸ hw

end RingQuotient

/-! ### 2. Euclidean duals of skew constacyclic codes over rings -/

section RingDual

private theorem isSkewConstacyclicCode_euclideanDual_of_surj {R : Type*} [CommRing R] {n : ℕ}
    {θ : R ≃+* R} {lam : Rˣ} {C : LinearCode R (Fin n)}
    (hC : IsSkewConstacyclicCode θ lam C)
    (hsurj : Function.Surjective
      (fun x : C ↦ (⟨skewConstacyclicShift R n θ (lam : R) x.1, hC x.1 x.2⟩ : C))) :
    IsSkewConstacyclicCode θ lam⁻¹ (Submodule.euclideanDual C) := by
  intro z hz; rw [Submodule.mem_euclideanDual] at hz ⊢; intro y hy
  obtain ⟨⟨c, hc⟩, hcy⟩ := hsurj ⟨y, hy⟩
  have hy_eq : skewConstacyclicShift R n θ (lam : R) c = y := congrArg Subtype.val hcy
  rcases n with _ | m
  · simp [dotProduct]
  · rw [← hy_eq, dotProduct, Fin.sum_univ_succ]
    simp only [skewConstacyclicShift_apply, Fin.val_zero, ↓reduceIte, cyclicShiftPerm_symm_zero,
      RingEquiv.coe_toRingHom, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      cyclicShiftPerm_symm_succ]
    have h0 :
        ((lam : R) * θ (c (Fin.last m))) * (((lam⁻¹ : Rˣ) : R) * θ (z (Fin.last m))) =
          θ (c (Fin.last m) * z (Fin.last m)) := by
      rw [map_mul]
      calc ((lam : R) * θ (c (Fin.last m))) * (((lam⁻¹ : Rˣ) : R) * θ (z (Fin.last m)))
          = ((lam : R) * ((lam⁻¹ : Rˣ) : R)) * (θ (c (Fin.last m)) * θ (z (Fin.last m))) := by ring
        _ = θ (c (Fin.last m)) * θ (z (Fin.last m)) := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    have hrest :
        (∑ x : Fin m, θ (c x.castSucc) * θ (z x.castSucc)) =
          θ (∑ x : Fin m, c x.castSucc * z x.castSucc) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun x _ ↦ (map_mul θ _ _).symm
    rw [h0, hrest, ← map_add, add_comm]
    have hdot : (∑ x : Fin m, c x.castSucc * z x.castSucc) + c (Fin.last m) * z (Fin.last m) =
        c ⬝ᵥ z := by rw [dotProduct, Fin.sum_univ_castSucc]
    rw [hdot, hz c hc, map_zero]

/-- The Euclidean dual of a `θ`-`λ`-cyclic code over any finite commutative ring `R` is
`θ`-`λ⁻¹`-cyclic. -/
theorem isSkewConstacyclicCode_euclideanDual_of_finite {R : Type*} [CommRing R] [Finite R]
    {n : ℕ} {θ : R ≃+* R} {lam : Rˣ} {C : LinearCode R (Fin n)}
    (hC : IsSkewConstacyclicCode θ lam C) :
    IsSkewConstacyclicCode θ lam⁻¹ (Submodule.euclideanDual C) := by
  refine isSkewConstacyclicCode_euclideanDual_of_surj hC
    (Finite.injective_iff_bijective.mp fun x y hxy ↦ ?_).surjective
  exact Subtype.ext ((skewConstacyclicShiftEquiv R n θ lam).injective (congrArg Subtype.val hxy))

private theorem linearIndependent_comp_of_injective_semilin {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Module.Finite F V] [AddCommGroup W] [Module F W]
    (σ : F ≃+* F) (f : V →ₛₗ[σ.toRingHom] W) (hinj : Function.Injective f) :
    LinearIndependent F (fun i : Fin (Module.finrank F V) ↦ f (Module.finBasis F V i)) := by
  let b := Module.finBasis F V
  rw [Fintype.linearIndependent_iff]; intro a ha i
  have ha' : f (∑ j, σ.symm (a j) • b j) = 0 := by
    rw [map_sum]; refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans ha
    rw [map_smulₛₗ]; change σ (σ.symm (a j)) • f (b j) = a j • f (b j)
    rw [RingEquiv.apply_symm_apply]
  have hsum0 : (∑ j, σ.symm (a j) • b j) = 0 := hinj (ha'.trans (map_zero f).symm)
  have h := congrArg σ ((Fintype.linearIndependent_iff.mp b.linearIndependent) _ hsum0 i)
  rw [RingEquiv.apply_symm_apply, map_zero] at h; exact h

private theorem surjective_of_injective_semilin_eq_finrank {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    [AddCommGroup W] [Module F W] [Module.Finite F W]
    (σ : F ≃+* F) (f : V →ₛₗ[σ.toRingHom] W) (hinj : Function.Injective f)
    (hrank : Module.finrank F V = Module.finrank F W) : Function.Surjective f := by
  let b := Module.finBasis F V
  have hspan_top : Submodule.span F (Set.range (fun i ↦ f (b i))) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card (linearIndependent_comp_of_injective_semilin σ f hinj)).trans
        ((Fintype.card_fin _).trans hrank))
  let Rng : Submodule F W :=
    { carrier := Set.range f, zero_mem' := ⟨0, map_zero f⟩
      add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add f x y⟩
      smul_mem' := by
        rintro a _ ⟨x, rfl⟩; refine ⟨σ.symm a • x, ?_⟩
        rw [map_smulₛₗ]; change σ (σ.symm a) • f x = a • f x; rw [RingEquiv.apply_symm_apply] }
  have hle : (⊤ : Submodule F W) ≤ Rng := by
    rw [← hspan_top, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact ⟨b i, rfl⟩
  intro y; exact hle Submodule.mem_top

private theorem sum_perm_le_eq_self {ι : Type*} [Fintype ι] (π : Equiv.Perm ι)
    (a : ι → ℕ) (hle : ∀ j, a j ≤ a (π j)) :
    (∑ i : ι, a i = ∑ i : ι, a (π i)) ∧ ∀ j, a j = a (π j) := by
  refine ⟨(Equiv.sum_comp π a).symm, fun j ↦ ?_⟩
  by_contra hlt
  have hsum_lt : ∑ i : ι, a i < ∑ i : ι, a (π i) :=
    Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hle j) hlt⟩
  rw [Equiv.sum_comp π a] at hsum_lt; exact lt_irrefl _ hsum_lt

/-- The Euclidean dual of a `θ`-`λ`-cyclic code over `Fin t → F` is `θ`-`λ⁻¹`-cyclic for any
field `F` (finite or infinite). -/
theorem isSkewConstacyclicCode_euclideanDual_ring {F : Type*} [Field F] {t n : ℕ}
    {θ : (Fin t → F) ≃+* (Fin t → F)} {lam : (Fin t → F)ˣ}
    {C : LinearCode (Fin t → F) (Fin n)} (hC : IsSkewConstacyclicCode θ lam C) :
    IsSkewConstacyclicCode θ lam⁻¹ (Submodule.euclideanDual C) := by
  refine isSkewConstacyclicCode_euclideanDual_of_surj hC ?_
  let π := permOfRingAut F t θ
  let ψ := ringAutComponent F t θ
  let lamComp := MulEquiv.piUnits lam
  have hcol_shift : ∀ (x : Fin n → (Fin t → F)) (j : Fin t),
      (fun i ↦ skewConstacyclicShift (Fin t → F) n θ (lam : Fin t → F) x i (π j)) =
        skewConstacyclicShift F n (ψ j) (lamComp (π j) : F) (fun i ↦ x i j) := by
    intro x j; ext i; rw [skewConstacyclicShift_apply, skewConstacyclicShift_apply]
    simp only [RingEquiv.coe_toRingHom]; split_ifs
    · rw [Pi.mul_apply, ringAut_apply, Equiv.symm_apply_apply]; rfl
    · rw [ringAut_apply, Equiv.symm_apply_apply]
  have hmap_mem : ∀ (j : Fin t) {v : Fin n → F}, v ∈ componentCode C j →
      skewConstacyclicShift F n (ψ j) (lamComp (π j) : F) v ∈ componentCode C (π j) := by
    intro j v hv; let x : Fin n → (Fin t → F) := fun i ↦ v i • Pi.single j (1 : F)
    have hcol := (mem_componentCode_iff_exists C (π j) _).mpr
      ⟨_, hC x ((mem_componentCode_iff C j v).mp hv), fun _ ↦ rfl⟩
    rw [hcol_shift x j] at hcol
    have hxj : (fun i ↦ x i j) = v := funext fun i ↦ by simp [x]
    rwa [hxj] at hcol
  let T : ∀ j : Fin t, componentCode C j →ₛₗ[(ψ j).toRingHom] componentCode C (π j) := fun j ↦
    { toFun := fun v ↦ ⟨skewConstacyclicShift F n (ψ j) (lamComp (π j) : F) v.1, hmap_mem j v.2⟩
      map_add' := fun u v ↦ Subtype.ext (map_add _ u.1 v.1)
      map_smul' := fun a v ↦ Subtype.ext (skewConstacyclicShift_smul n (ψ j) _ a v.1) }
  have hT_inj : ∀ j : Fin t, Function.Injective (T j) := fun j u v huv ↦ Subtype.ext
    ((skewConstacyclicShiftEquiv F n (ψ j) (lamComp (π j))).injective (congrArg Subtype.val huv))
  have hrank_le : ∀ j : Fin t,
      Module.finrank F (componentCode C j) ≤ Module.finrank F (componentCode C (π j)) := fun j ↦ by
    simpa using (linearIndependent_comp_of_injective_semilin (ψ j) (T j)
      (hT_inj j)).fintype_card_le_finrank
  have hT_surj : ∀ j : Fin t, Function.Surjective (T j) := fun j ↦
    surjective_of_injective_semilin_eq_finrank (ψ j) (T j) (hT_inj j)
      ((sum_perm_le_eq_self π (fun k ↦ Module.finrank F (componentCode C k)) hrank_le).2 j)
  rintro ⟨y, hy⟩
  have hy_comp : ∀ j : Fin t, (fun i ↦ y i (π j)) ∈ componentCode C (π j) := fun j ↦
    (mem_componentCode_iff_exists C (π j) _).mpr ⟨y, hy, fun _ ↦ rfl⟩
  let w : ∀ j : Fin t, componentCode C j := fun j ↦
    (hT_surj j ⟨fun i ↦ y i (π j), hy_comp j⟩).choose
  have hw_spec : ∀ j : Fin t,
      skewConstacyclicShift F n (ψ j) (lamComp (π j) : F) (w j).1 = fun i ↦ y i (π j) :=
    fun j ↦ congrArg Subtype.val (hT_surj j ⟨fun i ↦ y i (π j), hy_comp j⟩).choose_spec
  let x : Fin n → (Fin t → F) := fun i j ↦ (w j).1 i
  have hxC : x ∈ C := by
    rw [← assembleCode_componentCode C, mem_assembleCode_iff]; exact fun j ↦ (w j).2
  refine ⟨⟨x, hxC⟩, Subtype.ext (funext fun i ↦ funext fun k ↦ ?_)⟩
  obtain ⟨j, rfl⟩ := π.surjective k
  exact (congrFun (hcol_shift x j) i).trans (congrFun (hw_spec j) i)

end RingDual

/-! ### 3. Special case one: skew constacyclic codes under `G₁` -/

section SpecialCaseOne

/-- The `j`-th standard basis idempotent `ringIdemp F t j` equals `Pi.single j (1 : F)`. -/
theorem ringIdemp_eq_single (F : Type*) [Semiring F] (t : ℕ) (j : Fin t) :
    ringIdemp F t j = Pi.single j (1 : F) :=
  ringIdemp_def F t j

/-- An automorphism `θ ∈ autSubgroupG1 F t` fixes every standard basis idempotent. -/
theorem ringAut_ringIdemp_of_mem_G1 {F : Type*} [Field F] {t : ℕ}
    {θ : (Fin t → F) ≃+* (Fin t → F)} (hθ : θ ∈ autSubgroupG1 F t) (j : Fin t) :
    θ (ringIdemp F t j) = ringIdemp F t j := by
  rw [ringAut_ringIdemp, (mem_autSubgroupG1_iff θ).mp hθ, Equiv.Perm.one_apply]

/-- For `θ ∈ autSubgroupG1 F t`, `θ` acts coordinatewise via `ringAutComponent F t θ`. -/
theorem ringAut_apply_of_mem_G1 {F : Type*} [Field F] {t : ℕ}
    {θ : (Fin t → F) ≃+* (Fin t → F)} (hθ : θ ∈ autSubgroupG1 F t)
    (α : Fin t → F) (i : Fin t) :
    θ α i = ringAutComponent F t θ i (α i) := by
  rw [ringAut_apply, (mem_autSubgroupG1_iff θ).mp hθ]; rfl

/-- When `θ ∈ autSubgroupG1 F t`, the `j`-th coordinate column of `skewConstacyclicShift` is the
componentwise `(ringAutComponent F t θ j, MulEquiv.piUnits lam j)`-constacyclic shift. -/
theorem skewConstacyclicShift_apply_col_of_mem_G1 {F : Type*} [Field F] {t n : ℕ}
    {θ : (Fin t → F) ≃+* (Fin t → F)} (hθ : θ ∈ autSubgroupG1 F t)
    (lam : (Fin t → F)ˣ) (x : Fin n → (Fin t → F)) (j : Fin t) :
    (fun i ↦ skewConstacyclicShift (Fin t → F) n θ (lam : Fin t → F) x i j) =
      skewConstacyclicShift F n (ringAutComponent F t θ j)
        ((MulEquiv.piUnits lam j : Fˣ) : F) (fun i ↦ x i j) := by
  ext i; rw [skewConstacyclicShift_apply, skewConstacyclicShift_apply]
  simp only [RingEquiv.coe_toRingHom]; split_ifs
  · rw [Pi.mul_apply, ringAut_apply_of_mem_G1 hθ, MulEquiv.val_piUnits_apply]
  · rw [ringAut_apply_of_mem_G1 hθ]

/-- An assembled code `assembleCode Ccomp` over `Fin t → F` is `θ`-`λ`-cyclic (for `θ ∈ G₁`)
if and only if each `Ccomp j` is `ψ_j`-`λ_j`-cyclic over `F`. -/
theorem isSkewConstacyclicCode_assembleCode_iff_of_mem_G1 {F : Type*} [Field F] {t n : ℕ}
    {θ : (Fin t → F) ≃+* (Fin t → F)} (hθ : θ ∈ autSubgroupG1 F t)
    (lam : (Fin t → F)ˣ) (Ccomp : Fin t → LinearCode F (Fin n)) :
    IsSkewConstacyclicCode θ lam (assembleCode Ccomp) ↔
      ∀ j : Fin t,
        IsSkewConstacyclicCode (ringAutComponent F t θ j)
          (MulEquiv.piUnits lam j) (Ccomp j) := by
  constructor
  · intro hC j v hv
    let x : Fin n → (Fin t → F) := fun i ↦ v i • Pi.single j (1 : F)
    have hx : x ∈ assembleCode Ccomp := by
      rw [← mem_componentCode_iff, componentCode_assembleCode]; exact hv
    have hx' := (mem_assembleCode_iff Ccomp _).mp (hC x hx) j
    rw [skewConstacyclicShift_apply_col_of_mem_G1 hθ] at hx'
    have hxj : (fun i ↦ x i j) = v := funext fun i ↦ by simp [x]
    rwa [hxj] at hx'
  · intro hcomp x hx; rw [mem_assembleCode_iff] at hx ⊢; intro j
    rw [skewConstacyclicShift_apply_col_of_mem_G1 hθ]; exact hcomp j _ (hx j)

/-- For `θ ∈ autSubgroupG1 F t`, a linear code `C` over `Fin t → F` is `θ`-`λ`-cyclic if and only
if every component code `componentCode C j` is `ψ_j`-`λ_j`-cyclic over `F`. -/
theorem isSkewConstacyclicCode_iff_forall_componentCode_of_mem_G1 {F : Type*} [Field F]
    {t n : ℕ} {θ : (Fin t → F) ≃+* (Fin t → F)} (hθ : θ ∈ autSubgroupG1 F t)
    (lam : (Fin t → F)ˣ) (C : LinearCode (Fin t → F) (Fin n)) :
    IsSkewConstacyclicCode θ lam C ↔
      ∀ j : Fin t,
        IsSkewConstacyclicCode (ringAutComponent F t θ j)
          (MulEquiv.piUnits lam j) (componentCode C j) := by
  conv_lhs => rw [← assembleCode_componentCode C]
  exact isSkewConstacyclicCode_assembleCode_iff_of_mem_G1 hθ lam (componentCode C)

/-- Coordinate embedding `p ↦ p(x) e_j` of a component skew polynomial
`p : SkewPoly F (ringAutComponent F t θ j)` into `SkewPoly (Fin t → F) θ`. -/
noncomputable def embedSkewPolyComponent {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (j : Fin t)
    (p : SkewPoly F (ringAutComponent F t θ j)) : SkewPoly (Fin t → F) θ :=
  ∑ m ∈ p.toFinsupp.support, monomial m (p.coeff m • ringIdemp F t j)

/-- Definitional unfolding of `embedSkewPolyComponent`. -/
theorem embedSkewPolyComponent_def {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (j : Fin t)
    (p : SkewPoly F (ringAutComponent F t θ j)) :
    embedSkewPolyComponent θ j p =
      ∑ m ∈ p.toFinsupp.support, monomial m (p.coeff m • ringIdemp F t j) :=
  rfl

/-- Coefficient evaluation of `embedSkewPolyComponent`. -/
@[simp, grind =]
theorem coeff_embedSkewPolyComponent {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (j : Fin t)
    (p : SkewPoly F (ringAutComponent F t θ j)) (m : ℕ) :
    coeff (embedSkewPolyComponent θ j p) m = p.coeff m • ringIdemp F t j := by
  rw [embedSkewPolyComponent_def, finsetSum_coeff]
  by_cases hm : m ∈ p.toFinsupp.support
  · rw [Finset.sum_eq_single m
      (fun k _ hkm ↦ by rw [coeff_monomial]; split_ifs with h <;> [exact absurd h hkm; rfl])
      (fun hmem ↦ absurd hm hmem)]; simp
  · rw [Finset.sum_eq_zero fun k hk ↦ by
      rw [coeff_monomial]; split_ifs with h <;> [exact absurd (h ▸ hk) hm; rfl]]
    rw [coeff_def, Finsupp.notMem_support_iff.mp hm, zero_smul]

/-- `embedSkewPolyComponent` maps `0` to `0`. -/
@[simp]
theorem embedSkewPolyComponent_zero {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (j : Fin t) :
    embedSkewPolyComponent θ j 0 = 0 := by ext m; simp

/-- `embedSkewPolyComponent` preserves addition. -/
@[simp]
theorem embedSkewPolyComponent_add {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (j : Fin t)
    (p₁ p₂ : SkewPoly F (ringAutComponent F t θ j)) :
    embedSkewPolyComponent θ j (p₁ + p₂) =
      embedSkewPolyComponent θ j p₁ + embedSkewPolyComponent θ j p₂ := by
  ext m
  rw [coeff_embedSkewPolyComponent, coeff_add, coeff_add,
    coeff_embedSkewPolyComponent, coeff_embedSkewPolyComponent, add_smul]

/-- `embedSkewPolyComponent` preserves negation. -/
@[simp]
theorem embedSkewPolyComponent_neg {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (j : Fin t)
    (p : SkewPoly F (ringAutComponent F t θ j)) :
    embedSkewPolyComponent θ j (-p) = -embedSkewPolyComponent θ j p := by
  ext m
  rw [coeff_embedSkewPolyComponent, coeff_neg, coeff_neg, coeff_embedSkewPolyComponent, neg_smul]

/-- `embedSkewPolyComponent` preserves subtraction. -/
@[simp]
theorem embedSkewPolyComponent_sub {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (j : Fin t)
    (p₁ p₂ : SkewPoly F (ringAutComponent F t θ j)) :
    embedSkewPolyComponent θ j (p₁ - p₂) =
      embedSkewPolyComponent θ j p₁ - embedSkewPolyComponent θ j p₂ := by
  ext m
  rw [coeff_embedSkewPolyComponent, coeff_sub, coeff_sub,
    coeff_embedSkewPolyComponent, coeff_embedSkewPolyComponent, sub_smul]

/-- `embedSkewPolyComponent` is `F`-homogeneous. -/
@[simp]
theorem embedSkewPolyComponent_smul {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (j : Fin t) (a : F)
    (p : SkewPoly F (ringAutComponent F t θ j)) :
    embedSkewPolyComponent θ j (a • p) = a • embedSkewPolyComponent θ j p := by
  ext m; simp [smul_eq_mul]

/-- `embedSkewPolyComponent` as an `F`-linear map. -/
noncomputable def embedSkewPolyComponentLinearMap {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (j : Fin t) :
    SkewPoly F (ringAutComponent F t θ j) →ₗ[F] SkewPoly (Fin t → F) θ where
  toFun := embedSkewPolyComponent θ j
  map_add' := embedSkewPolyComponent_add θ j
  map_smul' := embedSkewPolyComponent_smul θ j

/-- Evaluation of `embedSkewPolyComponentLinearMap`. -/
@[simp]
theorem embedSkewPolyComponentLinearMap_apply {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (j : Fin t)
    (p : SkewPoly F (ringAutComponent F t θ j)) :
    embedSkewPolyComponentLinearMap θ j p = embedSkewPolyComponent θ j p := rfl

/-- `embedSkewPolyComponent` distributes over finite sums. -/
theorem embedSkewPolyComponent_sum {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (j : Fin t) {ι : Type*} (s : Finset ι)
    (f : ι → SkewPoly F (ringAutComponent F t θ j)) :
    embedSkewPolyComponent θ j (∑ i ∈ s, f i) =
      ∑ i ∈ s, embedSkewPolyComponent θ j (f i) :=
  map_sum (embedSkewPolyComponentLinearMap θ j) f s

/-- `embedSkewPolyComponent` on constants `C a`. -/
@[simp]
theorem embedSkewPolyComponent_C {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (j : Fin t) (a : F) :
    embedSkewPolyComponent θ j (OreExtension.C a) = OreExtension.C (a • ringIdemp F t j) := by
  ext m; rcases m with _ | m <;> simp

/-- `embedSkewPolyComponent` maps `1` to `C (ringIdemp F t j)`. -/
@[simp]
theorem embedSkewPolyComponent_one {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (j : Fin t) :
    embedSkewPolyComponent θ j 1 = OreExtension.C (ringIdemp F t j) := by
  rw [← C_one, embedSkewPolyComponent_C, one_smul]

/-- `embedSkewPolyComponent` on monomials. -/
@[simp]
theorem embedSkewPolyComponent_monomial {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (j : Fin t) (m : ℕ) (a : F) :
    embedSkewPolyComponent θ j (monomial m a) = monomial m (a • ringIdemp F t j) := by
  ext k; by_cases hmk : m = k <;> simp [hmk]

private theorem ringEquivToIntAlgHom_iterate_apply {R : Type*} [Ring R] (θ : R ≃+* R)
    (k : ℕ) (x : R) : (ringEquivToIntAlgHom θ)^[k] x = (θ^[k]) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, ringEquivToIntAlgHom_apply]

private theorem ringAut_smul_ringIdemp_of_mem_G1 {F : Type*} [Field F] {t : ℕ}
    {θ : (Fin t → F) ≃+* (Fin t → F)} (hθ : θ ∈ autSubgroupG1 F t) (a : F) (j : Fin t) :
    θ (a • ringIdemp F t j) = ringAutComponent F t θ j a • ringIdemp F t j := by
  ext i; rw [ringAut_apply_of_mem_G1 hθ]; by_cases hij : i = j <;> simp [hij]

private theorem iterate_ringEquivToIntAlgHom_smul_ringIdemp {F : Type*} [Field F] {t : ℕ}
    {θ : (Fin t → F) ≃+* (Fin t → F)} (hθ : θ ∈ autSubgroupG1 F t)
    (m : ℕ) (a : F) (j : Fin t) :
    (ringEquivToIntAlgHom θ)^[m] (a • ringIdemp F t j) =
      ((ringAutComponent F t θ j)^[m]) a • ringIdemp F t j := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ringEquivToIntAlgHom_apply,
      ringAut_smul_ringIdemp_of_mem_G1 hθ, ih]

private theorem coeff_mul_embedSkewPolyComponent {F : Type*} [Field F] {t : ℕ}
    {θ : (Fin t → F) ≃+* (Fin t → F)} (hθ : θ ∈ autSubgroupG1 F t) (j₁ j₂ : Fin t)
    (p₁ : SkewPoly F (ringAutComponent F t θ j₁))
    (p₂ : SkewPoly F (ringAutComponent F t θ j₂)) (m : ℕ) :
    coeff (embedSkewPolyComponent θ j₁ p₁ * embedSkewPolyComponent θ j₂ p₂) m =
      ∑ ab ∈ Finset.antidiagonal m,
        (p₁.coeff ab.1 * ((ringAutComponent F t θ j₂)^[ab.1]) (p₂.coeff ab.2)) •
          (ringIdemp F t j₁ * ringIdemp F t j₂) := by
  rw [coeff_mul_zero_derivation]; refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [coeff_embedSkewPolyComponent, coeff_embedSkewPolyComponent,
    iterate_ringEquivToIntAlgHom_smul_ringIdemp hθ]
  ext i; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- When `θ ∈ autSubgroupG1 F t`, `embedSkewPolyComponent θ j` preserves multiplication. -/
theorem embedSkewPolyComponent_mul_of_mem_G1 {F : Type*} [Field F] {t : ℕ}
    {θ : (Fin t → F) ≃+* (Fin t → F)} (hθ : θ ∈ autSubgroupG1 F t) (j : Fin t)
    (p₁ p₂ : SkewPoly F (ringAutComponent F t θ j)) :
    embedSkewPolyComponent θ j (p₁ * p₂) =
      embedSkewPolyComponent θ j p₁ * embedSkewPolyComponent θ j p₂ := by
  ext m
  rw [coeff_mul_embedSkewPolyComponent hθ j j p₁ p₂ m, ringIdemp_mul_ringIdemp]
  simp only [↓reduceIte, ← Finset.sum_smul, coeff_embedSkewPolyComponent]
  have hcoeff :
      (∑ ab ∈ Finset.antidiagonal m,
        p₁.coeff ab.1 * ((ringAutComponent F t θ j)^[ab.1]) (p₂.coeff ab.2)) =
      (p₁ * p₂).coeff m := by
    rw [coeff_mul_zero_derivation]
    exact Finset.sum_congr rfl fun ab _ ↦ by rw [ringEquivToIntAlgHom_iterate_apply]
  rw [hcoeff]

/-- When `θ ∈ autSubgroupG1 F t` and `j₁ ≠ j₂`, the images of `embedSkewPolyComponent` at `j₁`
and `j₂` are orthogonal (`p₁ e_{j₁} * p₂ e_{j₂} = 0`). -/
theorem embedSkewPolyComponent_mul_ne_of_mem_G1 {F : Type*} [Field F] {t : ℕ}
    {θ : (Fin t → F) ≃+* (Fin t → F)} (hθ : θ ∈ autSubgroupG1 F t) {j₁ j₂ : Fin t}
    (hj : j₁ ≠ j₂)
    (p₁ : SkewPoly F (ringAutComponent F t θ j₁))
    (p₂ : SkewPoly F (ringAutComponent F t θ j₂)) :
    embedSkewPolyComponent θ j₁ p₁ * embedSkewPolyComponent θ j₂ p₂ = 0 := by
  ext m; rw [coeff_mul_embedSkewPolyComponent hθ j₁ j₂ p₁ p₂ m, ringIdemp_mul_ringIdemp]; simp [hj]

private theorem embedSkewPolyComponent_X_pow_sub_C_eq_mul {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (n : ℕ) (lam : Fin t → F) (j : Fin t) :
    embedSkewPolyComponent θ j
        ((X : SkewPoly F (ringAutComponent F t θ j)) ^ n - OreExtension.C (lam j)) =
      OreExtension.C (ringIdemp F t j) *
        ((X : SkewPoly (Fin t → F) θ) ^ n - OreExtension.C lam) := by
  have hlam : (OreExtension.C (ringIdemp F t j) : SkewPoly (Fin t → F) θ) *
      OreExtension.C lam = OreExtension.C (lam j • ringIdemp F t j) := by
    rw [← C_mul]; congr 1; ext i; by_cases hij : i = j <;> simp [hij]
  rw [embedSkewPolyComponent_sub, X_pow_eq_monomial, embedSkewPolyComponent_monomial,
    one_smul, embedSkewPolyComponent_C, mul_sub, C_mul_X_pow_eq_monomial, hlam]

private theorem sum_embedSkewPolyComponent_X_pow_sub_C {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (n : ℕ) (lam : Fin t → F) :
    (∑ j : Fin t, embedSkewPolyComponent θ j
        ((X : SkewPoly F (ringAutComponent F t θ j)) ^ n - OreExtension.C (lam j))) =
      (X : SkewPoly (Fin t → F) θ) ^ n - OreExtension.C lam := by
  simp_rw [embedSkewPolyComponent_X_pow_sub_C_eq_mul θ n lam]
  rw [← Finset.sum_mul, ← map_sum, sum_ringIdemp, C_one, one_mul]

/-- In `SkewQuot (Fin t → F) θ n lam` with `θ ∈ autSubgroupG1 F t`, the left `R[x; θ]`-submodule
generated by the `t` cosets `g_j(x) e_j` equals the cyclic left submodule generated by the single
coset `∑ j, g_j(x) e_j`. -/
theorem span_range_embedSkewPolyComponent_eq_span_sum {F : Type*} [Field F] {t n : ℕ}
    {θ : (Fin t → F) ≃+* (Fin t → F)} (hθ : θ ∈ autSubgroupG1 F t) (lam : Fin t → F)
    (g : ∀ j : Fin t, SkewPoly F (ringAutComponent F t θ j)) :
    Submodule.span (SkewPoly (Fin t → F) θ)
      (Set.range fun j : Fin t ↦
        (Submodule.Quotient.mk (embedSkewPolyComponent θ j (g j)) :
          SkewQuot (Fin t → F) θ n lam)) =
      Submodule.span (SkewPoly (Fin t → F) θ)
        {(Submodule.Quotient.mk (∑ j : Fin t, embedSkewPolyComponent θ j (g j)) :
          SkewQuot (Fin t → F) θ n lam)} := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; dsimp only
    have hmul : (OreExtension.C (ringIdemp F t j) : SkewPoly (Fin t → F) θ) *
        (∑ j' : Fin t, embedSkewPolyComponent θ j' (g j')) =
        embedSkewPolyComponent θ j (g j) := by
      rw [Finset.mul_sum, ← embedSkewPolyComponent_one θ j, Finset.sum_eq_single j]
      · rw [← embedSkewPolyComponent_mul_of_mem_G1 hθ j 1 (g j), one_mul]
      · intro j' _ hj'; exact embedSkewPolyComponent_mul_ne_of_mem_G1 hθ hj'.symm 1 (g j')
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    have hmk : (Submodule.Quotient.mk (embedSkewPolyComponent θ j (g j)) :
        SkewQuot (Fin t → F) θ n lam) =
        (OreExtension.C (ringIdemp F t j) : SkewPoly (Fin t → F) θ) •
          (Submodule.Quotient.mk (∑ j' : Fin t, embedSkewPolyComponent θ j' (g j')) :
            SkewQuot (Fin t → F) θ n lam) := by
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, hmul]
    rw [hmk]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem]
    have hsum : (Submodule.Quotient.mk (∑ j : Fin t, embedSkewPolyComponent θ j (g j)) :
        SkewQuot (Fin t → F) θ n lam) =
        ∑ j : Fin t, (Submodule.Quotient.mk (embedSkewPolyComponent θ j (g j)) :
          SkewQuot (Fin t → F) θ n lam) := by
      induction (Finset.univ : Finset (Fin t)) using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Submodule.Quotient.mk_add, ih]
    rw [hsum]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span (Set.mem_range_self j)

private theorem genSkewPoly_eq_X_pow_sub_C_of_eq_bot {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (θ : F ≃+* F) (lam : Fˣ) :
    genSkewPoly θ lam (⊥ : LinearCode F (Fin n)) =
      (X : SkewPoly F θ) ^ n - OreExtension.C (lam : F) := by
  have hbot : IsSkewConstacyclicCode θ lam (⊥ : LinearCode F (Fin n)) := by
    intro v hv
    rw [Submodule.mem_bot] at hv
    simp [hv]
  have hfin := finrank_of_isSkewConstacyclicCode hbot
  rw [finrank_bot] at hfin
  have hle := natDegree_genSkewPoly_le hbot
  have hdeg : (genSkewPoly θ lam (⊥ : LinearCode F (Fin n))).natDegree = n := by omega
  obtain ⟨q, hq⟩ := genSkewPoly_rightDvd hbot
  have hq_ne : q ≠ 0 := fun h0 ↦
    X_pow_sub_C_skew_ne_zero θ n (lam : F) (by rw [hq, h0, zero_mul])
  have hg_monic := monic_genSkewPoly θ lam (⊥ : LinearCode F (Fin n))
  have hq_deg : q.natDegree = 0 := by
    have hmul := hg_monic.natDegree_mul hq_ne
    rw [← hq, natDegree_X_pow_sub_C_skew, hdeg] at hmul; omega
  have hqC := eq_C_coeff_zero_of_natDegree_eq_zero hq_deg
  have hlc : coeff q 0 = 1 := by
    have h := hg_monic.leadingCoeff_mul q
    rw [← hq, monic_iff.mp (monic_X_pow_sub_C_ring θ n (lam : F)), hqC, leadingCoeff_C] at h
    exact h.symm
  rw [hq, hqC, hlc, C_one, one_mul]

/-- For `θ ∈ autSubgroupG1 F t`, the quotient image `C^x` of a `θ`-`λ`-cyclic code `C` is generated
as a left `R[x; θ]`-submodule by the `t` cosets `g_j(x) e_j + ⟨x^n - λ⟩`. -/
theorem skewCode_eq_span_range_genSkewPoly_of_mem_G1 {F : Type*} [Field F] {t n : ℕ}
    [NeZero t] [NeZero n] {θ : (Fin t → F) ≃+* (Fin t → F)} (hθ : θ ∈ autSubgroupG1 F t)
    {lam : (Fin t → F)ˣ} {C : LinearCode (Fin t → F) (Fin n)}
    (hC : IsSkewConstacyclicCode θ lam C) :
    let g : ∀ j : Fin t, SkewPoly F (ringAutComponent F t θ j) := fun j ↦
      genSkewPoly (ringAutComponent F t θ j) (MulEquiv.piUnits lam j) (componentCode C j)
    C.map (ringSkewQuotEquiv (Fin t → F) θ n (lam : Fin t → F)).toLinearMap =
      (Submodule.span (SkewPoly (Fin t → F) θ)
        (Set.range fun j : Fin t ↦
          (Submodule.Quotient.mk (embedSkewPolyComponent θ j (g j)) :
            SkewQuot (Fin t → F) θ n (lam : Fin t → F)))).restrictScalars (Fin t → F) := by
  intro g
  let ψ := ringAutComponent F t θ
  let lamComp := MulEquiv.piUnits lam
  let φ := ringSkewQuotEquiv (Fin t → F) θ n (lam : Fin t → F)
  have hCj := (isSkewConstacyclicCode_iff_forall_componentCode_of_mem_G1 hθ lam C).mp hC
  obtain ⟨M, hM⟩ := (isSkewConstacyclicCode_iff_exists_submodule_ring θ lam C).mp hC
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩; rw [Submodule.restrictScalars_mem]
    have hx_sum : x = ∑ j : Fin t, (fun i ↦ x i j • ringIdemp F t j) := by
      ext i k; simp [Finset.sum_apply]
    have hφx : φ x =
        ∑ j : Fin t, (Submodule.Quotient.mk
          (embedSkewPolyComponent θ j (∑ i : Fin n, monomial (i : ℕ) (x i j))) :
          SkewQuot (Fin t → F) θ n (lam : Fin t → F)) := by
      conv_lhs => rw [hx_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ringSkewQuotEquiv_apply, embedSkewPolyComponent_sum]
      exact congrArg Submodule.Quotient.mk
        (Finset.sum_congr rfl fun i _ ↦ by rw [embedSkewPolyComponent_monomial])
    change φ x ∈ _; rw [hφx]; refine Submodule.sum_mem _ fun j _ ↦ ?_
    obtain ⟨q, hq⟩ := (mem_skewCode_iff_rightDvd_genSkewPoly (hCj j) _).mp
      ((mem_componentCode_iff_exists C j _).mpr ⟨x, hx, fun _ ↦ rfl⟩)
    rw [hq, embedSkewPolyComponent_mul_of_mem_G1 hθ j q (g j), ← smul_eq_mul,
      Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  · rw [← hM]; change Submodule.span (SkewPoly (Fin t → F) θ) _ ≤ M; rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change (Submodule.Quotient.mk (embedSkewPolyComponent θ j (g j)) :
      SkewQuot (Fin t → F) θ n (lam : Fin t → F)) ∈ M.restrictScalars (Fin t → F)
    rw [hM]
    by_cases hbot : componentCode C j = ⊥
    · have hg_bot : g j = (X : SkewPoly F (ψ j)) ^ n - OreExtension.C ((lamComp j : Fˣ) : F) := by
        dsimp only [g]; rw [hbot]; exact genSkewPoly_eq_X_pow_sub_C_of_eq_bot (ψ j) (lamComp j)
      have hemb_zero : (Submodule.Quotient.mk (embedSkewPolyComponent θ j (g j)) :
          SkewQuot (Fin t → F) θ n (lam : Fin t → F)) = 0 := by
        rw [hg_bot, MulEquiv.val_piUnits_apply,
          embedSkewPolyComponent_X_pow_sub_C_eq_mul θ n (lam : Fin t → F) j,
          Submodule.Quotient.mk_eq_zero]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      rw [hemb_zero]; exact (C.map φ.toLinearMap).zero_mem
    · let v : Fin n → F := fun i ↦ (g j).coeff i.1
      have hv_poly :
          (∑ i : Fin n, monomial (σ := ringEquivToIntAlgHom (ψ j)) (δ := 0) (i : ℕ) (v i)) =
            g j :=
        sum_monomial_coeff_fin (ψ j) n (Or.inr (natDegree_genSkewPoly_lt_of_ne_bot hbot (hCj j)))
      have hv_mem : v ∈ componentCode C j :=
        (mem_skewCode_iff_rightDvd_genSkewPoly (hCj j) v).mpr (hv_poly ▸ rightDvd_refl (g j))
      let w : Fin n → (Fin t → F) := fun i ↦ v i • ringIdemp F t j
      have hw_mem : w ∈ C := by
        rw [mem_componentCode_iff, ← ringIdemp_eq_single] at hv_mem; exact hv_mem
      refine ⟨w, hw_mem, ?_⟩; change φ w = _; rw [ringSkewQuotEquiv_apply]; congr 1
      rw [← hv_poly, embedSkewPolyComponent_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [embedSkewPolyComponent_monomial]

/-- For `θ ∈ autSubgroupG1 F t`, the quotient image `C^x` of a `θ`-`λ`-cyclic code `C` is generated
as a left `R[x; θ]`-submodule by the single coset `∑ j, g_j(x) e_j + ⟨x^n - λ⟩`. -/
theorem skewCode_eq_span_sum_genSkewPoly_of_mem_G1 {F : Type*} [Field F] {t n : ℕ}
    [NeZero t] [NeZero n] {θ : (Fin t → F) ≃+* (Fin t → F)} (hθ : θ ∈ autSubgroupG1 F t)
    {lam : (Fin t → F)ˣ} {C : LinearCode (Fin t → F) (Fin n)}
    (hC : IsSkewConstacyclicCode θ lam C) :
    let g : ∀ j : Fin t, SkewPoly F (ringAutComponent F t θ j) := fun j ↦
      genSkewPoly (ringAutComponent F t θ j) (MulEquiv.piUnits lam j) (componentCode C j)
    let G : SkewPoly (Fin t → F) θ := ∑ j : Fin t, embedSkewPolyComponent θ j (g j)
    C.map (ringSkewQuotEquiv (Fin t → F) θ n (lam : Fin t → F)).toLinearMap =
      (Submodule.span (SkewPoly (Fin t → F) θ)
        {(Submodule.Quotient.mk G :
          SkewQuot (Fin t → F) θ n (lam : Fin t → F))}).restrictScalars (Fin t → F) := by
  intro g G
  rw [skewCode_eq_span_range_genSkewPoly_of_mem_G1 hθ hC,
    span_range_embedSkewPolyComponent_eq_span_sum hθ (lam : Fin t → F)]

/-- For `θ ∈ autSubgroupG1 F t`, the combined generator polynomial `G = ∑ j, g_j(x) e_j` is a
right divisor of `X ^ n - C (lam : Fin t → F)` in `R[x; θ]`. -/
theorem rightDvd_sum_genSkewPoly_of_mem_G1 {F : Type*} [Field F] {t n : ℕ} [NeZero n]
    {θ : (Fin t → F) ≃+* (Fin t → F)} (hθ : θ ∈ autSubgroupG1 F t)
    {lam : (Fin t → F)ˣ} {C : LinearCode (Fin t → F) (Fin n)}
    (hC : IsSkewConstacyclicCode θ lam C) :
    let g : ∀ j : Fin t, SkewPoly F (ringAutComponent F t θ j) := fun j ↦
      genSkewPoly (ringAutComponent F t θ j) (MulEquiv.piUnits lam j) (componentCode C j)
    let G : SkewPoly (Fin t → F) θ := ∑ j : Fin t, embedSkewPolyComponent θ j (g j)
    OreExtension.RightDvd G ((X : SkewPoly (Fin t → F) θ) ^ n - OreExtension.C (lam : Fin t → F))
    := by
  intro g G
  have hCj := (isSkewConstacyclicCode_iff_forall_componentCode_of_mem_G1 hθ lam C).mp hC
  have hfac : ∀ j : Fin t, ∃ h, (X : SkewPoly F (ringAutComponent F t θ j)) ^ n -
      OreExtension.C ((MulEquiv.piUnits lam j : Fˣ) : F) = h * g j :=
    fun j ↦ genSkewPoly_rightDvd (hCj j)
  refine ⟨∑ j : Fin t, embedSkewPolyComponent θ j (hfac j).choose, ?_⟩
  rw [Finset.sum_mul]
  have hterm : ∀ j : Fin t, embedSkewPolyComponent θ j (hfac j).choose * G =
      embedSkewPolyComponent θ j
        ((X : SkewPoly F (ringAutComponent F t θ j)) ^ n -
          OreExtension.C ((lam : Fin t → F) j)) := by
    intro j; dsimp only [G]; rw [Finset.mul_sum, Finset.sum_eq_single j]
    · rw [← embedSkewPolyComponent_mul_of_mem_G1 hθ j _ (g j), ← (hfac j).choose_spec,
        MulEquiv.val_piUnits_apply]
    · intro j' _ hj'; exact embedSkewPolyComponent_mul_ne_of_mem_G1 hθ hj'.symm _ (g j')
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  exact (sum_embedSkewPolyComponent_X_pow_sub_C θ n (lam : Fin t → F)).symm

private def codePiEquiv (F : Type*) [CommRing F] (t n : ℕ)
    (C : LinearCode (Fin t → F) (Fin n)) :
    C ≃ (∀ j : Fin t, componentCode C j) where
  toFun x j := ⟨fun i ↦ x.1 i j, (mem_componentCode_iff_exists C j _).mpr ⟨x.1, x.2, fun _ ↦ rfl⟩⟩
  invFun c := ⟨fun i j ↦ (c j).1 i, by
    have hsum : (fun i j ↦ (c j).1 i) =
        ∑ j : Fin t, fun i ↦ (c j).1 i • Pi.single j (1 : F) := by
      ext i k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]; exact C.sum_mem fun j _ ↦ (mem_componentCode_iff C j _).mp (c j).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The cardinality of any linear code `C` over `Fin t → F` equals the product of the
cardinalities of its `t` component codes. -/
theorem card_eq_prod_componentCode (F : Type*) [CommRing F] (t n : ℕ)
    (C : LinearCode (Fin t → F) (Fin n)) :
    Nat.card C = ∏ j : Fin t, Nat.card (componentCode C j) := by
  rw [Nat.card_congr (codePiEquiv F t n C), Nat.card_pi]

/-- For `θ ∈ autSubgroupG1 F t` and a `θ`-`λ`-cyclic code `C`, `Nat.card C` equals both
`∏ j, Nat.card (componentCode C j)` and `Nat.card F ^ (∑ j, (n - (g j).natDegree))`. -/
theorem card_of_isSkewConstacyclicCode_of_mem_G1 {F : Type*} [Field F] {t n : ℕ} [NeZero n]
    {θ : (Fin t → F) ≃+* (Fin t → F)} (hθ : θ ∈ autSubgroupG1 F t)
    {lam : (Fin t → F)ˣ} {C : LinearCode (Fin t → F) (Fin n)}
    (hC : IsSkewConstacyclicCode θ lam C) :
    let g : ∀ j : Fin t, SkewPoly F (ringAutComponent F t θ j) := fun j ↦
      genSkewPoly (ringAutComponent F t θ j) (MulEquiv.piUnits lam j) (componentCode C j)
    Nat.card C = (∏ j : Fin t, Nat.card (componentCode C j)) ∧
      Nat.card C = Nat.card F ^ (∑ j : Fin t, (n - (g j).natDegree)) := by
  intro g; have hprod := card_eq_prod_componentCode F t n C; refine ⟨hprod, ?_⟩
  have hCj := (isSkewConstacyclicCode_iff_forall_componentCode_of_mem_G1 hθ lam C).mp hC
  rw [hprod]
  have hcomp_card : ∀ j : Fin t,
      Nat.card (componentCode C j) = Nat.card F ^ (n - (g j).natDegree) :=
    fun j ↦ card_of_isSkewConstacyclicCode (hCj j)
  simp_rw [hcomp_card, Finset.prod_pow_eq_pow_sum]

/-- When `θ ∈ autSubgroupG1 F t` and `C` is `θ`-`λ`-cyclic, each component dual
`componentCode (Submodule.euclideanDual C) j` is `ψ_j`-`λ_j⁻¹`-cyclic. -/
theorem isSkewConstacyclicCode_componentCode_euclideanDual_of_mem_G1 {F : Type*} [Field F]
    {t n : ℕ} {θ : (Fin t → F) ≃+* (Fin t → F)} (hθ : θ ∈ autSubgroupG1 F t)
    {lam : (Fin t → F)ˣ} {C : LinearCode (Fin t → F) (Fin n)}
    (hC : IsSkewConstacyclicCode θ lam C) (j : Fin t) :
    IsSkewConstacyclicCode (ringAutComponent F t θ j)
      (MulEquiv.piUnits lam j)⁻¹
      (componentCode (Submodule.euclideanDual C) j) := by
  have hcomp := (isSkewConstacyclicCode_iff_forall_componentCode_of_mem_G1
    hθ lam⁻¹ (Submodule.euclideanDual C)).mp (isSkewConstacyclicCode_euclideanDual_ring hC) j
  rwa [map_inv, Pi.inv_apply] at hcomp

/-- Cardinality of the Euclidean dual `Submodule.euclideanDual C` when `θ ∈ autSubgroupG1 F t` and
`C` is `θ`-`λ`-cyclic: `Nat.card (Submodule.euclideanDual C) = Nat.card F ^ (∑ j, (g j).natDegree)`.
-/
theorem card_euclideanDual_of_isSkewConstacyclicCode_of_mem_G1 {F : Type*} [Field F] {t n : ℕ}
    [NeZero n] {θ : (Fin t → F) ≃+* (Fin t → F)} (hθ : θ ∈ autSubgroupG1 F t)
    {lam : (Fin t → F)ˣ} {C : LinearCode (Fin t → F) (Fin n)}
    (hC : IsSkewConstacyclicCode θ lam C) :
    let g : ∀ j : Fin t, SkewPoly F (ringAutComponent F t θ j) := fun j ↦
      genSkewPoly (ringAutComponent F t θ j) (MulEquiv.piUnits lam j) (componentCode C j)
    Nat.card (Submodule.euclideanDual C) = Nat.card F ^ (∑ j : Fin t, (g j).natDegree) := by
  intro g
  have hCj := (isSkewConstacyclicCode_iff_forall_componentCode_of_mem_G1 hθ lam C).mp hC
  have hCPerp := isSkewConstacyclicCode_euclideanDual_ring hC
  have hCPerp_comp := isSkewConstacyclicCode_componentCode_euclideanDual_of_mem_G1 hθ hC
  rw [(card_of_isSkewConstacyclicCode_of_mem_G1 hθ hCPerp).2]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only
  rw [map_inv, Pi.inv_apply, componentCode_euclideanDual]
  have hPerp_j : IsSkewConstacyclicCode (ringAutComponent F t θ j)
      (MulEquiv.piUnits lam j)⁻¹ (Submodule.euclideanDual (componentCode C j)) := by
    rw [← componentCode_euclideanDual]; exact hCPerp_comp j
  have hdim_sum := Submodule.finrank_add_finrank_euclideanDual (componentCode C j)
  rw [finrank_of_isSkewConstacyclicCode (hCj j),
    finrank_of_isSkewConstacyclicCode hPerp_j] at hdim_sum
  simp only [Fintype.card_fin] at hdim_sum
  have h1 := natDegree_genSkewPoly_le (hCj j)
  have h2 := natDegree_genSkewPoly_le hPerp_j
  dsimp only [g]
  omega

/-- If `θ ∈ autSubgroupG1 F t` and `C` is `θ`-`λ`-cyclic with proper components
`componentCode C j ≠ ⊤` and factorizations `x^n - λ_j = h_j(x) g_j(x)`, then:
1. `C^⊥` is `θ`-`λ⁻¹`-cyclic;
2. each `C_j^⊥` is `ψ_j`-`λ_j⁻¹`-cyclic;
3. `genSkewPoly ψ_j λ_j⁻¹ C_j^⊥ = C ((ψ_j^[k_j]) (hbar_j.coeff 0))⁻¹ * hbarStar_j` where
   `k_j = n - deg g_j`;
4. `(C^⊥)^x` is generated as a left `R[x; θ]`-submodule both by the `t` cosets
   `hbarStar_j(x) e_j + ⟨x^n - λ⁻¹⟩` and by the single coset
   `∑ j, hbarStar_j(x) e_j + ⟨x^n - λ⁻¹⟩`;
5. `Nat.card C^⊥ = Nat.card F ^ (∑ j, deg g_j)`. -/
theorem dual_of_isSkewConstacyclicCode_of_mem_G1 {F : Type*} [Field F] {t n : ℕ}
    [NeZero t] [NeZero n] {θ : (Fin t → F) ≃+* (Fin t → F)} (hθ : θ ∈ autSubgroupG1 F t)
    {lam : (Fin t → F)ˣ} {C : LinearCode (Fin t → F) (Fin n)}
    (hC : IsSkewConstacyclicCode θ lam C)
    (hC_top : ∀ j : Fin t, componentCode C j ≠ ⊤)
    {h : ∀ j : Fin t, SkewPoly F (ringAutComponent F t θ j)}
    (hfac : ∀ j : Fin t,
      (X : SkewPoly F (ringAutComponent F t θ j)) ^ n -
        OreExtension.C ((MulEquiv.piUnits lam j : Fˣ) : F) =
        h j * genSkewPoly (ringAutComponent F t θ j)
          (MulEquiv.piUnits lam j) (componentCode C j)) :
    let ψ := ringAutComponent F t θ
    let lamComp := MulEquiv.piUnits lam
    let g : ∀ j : Fin t, SkewPoly F (ψ j) := fun j ↦
      genSkewPoly (ψ j) (lamComp j) (componentCode C j)
    let k : Fin t → ℕ := fun j ↦ n - (g j).natDegree
    let hbar : ∀ j : Fin t, SkewPoly F (ψ j) := fun j ↦
      OreExtension.C ((lamComp j)⁻¹ : F) * h j *
        OreExtension.C (((ψ j).symm^[k j]) (lamComp j : F))
    let hbarStar : ∀ j : Fin t, SkewPoly F (ψ j) := fun j ↦
      ∑ r ∈ Finset.range (k j + 1),
        OreExtension.monomial r (((ψ j)^[r]) ((hbar j).coeff (k j - r)))
    IsSkewConstacyclicCode θ lam⁻¹ (Submodule.euclideanDual C) ∧
      (∀ j : Fin t,
        IsSkewConstacyclicCode (ψ j) (lamComp j)⁻¹
          (componentCode (Submodule.euclideanDual C) j)) ∧
      (∀ j : Fin t,
        genSkewPoly (ψ j) (lamComp j)⁻¹ (componentCode (Submodule.euclideanDual C) j) =
          OreExtension.C (((ψ j)^[k j]) ((hbar j).coeff 0))⁻¹ * hbarStar j) ∧
      ((Submodule.euclideanDual C).map
        (ringSkewQuotEquiv (Fin t → F) θ n ((lam⁻¹ : (Fin t → F)ˣ) : Fin t → F)).toLinearMap =
        (Submodule.span (SkewPoly (Fin t → F) θ)
          (Set.range fun j : Fin t ↦
            (Submodule.Quotient.mk (embedSkewPolyComponent θ j (hbarStar j)) :
              SkewQuot (Fin t → F) θ n
                ((lam⁻¹ : (Fin t → F)ˣ) : Fin t → F)))).restrictScalars (Fin t → F)) ∧
      ((Submodule.euclideanDual C).map
        (ringSkewQuotEquiv (Fin t → F) θ n ((lam⁻¹ : (Fin t → F)ˣ) : Fin t → F)).toLinearMap =
        (Submodule.span (SkewPoly (Fin t → F) θ)
          {(Submodule.Quotient.mk (∑ j : Fin t, embedSkewPolyComponent θ j (hbarStar j)) :
            SkewQuot (Fin t → F) θ n
              ((lam⁻¹ : (Fin t → F)ˣ) : Fin t → F))}).restrictScalars (Fin t → F)) ∧
      Nat.card (Submodule.euclideanDual C) = Nat.card F ^ (∑ j : Fin t, (g j).natDegree) := by
  intro ψ lamComp g k hbar hbarStar
  have hCj := (isSkewConstacyclicCode_iff_forall_componentCode_of_mem_G1 hθ lam C).mp hC
  have hCPerp := isSkewConstacyclicCode_euclideanDual_ring hC
  have hCPerp_comp := isSkewConstacyclicCode_componentCode_euclideanDual_of_mem_G1 hθ hC
  have hgPerp_eq : ∀ j : Fin t,
      genSkewPoly (ψ j) (lamComp j)⁻¹ (componentCode (Submodule.euclideanDual C) j) =
        OreExtension.C (((ψ j)^[k j]) ((hbar j).coeff 0))⁻¹ * hbarStar j := by
    intro j; rw [componentCode_euclideanDual]
    exact dual_genSkewPoly_eq (hC_top j) (hCj j)
      (Nat.sub_sub_self (natDegree_genSkewPoly_le (hCj j))).symm (hfac j)
  let c₀ : Fin t → F := fun j ↦ ((ψ j)^[k j]) ((hbar j).coeff 0)
  have hc₀_ne : ∀ j : Fin t, c₀ j ≠ 0 := fun j hc0 ↦
    (monic_genSkewPoly (ψ j) (lamComp j)⁻¹ (componentCode (Submodule.euclideanDual C) j)).ne_zero
      (by
        rw [hgPerp_eq j]; change OreExtension.C (c₀ j)⁻¹ * hbarStar j = 0
        rw [hc0, _root_.inv_zero, map_zero, zero_mul])
  let mkQ : SkewPoly (Fin t → F) θ →
      SkewQuot (Fin t → F) θ n ((lam⁻¹ : (Fin t → F)ˣ) : Fin t → F) := Submodule.Quotient.mk
  have hspan_eq :
      Submodule.span (SkewPoly (Fin t → F) θ)
        (Set.range fun j : Fin t ↦ mkQ (embedSkewPolyComponent θ j
          (genSkewPoly (ψ j) (MulEquiv.piUnits lam⁻¹ j)
            (componentCode (Submodule.euclideanDual C) j)))) =
        Submodule.span (SkewPoly (Fin t → F) θ)
          (Set.range fun j : Fin t ↦ mkQ (embedSkewPolyComponent θ j (hbarStar j))) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩; dsimp only; rw [map_inv, Pi.inv_apply, hgPerp_eq j]
      change mkQ (embedSkewPolyComponent θ j (OreExtension.C (c₀ j)⁻¹ * hbarStar j)) ∈ _
      rw [embedSkewPolyComponent_mul_of_mem_G1 hθ j, ← smul_eq_mul]
      dsimp only [mkQ]; rw [Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
    · rintro _ ⟨j, rfl⟩; dsimp only
      have hmul : embedSkewPolyComponent θ j (OreExtension.C (c₀ j)) *
          embedSkewPolyComponent θ j (genSkewPoly (ψ j) (MulEquiv.piUnits lam⁻¹ j)
            (componentCode (Submodule.euclideanDual C) j)) =
          embedSkewPolyComponent θ j (hbarStar j) := by
        rw [map_inv, Pi.inv_apply, hgPerp_eq j, ← embedSkewPolyComponent_mul_of_mem_G1 hθ j]
        change embedSkewPolyComponent θ j
          (OreExtension.C (c₀ j) * (OreExtension.C (c₀ j)⁻¹ * hbarStar j)) = _
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (hc₀_ne j), C_one, one_mul]
      have hmk : mkQ (embedSkewPolyComponent θ j (hbarStar j)) =
          embedSkewPolyComponent θ j (OreExtension.C (c₀ j)) •
            mkQ (embedSkewPolyComponent θ j (genSkewPoly (ψ j) (MulEquiv.piUnits lam⁻¹ j)
              (componentCode (Submodule.euclideanDual C) j))) := by
        dsimp only [mkQ]; rw [← Submodule.Quotient.mk_smul, smul_eq_mul, hmul]
      rw [hmk]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  have hspan_range :
      (Submodule.euclideanDual C).map
        (ringSkewQuotEquiv (Fin t → F) θ n ((lam⁻¹ : (Fin t → F)ˣ) : Fin t → F)).toLinearMap =
        (Submodule.span (SkewPoly (Fin t → F) θ)
          (Set.range fun j : Fin t ↦
            mkQ (embedSkewPolyComponent θ j (hbarStar j)))).restrictScalars (Fin t → F) := by
    rw [skewCode_eq_span_range_genSkewPoly_of_mem_G1 hθ hCPerp, hspan_eq]
  refine ⟨hCPerp, hCPerp_comp, hgPerp_eq, hspan_range, ?_,
    card_euclideanDual_of_isSkewConstacyclicCode_of_mem_G1 hθ hC⟩
  rw [hspan_range, span_range_embedSkewPolyComponent_eq_span_sum hθ _ hbarStar]

private def erratumV0 : Fin 2 → ZMod 7 := ![4, 1]

private def erratumC0 : LinearCode (ZMod 7) (Fin 2) := Submodule.span (ZMod 7) {erratumV0}

private def erratumLam0 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

private theorem zmod7_counterexample_data :
    IsSkewConstacyclicCode (RingEquiv.refl (ZMod 7)) erratumLam0 erratumC0 ∧
      erratumC0 ≠ ⊥ ∧ erratumC0 ≠ ⊤ ∧
      ¬ IsSkewConstacyclicCode (RingEquiv.refl (ZMod 7)) erratumLam0
        (Submodule.euclideanDual erratumC0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hshift_v₀ :
        skewConstacyclicShift (ZMod 7) 2 (RingEquiv.refl (ZMod 7)) (erratumLam0 : ZMod 7)
          erratumV0 = (4 : ZMod 7) • erratumV0 := by ext i; fin_cases i <;> decide
    rw [skewConstacyclicShift_smul, hshift_v₀]
    exact erratumC0.smul_mem _
      (erratumC0.smul_mem _ (Submodule.subset_span (Set.mem_singleton _)))
  · intro hbot
    have hv₀_mem : erratumV0 ∈ erratumC0 := Submodule.subset_span (Set.mem_singleton _)
    rw [hbot, Submodule.mem_bot] at hv₀_mem
    exact absurd (congrFun hv₀_mem 1) (by decide)
  · intro htop
    have h1_mem : (1 : Fin 2 → ZMod 7) ∈ erratumC0 := by rw [htop]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1_mem
    have hc1 : c = 1 := by simpa [erratumV0] using congrFun hc 1
    have hc0 : c * 4 = 1 := by simpa [erratumV0] using congrFun hc 0
    rw [hc1, one_mul] at hc0; exact absurd hc0 (by decide)
  · intro hbad; let w : Fin 2 → ZMod 7 := ![1, 3]
    have hw_mem : w ∈ Submodule.euclideanDual erratumC0 := by
      rw [erratumC0, Submodule.mem_euclideanDual_span]; rintro _ rfl
      rw [dotProduct, Fin.sum_univ_two]; decide
    have hw_shift := hbad w hw_mem; rw [Submodule.mem_euclideanDual] at hw_shift
    have hdot := hw_shift erratumV0 (Submodule.subset_span (Set.mem_singleton _))
    have hshift_w :
        skewConstacyclicShift (ZMod 7) 2 (RingEquiv.refl (ZMod 7)) (erratumLam0 : ZMod 7) w =
          ![6, 1] := by ext i; fin_cases i <;> decide
    rw [hshift_w, dotProduct, Fin.sum_univ_two] at hdot; exact absurd hdot (by decide)

/-- Over `Fin 2 → ZMod 7` (`t = 2`, `n = 2`, `θ = id ∈ G₁`, `λ = (2, 2)`), there exists a
`θ`-`λ`-cyclic code `C` with nontrivial proper component codes whose Euclidean dual `C^⊥` is
`θ`-`λ⁻¹`-cyclic with `λ_j⁻¹`-cyclic components, while `(C^⊥)_0` is not `ψ_0`-`λ_0`-cyclic. -/
theorem erratum_case1_dual_lambda_counterexample :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (θ : (Fin 2 → F) ≃+* (Fin 2 → F))
      (lam : (Fin 2 → F)ˣ) (C : LinearCode (Fin 2 → F) (Fin 2)),
      Nat.card F = 7 ∧
      θ ∈ autSubgroupG1 F 2 ∧
      (∀ j : Fin 2, componentCode C j ≠ ⊥ ∧ componentCode C j ≠ ⊤) ∧
      IsSkewConstacyclicCode θ lam C ∧
      IsSkewConstacyclicCode θ lam⁻¹ (Submodule.euclideanDual C) ∧
      (∀ j : Fin 2,
        IsSkewConstacyclicCode (ringAutComponent F 2 θ j)
          (MulEquiv.piUnits lam j)⁻¹ (componentCode (Submodule.euclideanDual C) j)) ∧
      ¬ IsSkewConstacyclicCode (ringAutComponent F 2 θ 0)
        (MulEquiv.piUnits lam 0) (componentCode (Submodule.euclideanDual C) 0) := by
  obtain ⟨hC₀_skew, hC₀_ne_bot, hC₀_ne_top, hnot_skew⟩ := zmod7_counterexample_data
  have hp : Fact (Nat.Prime 7) := ⟨by decide⟩
  let θ : (Fin 2 → ZMod 7) ≃+* (Fin 2 → ZMod 7) := 1
  have hθ : θ ∈ autSubgroupG1 (ZMod 7) 2 := by
    rw [mem_autSubgroupG1_iff]; exact map_one (permOfRingAut (ZMod 7) 2)
  let lam : (Fin 2 → ZMod 7)ˣ := MulEquiv.piUnits.symm (fun _ ↦ erratumLam0)
  let C : LinearCode (Fin 2 → ZMod 7) (Fin 2) := assembleCode (fun _ : Fin 2 ↦ erratumC0)
  have hC : IsSkewConstacyclicCode θ lam C :=
    (isSkewConstacyclicCode_assembleCode_iff_of_mem_G1 hθ lam _).mpr fun j ↦ by
      rw [ringAutComponent_one j, MulEquiv.piUnits.apply_symm_apply]
      exact hC₀_skew
  refine ⟨ZMod 7, inferInstance, inferInstance, θ, lam, C, Nat.card_zmod 7, hθ, fun j ↦ ?_,
    hC, isSkewConstacyclicCode_euclideanDual_ring hC,
    isSkewConstacyclicCode_componentCode_euclideanDual_of_mem_G1 hθ hC, ?_⟩
  · rw [congrFun (componentCode_assembleCode _) j]; exact ⟨hC₀_ne_bot, hC₀_ne_top⟩
  · rw [componentCode_euclideanDual, congrFun (componentCode_assembleCode _) 0,
      ringAutComponent_one 0, MulEquiv.piUnits.apply_symm_apply]
    exact hnot_skew

end SpecialCaseOne

end Papers.arxiv_2205_08964
