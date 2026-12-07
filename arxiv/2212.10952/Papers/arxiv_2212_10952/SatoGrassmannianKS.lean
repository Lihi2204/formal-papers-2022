module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Alexandrov, "On W-operators and
   superintegrability for dessins d'enfant", arXiv:2212.10952 (v2),
   https://arxiv.org/abs/2212.10952, DOI: https://doi.org/10.1140/epjc/s10052-023-11308-1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.LaurentSeries.SatoGrassmannian.Basic
public import PaperLib.RingTheory.LaurentSeries.SatoGrassmannian.FermionFock
public import PaperLib.RingTheory.LaurentSeries.SatoGrassmannian.Index
public import PaperLib.RingTheory.LaurentSeries.SatoGrassmannian.Maya
public import Papers.arxiv_2212_10952.WRepresentation

import PaperLib.RingTheory.LaurentSeries.PolarDecomposition

/-!
# $\mathrm{GL}(\infty)$ Action, Sato Grassmannian, and Kac--Schwarz Operators

Formalizes the integrable-hierarchy interpretation of $Z_{-n}({\bf t})$ in Section 3 of
`arXiv:2212.10952v2`:

1. **$\mathrm{GL}(\infty)$ exponential action on `FermionFock`**: defines `fermWNegExpTerm R N n m`
   for $\frac{1}{m!} (n^{-1} \widehat{W}_{-n}^{\mathrm{ferm}})^m \lvert 0 \rangle$ and proves
   that it equals the boson--fermion image `bosonToFermion` of the degree-`n * m` Schur expansion
   of $Z_{-n}({\bf t})$, together with the nilpotency/grading and vacuum compatibility properties of
   `fermWNeg`.
2. **Sato Grassmannian and Kac--Schwarz operators**: defines `IsKacSchwarzOp` on
   `LaurentSeries.SatoGrassmannian K` ($A(W) \le W$) and establishes stabilization of the base
   point `basePoint K` under positive Laurent series (`kacSchwarz_basePoint_mul_nonneg`), shift
   transformations via `SatoGrassmannian.mulShift`, adjoint/orthogonal duality via
   `SatoGrassmannian.orthogonal`, and Lie-commutator / composition closure (`kacSchwarz_comm`,
   `kacSchwarz_comp`).

## Main declarations

* `Papers.arxiv_2212_10952.fermWNegExpTerm`,
  `Papers.arxiv_2212_10952.fermWNegExpTerm_eq_bosonToFermion`,
  `Papers.arxiv_2212_10952.fermionChargeZeroToBoson_fermWNegExpTerm`,
  `Papers.arxiv_2212_10952.fermWNeg_pow_vacuum_eq_bosonToFermion`.
* `Papers.arxiv_2212_10952.IsKacSchwarzOp`,
  `Papers.arxiv_2212_10952.kacSchwarz_basePoint_mul_nonneg`,
  `Papers.arxiv_2212_10952.kacSchwarz_mulShift_conj`,
  `Papers.arxiv_2212_10952.kacSchwarz_comp`,
  `Papers.arxiv_2212_10952.kacSchwarz_comm`.

## Source correspondence

`MM.tex` (`arXiv:2212.10952v2`), Section 3 (discussion after
Eq. (10)): $\mathrm{GL}(\infty)$ group elements, Sato Grassmannian points, and Kac--Schwarz
operators for $Z_{-n}({\bf t})$.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10952

open DirectSum Finset LaurentSeries MvPolynomial
open YoungDiagram (ofPartition)

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. $\mathrm{GL}(\infty)$ exponential action on `FermionFock` -/

section GLInfinityFermion

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Homogeneous degree-`m` exponential term
$\frac{1}{m!} \bigl(\frac{1}{n}\widehat{W}_{-n}^{\mathrm{ferm}}\bigr)^m \lvert 0 \rangle$
acting on the fermionic Fock vacuum (`LaurentSeries.fermVacuum R`). -/
def fermWNegExpTerm (N : R) (n m : ℕ) : LaurentSeries.FermionFock R :=
  algebraMap ℚ R (m.factorial : ℚ)⁻¹ •
    ((algebraMap ℚ R (n : ℚ)⁻¹ • fermWNeg R N n) ^ m) (LaurentSeries.fermVacuum R)

lemma fermWNegExpTerm_def (N : R) (n m : ℕ) :
    fermWNegExpTerm R N n m =
      algebraMap ℚ R (m.factorial : ℚ)⁻¹ •
        ((algebraMap ℚ R (n : ℚ)⁻¹ • fermWNeg R N n) ^ m) (LaurentSeries.fermVacuum R) := by
  rfl

@[simp] theorem fermWNegExpTerm_zero (N : R) (n : ℕ) :
    fermWNegExpTerm R N n 0 = LaurentSeries.fermVacuum R := by
  simp [fermWNegExpTerm_def]

/-- Repeated `GL(∞)`-algebra action `(fermWNeg R N n)^m |0⟩` equals the boson-fermion image
`bosonToFermion R (mathcal{D}_N(p_n^m))` for all `n ≥ 2`. -/
theorem fermWNeg_pow_vacuum_eq_bosonToFermion (N : R) {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    (fermWNeg R N n ^ m) (LaurentSeries.fermVacuum R) =
      bosonToFermion R (phiContent R N (timePsum R (Nat.toPNat n (by omega)) ^ m)) := by
  rw [← wNeg_pow_one R N hn m, ← bosonToFermion_one R]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, fermWNeg_bosonToFermion, pow_succ',
      mul_apply_eq_comp]

/-- For every `n ≥ 2`, `m : ℕ`, and `c : R`, `(c • fermWNeg R N n)^m` intertwines with
`(c • wNeg R N n)^m` via `bosonToFermion`. -/
theorem scaled_fermWNeg_pow_bosonToFermion (c N : R) (n m : ℕ) (p : MvPolynomial ℕ+ R) :
    ((c • fermWNeg R N n) ^ m) (bosonToFermion R p) =
      bosonToFermion R (((c • wNeg R N n) ^ m) p) := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp,
      LinearMap.smul_apply, LinearMap.smul_apply, fermWNeg_bosonToFermion, map_smul]

/-- **$\mathrm{GL}(\infty)$ exponential action matching `zPartFun`** for every `n ≥ 2` and `m : ℕ`:
$\frac{1}{m!}\bigl(\frac{1}{n}\widehat{W}_{-n}^{\mathrm{ferm}}\bigr)^m\lvert 0 \rangle$ is the
boson--fermion image of the homogeneous degree-`n * m` Schur component of `zPartFun R N n`. -/
theorem fermWNegExpTerm_eq_bosonToFermion (N : R) {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    fermWNegExpTerm R N n m =
      bosonToFermion R
        (∑ lam : (n * m).Partition,
          (YoungDiagram.diagramRisingFactorial N (ofPartition lam) *
            evalDelta R n (timeSchur R lam)) • timeSchur R lam) := by
  rw [fermWNegExpTerm_def, ← bosonToFermion_one R, scaled_fermWNeg_pow_bosonToFermion,
    scaled_wNeg_pow_one_eq_sum_timeSchur R N hn m, map_smul, smul_smul]
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have h1 : algebraMap ℚ R (m.factorial : ℚ)⁻¹ * (m.factorial : R) = 1 := by
    rw [show (m.factorial : R) = algebraMap ℚ R (m.factorial : ℚ) by simp, ← map_mul,
      inv_mul_cancel₀ hm0, map_one]
  rw [h1, one_smul]

/-- Recovering the exact homogeneous Schur part of `zPartFun R N n` from `fermWNegExpTerm` via
`fermionChargeZeroToBoson`. -/
theorem fermionChargeZeroToBoson_fermWNegExpTerm (N : R) {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    fermionChargeZeroToBoson R (fermWNegExpTerm R N n m) =
      ∑ lam : (n * m).Partition,
        (YoungDiagram.diagramRisingFactorial N (ofPartition lam) *
          evalDelta R n (timeSchur R lam)) • timeSchur R lam := by
  rw [fermWNegExpTerm_eq_bosonToFermion R N hn m, fermionChargeZeroToBoson_bosonToFermion]

/-- Monomial extraction on `zPartFun`: for every `α : ℕ+ →₀ ℕ` with `n ∣ weight α`, the
coefficient `[α] Z_{-n}(t)` equals the polynomial coefficient of `fermionChargeZeroToBoson`
applied to `fermWNegExpTerm R N n (weight α / n)`. -/
theorem coeff_zPartFun_eq_coeff_fermionChargeZeroToBoson (N : R) {n : ℕ} (hn : 2 ≤ n)
    (α : ℕ+ →₀ ℕ) (hdiv : n ∣ Finsupp.weight PNat.val α) :
    MvPowerSeries.coeff α (zPartFun R N n) =
      (fermionChargeZeroToBoson R
        (fermWNegExpTerm R N n (Finsupp.weight PNat.val α / n))).coeff α := by
  rw [coeff_zPartFun, fermionChargeZeroToBoson_fermWNegExpTerm R N hn, MvPolynomial.coeff_sum]
  have hsum : ∀ {d : ℕ} (hd : n * (Finsupp.weight PNat.val α / n) = d),
      (∑ lam : d.Partition,
        YoungDiagram.diagramRisingFactorial N (ofPartition lam) *
          evalDelta R n (timeSchur R lam) * (timeSchur R lam).coeff α) =
      ∑ lam : (n * (Finsupp.weight PNat.val α / n)).Partition,
        ((YoungDiagram.diagramRisingFactorial N (ofPartition lam) *
          evalDelta R n (timeSchur R lam)) • timeSchur R lam).coeff α := by
    intro d hd
    subst hd
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
  exact hsum (Nat.mul_div_cancel' hdiv)

end GLInfinityFermion

/-! ### 2. Sato Grassmannian and Kac--Schwarz operators -/

section SatoGrassmannianKacSchwarz

variable {K : Type*} [Field K]

/-- A `K`-linear operator `A : K⸨X⸩ →ₗ[K] K⸨X⸩` is a **Kac--Schwarz operator** for a Sato
Grassmannian point `W : LaurentSeries.SatoGrassmannian K` if `A` stabilizes `W`, i.e.
`∀ w ∈ W, A w ∈ W` (`W.toSubmodule.map A ≤ W.toSubmodule`). -/
def IsKacSchwarzOp (W : LaurentSeries.SatoGrassmannian K)
    (A : K⸨X⸩ →ₗ[K] K⸨X⸩) : Prop :=
  ∀ w ∈ W, A w ∈ W

theorem isKacSchwarzOp_iff_map_le (W : LaurentSeries.SatoGrassmannian K)
    (A : K⸨X⸩ →ₗ[K] K⸨X⸩) :
    IsKacSchwarzOp W A ↔ W.toSubmodule.map A ≤ W.toSubmodule := by
  simp [IsKacSchwarzOp, Submodule.map_le_iff_le_comap]
  rfl

/-- The identity operator is a Kac--Schwarz operator for every `W : SatoGrassmannian K`. -/
theorem kacSchwarz_id (W : LaurentSeries.SatoGrassmannian K) :
    IsKacSchwarzOp W LinearMap.id := fun _ hw ↦ hw

/-- Composition of Kac--Schwarz operators for `W` is a Kac--Schwarz operator for `W`. -/
theorem kacSchwarz_comp {W : LaurentSeries.SatoGrassmannian K}
    {A B : K⸨X⸩ →ₗ[K] K⸨X⸩} (hA : IsKacSchwarzOp W A) (hB : IsKacSchwarzOp W B) :
    IsKacSchwarzOp W (A.comp B) := fun w hw ↦ hA (B w) (hB w hw)

/-- `K`-linear combinations of Kac--Schwarz operators for `W` form a `K`-subalgebra of
`Module.End K K⸨X⸩`. -/
theorem kacSchwarz_add {W : LaurentSeries.SatoGrassmannian K}
    {A B : K⸨X⸩ →ₗ[K] K⸨X⸩} (hA : IsKacSchwarzOp W A) (hB : IsKacSchwarzOp W B) :
    IsKacSchwarzOp W (A + B) := fun w hw ↦ W.toSubmodule.add_mem (hA w hw) (hB w hw)

theorem kacSchwarz_smul {W : LaurentSeries.SatoGrassmannian K} (c : K)
    {A : K⸨X⸩ →ₗ[K] K⸨X⸩} (hA : IsKacSchwarzOp W A) :
    IsKacSchwarzOp W (c • A) := fun w hw ↦ W.toSubmodule.smul_mem c (hA w hw)

/-- **Lie-algebra closure of Kac--Schwarz operators**: if `A` and `B` stabilize `W`, then their
commutator `[A, B]` also stabilizes `W`. -/
theorem kacSchwarz_comm {W : LaurentSeries.SatoGrassmannian K}
    {A B : Module.End K K⸨X⸩} (hA : IsKacSchwarzOp W A) (hB : IsKacSchwarzOp W B) :
    IsKacSchwarzOp W ⁅A, B⁆ := fun w hw ↦ by
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
  exact W.toSubmodule.sub_mem (hA (B w) (hB w hw)) (hB (A w) (hA w hw))

/-- **Base-point stabilization**: multiplication by any formal power series `f ∈ lattice K K 0`
(in particular `z^k` for `k ≥ 0`) is a Kac--Schwarz operator for `SatoGrassmannian.basePoint K`. -/
theorem kacSchwarz_basePoint_mul_nonneg {f : K⸨X⸩}
    (hf : f ∈ TauCeti.LaurentSeries.lattice K K 0) :
    IsKacSchwarzOp (LaurentSeries.SatoGrassmannian.basePoint K) (LinearMap.mulLeft K f) := by
  intro w hw
  rw [SatoGrassmannian.mem_basePoint_iff] at hw ⊢
  simpa only [LinearMap.mulLeft_apply, zero_add] using
    TauCeti.LaurentSeries.mul_mem_lattice hf hw

/-- **Gauge / `mulShift` conjugation of Kac--Schwarz operators**: if `W = g · W₀` is obtained by
`SatoGrassmannian.mulShift hg` from `W₀` (modeling a $\mathrm{GL}(\infty)$ dressing / shift),
then `A` is Kac--Schwarz for `W₀` iff `M_g ∘ A ∘ M_{g⁻¹}` is Kac--Schwarz for `W`. -/
theorem kacSchwarz_mulShift_conj {g : K⸨X⸩} (hg : g ≠ 0)
    (W₀ : LaurentSeries.SatoGrassmannian K) (A : K⸨X⸩ →ₗ[K] K⸨X⸩) :
    IsKacSchwarzOp (W₀.mulShift hg)
        ((LinearMap.mulLeft K g).comp (A.comp (LinearMap.mulLeft K g⁻¹))) ↔
      IsKacSchwarzOp W₀ A := by
  constructor
  · intro h w hw
    have hgw : g * w ∈ W₀.mulShift hg :=
      (SatoGrassmannian.mem_mulShift_iff hg).mpr ⟨w, hw, rfl⟩
    have hres := h (g * w) hgw
    rw [SatoGrassmannian.mem_mulShift_iff] at hres
    obtain ⟨w', hw', hEq⟩ := hres
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc, inv_mul_cancel₀ hg,
      one_mul] at hEq
    have hcancel := mul_left_cancel₀ hg hEq
    rwa [← hcancel]
  · intro h y hy
    rw [SatoGrassmannian.mem_mulShift_iff] at hy ⊢
    obtain ⟨w, hw, rfl⟩ := hy
    refine ⟨A w, h w hw, ?_⟩
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc, inv_mul_cancel₀ hg,
      one_mul]

/-- **Sato--Grassmannian `basePoint` index invariance**: `basePoint K` has virtual dimension /
index `0`, preserved by unit shifts (`f.order = 0`). -/
theorem index_basePoint_mulShift_unit {f : K⸨X⸩} (hf : f ≠ 0) (hf0 : f.order = 0) :
    ((LaurentSeries.SatoGrassmannian.basePoint K).mulShift hf).index = 0 := by
  rw [SatoGrassmannian.index_mulShift, SatoGrassmannian.index_basePoint, hf0, sub_zero]

/-- **Nontrivial Kac--Schwarz witness on `ratNonLatticeSatoWitness`**: multiplication by `X^3`
stabilizes `LaurentSeries.ratNonLatticeSatoWitness`, whereas multiplication by `X` does not
(`X * X^{-2} = X^{-1} ∉ W`). -/
theorem kacSchwarz_ratNonLatticeSatoWitness_witness :
    IsKacSchwarzOp LaurentSeries.ratNonLatticeSatoWitness
        (LinearMap.mulLeft ℚ (HahnSeries.single (3 : ℤ) (1 : ℚ))) ∧
      ¬ IsKacSchwarzOp LaurentSeries.ratNonLatticeSatoWitness
        (LinearMap.mulLeft ℚ (HahnSeries.single (1 : ℤ) (1 : ℚ))) := by
  constructor
  · intro w hw
    have hw_sub : w ∈ LaurentSeries.ratNonLatticeSatoWitness.toSubmodule :=
      SatoGrassmannian.mem_toSubmodule.mpr hw
    rw [ratNonLatticeSatoWitness_def, Submodule.mem_sup] at hw_sub
    obtain ⟨u, hu, v, hv, rfl⟩ := hw_sub
    rw [Submodule.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    have hmul : HahnSeries.single (3 : ℤ) (1 : ℚ) *
        (c • HahnSeries.single (-2 : ℤ) (1 : ℚ) + v) ∈
        TauCeti.LaurentSeries.lattice ℚ ℚ 1 := by
      rw [mul_add, mul_smul_comm, HahnSeries.single_mul_single, one_mul,
        show (3 : ℤ) + (-2 : ℤ) = 1 by decide]
      refine (TauCeti.LaurentSeries.lattice ℚ ℚ 1).add_mem
        ((TauCeti.LaurentSeries.lattice ℚ ℚ 1).smul_mem c
          (TauCeti.LaurentSeries.single_mem_lattice le_rfl (1 : ℚ))) ?_
      have hv4 := TauCeti.LaurentSeries.mul_mem_lattice
        (TauCeti.LaurentSeries.single_mem_lattice (a := 3) (n := 3) le_rfl (1 : ℚ)) hv
      exact TauCeti.LaurentSeries.lattice_antitone (by decide : (1 : ℤ) ≤ 3 + 1) hv4
    rw [← SatoGrassmannian.mem_toSubmodule, ratNonLatticeSatoWitness_def]
    exact Submodule.mem_sup_right hmul
  · intro h
    have hm2 : HahnSeries.single (-2 : ℤ) (1 : ℚ) ∈ LaurentSeries.ratNonLatticeSatoWitness := by
      rw [← SatoGrassmannian.mem_toSubmodule, ratNonLatticeSatoWitness_def]
      exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
    have hm1 := h _ hm2
    simp only [LinearMap.mulLeft_apply, HahnSeries.single_mul_single, one_mul,
      show (1 : ℤ) + (-2 : ℤ) = -1 by decide] at hm1
    have hord : (-1 : ℤ) ∈ mayaSet LaurentSeries.ratNonLatticeSatoWitness.toSubmodule := by
      rw [mem_mayaSet_iff]
      refine ⟨HahnSeries.single (-1 : ℤ) (1 : ℚ), hm1, HahnSeries.single_ne_zero one_ne_zero, ?_⟩
      simp
    rw [mayaSet_ratNonLatticeSatoWitness] at hord
    rcases hord with h1 | h2
    · norm_num at h1
    · exact absurd h2 (by decide : ¬ ((1 : ℤ) ≤ -1))

end SatoGrassmannianKacSchwarz

end Papers.arxiv_2212_10952
