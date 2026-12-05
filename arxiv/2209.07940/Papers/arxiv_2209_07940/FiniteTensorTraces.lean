module

public import PaperLib.Analysis.VonNeumannAlgebra.FiniteDimensional
public import Papers.arxiv_2209_07940.SynchronousTraces

import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import TauCeti.Analysis.CStarAlgebra.GNS.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Frei, "Connes implies Tsirelson:
   a simple proof", arXiv:2209.07940, https://arxiv.org/abs/2209.07940. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Finite-Dimensional Quotient Trace Characterization of $C_q^s(X \mid m)$

Formalizes Part 2 of Proposition `\ref{SYNC=TRACES}` (Section 3, `Ingredients.tex`) of
Alexander Frei's *"Connes implies Tsirelson: a simple proof"* (`arXiv:2209.07940`): a correlation
$p \in \mathbb{R}^{X \times X \times \mathrm{Fin}\, m \times \mathrm{Fin}\, m}$ lies in
$C_q^s(X \mid m)$ if and only if there exist a finite-dimensional unital C*-algebra $B$, a
surjective unital $*$-algebra homomorphism $q : C^*(X \mid m) \to_{\star\mathrm{alg}} B$, and a
tracial state $\tau_B$ on $B$ such that
$p(a, b \mid x, y) = \mathrm{Re}\,\tau_B(q(e(a \mid x) e(b \mid y)))$.

## Main declarations

- `Papers.«arxiv-2209.07940».exists_quotientTrace_of_mem_synchronousFiniteTensorCorrelations`:
  forward direction extracting a finite-dimensional C*-quotient and tracial state from any
  correlation in $C_q^s(X \mid m)$.
- `Papers.«arxiv-2209.07940».mem_synchronousFiniteTensorCorrelations_of_quotientTrace`:
  reverse direction realizing any finite-dimensional quotient tracial two-moment table in
  $C_q^s(X \mid m)$ via spatial Artin--Wedderburn decomposition of the GNS von Neumann algebra.
- `Papers.«arxiv-2209.07940».mem_synchronousFiniteTensorCorrelations_iff_exists_quotientTrace`:
  Proposition `\ref{SYNC=TRACES}` (Part 2).

## Source correspondence

- `Ingredients.tex`, Section 3, Proposition `\ref{SYNC=TRACES}`:
  finite-dimensional quotient trace characterization of finite-dimensional synchronous
  correlations.
-/

@[expose] public noncomputable section

open scoped BigOperators CStarAlgebra ComplexOrder InnerProductSpace Matrix
open CStarAlgebra

namespace Papers.arxiv_2209_07940

section FiniteDimensionalQuotientCharacterization

/-- Every finite-dimensional synchronous quantum correlation `p ∈ C_q^s(X | m)` arises from a
tracial state on a finite-dimensional C*-quotient `B = C*(X | m) ⧸ I` restricted to two-moments.
-/
theorem exists_quotientTrace_of_mem_synchronousFiniteTensorCorrelations {X : Type*} (m : ℕ)
    [NeZero m] {p : BipartiteCorrelation X X (Fin m) (Fin m)}
    (hp : p ∈ SynchronousFiniteTensorCorrelations X m) :
    ∃ (B : Type) (_ : CStarAlgebra B) (_ : PartialOrder B) (_ : StarOrderedRing B)
      (_ : FiniteDimensional ℂ B) (q : PlayerAlgebra X m →⋆ₐ[ℂ] B) (τ : B →ₚ[ℂ] ℂ),
      Function.Surjective q ∧ τ.IsTracialState ∧ p = quotientTwoMomentCorrelation m q τ := by
  obtain ⟨⟨dA, dB, _, _, E, F, ξ, hE, hF, hξ, rfl⟩, hsync⟩ := hp
  let H := EuclideanSpace ℂ (Fin dA × Fin dB)
  let E' : X → Fin m → H →L[ℂ] H := fun x a ↦ tensorLeftCLM (E x a)
  let F' : X → Fin m → H →L[ℂ] H := fun y b ↦ tensorRightCLM (F y b)
  have hE' : IsCompletePVMSystem H E' := isCompletePVMSystem_tensorLeftCLM hE
  have hF' : IsCompletePVMSystem H F' := isCompletePVMSystem_tensorRightCLM hF
  have hcomm' : ∀ x y a b, E' x a * F' y b = F' y b * E' x a :=
    fun x y a b ↦ tensorLeftCLM_mul_tensorRightCLM (E x a) (F y b)
  have heq : ∀ x a, E' x a ξ = F' x a ξ :=
    eq_apply_of_commute_completePVM hE' hF' hcomm' hsync
  let φ : PlayerAlgebra X m →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)) :=
    playerAlgebraLift X m ⟨E, isCompletePVMSystem_toPVM hE⟩
  have hφ_gen : ∀ x a, φ (playerGen x a) = E x a :=
    playerAlgebraLift_apply X m ⟨E, isCompletePVMSystem_toPVM hE⟩
  let π : PlayerAlgebra X m →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    playerAlgebraLift X m ⟨E', isCompletePVMSystem_toPVM hE'⟩
  have hπ_gen : ∀ x a, π (playerGen x a) = E' x a :=
    playerAlgebraLift_apply X m ⟨E', isCompletePVMSystem_toPVM hE'⟩
  have hπ_eq : ∀ u : PlayerAlgebra X m, π u = tensorLeftCLM (φ u) := by
    have hcomp : π =
        { toFun := fun u ↦ tensorLeftCLM (φ u)
          map_one' := by simp
          map_mul' := fun u v ↦ by simp [tensorLeftCLM_mul]
          map_zero' := by simp
          map_add' := fun u v ↦ by simp [tensorLeftCLM_add]
          commutes' := fun c ↦ by
            change tensorLeftCLM (φ (algebraMap ℂ (PlayerAlgebra X m) c)) =
              algebraMap ℂ (H →L[ℂ] H) c
            rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one,
              Algebra.algebraMap_eq_smul_one, tensorLeftCLM_smul, tensorLeftCLM_one]
          map_star' := fun u ↦ by
            change tensorLeftCLM (φ (star u)) = star (tensorLeftCLM (φ u))
            rw [map_star, tensorLeftCLM_star] } := by
      refine playerAlgebraHom_ext fun x a ↦ ?_
      change π (playerGen x a) = tensorLeftCLM (φ (playerGen x a))
      rw [hπ_gen, hφ_gen]
    exact DFunLike.congr_fun hcomp
  let τ₀ : PlayerAlgebra X m →ₚ[ℂ] ℂ := vectorPositiveMap π ξ
  have hτ₀_tr : τ₀.IsTracialState :=
    isTracialState_vectorState_of_commute π F' (fun y b ↦ hF'.1 y b)
      (fun x y a b ↦ by rw [hπ_gen x a]; exact hcomm' x y a b) hξ
      (fun x a ↦ by rw [hπ_gen x a]; exact heq x a)
  let B : Type := φ.range
  have hB_closed :
      IsClosed (φ.range : Set (EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))) :=
    (Subalgebra.toSubmodule φ.range.toSubalgebra).isClosed_of_finiteDimensional
  have _ : CompleteSpace B := hB_closed.completeSpace_coe
  let instCS : CStarAlgebra B := {}
  let instPO : PartialOrder B := CStarAlgebra.spectralOrder B
  let instSOR : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  let fB : B →ₗ[ℂ] (EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)) :=
    { toFun := Subtype.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hB_fin : FiniteDimensional ℂ B := FiniteDimensional.of_injective fB Subtype.val_injective
  let q : PlayerAlgebra X m →⋆ₐ[ℂ] B := φ.rangeRestrict
  have hq_surj : Function.Surjective q := φ.rangeRestrict_surjective
  let τLinear : B →ₗ[ℂ] ℂ :=
    { toFun := fun b ↦ ⟪ξ, tensorLeftCLM b.1 ξ⟫_ℂ
      map_add' := fun b₁ b₂ ↦ by
        change ⟪ξ, tensorLeftCLM (b₁.1 + b₂.1) ξ⟫_ℂ =
          ⟪ξ, tensorLeftCLM b₁.1 ξ⟫_ℂ + ⟪ξ, tensorLeftCLM b₂.1 ξ⟫_ℂ
        rw [tensorLeftCLM_add, add_apply, inner_add_right]
      map_smul' := fun c b ↦ by
        change ⟪ξ, tensorLeftCLM (c • b.1) ξ⟫_ℂ = c * ⟪ξ, tensorLeftCLM b.1 ξ⟫_ℂ
        rw [tensorLeftCLM_smul, smul_apply, inner_smul_right] }
  have hτLinear_q : ∀ u : PlayerAlgebra X m, τLinear (q u) = τ₀ u := fun u ↦ by
    change ⟪ξ, tensorLeftCLM (φ u) ξ⟫_ℂ = ⟪ξ, π u ξ⟫_ℂ
    rw [hπ_eq u]
  let τ : B →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀ τLinear fun x hx ↦ by
      obtain ⟨r, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
      obtain ⟨u, rfl⟩ := hq_surj r
      change 0 ≤ τLinear (star (q u) * q u)
      rw [← map_star, ← map_mul, hτLinear_q]
      exact τ₀.map_nonneg (star_mul_self_nonneg u)
  have hτ_q : ∀ u : PlayerAlgebra X m, τ (q u) = τ₀ u := hτLinear_q
  have hτ_tr : τ.IsTracialState := by
    refine ⟨?_, fun b₁ b₂ ↦ ?_⟩
    · rw [← map_one q, hτ_q, hτ₀_tr.map_one]
    · obtain ⟨u₁, rfl⟩ := hq_surj b₁
      obtain ⟨u₂, rfl⟩ := hq_surj b₂
      rw [← map_mul, ← map_mul, hτ_q, hτ_q, hτ₀_tr.map_mul_comm]
  refine ⟨B, instCS, instPO, instSOR, hB_fin, q, τ, hq_surj, hτ_tr, ?_⟩
  ext x y a b
  rw [pvmCorrelationTable_apply]
  change (⟪ξ, (E' x a * F' y b) ξ⟫_ℂ).re = (τ (q (playerGen x a * playerGen y b))).re
  rw [hτ_q]
  congr 1
  change ⟪ξ, (E' x a * F' y b) ξ⟫_ℂ = ⟪ξ, π (playerGen x a * playerGen y b) ξ⟫_ℂ
  rw [map_mul, hπ_gen x a, hπ_gen y b, mul_apply_eq_comp, mul_apply_eq_comp, heq y b]

private lemma finiteDimensional_gns_of_finiteDimensional {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [FiniteDimensional ℂ B] (τ : B →ₚ[ℂ] ℂ) :
    FiniteDimensional ℂ τ.GNS := by
  let f : B →ₗ[ℂ] τ.GNS := τ.toGNS.toLinearMap
  have hclosed : IsClosed (LinearMap.range f : Set τ.GNS) :=
    (LinearMap.range f).isClosed_of_finiteDimensional
  have hrange : LinearMap.range f = ⊤ := by
    rw [← SetLike.coe_set_eq, Submodule.top_coe, ← hclosed.closure_eq]
    exact τ.denseRange_toGNS.closure_eq
  exact FiniteDimensional.of_surjective f (LinearMap.range_eq_top.mp hrange)

private def blockEntryAux {r : ℕ} (n : Fin r → ℕ)
    (C : ∀ k : Fin r, Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    (Σ k : Fin r, Fin (n k)) → (Σ k : Fin r, Fin (n k)) → ℂ
  | ⟨k₁, i₁⟩, ⟨k₂, i₂⟩ => if h : k₁ = k₂ then C k₁ i₁ (h ▸ i₂) else 0

private lemma blockEntryAux_diag {r : ℕ} (n : Fin r → ℕ)
    (C : ∀ k : Fin r, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (k : Fin r) (i j : Fin (n k)) :
    blockEntryAux n C ⟨k, i⟩ ⟨k, j⟩ = C k i j :=
  dite_eq_left rfl

private lemma blockEntryAux_ne {r : ℕ} (n : Fin r → ℕ)
    (C : ∀ k : Fin r, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    {k₁ k₂ : Fin r} (hk : k₁ ≠ k₂) (i₁ : Fin (n k₁)) (i₂ : Fin (n k₂)) :
    blockEntryAux n C ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ = 0 :=
  dite_eq_right hk

private def blockEntry {r d : ℕ} (n : Fin r → ℕ)
    (eIdx : (Σ k : Fin r, Fin (n k)) ≃ Fin d)
    (C : ∀ k : Fin r, Matrix (Fin (n k)) (Fin (n k)) ℂ) (p q : Fin d) : ℂ :=
  blockEntryAux n C (eIdx.symm p) (eIdx.symm q)

private lemma blockEntry_eq_of_eq {r d : ℕ} (n : Fin r → ℕ)
    (eIdx : (Σ k : Fin r, Fin (n k)) ≃ Fin d)
    (C : ∀ k : Fin r, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (p q : Fin d) (k : Fin r) (i j : Fin (n k))
    (hp : eIdx.symm p = ⟨k, i⟩) (hq : eIdx.symm q = ⟨k, j⟩) :
    blockEntry n eIdx C p q = C k i j := by
  rw [blockEntry, hp, hq, blockEntryAux_diag]

private lemma blockEntry_eq_zero_of_ne {r d : ℕ} (n : Fin r → ℕ)
    (eIdx : (Σ k : Fin r, Fin (n k)) ≃ Fin d)
    (C : ∀ k : Fin r, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (p q : Fin d) {kp kq : Fin r} (hk : kp ≠ kq) (ip : Fin (n kp)) (iq : Fin (n kq))
    (hp : eIdx.symm p = ⟨kp, ip⟩) (hq : eIdx.symm q = ⟨kq, iq⟩) :
    blockEntry n eIdx C p q = 0 := by
  rw [blockEntry, hp, hq, blockEntryAux_ne n C hk]

@[simp]
private lemma blockEntry_zero {r d : ℕ} (n : Fin r → ℕ)
    (eIdx : (Σ k : Fin r, Fin (n k)) ≃ Fin d) (p q : Fin d) :
    blockEntry n eIdx (fun _ ↦ 0) p q = 0 := by
  rcases hp : eIdx.symm p with ⟨kp, ip⟩
  rcases hq : eIdx.symm q with ⟨kq, iq⟩
  by_cases hk : kp = kq
  · subst hk
    rw [blockEntry_eq_of_eq n eIdx (fun _ ↦ 0) p q kp ip iq hp hq, Matrix.zero_apply]
  · exact blockEntry_eq_zero_of_ne n eIdx (fun _ ↦ 0) p q hk ip iq hp hq

private lemma star_blockEntry {r d : ℕ} (n : Fin r → ℕ)
    (eIdx : (Σ k : Fin r, Fin (n k)) ≃ Fin d)
    (C : ∀ k : Fin r, Matrix (Fin (n k)) (Fin (n k)) ℂ) (p q : Fin d) :
    starRingEnd ℂ (blockEntry n eIdx (fun k ↦ star (C k)) p q) = blockEntry n eIdx C q p := by
  rcases hp : eIdx.symm p with ⟨kp, ip⟩
  rcases hq : eIdx.symm q with ⟨kq, iq⟩
  by_cases hk : kp = kq
  · subst hk
    rw [blockEntry_eq_of_eq n eIdx (fun k ↦ star (C k)) p q kp ip iq hp hq,
      blockEntry_eq_of_eq n eIdx C q p kp iq ip hq hp]
    simp [Matrix.star_apply]
  · rw [blockEntry_eq_zero_of_ne n eIdx (fun k ↦ star (C k)) p q hk ip iq hp hq,
      blockEntry_eq_zero_of_ne n eIdx C q p (Ne.symm hk) iq ip hq hp, map_zero]

private def blockDiagCLM {r d : ℕ} (n : Fin r → ℕ)
    (eIdx : (Σ k : Fin r, Fin (n k)) ≃ Fin d)
    (C : ∀ k : Fin r, Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.of (blockEntry n eIdx C)))

private lemma blockDiagCLM_apply {r d : ℕ} (n : Fin r → ℕ)
    (eIdx : (Σ k : Fin r, Fin (n k)) ≃ Fin d)
    (C : ∀ k : Fin r, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (v : EuclideanSpace ℂ (Fin d)) (p : Fin d) :
    blockDiagCLM n eIdx C v p = ∑ q : Fin d, blockEntry n eIdx C p q * v q :=
  rfl

private lemma blockDiagCLM_one {r d : ℕ} (n : Fin r → ℕ)
    (eIdx : (Σ k : Fin r, Fin (n k)) ≃ Fin d) :
    blockDiagCLM n eIdx (fun _ ↦ 1) = 1 := by
  ext v p
  rw [blockDiagCLM_apply, one_apply_eq_self]
  rcases hp : eIdx.symm p with ⟨kp, ip⟩
  have hterm (q : Fin d) :
      blockEntry n eIdx (fun _ ↦ 1) p q * v q = if q = p then v p else 0 := by
    by_cases hqp : q = p
    · subst hqp
      rw [blockEntry_eq_of_eq n eIdx (fun _ ↦ 1) q q kp ip ip hp hp]
      simp
    · rw [ite_eq_right hqp]
      rcases hq : eIdx.symm q with ⟨kq, iq⟩
      by_cases hk : kp = kq
      · subst hk
        rw [blockEntry_eq_of_eq n eIdx (fun _ ↦ 1) p q kp ip iq hp hq]
        have hij : ip ≠ iq := by
          intro h2
          subst h2
          exact hqp (eIdx.symm.injective (hp.trans hq.symm)).symm
        simp [Matrix.one_apply_ne hij]
      · rw [blockEntry_eq_zero_of_ne n eIdx (fun _ ↦ 1) p q hk ip iq hp hq, zero_mul]
  simp_rw [hterm]
  simp

private lemma blockDiagCLM_mul {r d : ℕ} (n : Fin r → ℕ)
    (eIdx : (Σ k : Fin r, Fin (n k)) ≃ Fin d)
    (C D : ∀ k : Fin r, Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    blockDiagCLM n eIdx (fun k ↦ C k * D k) =
      blockDiagCLM n eIdx C * blockDiagCLM n eIdx D := by
  ext v p
  rw [blockDiagCLM_apply, mul_apply_eq_comp, blockDiagCLM_apply]
  simp_rw [blockDiagCLM_apply, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_mul]
  congr 1
  rcases hp : eIdx.symm p with ⟨kp, ip⟩
  rcases hs : eIdx.symm s with ⟨ks, is⟩
  by_cases hks : kp = ks
  · subst hks
    rw [blockEntry_eq_of_eq n eIdx (fun k ↦ C k * D k) p s kp ip is hp hs, Matrix.mul_apply,
      ← Fintype.sum_bijective eIdx eIdx.bijective
        (fun iq : Σ k : Fin r, Fin (n k) ↦
          blockEntry n eIdx C p (eIdx iq) * blockEntry n eIdx D (eIdx iq) s)
        (fun q : Fin d ↦ blockEntry n eIdx C p q * blockEntry n eIdx D q s)
        (fun _ ↦ rfl)]
    symm
    rw [Fintype.sum_sigma, Finset.sum_eq_single kp
      (fun k _ hk ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [blockEntry_eq_zero_of_ne n eIdx C p (eIdx ⟨k, j⟩) hk.symm ip j hp
          (eIdx.symm_apply_apply _), zero_mul])
      (fun hk ↦ (hk (Finset.mem_univ kp)).elim)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [blockEntry_eq_of_eq n eIdx C p (eIdx ⟨kp, j⟩) kp ip j hp (eIdx.symm_apply_apply _),
      blockEntry_eq_of_eq n eIdx D (eIdx ⟨kp, j⟩) s kp j is (eIdx.symm_apply_apply _) hs]
  · rw [blockEntry_eq_zero_of_ne n eIdx (fun k ↦ C k * D k) p s hks ip is hp hs]
    refine (Finset.sum_eq_zero fun q _ ↦ ?_).symm
    rcases hq : eIdx.symm q with ⟨kq, iq⟩
    by_cases hpq : kp = kq
    · have hqs : kq ≠ ks := hpq ▸ hks
      rw [blockEntry_eq_zero_of_ne n eIdx D q s hqs iq is hq hs, mul_zero]
    · rw [blockEntry_eq_zero_of_ne n eIdx C p q hpq ip iq hp hq, zero_mul]

private lemma blockDiagCLM_star {r d : ℕ} (n : Fin r → ℕ)
    (eIdx : (Σ k : Fin r, Fin (n k)) ≃ Fin d)
    (C : ∀ k : Fin r, Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    star (blockDiagCLM n eIdx C) = blockDiagCLM n eIdx (fun k ↦ star (C k)) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro v u
  simp only [PiLp.inner_apply, blockDiagCLM_apply, RCLike.inner_apply, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [star_blockEntry]
  ring

private lemma isCompletePVMSystem_blockDiagCLM_of_matrix {X : Type*} {m r d : ℕ} (n : Fin r → ℕ)
    (eIdx : (Σ k : Fin r, Fin (n k)) ≃ Fin d)
    (M : X → Fin m → ∀ k : Fin r, Matrix (Fin (n k)) (Fin (n k)) ℂ)
    (hidem : ∀ x a k, M x a k * M x a k = M x a k)
    (hstar : ∀ x a k, star (M x a k) = M x a k)
    (horth : ∀ x a₁ a₂ k, a₁ ≠ a₂ → M x a₁ k * M x a₂ k = 0)
    (hsum : ∀ x k, ∑ a : Fin m, M x a k = 1) :
    IsCompletePVMSystem (EuclideanSpace ℂ (Fin d)) (fun x a ↦ blockDiagCLM n eIdx (M x a)) := by
  refine ⟨fun x a ↦ ⟨?_, ?_⟩, fun x a₁ a₂ hne ↦ ?_, fun x ↦ ?_⟩
  · change blockDiagCLM n eIdx (M x a) * blockDiagCLM n eIdx (M x a) = _
    rw [← blockDiagCLM_mul]
    congr 1
    funext k
    exact hidem x a k
  · change star (blockDiagCLM n eIdx (M x a)) = blockDiagCLM n eIdx (M x a)
    rw [blockDiagCLM_star]
    congr 1
    funext k
    exact hstar x a k
  · change blockDiagCLM n eIdx (M x a₁) * blockDiagCLM n eIdx (M x a₂) = 0
    rw [← blockDiagCLM_mul]
    simp_rw [horth x a₁ a₂ _ hne]
    ext v p
    simp [blockDiagCLM_apply]
  · ext v p
    rw [sum_apply, one_apply_eq_self]
    have h1v : v p = blockDiagCLM n eIdx (fun _ ↦ 1) v p := by
      rw [blockDiagCLM_one]
      rfl
    have hsum_v : (∑ a : Fin m, blockDiagCLM n eIdx (M x a) v) p =
        ∑ a : Fin m, blockDiagCLM n eIdx (M x a) v p := by
      simp
    rw [hsum_v, h1v]
    change ∑ a : Fin m, ∑ s : Fin d, blockEntry n eIdx (M x a) p s * v s =
      ∑ s : Fin d, blockEntry n eIdx (fun _ ↦ 1) p s * v s
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    rcases hp : eIdx.symm p with ⟨kp, ip⟩
    rcases hs : eIdx.symm s with ⟨ks, is⟩
    by_cases hks : kp = ks
    · subst hks
      rw [blockEntry_eq_of_eq n eIdx (fun _ ↦ 1) p s kp ip is hp hs]
      have hterm_a : ∀ a : Fin m, blockEntry n eIdx (M x a) p s = M x a kp ip is :=
        fun a ↦ blockEntry_eq_of_eq n eIdx (M x a) p s kp ip is hp hs
      simp_rw [hterm_a]
      rw [← Matrix.sum_apply, hsum x kp]
    · rw [blockEntry_eq_zero_of_ne n eIdx (fun _ ↦ 1) p s hks ip is hp hs]
      exact Finset.sum_eq_zero fun a _ ↦
        blockEntry_eq_zero_of_ne n eIdx (M x a) p s hks ip is hp hs

private def diagVec {r d : ℕ} (n : Fin r → ℕ)
    (eIdx : (Σ k : Fin r, Fin (n k)) ≃ Fin d) (w : Fin r → ℝ) :
    EuclideanSpace ℂ (Fin d × Fin d) :=
  WithLp.toLp 2 fun p ↦ if p.1 = p.2 then ((Real.sqrt (w (eIdx.symm p.1).1) : ℝ) : ℂ) else 0

private lemma norm_diagVec {r d : ℕ} (n : Fin r → ℕ)
    (eIdx : (Σ k : Fin r, Fin (n k)) ≃ Fin d) (w : Fin r → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hw_sum : ∑ k : Fin r, (n k : ℝ) * w k = 1) :
    ‖diagVec n eIdx w‖ = 1 := by
  have hsq : ‖diagVec n eIdx w‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (p : Fin d × Fin d) :
        ‖diagVec n eIdx w p‖ ^ 2 = if p.1 = p.2 then w (eIdx.symm p.1).1 else 0 := by
      by_cases hp : p.1 = p.2
      · simp [diagVec, hp, Real.sq_sqrt (hw _)]
      · simp [diagVec, hp]
    simp_rw [hterm, Fintype.sum_prod_type]
    have hdiag_sum :
        (∑ x : Fin d, ∑ y : Fin d, if x = y then w (eIdx.symm x).1 else 0) =
        ∑ x : Fin d, w (eIdx.symm x).1 :=
      Finset.sum_congr rfl fun x _ ↦ by simp
    have heqv : (∑ x : Fin d, w (eIdx.symm x).1) = ∑ idx : Σ k, Fin (n k), w idx.1 :=
      (Fintype.sum_equiv eIdx (fun idx : Σ k, Fin (n k) ↦ w idx.1)
        (fun x : Fin d ↦ w (eIdx.symm x).1) fun idx ↦ by simp).symm
    rw [hdiag_sum, heqv, Fintype.sum_sigma]
    simpa [Finset.sum_const, nsmul_eq_mul] using hw_sum
  nlinarith [norm_nonneg (diagVec n eIdx w)]

private lemma inner_blockDiagCLM_diagVec {r d : ℕ} (n : Fin r → ℕ)
    (eIdx : (Σ k : Fin r, Fin (n k)) ≃ Fin d) (w : Fin r → ℝ) (hw : ∀ k, 0 ≤ w k)
    (A B : ∀ k : Fin r, Matrix (Fin (n k)) (Fin (n k)) ℂ) :
    ⟪diagVec n eIdx w,
      (tensorLeftCLM (dB := d) (blockDiagCLM n eIdx A) *
        tensorRightCLM (dA := d) (blockDiagCLM n eIdx B))
        (diagVec n eIdx w)⟫_ℂ =
      ∑ k : Fin r, ((w k : ℝ) : ℂ) * ∑ i : Fin (n k), ∑ j : Fin (n k), A k i j * B k i j := by
  have hright (i p₂ : Fin d) :
      tensorRightCLM (dA := d) (blockDiagCLM n eIdx B) (diagVec n eIdx w) (i, p₂) =
        blockEntry n eIdx B p₂ i * ((Real.sqrt (w (eIdx.symm i).1) : ℝ) : ℂ) := by
    rw [tensorRightCLM_apply]
    change (blockDiagCLM n eIdx B (WithLp.toLp 2 fun j ↦ diagVec n eIdx w (i, j))) p₂ = _
    rw [blockDiagCLM_apply, Finset.sum_eq_single i
      (fun j _ hji ↦ by simp [diagVec, hji.symm]) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    simp [diagVec]
  have hact (p₁ p₂ : Fin d) :
      (tensorLeftCLM (dB := d) (blockDiagCLM n eIdx A) *
        tensorRightCLM (dA := d) (blockDiagCLM n eIdx B))
        (diagVec n eIdx w) (p₁, p₂) =
      ∑ s : Fin d, blockEntry n eIdx A p₁ s * blockEntry n eIdx B p₂ s *
        ((Real.sqrt (w (eIdx.symm s).1) : ℝ) : ℂ) := by
    rw [mul_apply_eq_comp, tensorLeftCLM_apply]
    change (blockDiagCLM n eIdx A (WithLp.toLp 2 fun i ↦
      tensorRightCLM (dA := d) (blockDiagCLM n eIdx B) (diagVec n eIdx w) (i, p₂))) p₁ = _
    rw [blockDiagCLM_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hright s p₂, mul_assoc]
  have hsum_d :
      ⟪diagVec n eIdx w,
        (tensorLeftCLM (dB := d) (blockDiagCLM n eIdx A) *
          tensorRightCLM (dA := d) (blockDiagCLM n eIdx B))
          (diagVec n eIdx w)⟫_ℂ =
      ∑ p : Fin d, ∑ s : Fin d,
        ((Real.sqrt (w (eIdx.symm p).1) : ℝ) : ℂ) *
          (blockEntry n eIdx A p s * blockEntry n eIdx B p s *
            ((Real.sqrt (w (eIdx.symm s).1) : ℝ) : ℂ)) := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.sum_eq_single p₁
      (fun p₂ _ hp₂ ↦ by simp [diagVec, hp₂.symm])
      (fun hp₁ ↦ (hp₁ (Finset.mem_univ p₁)).elim)]
    rw [hact p₁ p₁]
    simp [diagVec, Finset.mul_sum, mul_comm]
  have heqv_outer :
      (∑ p : Fin d, ∑ s : Fin d,
        ((Real.sqrt (w (eIdx.symm p).1) : ℝ) : ℂ) *
          (blockEntry n eIdx A p s * blockEntry n eIdx B p s *
            ((Real.sqrt (w (eIdx.symm s).1) : ℝ) : ℂ))) =
      ∑ ip : Σ k, Fin (n k), ∑ is : Σ k, Fin (n k),
        ((Real.sqrt (w ip.1) : ℝ) : ℂ) *
          (blockEntry n eIdx A (eIdx ip) (eIdx is) * blockEntry n eIdx B (eIdx ip) (eIdx is) *
            ((Real.sqrt (w is.1) : ℝ) : ℂ)) := by
    rw [(Fintype.sum_equiv eIdx _ _ fun _ ↦ rfl).symm]
    refine Finset.sum_congr rfl fun ip _ ↦ ?_
    rw [(Fintype.sum_equiv eIdx _ _ fun _ ↦ rfl).symm]
    simp only [Equiv.symm_apply_apply]
  rw [hsum_d, heqv_outer, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Fintype.sum_sigma, Finset.sum_eq_single k₁
    (fun k₂ _ hk₂ ↦ Finset.sum_eq_zero fun i₂ _ ↦ by
      rw [blockEntry_eq_zero_of_ne n eIdx A (eIdx ⟨k₁, i₁⟩) (eIdx ⟨k₂, i₂⟩) hk₂.symm i₁ i₂
        (eIdx.symm_apply_apply _) (eIdx.symm_apply_apply _), zero_mul, zero_mul, mul_zero])
    (fun hk₁ ↦ (hk₁ (Finset.mem_univ k₁)).elim)]
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [blockEntry_eq_of_eq n eIdx A (eIdx ⟨k₁, i₁⟩) (eIdx ⟨k₁, i₂⟩) k₁ i₁ i₂
      (eIdx.symm_apply_apply _) (eIdx.symm_apply_apply _),
    blockEntry_eq_of_eq n eIdx B (eIdx ⟨k₁, i₁⟩) (eIdx ⟨k₁, i₂⟩) k₁ i₁ i₂
      (eIdx.symm_apply_apply _) (eIdx.symm_apply_apply _)]
  have hsqrt : ((Real.sqrt (w k₁) : ℝ) : ℂ) * ((Real.sqrt (w k₁) : ℝ) : ℂ) =
      ((w k₁ : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (hw k₁)
  calc ((Real.sqrt (w k₁) : ℝ) : ℂ) *
        (A k₁ i₁ i₂ * B k₁ i₁ i₂ * ((Real.sqrt (w k₁) : ℝ) : ℂ))
      = (((Real.sqrt (w k₁) : ℝ) : ℂ) * ((Real.sqrt (w k₁) : ℝ) : ℂ)) *
          (A k₁ i₁ i₂ * B k₁ i₁ i₂) := by ring
    _ = ((w k₁ : ℝ) : ℂ) * (A k₁ i₁ i₂ * B k₁ i₁ i₂) := by rw [hsqrt]

private lemma coe_sum_vna {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (M : VonNeumannAlgebra K) {ι : Type*} (s : Finset ι) (f : ι → M) :
    ((∑ i ∈ s, f i : M) : K →L[ℂ] K) = ∑ i ∈ s, (f i : K →L[ℂ] K) := by
  classical
  refine Finset.induction_on s (by simp) fun a t hat ih ↦ ?_
  simp only [Finset.sum_insert hat]
  change ((f a : M) : K →L[ℂ] K) + ((∑ i ∈ t, f i : M) : K →L[ℂ] K) = _
  rw [ih]

private lemma exists_synchronousFiniteTensor_of_vnaTrace {X K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (M : VonNeumannAlgebra K)
    [FiniteDimensional ℂ M] (m : ℕ) [NeZero m] (φM : PlayerAlgebra X m →⋆ₐ[ℂ] M)
    (τM : M →ₗ[ℂ] ℂ) (hτM_one : τM 1 = 1) (hτM_comm : ∀ T₁ T₂ : M, τM (T₁ * T₂) = τM (T₂ * T₁))
    (hτM_nonneg : ∀ T : M, 0 ≤ τM (star T * T)) :
    (fun x y a b ↦ (τM (φM (playerGen x a * playerGen y b))).re) ∈
      FiniteTensorCorrelations X X (Fin m) (Fin m) := by
  classical
  obtain ⟨r, z, hz_min, _, hz_sum⟩ := M.exists_central_decomp_of_finiteDimensional
  choose n hn v hvM hmin hinit horth hsum hexp using
    fun k : Fin r ↦ VonNeumannAlgebra.exists_matrixUnits_of_isMinimalProj_center (hz_min k)
  let u : ∀ k : Fin r, Fin (n k) → Fin (n k) → K →L[ℂ] K :=
    fun k i j ↦ v k i * star (v k j)
  have huM : ∀ k i j, u k i j ∈ M :=
    fun k i j ↦ mul_mem (hvM k i) (star_mem (hvM k j))
  have hu_mul : ∀ k (a b c d : Fin (n k)),
      u k a b * u k c d = if b = c then u k a d else 0 := by
    intro k a b c d
    have hv_init : ∀ i, star (v k i) * v k i = star (v k ⟨0, hn k⟩) * v k ⟨0, hn k⟩ := hinit k
    have he0 : IsStarProjection (star (v k ⟨0, hn k⟩) * v k ⟨0, hn k⟩) := (hmin k).2.1
    have hinit_right : ∀ i, v k i * (star (v k ⟨0, hn k⟩) * v k ⟨0, hn k⟩) = v k i := by
      intro i
      let z0 := v k i * (1 - star (v k ⟨0, hn k⟩) * v k ⟨0, hn k⟩)
      have h0 : star z0 * z0 = 0 := by
        simp only [z0, star_mul, star_sub, star_one, he0.isSelfAdjoint.star_eq, mul_assoc]
        rw [← mul_assoc (star (v k i)), hv_init i, mul_sub, mul_one, he0.isIdempotentElem.eq,
          sub_self, mul_zero]
      have hn0 : ‖star z0 * z0‖ = ‖z0‖ * ‖z0‖ := CStarRing.norm_star_mul_self
      rw [h0, norm_zero, ← sq] at hn0
      have hsub : z0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn0.symm)
      change v k i * (1 - star (v k ⟨0, hn k⟩) * v k ⟨0, hn k⟩) = 0 at hsub
      rw [mul_sub, mul_one, sub_eq_zero] at hsub
      exact hsub.symm
    by_cases hbc : b = c
    · subst hbc
      rw [ite_eq_left rfl]
      calc (v k a * star (v k b)) * (v k b * star (v k d))
          = v k a * (star (v k b) * v k b) * star (v k d) := by simp [mul_assoc]
        _ = v k a * star (v k d) := by rw [hv_init b, hinit_right a]
    · rw [ite_eq_right hbc]
      calc (v k a * star (v k b)) * (v k c * star (v k d))
          = v k a * (star (v k b) * v k c) * star (v k d) := by simp [mul_assoc]
        _ = 0 := by rw [horth k b c hbc, mul_zero, zero_mul]
  let i0 : ∀ k : Fin r, Fin (n k) := fun k ↦ ⟨0, hn k⟩
  have hτ_u : ∀ k (i j : Fin (n k)),
      τM ⟨u k i j, huM k i j⟩ =
        if i = j then τM ⟨u k (i0 k) (i0 k), huM k (i0 k) (i0 k)⟩ else 0 := by
    intro k i j
    have hsplit : (⟨u k i j, huM k i j⟩ : M) =
        ⟨u k i (i0 k), huM k i (i0 k)⟩ * ⟨u k (i0 k) j, huM k (i0 k) j⟩ :=
      Subtype.ext (by simp [hu_mul])
    rw [hsplit, hτM_comm]
    have hback : (⟨u k (i0 k) j, huM k (i0 k) j⟩ * ⟨u k i (i0 k), huM k i (i0 k)⟩ : M) =
        if i = j then ⟨u k (i0 k) (i0 k), huM k (i0 k) (i0 k)⟩ else 0 := by
      by_cases hij : i = j
      · subst hij
        exact Subtype.ext (by simp [hu_mul])
      · rw [ite_eq_right hij]
        exact Subtype.ext (by simp [hu_mul, Ne.symm hij])
    rw [hback]
    by_cases hij : i = j <;> simp [hij]
  let w : Fin r → ℝ := fun k ↦ (τM ⟨u k (i0 k) (i0 k), huM k (i0 k) (i0 k)⟩).re
  have hw_nn : ∀ k, 0 ≤ τM ⟨u k (i0 k) (i0 k), huM k (i0 k) (i0 k)⟩ := fun k ↦ by
    have hu_eq : (⟨u k (i0 k) (i0 k), huM k (i0 k) (i0 k)⟩ : M) =
        star ⟨star (v k (i0 k)), star_mem (hvM k (i0 k))⟩ *
          ⟨star (v k (i0 k)), star_mem (hvM k (i0 k))⟩ :=
      Subtype.ext (by simp [u])
    rw [hu_eq]
    exact hτM_nonneg _
  have hw_nonneg : ∀ k, 0 ≤ w k := fun k ↦ (Complex.nonneg_iff.mp (hw_nn k)).1
  have hw_complex : ∀ k, ((w k : ℝ) : ℂ) = τM ⟨u k (i0 k) (i0 k), huM k (i0 k) (i0 k)⟩ := fun k ↦
    Complex.ext rfl (by simp [w, (Complex.nonneg_iff.mp (hw_nn k)).2])
  have hw_sum : (∑ k : Fin r, (n k : ℝ) * w k) = 1 := by
    have hC : ((∑ k : Fin r, (n k : ℝ) * w k : ℝ) : ℂ) = 1 := by
      push_cast
      simp_rw [hw_complex]
      have hdiag_u :
          (∑ k : Fin r, (n k : ℂ) * τM ⟨u k (i0 k) (i0 k), huM k (i0 k) (i0 k)⟩) =
          ∑ k : Fin r, ∑ i : Fin (n k), τM ⟨u k i i, huM k i i⟩ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hrow : (∑ i : Fin (n k), τM ⟨u k i i, huM k i i⟩) =
            ∑ _i : Fin (n k), τM ⟨u k (i0 k) (i0 k), huM k (i0 k) (i0 k)⟩ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hτ_u k i i, ite_eq_left rfl]
        rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (∑ k : Fin r, (n k : ℂ) * τM ⟨u k (i0 k) (i0 k), huM k (i0 k) (i0 k)⟩)
          = ∑ k : Fin r, ∑ i : Fin (n k), τM ⟨u k i i, huM k i i⟩ := hdiag_u
        _ = τM (∑ k : Fin r, ∑ i : Fin (n k), ⟨u k i i, huM k i i⟩) := by simp [map_sum]
        _ = τM 1 := by
            congr 1
            refine Subtype.ext ?_
            rw [coe_sum_vna, OneMemClass.coe_one]
            simp_rw [coe_sum_vna]
            exact (Finset.sum_congr rfl fun k _ ↦ hsum k).trans hz_sum
        _ = 1 := hτM_one
    exact_mod_cast hC
  let Idx := Σ k : Fin r, Fin (n k)
  let d := Fintype.card Idx
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hemp : IsEmpty Idx := Fintype.card_eq_zero_iff.mp (by omega)
    have hr0 : (∑ k : Fin r, (n k : ℝ) * w k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hnk : n k = 0 := by
          by_contra hpos
          exact hemp.false ⟨k, ⟨0, Nat.pos_of_ne_zero hpos⟩⟩
        simp [hnk]
    linarith
  let eIdx : Idx ≃ Fin d := Fintype.equivFin Idx
  let C : M → ∀ k : Fin r, Matrix (Fin (n k)) (Fin (n k)) ℂ :=
    fun T k ↦ Classical.choose (hexp k T.1 T.2).exists
  have hC_spec : ∀ (T : M) (k : Fin r),
      z k * (T : K →L[ℂ] K) = ∑ i : Fin (n k), ∑ j : Fin (n k), C T k i j • u k i j :=
    fun T k ↦ Classical.choose_spec (hexp k T.1 T.2).exists
  have hC_uniq : ∀ (T : M) (k : Fin r) (D : Matrix (Fin (n k)) (Fin (n k)) ℂ),
      z k * (T : K →L[ℂ] K) = ∑ i : Fin (n k), ∑ j : Fin (n k), D i j • u k i j →
      D = C T k :=
    fun T k D hD ↦ (hexp k T.1 T.2).unique hD (hC_spec T k)
  have hT_expand : ∀ T : M,
      (T : K →L[ℂ] K) =
        ∑ k : Fin r, ∑ i : Fin (n k), ∑ j : Fin (n k), C T k i j • u k i j := fun T ↦ by
    calc (T : K →L[ℂ] K) = (∑ k : Fin r, z k) * (T : K →L[ℂ] K) := by
          rw [hz_sum, one_mul]
      _ = ∑ k : Fin r, z k * (T : K →L[ℂ] K) := Finset.sum_mul _ _ _
      _ = ∑ k : Fin r, ∑ i : Fin (n k), ∑ j : Fin (n k), C T k i j • u k i j :=
          Finset.sum_congr rfl fun k _ ↦ hC_spec T k
  have hC_mul : ∀ (T₁ T₂ : M) (k : Fin r), C (T₁ * T₂) k = C T₁ k * C T₂ k := fun T₁ T₂ k ↦ by
    refine (hC_uniq (T₁ * T₂) k (C T₁ k * C T₂ k) ?_).symm
    have hz_idem : z k * z k = z k := (hz_min k).2.1.isIdempotentElem.eq
    have hz_comm : (T₁ : K →L[ℂ] K) * z k = z k * (T₁ : K →L[ℂ] K) :=
      (VonNeumannAlgebra.mul_comm_of_mem_center (hz_min k).1 T₁.2).symm
    calc z k * ((T₁ * T₂ : M) : K →L[ℂ] K)
        = (z k * (T₁ : K →L[ℂ] K)) * (T₂ : K →L[ℂ] K) := by
          change z k * ((T₁ : K →L[ℂ] K) * (T₂ : K →L[ℂ] K)) = _
          rw [← mul_assoc]
      _ = ((T₁ : K →L[ℂ] K) * z k) * (T₂ : K →L[ℂ] K) := by
          rw [← hz_comm]
      _ = ((T₁ : K →L[ℂ] K) * (z k * z k)) * (T₂ : K →L[ℂ] K) := by
          rw [hz_idem]
      _ = (z k * (T₁ : K →L[ℂ] K)) * (z k * (T₂ : K →L[ℂ] K)) := by
          rw [← mul_assoc (T₁ : K →L[ℂ] K) (z k), hz_comm, mul_assoc]
      _ = (∑ i, ∑ j, C T₁ k i j • u k i j) * (∑ a, ∑ b, C T₂ k a b • u k a b) := by
          rw [hC_spec T₁ k, hC_spec T₂ k]
      _ = ∑ i, ∑ b, (C T₁ k * C T₂ k) i b • u k i b := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          have hrhs : (∑ j, (C T₁ k i j • u k i j) * ∑ a, ∑ b, C T₂ k a b • u k a b) =
              ∑ j, ∑ b, (C T₁ k i j * C T₂ k j b) • u k i b :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [Finset.mul_sum, Finset.sum_eq_single j]
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                rw [smul_mul_assoc, mul_smul_comm, smul_smul, hu_mul k i j j b, ite_eq_left rfl]
              · intro a _ haj
                rw [Finset.mul_sum]
                exact Finset.sum_eq_zero fun b _ ↦ by
                  rw [smul_mul_assoc, mul_smul_comm, hu_mul k i j a b, ite_eq_right haj.symm,
                    smul_zero, smul_zero]
              · intro hj
                exact (hj (Finset.mem_univ j)).elim
          rw [hrhs, Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [Matrix.mul_apply, Finset.sum_smul]
  have hC_star : ∀ (T : M) (k : Fin r), C (star T) k = star (C T k) := fun T k ↦ by
    refine (hC_uniq (star T) k (star (C T k)) ?_).symm
    have hz_comm : (star T : M).1 * z k = z k * (star T : M).1 :=
      (VonNeumannAlgebra.mul_comm_of_mem_center (hz_min k).1 (star T).2).symm
    have hz_star : star (z k) = z k := (hz_min k).2.1.isSelfAdjoint.star_eq
    calc z k * ((star T : M) : K →L[ℂ] K)
        = ((star T : M) : K →L[ℂ] K) * star (z k) := by rw [← hz_comm, hz_star]
      _ = star (z k * (T : K →L[ℂ] K)) := by rw [StarMemClass.coe_star, star_mul]
      _ = star (∑ i, ∑ j, C T k i j • u k i j) := by rw [hC_spec T k]
      _ = ∑ i, ∑ j, (star (C T k)) i j • u k i j := by
          rw [star_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [star_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [Matrix.star_apply, star_smul, u, star_mul]
  have hC_one : ∀ k : Fin r, C 1 k = 1 := fun k ↦ by
    refine (hC_uniq 1 k 1 ?_).symm
    calc z k * ((1 : M) : K →L[ℂ] K)
        = z k := by rw [OneMemClass.coe_one, mul_one]
      _ = ∑ i : Fin (n k), u k i i := (hsum k).symm
      _ = ∑ i : Fin (n k), ∑ j : Fin (n k),
          (1 : Matrix (Fin (n k)) (Fin (n k)) ℂ) i j • u k i j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i
            (fun j _ hji ↦ by simp [Matrix.one_apply_ne hji.symm])
            (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
          simp
  have hsumC : ∀ (x : X) (k : Fin r), (∑ a : Fin m, C (φM (playerGen x a)) k) = 1 := fun x k ↦ by
    trans C 1 k
    · refine hC_uniq 1 k (∑ a : Fin m, C (φM (playerGen x a)) k) ?_
      have h1 : (1 : M) = ∑ a : Fin m, φM (playerGen x a) := by
        rw [← map_sum, (isCompletePVM_playerGen x).2.2, map_one]
      calc z k * ((1 : M) : K →L[ℂ] K)
          = z k * ∑ a : Fin m, (φM (playerGen x a) : K →L[ℂ] K) := by rw [h1, coe_sum_vna]
        _ = ∑ a : Fin m, z k * (φM (playerGen x a) : K →L[ℂ] K) := Finset.mul_sum _ _ _
        _ = ∑ a : Fin m, ∑ i, ∑ j, C (φM (playerGen x a)) k i j • u k i j :=
            Finset.sum_congr rfl fun a _ ↦ hC_spec (φM (playerGen x a)) k
        _ = ∑ i, ∑ j, (∑ a : Fin m, C (φM (playerGen x a)) k) i j • u k i j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Matrix.sum_apply, Finset.sum_smul]
    · exact hC_one k
  let E : X → Fin m → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
    fun x a ↦ blockDiagCLM n eIdx (C (φM (playerGen x a)))
  let F : X → Fin m → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
    fun y b ↦ blockDiagCLM n eIdx (fun k ↦ (C (φM (playerGen y b)) k).map (starRingEnd ℂ))
  have hE_sys : IsCompletePVMSystem (EuclideanSpace ℂ (Fin d)) E :=
    isCompletePVMSystem_blockDiagCLM_of_matrix n eIdx (fun x a ↦ C (φM (playerGen x a)))
      (fun x a k ↦ by rw [← hC_mul, ← map_mul, playerGen_mul_self])
      (fun x a k ↦ by rw [← hC_star, ← map_star, star_playerGen])
      (fun x a₁ a₂ k hne ↦ by
        rw [← hC_mul, ← map_mul, playerGen_mul_of_ne x hne, map_zero]
        exact (hC_uniq 0 k 0 (by simp)).symm)
      hsumC
  have hF_sys : IsCompletePVMSystem (EuclideanSpace ℂ (Fin d)) F :=
    isCompletePVMSystem_blockDiagCLM_of_matrix n eIdx
      (fun y b k ↦ (C (φM (playerGen y b)) k).map (starRingEnd ℂ))
      (fun y b k ↦ by
        ext i j
        simp only [Matrix.mul_apply, Matrix.map_apply, ← map_mul, ← map_sum]
        congr 1
        rw [← Matrix.mul_apply, ← hC_mul, ← map_mul, playerGen_mul_self])
      (fun y b k ↦ by
        have hs : star (C (φM (playerGen y b)) k) = C (φM (playerGen y b)) k := by
          rw [← hC_star, ← map_star, star_playerGen]
        ext i j
        simp only [Matrix.star_apply, Matrix.map_apply, RCLike.star_def, starRingEnd_self_apply]
        have hij := congrFun (congrFun hs j) i
        simpa [Matrix.star_apply] using hij.symm)
      (fun y b₁ b₂ k hne ↦ by
        have h0 : C (φM (playerGen y b₁)) k * C (φM (playerGen y b₂)) k = 0 := by
          rw [← hC_mul, ← map_mul, playerGen_mul_of_ne y hne, map_zero]
          exact (hC_uniq 0 k 0 (by simp)).symm
        ext i j
        simp only [Matrix.mul_apply, Matrix.map_apply, ← map_mul, ← map_sum, Matrix.zero_apply]
        rw [← Matrix.mul_apply, h0, Matrix.zero_apply, map_zero])
      (fun y k ↦ by
        ext i j
        simp only [Matrix.sum_apply, Matrix.map_apply, ← map_sum]
        rw [← Matrix.sum_apply, hsumC y k]
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij])
  let ξ := diagVec n eIdx w
  have hξ_norm : ‖ξ‖ = 1 := norm_diagVec n eIdx w hw_nonneg hw_sum
  refine ⟨d, d, hd_pos, hd_pos, E, F, ξ, hE_sys, hF_sys, hξ_norm, ?_⟩
  ext x y a b
  rw [pvmCorrelationTable_apply]
  congr 1
  let T₁ := φM (playerGen x a)
  let T₂ := φM (playerGen y b)
  have hC₂_herm : ∀ k i j, starRingEnd ℂ (C T₂ k i j) = C T₂ k j i := fun k i j ↦ by
    have hT₂_sa : star T₂ = T₂ := by rw [← map_star, star_playerGen]
    have hs : star (C T₂ k) = C T₂ k := by rw [← hC_star, hT₂_sa]
    simpa [Matrix.star_apply] using congrFun (congrFun hs j) i
  symm
  calc ⟪ξ, (tensorLeftCLM (dB := d) (E x a) * tensorRightCLM (dA := d) (F y b)) ξ⟫_ℂ
      = ∑ k : Fin r, ((w k : ℝ) : ℂ) * ∑ i : Fin (n k), ∑ j : Fin (n k),
          C T₁ k i j * starRingEnd ℂ (C T₂ k i j) :=
          inner_blockDiagCLM_diagVec n eIdx w hw_nonneg (C T₁)
            (fun k ↦ (C T₂ k).map (starRingEnd ℂ))
    _ = ∑ k : Fin r, ((w k : ℝ) : ℂ) * ∑ i : Fin (n k), (C T₁ k * C T₂ k) i i := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hC₂_herm k i j]
    _ = ∑ k : Fin r, ∑ i : Fin (n k), ∑ j : Fin (n k),
          C (T₁ * T₂) k i j * τM ⟨u k i j, huM k i j⟩ := by
          simp_rw [← hC_mul T₁ T₂, hw_complex]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i
            (fun j _ hji ↦ by simp [hτ_u k i j, hji.symm])
            (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
          simp [hτ_u k i i, mul_comm]
    _ = τM (∑ k : Fin r, ∑ i : Fin (n k), ∑ j : Fin (n k),
          C (T₁ * T₂) k i j • ⟨u k i j, huM k i j⟩) := by
          simp_rw [map_sum, map_smul, smul_eq_mul]
    _ = τM (T₁ * T₂) := by
          congr 1
          exact Subtype.ext (by
            rw [coe_sum_vna]
            simp_rw [coe_sum_vna, SetLike.val_smul]
            exact (hT_expand (T₁ * T₂)).symm)
    _ = τM (φM (playerGen x a * playerGen y b)) :=
          congrArg τM (map_mul φM (playerGen x a) (playerGen y b)).symm

/-- Any tracial state `τB` on a finite-dimensional unital C*-algebra `B` pulled back along a unital
$*$-algebra homomorphism `q : PlayerAlgebra X m →⋆ₐ[ℂ] B` yields a correlation in
`SynchronousFiniteTensorCorrelations X m`. -/
theorem mem_synchronousFiniteTensorCorrelations_of_quotientTrace {X B : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [FiniteDimensional ℂ B]
    (m : ℕ) [NeZero m] (q : PlayerAlgebra X m →⋆ₐ[ℂ] B) {τB : B →ₚ[ℂ] ℂ}
    (hτB : τB.IsTracialState) :
    quotientTwoMomentCorrelation m q τB ∈ SynchronousFiniteTensorCorrelations X m := by
  classical
  refine ⟨?_, isSynchronousCorrelation_quotientTwoMomentCorrelation m q τB⟩
  have hK_fin : FiniteDimensional ℂ τB.GNS := finiteDimensional_gns_of_finiteDimensional τB
  let L : B →⋆ₐ[ℂ] (τB.GNS →L[ℂ] τB.GNS) := τB.gnsStarAlgHom
  let Ω : τB.GNS := τB.gnsVector
  let S : StarSubalgebra ℂ (τB.GNS →L[ℂ] τB.GNS) := L.range
  have hS_fin : FiniteDimensional ℂ S := by
    let f : B →ₗ[ℂ] S :=
      { toFun := fun b ↦ L.rangeRestrict b
        map_add' := fun b₁ b₂ ↦ Subtype.ext (map_add L b₁ b₂)
        map_smul' := fun c b ↦ Subtype.ext (map_smul L c b) }
    exact FiniteDimensional.of_surjective f L.rangeRestrict_surjective
  let M : VonNeumannAlgebra τB.GNS := S.toVonNeumannAlgebraOfFiniteDimensional
  have hM_fin : FiniteDimensional ℂ M := hS_fin
  let τM : M →ₗ[ℂ] ℂ :=
    { toFun := fun T ↦ ⟪Ω, (T : τB.GNS →L[ℂ] τB.GNS) Ω⟫_ℂ
      map_add' := fun T₁ T₂ ↦ by simp
      map_smul' := fun c T ↦ by simp }
  have hτM_L : ∀ b : B, τM ⟨L b, ⟨b, rfl⟩⟩ = τB b := fun b ↦ by
    change ⟪Ω, L b Ω⟫_ℂ = τB b
    have h1 : L 1 Ω = Ω := by
      change τB.gnsStarAlgHom 1 τB.gnsVector = τB.gnsVector
      rw [map_one]
      rfl
    calc ⟪Ω, L b Ω⟫_ℂ
        = ⟪τB.gnsStarAlgHom 1 τB.gnsVector, τB.gnsStarAlgHom b τB.gnsVector⟫_ℂ := by
          change ⟪Ω, L b Ω⟫_ℂ = ⟪L 1 Ω, L b Ω⟫_ℂ
          rw [h1]
      _ = τB b := by rw [τB.inner_gnsStarAlgHom_gnsVector 1 b, star_one, one_mul]
  have hτM_one : τM 1 = 1 := by
    have h1 : (1 : M) = ⟨L 1, ⟨1, rfl⟩⟩ := Subtype.ext (map_one L).symm
    rw [h1, hτM_L, hτB.map_one]
  have hτM_comm : ∀ T₁ T₂ : M, τM (T₁ * T₂) = τM (T₂ * T₁) := fun T₁ T₂ ↦ by
    obtain ⟨b₁, hb₁⟩ := T₁.2
    obtain ⟨b₂, hb₂⟩ := T₂.2
    have hT₁ : T₁ = ⟨L b₁, ⟨b₁, rfl⟩⟩ := Subtype.ext hb₁.symm
    have hT₂ : T₂ = ⟨L b₂, ⟨b₂, rfl⟩⟩ := Subtype.ext hb₂.symm
    rw [hT₁, hT₂,
      show (⟨L b₁, ⟨b₁, rfl⟩⟩ * ⟨L b₂, ⟨b₂, rfl⟩⟩ : M) = ⟨L (b₁ * b₂), ⟨b₁ * b₂, rfl⟩⟩
        from Subtype.ext (map_mul L b₁ b₂).symm,
      show (⟨L b₂, ⟨b₂, rfl⟩⟩ * ⟨L b₁, ⟨b₁, rfl⟩⟩ : M) = ⟨L (b₂ * b₁), ⟨b₂ * b₁, rfl⟩⟩
        from Subtype.ext (map_mul L b₂ b₁).symm,
      hτM_L, hτM_L, hτB.map_mul_comm]
  have hτM_nonneg : ∀ T : M, 0 ≤ τM (star T * T) := fun T ↦ by
    change 0 ≤ ⟪Ω, ((star T * T : M) : τB.GNS →L[ℂ] τB.GNS) Ω⟫_ℂ
    simp only [MulMemClass.coe_mul, StarMemClass.coe_star, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.zero_le_real]
    exact sq_nonneg _
  let φM : PlayerAlgebra X m →⋆ₐ[ℂ] M :=
    { toFun := fun a ↦ ⟨L (q a), ⟨q a, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b ↦ Subtype.ext (by simp)
      commutes' := fun c ↦ Subtype.ext (by simp [Algebra.algebraMap_eq_smul_one])
      map_star' := fun a ↦ Subtype.ext (by
        change (L (q (star a)) : τB.GNS →L[ℂ] τB.GNS) = star (L (q a))
        rw [map_star, map_star]) }
  have hmem := exists_synchronousFiniteTensor_of_vnaTrace M m φM τM hτM_one hτM_comm hτM_nonneg
  have hcorr : quotientTwoMomentCorrelation m q τB =
      fun x y a b ↦ (τM (φM (playerGen x a * playerGen y b))).re := by
    ext x y a b
    rw [quotientTwoMomentCorrelation_apply]
    congr 1
    exact (hτM_L (q (playerGen x a * playerGen y b))).symm
  rwa [hcorr]

/-- A correlation $p : X \times X \times \mathrm{Fin}\, m \times \mathrm{Fin}\, m \to \mathbb{R}$
lies in $C_q^s(X \mid m)$ if and only if there exist a finite-dimensional unital C*-algebra $B$,
a surjective unital $*$-algebra homomorphism $q : C^*(X \mid m) \to_{\star\mathrm{alg}} B$, and a
tracial state $\tau_B$ on $B$ such that
$p(a, b \mid x, y) = \mathrm{Re}\,\tau_B(q(e(a \mid x) e(b \mid y)))$. -/
theorem mem_synchronousFiniteTensorCorrelations_iff_exists_quotientTrace {X : Type*} (m : ℕ)
    [NeZero m] (p : BipartiteCorrelation X X (Fin m) (Fin m)) :
    p ∈ SynchronousFiniteTensorCorrelations X m ↔
      ∃ (B : Type) (_ : CStarAlgebra B) (_ : PartialOrder B) (_ : StarOrderedRing B)
        (_ : FiniteDimensional ℂ B) (q : PlayerAlgebra X m →⋆ₐ[ℂ] B) (τ : B →ₚ[ℂ] ℂ),
        Function.Surjective q ∧ τ.IsTracialState ∧ p = quotientTwoMomentCorrelation m q τ := by
  refine ⟨exists_quotientTrace_of_mem_synchronousFiniteTensorCorrelations m, ?_⟩
  rintro ⟨B, _, _, _, _, q, τ, _, htr, rfl⟩
  exact mem_synchronousFiniteTensorCorrelations_of_quotientTrace m q htr

end FiniteDimensionalQuotientCharacterization

end Papers.arxiv_2209_07940

end
