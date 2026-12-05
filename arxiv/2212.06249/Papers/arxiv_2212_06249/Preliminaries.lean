module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Cotardo, "Zeta Functions for
   Tensor Codes", arXiv:2212.06249 (v1), https://arxiv.org/abs/2212.06249. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.MobiusInversion.ZetaPolynomial
public import Papers.arxiv_2212_06249.Defs

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Section 2 Preliminaries: Poset Möbius Inversion, Dual Tensor Codes, and Anticodes

This module formalizes Section 2 (`sec:prelim`) of Giuseppe Cotardo,
*Zeta Functions for Tensor Codes* (`arXiv:2212.06249v1`), under standard Lean axioms:

* Lower-interval Möbius inversion (`moebius_inversion`), product Möbius formula (`moebius_prod`),
  subspace interval slice enumeration (`card_submodules_Icc`), and subspace lattice Möbius
  function (`mu_submodule_eq`).
* Ambient tensor space dimension (`finrank_tensorSpace`), `tensorDot` nondegeneracy and pure-tensor
  factorization (`tensorDot_isPerfPair`, `tensorDot_tprod`), orthogonal duality (`lem:propdual`),
  and $3$-tensor generator and parity-check matrix dimension identities.
* Dimension, lattice, injectivity, and duality theorems for `closureSubspace` and `slotAnticode`,
  dual anticode family characterizations (`prop:charoverlineA`), and generalized tensor weight
  monotonicity and hierarchy inequalities (`prop:proptj`).
* Poset-level binomial-moment / weight-distribution Möbius inversion, fiber-regular level sums, a
  concrete counterexample to the level-pair count in `prop:oldBaWb`, and boundary binomial-moment
  formulas (`prop:Badetermied`).

## Main declarations

* `Papers.arxiv_2212_06249.moebius_inversion`, `Papers.arxiv_2212_06249.moebius_prod`
* `Papers.arxiv_2212_06249.card_submodules_Icc`, `Papers.arxiv_2212_06249.mu_submodule_eq`
* `Papers.arxiv_2212_06249.finrank_tensorSpace`, `Papers.arxiv_2212_06249.tensorDot_isPerfPair`
* `Papers.arxiv_2212_06249.dualCode_dualCode`, `Papers.arxiv_2212_06249.finrank_dualCode`
* `Papers.arxiv_2212_06249.dualCode_inf`, `Papers.arxiv_2212_06249.finrank_inf_add_totalDim`
* `Papers.arxiv_2212_06249.finrank_closureSubspace`
* `Papers.arxiv_2212_06249.dualCode_slotAnticode`,
  `Papers.arxiv_2212_06249.dualCode_closureSubspace`
* `Papers.arxiv_2212_06249.binomMomentAt_eq_sum_weightDistAt`,
  `Papers.arxiv_2212_06249.weightDistAt_eq_sum_moebius_binomMomentAt`
* `Papers.arxiv_2212_06249.binomMoment_eq_sum_weightDist_mul_fiber`,
  `Papers.arxiv_2212_06249.counterexample_prop_oldBaWb`
* `Papers.arxiv_2212_06249.binomMoment_eq_zero_of_lt_tensorWeight`,
  `Papers.arxiv_2212_06249.binomMoment_eq_of_gt_sub_dualTensorWeight`

## Source correspondence

* `Zeta_Functions_for_Tensor_Codes.tex` (`arXiv:2212.06249v1`), Section 2 (`sec:prelim`):
  `lem:propdual`, `prop:charoverlineA`, `prop:proptj`, `prop:oldBaWb`, `prop:Badetermied`.

## Formalization notes

* In `prop:oldBaWb` (`L464–471`, recalled from Theorem 6.4 of `byrne2021tensor`), multiplying
  $W_b^{(j)}(\mathcal{C})$ by $|\{(A', A) \in \mathcal{A}_b \times \mathcal{A}_a : A' \le A\}|$
  overcounts by $|\mathcal{A}_b|$ when upper fibers have uniform size $c(b, a) = |\{A \in
  \mathcal{A}_a : A' \le A\}|$; poset-level inversion holds on $\mathcal{A}$, level aggregation
  holds with $c(b, a)$ (`binomMoment_eq_sum_weightDist_mul_fiber`), and
  `counterexample_prop_oldBaWb` witnesses $7 \neq 21$ on $\mathbb{F}_2^2 \otimes \mathbb{F}_2^3$.
-/

public section

namespace Papers.arxiv_2212_06249

open scoped BigOperators TensorProduct

/-! ### Scoped Finiteness and Locally Finite Order Instances -/

/-- The ambient $r$-tensor space over any commutative semiring is a finitely generated module. -/
scoped instance instModuleFiniteTensorSpace (Fq : Type*) [CommSemiring Fq] {r : ℕ}
    (dims : Fin r → ℕ) : Module.Finite Fq (TensorSpace Fq dims) :=
  Module.Finite.equiv
    (PiTensorProduct.piFunEquiv (R := Fq) (fun i : Fin r ↦ Fin (dims i))).symm

/-- Subspaces of a finite-dimensional vector space over a finite field form a locally finite
partial order. -/
noncomputable scoped instance instLocallyFiniteOrderSubmodule (Fq V : Type*) [Field Fq]
    [Finite Fq] [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V] :
    LocallyFiniteOrder (Submodule Fq V) := by
  have : Finite V := Module.finite_of_finite Fq
  exact LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _

/-! ### 1. Poset Möbius Inversion, Product Formula, and Subspace Lattice Möbius Function -/

/-- Lower-interval Möbius inversion formula on a locally finite poset with finite lower rays: if
$g(t) = \sum_{s \le t} f(s)$ for all $t$, then $f(t) = \sum_{s \le t} \mu(s, t) g(s)$. -/
theorem moebius_inversion {K P : Type*} [Field K] [PartialOrder P]
    [LocallyFiniteOrder P] [LocallyFiniteOrderBot P] [DecidableEq P]
    {f g : P → K} (h : ∀ t : P, g t = ∑ s ∈ Finset.Iic t, f s) (t : P) :
    f t = ∑ s ∈ Finset.Iic t, IncidenceAlgebra.mu K s t * g s := by
  simp_rw [h, Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.Iic t) (s' := fun u ↦ Finset.Icc u t) fun s u ↦ by
    simp only [Finset.mem_Iic, Finset.mem_Icc]
    exact ⟨fun hs ↦ ⟨⟨hs.2, hs.1⟩, hs.2.trans hs.1⟩, fun hu ↦ ⟨hu.1.2, hu.1.1⟩⟩]
  simp [← Finset.sum_mul, IncidenceAlgebra.sum_Icc_mu_left]

/-- Product theorem for the Möbius function on a finite direct product $\prod_{i=1}^r P_i$ of
locally finite posets. -/
theorem moebius_prod {K : Type*} [CommRing K] {r : ℕ} {P : Fin r → Type*}
    [∀ i, PartialOrder (P i)] [∀ i, LocallyFiniteOrder (P i)] [∀ i, DecidableEq (P i)]
    (s t : ∀ i : Fin r, P i) :
    IncidenceAlgebra.mu K s t = ∏ i : Fin r, IncidenceAlgebra.mu K (s i) (t i) :=
  IncidenceAlgebra.mu_pi_apply s t

/-- In a finite-dimensional vector space over $\mathbb{F}_q$, the number of $m$-dimensional
subspaces $M$ in an order interval $U \le M \le W$ ($\dim U \le m \le \dim W$) is
$\begin{bmatrix} \dim W - \dim U \\ m - \dim U \end{bmatrix}_q$. -/
theorem card_submodules_Icc {Fq V : Type*} [Field Fq] [Fintype Fq] [AddCommGroup V]
    [Module Fq V] [FiniteDimensional Fq V] {U W : Submodule Fq V} (hUW : U ≤ W)
    {m : ℕ} (hUm : Module.finrank Fq ↥U ≤ m) :
    ((Finset.Icc U W).filter fun M : Submodule Fq V ↦ Module.finrank Fq ↥M = m).card =
      qBinom (Fintype.card Fq) (Module.finrank Fq ↥W - Module.finrank Fq ↥U)
        (m - Module.finrank Fq ↥U) := by
  classical
  have : Finite V := Module.finite_of_finite Fq
  let _ : Fintype V := Fintype.ofFinite V
  have hset : (Finset.Icc U W).filter (fun M : Submodule Fq V ↦ Module.finrank Fq ↥M = m) =
      Finset.univ.filter (fun M : Submodule Fq V ↦
        U ≤ M ∧ M ≤ W ∧ Module.finrank Fq ↥M =
          Module.finrank Fq ↥U + (m - Module.finrank Fq ↥U)) := by
    ext M; simp [Nat.add_sub_of_le hUm, and_assoc]
  rw [hset]
  exact Submodule.card_le_and_le_and_finrank_eq hUW (m - Module.finrank Fq ↥U)

/-- Closed formula for the rational Möbius function of the subspace lattice of a
finite-dimensional vector space over $\mathbb{F}_q$: for $U \le W$,
$\mu(U, W) = (-1)^d q^{\binom{d}{2}}$ where $d = \dim W - \dim U$. -/
theorem mu_submodule_eq {Fq V : Type*} [Field Fq] [Fintype Fq] [AddCommGroup V]
    [Module Fq V] [FiniteDimensional Fq V] [DecidableEq (Submodule Fq V)]
    {U W : Submodule Fq V} (hUW : U ≤ W) :
    IncidenceAlgebra.mu ℚ U W =
      (-1 : ℚ) ^ (Module.finrank Fq ↥W - Module.finrank Fq ↥U) *
        (Fintype.card Fq : ℚ) ^ ((Module.finrank Fq ↥W - Module.finrank Fq ↥U).choose 2) := by
  classical
  set q : ℕ := Fintype.card Fq
  induction hd : Module.finrank Fq ↥W - Module.finrank Fq ↥U
      using Nat.strong_induction_on generalizing W with
  | _ d ih =>
    have hle_dim : Module.finrank Fq ↥U ≤ Module.finrank Fq ↥W := Submodule.finrank_mono hUW
    rcases eq_or_ne d 0 with rfl | hd0
    · obtain rfl : U = W := Submodule.eq_of_le_of_finrank_eq hUW (by omega)
      simp
    · have hne : U ≠ W := fun h ↦ by subst h; simp at hd; exact hd0 hd.symm
      rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hne]
      have hpart : Finset.Ico U W = (Finset.range d).biUnion fun k ↦
          (Finset.Icc U W).filter
            (fun M : Submodule Fq V ↦ Module.finrank Fq ↥M = Module.finrank Fq ↥U + k) := by
        ext M
        simp only [Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
          Finset.mem_Icc]
        refine ⟨fun ⟨hUM, hMW⟩ ↦ ?_, fun ⟨k, hk, ⟨hUM, hMW⟩, hdim⟩ ↦ ⟨hUM, ?_⟩⟩
        · have hlt := Submodule.finrank_lt_finrank_of_lt hMW
          have hUM_dim := Submodule.finrank_mono hUM
          exact ⟨Module.finrank Fq ↥M - Module.finrank Fq ↥U, by omega, ⟨hUM, hMW.le⟩, by omega⟩
        · exact lt_of_le_of_ne hMW fun hMW_eq ↦ by subst hMW_eq; omega
      have hdisj : (↑(Finset.range d) : Set ℕ).PairwiseDisjoint fun k ↦
          (Finset.Icc U W).filter
            (fun M : Submodule Fq V ↦ Module.finrank Fq ↥M = Module.finrank Fq ↥U + k) := by
        intro k₁ _ k₂ _ hne_k
        refine Finset.disjoint_left.mpr fun M hM₁ hM₂ ↦ hne_k ?_
        simp only [Finset.mem_filter] at hM₁ hM₂; omega
      rw [hpart, Finset.sum_biUnion hdisj]
      have hsum_k : ∑ k ∈ Finset.range d,
          ∑ M ∈ (Finset.Icc U W).filter
              (fun M : Submodule Fq V ↦ Module.finrank Fq ↥M = Module.finrank Fq ↥U + k),
            IncidenceAlgebra.mu ℚ U M =
          ∑ k ∈ Finset.range d,
            (-1 : ℚ) ^ k * (q : ℚ) ^ (k.choose 2) * qBinom (q : ℚ) d k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkd : k < d := Finset.mem_range.mp hk
        have hconst : ∀ M ∈ (Finset.Icc U W).filter
            (fun M : Submodule Fq V ↦ Module.finrank Fq ↥M = Module.finrank Fq ↥U + k),
            IncidenceAlgebra.mu ℚ U M = (-1 : ℚ) ^ k * (q : ℚ) ^ (k.choose 2) := fun M hM ↦ by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hM
          exact ih k hkd hM.1.1 (by omega)
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 1
        have hcard := card_submodules_Icc hUW (Nat.le_add_right (Module.finrank Fq ↥U) k)
        rw [Nat.add_sub_cancel_left, hd] at hcard
        rw [hcard]; exact (Nat.castRingHom ℚ).map_qBinom q d k
      rw [hsum_k]
      have hgauss := sum_neg_one_pow_mul_pow_choose_two_mul_qBinom (q : ℚ) d
      simp only [hd0, ↓reduceIte, Finset.sum_range_succ, qBinom_self, mul_one] at hgauss
      linear_combination -hgauss

/-! ### 2. Ambient Tensor Space, Coordinate Pairing `tensorDot`, and Dual Codes (`lem:propdual`) -/

/-- The dimension of the ambient $r$-tensor space $\bigotimes_{i=1}^r \mathbb{F}_q^{n_i}$ equals
$n = \prod_{i=1}^r n_i$. -/
theorem finrank_tensorSpace (Fq : Type*) [Field Fq] {r : ℕ} (dims : Fin r → ℕ) :
    Module.finrank Fq (TensorSpace Fq dims) = totalDim dims := by
  simp [PiTensorProduct.finrank_piTensorProduct, totalDim_def]

/-- Symmetry of the coordinate dot-product bilinear form $X * Y = Y * X$. -/
theorem tensorDot_symm {Fq : Type*} [CommRing Fq] {r : ℕ} {dims : Fin r → ℕ}
    (X Y : TensorSpace Fq dims) :
    tensorDot Fq dims X Y = tensorDot Fq dims Y X := by
  simp [dotProduct_comm]

/-- The coordinate dot-product bilinear form `tensorDot` is a perfect pairing on the ambient
$r$-tensor space. -/
theorem tensorDot_isPerfPair (Fq : Type*) [Field Fq] {r : ℕ} (dims : Fin r → ℕ) :
    (tensorDot Fq dims).IsPerfPair := by
  rw [tensorDot_def]
  exact LinearMap.IsPerfPair.compl₁₂ (dotProductBilin Fq Fq)
    (PiTensorProduct.piFunEquiv (R := Fq) (fun i : Fin r ↦ Fin (dims i)))
    (PiTensorProduct.piFunEquiv (R := Fq) (fun i : Fin r ↦ Fin (dims i)))

private theorem tensorDot_nondegenerate (Fq : Type*) [Field Fq] {r : ℕ} (dims : Fin r → ℕ) :
    (tensorDot Fq dims).Nondegenerate := by
  have := tensorDot_isPerfPair Fq dims
  refine ⟨fun x hx ↦ (LinearMap.IsPerfPair.bijective_left (tensorDot Fq dims)).1
    (LinearMap.ext fun y ↦ by simp [hx y]),
    fun x hx ↦ (LinearMap.IsPerfPair.bijective_right (tensorDot Fq dims)).1
    (LinearMap.ext fun y ↦ by simp [hx y])⟩

private theorem tensorDot_isRefl (Fq : Type*) [CommRing Fq] {r : ℕ} (dims : Fin r → ℕ) :
    (tensorDot Fq dims).IsRefl :=
  fun x y h ↦ (tensorDot_symm x y).symm.trans h

/-- On simple tensors, the coordinate bilinear form factors as the product of the slotwise dot
products: $(\bigotimes_i x^{(i)}) * (\bigotimes_i y^{(i)}) = \prod_{i=1}^r (x^{(i)} \cdot
y^{(i)})$. -/
theorem tensorDot_tprod {Fq : Type*} [CommRing Fq] {r : ℕ} {dims : Fin r → ℕ}
    (x y : ∀ i : Fin r, Fin (dims i) → Fq) :
    tensorDot Fq dims (⨂ₜ[Fq] i, x i) (⨂ₜ[Fq] i, y i) = ∏ i : Fin r, (x i ⬝ᵥ y i) := by
  simp only [tensorDot_apply, dotProduct, PiTensorProduct.piFunEquiv_tprod_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.prod_mul_distrib.symm

/-- Double-dual involution $(\mathcal{C}^\perp)^\perp = \mathcal{C}$ for linear tensor codes. -/
@[simp]
theorem dualCode_dualCode {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) : dualCode (dualCode C) = C := by
  rw [dualCode_def, dualCode_def]
  exact LinearMap.BilinForm.orthogonal_orthogonal
    (tensorDot_nondegenerate Fq dims) (tensorDot_isRefl Fq dims) C

/-- Dual dimension formula $\dim_{\mathbb{F}_q}(\mathcal{C}^\perp) = n -
\dim_{\mathbb{F}_q}(\mathcal{C})$. -/
theorem finrank_dualCode {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) :
    Module.finrank Fq ↥(dualCode C) = totalDim dims - Module.finrank Fq ↥C := by
  rw [dualCode_def, LinearMap.BilinForm.finrank_orthogonal (tensorDot_nondegenerate Fq dims),
    finrank_tensorSpace]

/-- Dual of an intersection of tensor codes: $(\mathcal{C} \cap \mathcal{D})^\perp =
\mathcal{C}^\perp + \mathcal{D}^\perp$. -/
theorem dualCode_inf {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C D : TensorCode Fq dims) : dualCode (C ⊓ D) = dualCode C ⊔ dualCode D := by
  rw [dualCode_def, dualCode_def, dualCode_def]
  exact LinearMap.BilinForm.orthogonal_inf (tensorDot Fq dims) (tensorDot_nondegenerate Fq dims) C D

/-- Dual of a sum of tensor codes: $(\mathcal{C} + \mathcal{D})^\perp =
\mathcal{C}^\perp \cap \mathcal{D}^\perp$. -/
theorem dualCode_sup {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C D : TensorCode Fq dims) : dualCode (C ⊔ D) = dualCode C ⊓ dualCode D := by
  simp only [dualCode_def, LinearMap.BilinForm.orthogonal]; exact Submodule.orthogonalBilin_sup C D

/-- The dual of the zero tensor code is the full ambient tensor space. -/
@[simp]
theorem dualCode_bot {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ} :
    dualCode (⊥ : TensorCode Fq dims) = ⊤ := by
  rw [dualCode_def]; exact LinearMap.BilinForm.orthogonal_bot

/-- The dual of the full ambient tensor space is the zero tensor code. -/
@[simp]
theorem dualCode_top {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ} :
    dualCode (⊤ : TensorCode Fq dims) = ⊥ := by
  rw [dualCode_def]
  exact LinearMap.BilinForm.orthogonal_top_eq_bot (tensorDot_nondegenerate Fq dims)

/-- Galois connection symmetry for orthogonal dual codes: $\mathcal{C} \le \mathcal{D}^\perp \iff
\mathcal{D} \le \mathcal{C}^\perp$. -/
theorem le_dualCode_iff {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    {C D : TensorCode Fq dims} : C ≤ dualCode D ↔ D ≤ dualCode C := by
  constructor <;> intro h x hx <;> rw [mem_dualCode_iff] <;> intro y hy <;>
    rw [tensorDot_symm] <;> exact mem_dualCode_iff.mp (h hy) x hx

/-- Primal-dual intersection dimension identity:
$\dim(\mathcal{C} \cap A) + n = \dim \mathcal{C} + \dim A +
\dim(\mathcal{C}^\perp \cap A^\perp)$. -/
theorem finrank_inf_add_totalDim {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C A : TensorCode Fq dims) :
    Module.finrank Fq ↥(C ⊓ A) + totalDim dims =
      Module.finrank Fq ↥C + Module.finrank Fq ↥A +
        Module.finrank Fq ↥(dualCode C ⊓ dualCode A) := by
  rw [← dualCode_sup, finrank_dualCode]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq C A
  have hle : Module.finrank Fq ↥(C ⊔ A) ≤ totalDim dims := by
    simpa [finrank_tensorSpace] using Submodule.finrank_le (C ⊔ A)
  omega

/-- If $G \in \mathbb{F}_q^{k \times n_1 n_2 n_3}$ is a generator matrix of a $3$-tensor code
$\mathcal{C}$, then $\dim_{\mathbb{F}_q}(\mathcal{C}) = k$. -/
theorem finrank_of_isThreeTensorGeneratorMatrix {Fq : Type*} [Field Fq] {n₁ n₂ n₃ k : ℕ}
    {C : TensorCode Fq ![n₁, n₂, n₃]} {G : Matrix (Fin k) (Fin (n₁ * n₂ * n₃)) Fq}
    (hG : IsThreeTensorGeneratorMatrix C G) : Module.finrank Fq ↥C = k := by
  obtain ⟨hgen, hli⟩ := isThreeTensorGeneratorMatrix_iff.mp hG
  have hcard := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    hgen hli
  rw [Fintype.card_fin, LinearEquiv.finrank_map_eq] at hcard; exact hcard.symm

/-- If $H \in \mathbb{F}_q^{m \times n_1 n_2 n_3}$ is a parity-check matrix of a $3$-tensor code
$\mathcal{C}$, then $\dim_{\mathbb{F}_q}(\mathcal{C}^\perp) = m$. -/
theorem finrank_dualCode_of_isThreeTensorParityCheckMatrix {Fq : Type*} [Field Fq]
    {n₁ n₂ n₃ m : ℕ} {C : TensorCode Fq ![n₁, n₂, n₃]}
    {H : Matrix (Fin m) (Fin (n₁ * n₂ * n₃)) Fq}
    (hH : IsThreeTensorParityCheckMatrix C H) : Module.finrank Fq ↥(dualCode C) = m :=
  finrank_of_isThreeTensorGeneratorMatrix (isThreeTensorParityCheckMatrix_iff.mp hH)

/-! ### 3. Closure Anticodes, Slot Anticodes, Dual Families & Tensor Weights
(`prop:charoverlineA`, `prop:proptj`) -/

/-- A simple tensor whose factor vectors lie in $U_i$ belongs to $\bigotimes_{i=1}^r U_i$. -/
theorem tprod_mem_closureSubspace {Fq : Type*} [CommSemiring Fq] {r : ℕ} {dims : Fin r → ℕ}
    {U : ∀ i : Fin r, Submodule Fq (Fin (dims i) → Fq)}
    {x : ∀ i : Fin r, Fin (dims i) → Fq} (hx : ∀ i : Fin r, x i ∈ U i) :
    (⨂ₜ[Fq] i, x i) ∈ closureSubspace U := by
  rw [closureSubspace_def]
  exact Submodule.subset_span ⟨x, hx, rfl⟩

private theorem range_map_subtype_eq_closureSubspace {Fq : Type*} [CommSemiring Fq] {r : ℕ}
    {dims : Fin r → ℕ} (U : ∀ i : Fin r, Submodule Fq (Fin (dims i) → Fq)) :
    LinearMap.range (PiTensorProduct.map fun i : Fin r ↦ (U i).subtype) =
      closureSubspace U := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    refine PiTensorProduct.induction_on' z (fun c u ↦ ?_)
      (fun x y hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, map_smul, PiTensorProduct.map_tprod]
    exact Submodule.smul_mem _ c (tprod_mem_closureSubspace fun i ↦ (u i).2)
  · rw [closureSubspace_def, Submodule.span_le]
    rintro X ⟨x, hx, rfl⟩
    exact ⟨⨂ₜ[Fq] i, ⟨x i, hx i⟩, PiTensorProduct.map_tprod _ _⟩

private theorem injective_map_subtype_closureSubspace {Fq : Type*} [Field Fq] {r : ℕ}
    {dims : Fin r → ℕ} (U : ∀ i : Fin r, Submodule Fq (Fin (dims i) → Fq)) :
    Function.Injective (PiTensorProduct.map fun i : Fin r ↦ (U i).subtype) := by
  have hleft : ∀ i : Fin r, ∃ p : (Fin (dims i) → Fq) →ₗ[Fq] ↥(U i),
      p ∘ₗ (U i).subtype = LinearMap.id :=
    fun i ↦ LinearMap.exists_leftInverse_of_injective (U i).subtype (Submodule.ker_subtype (U i))
  choose p hp using hleft
  have hcomp : (PiTensorProduct.map p) ∘ₗ (PiTensorProduct.map fun i ↦ (U i).subtype) =
      LinearMap.id := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun u ↦ ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      PiTensorProduct.map_tprod, LinearMap.id_apply]
    congr 1
    funext i
    exact LinearMap.congr_fun (hp i) (u i)
  exact Function.LeftInverse.injective fun z ↦ LinearMap.congr_fun hcomp z

/-- Dimension of a closure-type anticode: $\dim_{\mathbb{F}_q}(\bigotimes_{i=1}^r U_i) =
\prod_{i=1}^r \dim_{\mathbb{F}_q}(U_i)$. -/
theorem finrank_closureSubspace {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (U : ∀ i : Fin r, Submodule Fq (Fin (dims i) → Fq)) :
    Module.finrank Fq ↥(closureSubspace U) = ∏ i : Fin r, Module.finrank Fq ↥(U i) := by
  let e : (⨂[Fq] i : Fin r, ↥(U i)) ≃ₗ[Fq] ↥(closureSubspace U) :=
    (LinearEquiv.ofInjective _ (injective_map_subtype_closureSubspace U)).trans
      (LinearEquiv.ofEq _ _ (range_map_subtype_eq_closureSubspace U))
  rw [← e.finrank_eq, PiTensorProduct.finrank_piTensorProduct]

private theorem isPerfectSubspace_of_span_decomposable {Fq : Type*} [Field Fq] {r : ℕ}
    {dims : Fin r → ℕ} {V : TensorCode Fq dims} {S : Set (TensorSpace Fq dims)}
    (hspan : Submodule.span Fq S = V)
    (hdec : ∀ x ∈ S, PiTensorProduct.IsDecomposable Fq (fun i : Fin r ↦ Fin (dims i) → Fq) x) :
    IsPerfectSubspace V := by
  let S' : Set ↥V := Subtype.val ⁻¹' S
  have hspan' : Submodule.span Fq S' = ⊤ := by
    apply Submodule.map_injective_of_injective V.injective_subtype
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span]
    have himg : ⇑V.subtype '' S' = S := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Submodule.coe_subtype, S']
      exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy,
        fun hx ↦ ⟨⟨x, hspan ▸ Submodule.subset_span hx⟩, hx, rfl⟩⟩
    rw [himg, hspan]
  obtain ⟨t, htS', htspan, hli⟩ := exists_linearIndependent Fq S'
  rw [hspan'] at htspan
  have : Finite t := hli.finite
  let _ : Fintype t := Fintype.ofFinite t
  let b₀ : Module.Basis t Fq ↥V :=
    Module.Basis.mk hli (by rw [Subtype.range_coe, htspan])
  have hcard : Fintype.card t = Module.finrank Fq ↥V := (Module.finrank_eq_card_basis b₀).symm
  let b : Module.Basis (Fin (Module.finrank Fq ↥V)) Fq ↥V :=
    b₀.reindex ((Fintype.equivFin t).trans (finCongr hcard))
  rw [isPerfectSubspace_iff]
  refine ⟨b, fun k ↦ ?_⟩
  let idx : t := ((Fintype.equivFin t).trans (finCongr hcard)).symm k
  have hb : b k = idx.1 := by
    simp only [b, b₀, idx, Module.Basis.reindex_apply, Module.Basis.mk_apply]
  rw [hb]
  exact hdec idx.1.1 (htS' idx.2)

/-- Every closure-type anticode $\bigotimes_{i=1}^r U_i$ is a perfect subspace. -/
theorem isPerfectSubspace_closureSubspace {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (U : ∀ i : Fin r, Submodule Fq (Fin (dims i) → Fq)) :
    IsPerfectSubspace (closureSubspace U) := by
  refine isPerfectSubspace_of_span_decomposable (closureSubspace_def U).symm ?_
  rintro _ ⟨x, _, rfl⟩
  exact PiTensorProduct.isDecomposable_tprod x

private noncomputable def coordSlice {Fq : Type*} [CommSemiring Fq] {r : ℕ} {dims : Fin r → ℕ}
    (X : TensorSpace Fq dims) (i : Fin r) (p : ∀ j : Fin r, Fin (dims j)) :
    Fin (dims i) → Fq :=
  fun k ↦ PiTensorProduct.piFunEquiv (R := Fq) (fun j ↦ Fin (dims j)) X (Function.update p i k)

private noncomputable def coordSliceLin {Fq : Type*} [CommSemiring Fq] {r : ℕ}
    {dims : Fin r → ℕ} (i : Fin r) (p : ∀ j : Fin r, Fin (dims j)) :
    TensorSpace Fq dims →ₗ[Fq] (Fin (dims i) → Fq) where
  toFun Z := coordSlice Z i p
  map_add' Z₁ Z₂ := by funext k; simp [coordSlice]
  map_smul' c Z := by funext k; simp [coordSlice]

private theorem coordSlice_tprod {Fq : Type*} [CommSemiring Fq] {r : ℕ} {dims : Fin r → ℕ}
    (x : ∀ j : Fin r, Fin (dims j) → Fq) (i : Fin r) (p : ∀ j : Fin r, Fin (dims j)) :
    coordSlice (⨂ₜ[Fq] j, x j) i p = (∏ j ∈ Finset.univ.erase i, x j (p j)) • x i := by
  funext k
  simp only [coordSlice, PiTensorProduct.piFunEquiv_tprod_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem mem_closureSubspace_iff_coordSlice {Fq : Type*} [Field Fq] {r : ℕ}
    {dims : Fin r → ℕ} {U : ∀ i : Fin r, Submodule Fq (Fin (dims i) → Fq)}
    {X : TensorSpace Fq dims} :
    X ∈ closureSubspace U ↔
      ∀ (i : Fin r) (p : ∀ j : Fin r, Fin (dims j)), coordSlice X i p ∈ U i := by
  constructor
  · intro hX i p
    have hle : closureSubspace U ≤ (U i).comap (coordSliceLin i p) := by
      rw [closureSubspace_def, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      change coordSlice (⨂ₜ[Fq] j, x j) i p ∈ U i
      rw [coordSlice_tprod]
      exact Submodule.smul_mem _ _ (hx i)
    exact hle hX
  · intro hX
    have hleft : ∀ i : Fin r, ∃ p : (Fin (dims i) → Fq) →ₗ[Fq] ↥(U i),
        p ∘ₗ (U i).subtype = LinearMap.id :=
      fun i ↦ LinearMap.exists_leftInverse_of_injective (U i).subtype (Submodule.ker_subtype (U i))
    choose qProj hqProj using hleft
    let e : ∀ i : Fin r, (Fin (dims i) → Fq) →ₗ[Fq] (Fin (dims i) → Fq) :=
      fun i ↦ (U i).subtype ∘ₗ qProj i
    have he_mem : ∀ (i : Fin r) (v : Fin (dims i) → Fq), e i v ∈ U i := fun i v ↦ (qProj i v).2
    have he_id : ∀ (i : Fin r) {v : Fin (dims i) → Fq}, v ∈ U i → e i v = v := fun i {v} hv ↦
      congrArg Subtype.val (LinearMap.congr_fun (hqProj i) ⟨v, hv⟩)
    let singleMap (i : Fin r) : TensorSpace Fq dims →ₗ[Fq] TensorSpace Fq dims :=
      PiTensorProduct.map (Function.update
        (fun j : Fin r ↦ (LinearMap.id : (Fin (dims j) → Fq) →ₗ[Fq] (Fin (dims j) → Fq))) i (e i))
    have hsingle_eval : ∀ (i : Fin r) (Z : TensorSpace Fq dims) (p : ∀ j : Fin r, Fin (dims j)),
        PiTensorProduct.piFunEquiv (R := Fq) (fun j ↦ Fin (dims j)) (singleMap i Z) p =
          e i (coordSlice Z i p) (p i) := by
      intro i Z p
      let lhsMap : TensorSpace Fq dims →ₗ[Fq] Fq :=
        (LinearMap.proj p).comp
          ((PiTensorProduct.piFunEquiv (R := Fq) (fun j ↦ Fin (dims j))).toLinearMap.comp
            (singleMap i))
      let rhsMap : TensorSpace Fq dims →ₗ[Fq] Fq :=
        (LinearMap.proj (p i)).comp ((e i).comp (coordSliceLin i p))
      have heqMap : lhsMap = rhsMap := by
        refine PiTensorProduct.ext (MultilinearMap.ext fun z ↦ ?_)
        change PiTensorProduct.piFunEquiv (R := Fq) (fun j ↦ Fin (dims j))
          (singleMap i (⨂ₜ[Fq] j, z j)) p = e i (coordSlice (⨂ₜ[Fq] j, z j) i p) (p i)
        simp only [singleMap, PiTensorProduct.map_tprod, PiTensorProduct.piFunEquiv_tprod_apply,
          coordSlice_tprod, map_smul, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
          mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), LinearMap.id_apply]
      exact LinearMap.congr_fun heqMap Z
    have hsingle_fix : ∀ i : Fin r, singleMap i X = X := fun i ↦ by
      apply (PiTensorProduct.piFunEquiv (R := Fq) (fun j ↦ Fin (dims j))).injective
      funext p
      rw [hsingle_eval i X p, he_id i (hX i p)]
      simp [coordSlice]
    let setMap (s : Finset (Fin r)) : TensorSpace Fq dims →ₗ[Fq] TensorSpace Fq dims :=
      PiTensorProduct.map fun j : Fin r ↦ if j ∈ s then e j else LinearMap.id
    have hset_fix : ∀ s : Finset (Fin r), setMap s X = X := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have hid : setMap ∅ = LinearMap.id := by
          refine PiTensorProduct.ext (MultilinearMap.ext fun z ↦ ?_)
          simp [setMap]
        rw [hid, LinearMap.id_apply]
      | insert i s his ih =>
        have hcomp : setMap (insert i s) = (singleMap i).comp (setMap s) := by
          refine PiTensorProduct.ext (MultilinearMap.ext fun z ↦ ?_)
          simp only [setMap, singleMap, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
            PiTensorProduct.map_tprod]
          congr 1
          funext j
          rcases eq_or_ne j i with rfl | hne
          · simp [his]
          · rw [Function.update_of_ne hne]
            simp [Finset.mem_insert, hne]
        rw [hcomp, LinearMap.comp_apply, ih, hsingle_fix i]
    have hmem_all : setMap Finset.univ X ∈ closureSubspace U := by
      refine PiTensorProduct.induction_on' X (fun c z ↦ ?_)
        (fun x y hx hy ↦ by rw [map_add]; exact add_mem hx hy)
      rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, map_smul]
      refine Submodule.smul_mem _ c ?_
      simp only [setMap, Finset.mem_univ, ↓reduceIte, PiTensorProduct.map_tprod]
      exact tprod_mem_closureSubspace fun i ↦ he_mem i (z i)
    rwa [hset_fix Finset.univ] at hmem_all

/-- A closure-type anticode $\bigotimes_{i=1}^r U_i$ is zero if and only if at least one factor
$U_i$ is zero. -/
theorem closureSubspace_eq_bot_iff {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    {U : ∀ i : Fin r, Submodule Fq (Fin (dims i) → Fq)} :
    closureSubspace U = ⊥ ↔ ∃ i : Fin r, U i = ⊥ := by
  rw [← Submodule.finrank_eq_zero, finrank_closureSubspace, Finset.prod_eq_zero_iff]
  simp [Submodule.finrank_eq_zero]

/-- When all ambient factor dimensions are positive, $\bigotimes_{i=1}^r U_i = \mathbb{F}$ if and
only if $U_i = \mathbb{F}_q^{n_i}$ for all $i$. -/
theorem closureSubspace_eq_top_iff {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    {U : ∀ i : Fin r, Submodule Fq (Fin (dims i) → Fq)} (hdims : ∀ i : Fin r, 0 < dims i) :
    closureSubspace U = ⊤ ↔ ∀ i : Fin r, U i = ⊤ := by
  constructor
  · intro htop i
    have hprod : ∏ j : Fin r, Module.finrank Fq ↥(U j) = ∏ j : Fin r, dims j := by
      rw [← finrank_closureSubspace, htop, finrank_top, finrank_tensorSpace, totalDim_def]
    have hle : ∀ j : Fin r, Module.finrank Fq ↥(U j) ≤ dims j := fun j ↦ by
      simpa using Submodule.finrank_le (U j)
    apply Submodule.eq_top_of_finrank_eq
    simp only [Module.finrank_fin_fun]
    by_contra hne
    have hlt : Module.finrank Fq ↥(U i) < dims i := lt_of_le_of_ne (hle i) hne
    have hlt_prod : ∏ j : Fin r, Module.finrank Fq ↥(U j) < ∏ j : Fin r, dims j := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ dims (Finset.mem_univ i)]
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt
        (Finset.prod_le_prod fun j _ ↦ hle j)
        (Nat.zero_le _) (Finset.prod_pos fun j _ ↦ hdims j)
    exact hlt_prod.ne hprod
  · intro hall
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_closureSubspace, finrank_tensorSpace, totalDim_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hall i, finrank_top, Module.finrank_fin_fun]

/-- Intersection formula for closure-type anticodes:
$(\bigotimes_i U_i) \cap (\bigotimes_i V_i) = \bigotimes_i (U_i \cap V_i)$. -/
theorem closureSubspace_inf {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (U V : ∀ i : Fin r, Submodule Fq (Fin (dims i) → Fq)) :
    closureSubspace U ⊓ closureSubspace V = closureSubspace fun i ↦ U i ⊓ V i := by
  ext X
  simp only [Submodule.mem_inf, mem_closureSubspace_iff_coordSlice]
  exact ⟨fun ⟨hU, hV⟩ i p ↦ ⟨hU i p, hV i p⟩, fun h ↦ ⟨fun i p ↦ (h i p).1, fun i p ↦ (h i p).2⟩⟩

private theorem closureSubspace_mono {Fq : Type*} [CommSemiring Fq] {r : ℕ} {dims : Fin r → ℕ}
    {U V : ∀ i : Fin r, Submodule Fq (Fin (dims i) → Fq)} (hUV : ∀ i : Fin r, U i ≤ V i) :
    closureSubspace U ≤ closureSubspace V := by
  rw [closureSubspace_def, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact tprod_mem_closureSubspace fun i ↦ hUV i (hx i)

/-- Order characterization for nonzero closure-type anticodes: if $\bigotimes_i U_i \neq \{0\}$,
then $\bigotimes_i U_i \le \bigotimes_i V_i \iff \forall i,\; U_i \le V_i$. -/
theorem closureSubspace_le_iff {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    {U V : ∀ i : Fin r, Submodule Fq (Fin (dims i) → Fq)} (hne : closureSubspace U ≠ ⊥) :
    closureSubspace U ≤ closureSubspace V ↔ ∀ i : Fin r, U i ≤ V i := by
  refine ⟨fun hle i v hv ↦ ?_, closureSubspace_mono⟩
  rcases eq_or_ne v 0 with rfl | hv0
  · exact (V i).zero_mem
  have hU_ne : ∀ j : Fin r, U j ≠ ⊥ := fun j hj ↦
    hne (closureSubspace_eq_bot_iff.mpr ⟨j, hj⟩)
  have hex_u : ∀ j : Fin r, ∃ u ∈ U j, u ≠ 0 := fun j ↦ (Submodule.ne_bot_iff _).mp (hU_ne j)
  choose u hu_mem hu_ne using hex_u
  have hex_p : ∀ j : Fin r, ∃ k : Fin (dims j), u j k ≠ 0 := fun j ↦
    Function.ne_iff.mp (hu_ne j)
  choose p hp using hex_p
  let x : ∀ j : Fin r, Fin (dims j) → Fq := Function.update u i v
  have hxU : ∀ j : Fin r, x j ∈ U j := fun j ↦ by
    rcases eq_or_ne j i with rfl | hji
    · simpa [x] using hv
    · simpa [x, Function.update_of_ne hji] using hu_mem j
  have hxV : (⨂ₜ[Fq] j, x j) ∈ closureSubspace V := hle (tprod_mem_closureSubspace hxU)
  have hslice := (mem_closureSubspace_iff_coordSlice.mp hxV) i p
  rw [coordSlice_tprod] at hslice
  have hprod_eq : ∏ j ∈ Finset.univ.erase i, x j (p j) =
      ∏ j ∈ Finset.univ.erase i, u j (p j) :=
    Finset.prod_congr rfl fun j hj ↦ by
      simp [x, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hc_ne : (∏ j ∈ Finset.univ.erase i, u j (p j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hp j
  have hxi : x i = v := Function.update_self i v u
  rw [hprod_eq, hxi] at hslice
  simpa [smul_smul, inv_mul_cancel₀ hc_ne] using
    Submodule.smul_mem (V i) (∏ j ∈ Finset.univ.erase i, u j (p j))⁻¹ hslice

/-- Injectivity of `closureSubspace` on nonzero tuples: if $\bigotimes_i U_i \neq \{0\}$ and
$\bigotimes_i U_i = \bigotimes_i V_i$, then $U = V$. -/
theorem closureSubspace_inj_of_ne_bot {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    {U V : ∀ i : Fin r, Submodule Fq (Fin (dims i) → Fq)} (hne : closureSubspace U ≠ ⊥)
    (heq : closureSubspace U = closureSubspace V) :
    U = V := by
  have hle1 : ∀ i, U i ≤ V i := (closureSubspace_le_iff hne).mp heq.le
  have hle2 : ∀ i, V i ≤ U i := (closureSubspace_le_iff (heq ▸ hne)).mp heq.ge
  funext i
  exact le_antisymm (hle1 i) (hle2 i)

private def slotTuple {Fq : Type*} [CommSemiring Fq] {r : ℕ} {dims : Fin r → ℕ}
    (i : Fin r) (W : Submodule Fq (Fin (dims i) → Fq)) :
    ∀ j : Fin r, Submodule Fq (Fin (dims j) → Fq) :=
  fun j ↦ if h : j = i then
    W.map (LinearEquiv.funCongrLeft Fq Fq (finCongr (congrArg dims h))).toLinearMap
  else ⊤

private theorem slotAnticode_eq_closureSubspace_slotTuple {Fq : Type*} [CommSemiring Fq]
    {r : ℕ} {dims : Fin r → ℕ} (i : Fin r) (W : Submodule Fq (Fin (dims i) → Fq)) :
    slotAnticode i W = closureSubspace (slotTuple i W) :=
  slotAnticode_def i W

@[simp]
private theorem slotTuple_self {Fq : Type*} [CommSemiring Fq] {r : ℕ} {dims : Fin r → ℕ}
    (i : Fin r) (W : Submodule Fq (Fin (dims i) → Fq)) :
    slotTuple i W i = W := by
  simp only [slotTuple, ↓reduceDIte]
  have hid : (LinearEquiv.funCongrLeft Fq Fq (finCongr (rfl : dims i = dims i))).toLinearMap =
      LinearMap.id := by
    ext f k
    rfl
  rw [hid, Submodule.map_id]

private theorem slotTuple_of_ne {Fq : Type*} [CommSemiring Fq] {r : ℕ} {dims : Fin r → ℕ}
    (i : Fin r) (W : Submodule Fq (Fin (dims i) → Fq)) {j : Fin r} (hne : j ≠ i) :
    slotTuple i W j = ⊤ := by
  simp [slotTuple, hne]

private theorem mem_slotAnticode_iff_coordSlice {Fq : Type*} [Field Fq] {r : ℕ}
    {dims : Fin r → ℕ} {i : Fin r} {W : Submodule Fq (Fin (dims i) → Fq)}
    {X : TensorSpace Fq dims} :
    X ∈ slotAnticode i W ↔ ∀ p : ∀ j : Fin r, Fin (dims j), coordSlice X i p ∈ W := by
  rw [slotAnticode_eq_closureSubspace_slotTuple, mem_closureSubspace_iff_coordSlice]
  refine ⟨fun h p ↦ by simpa using h i p, fun h j p ↦ ?_⟩
  rcases eq_or_ne j i with rfl | hne
  · simpa using h p
  · simp [slotTuple_of_ne i W hne]

private theorem closureSubspace_eq_iInf_slotAnticode {Fq : Type*} [Field Fq] {r : ℕ}
    {dims : Fin r → ℕ} (U : ∀ i : Fin r, Submodule Fq (Fin (dims i) → Fq)) :
    closureSubspace U = ⨅ i : Fin r, slotAnticode i (U i) := by
  ext X
  simp [mem_closureSubspace_iff_coordSlice, Submodule.mem_iInf, mem_slotAnticode_iff_coordSlice]

/-- Dimension of a single-slot anticode: when all factor dimensions are positive,
$\dim_{\mathbb{F}_q}(\mathrm{slotAnticode}\,i\,W) = (n / n_i) \dim_{\mathbb{F}_q}(W)$. -/
theorem finrank_slotAnticode {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ j : Fin r, 0 < dims j) (i : Fin r) (W : Submodule Fq (Fin (dims i) → Fq)) :
    Module.finrank Fq ↥(slotAnticode i W) = (totalDim dims / dims i) * Module.finrank Fq ↥W := by
  rw [slotAnticode_eq_closureSubspace_slotTuple, finrank_closureSubspace,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), slotTuple_self, mul_comm]
  congr 1
  have hprod : ∏ j ∈ Finset.univ.erase i, Module.finrank Fq ↥(slotTuple i W j) =
      ∏ j ∈ Finset.univ.erase i, dims j :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [slotTuple_of_ne i W (Finset.ne_of_mem_erase hj), finrank_top, Module.finrank_fin_fun]
  rw [hprod, totalDim_def, ← Finset.mul_prod_erase Finset.univ dims (Finset.mem_univ i),
    Nat.mul_div_right _ (hdims i)]

@[simp]
private theorem slotAnticode_bot {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (i : Fin r) :
    slotAnticode i (⊥ : Submodule Fq (Fin (dims i) → Fq)) = ⊥ := by
  rw [slotAnticode_eq_closureSubspace_slotTuple, closureSubspace_eq_bot_iff]
  exact ⟨i, slotTuple_self i ⊥⟩

@[simp]
private theorem slotAnticode_top {Fq : Type*} [CommSemiring Fq] {r : ℕ} {dims : Fin r → ℕ}
    (i : Fin r) :
    slotAnticode i (⊤ : Submodule Fq (Fin (dims i) → Fq)) = ⊤ := by
  have htop : slotTuple i (⊤ : Submodule Fq (Fin (dims i) → Fq)) = fun _ ↦ ⊤ := by
    funext j
    rcases eq_or_ne j i with rfl | hne
    · exact slotTuple_self j ⊤
    · exact slotTuple_of_ne i ⊤ hne
  rw [slotAnticode_eq_closureSubspace_slotTuple, htop, closureSubspace_def]
  have hset : { X : TensorSpace Fq dims | ∃ x : ∀ j : Fin r, Fin (dims j) → Fq,
      (∀ j : Fin r, x j ∈ (⊤ : Submodule Fq (Fin (dims j) → Fq))) ∧ (⨂ₜ[Fq] j, x j) = X } =
      Set.range (PiTensorProduct.tprod Fq) := by
    ext X
    simp
  rw [hset, PiTensorProduct.span_tprod_eq_top]

/-- When all factor dimensions are positive, `slotAnticode i W = ⊥` if and only if `W = ⊥`. -/
theorem slotAnticode_eq_bot_iff {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ j : Fin r, 0 < dims j) {i : Fin r} {W : Submodule Fq (Fin (dims i) → Fq)} :
    slotAnticode i W = ⊥ ↔ W = ⊥ := by
  rw [slotAnticode_eq_closureSubspace_slotTuple, closureSubspace_eq_bot_iff]
  refine ⟨?_, fun hW ↦ ⟨i, by rw [slotTuple_self, hW]⟩⟩
  rintro ⟨j, hj⟩
  rcases eq_or_ne j i with rfl | hne
  · simpa using hj
  · rw [slotTuple_of_ne i W hne, ← Submodule.finrank_eq_zero, finrank_top,
      Module.finrank_fin_fun] at hj
    exact absurd hj (hdims j).ne'

/-- When all factor dimensions are positive, `slotAnticode i W = ⊤` if and only if `W = ⊤`. -/
theorem slotAnticode_eq_top_iff {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (hdims : ∀ j : Fin r, 0 < dims j) {i : Fin r} {W : Submodule Fq (Fin (dims i) → Fq)} :
    slotAnticode i W = ⊤ ↔ W = ⊤ := by
  rw [slotAnticode_eq_closureSubspace_slotTuple, closureSubspace_eq_top_iff hdims]
  refine ⟨fun h ↦ by simpa using h i, fun hW j ↦ ?_⟩
  rcases eq_or_ne j i with rfl | hne
  · simp [hW]
  · exact slotTuple_of_ne i W hne

/-- Intersection of single-slot anticodes in the same slot:
`slotAnticode i W₁ ⊓ slotAnticode i W₂ = slotAnticode i (W₁ ⊓ W₂)`. -/
theorem slotAnticode_inf_same {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (i : Fin r) (W₁ W₂ : Submodule Fq (Fin (dims i) → Fq)) :
    slotAnticode i W₁ ⊓ slotAnticode i W₂ = slotAnticode i (W₁ ⊓ W₂) := by
  simp only [slotAnticode_eq_closureSubspace_slotTuple, closureSubspace_inf]
  congr 1
  funext j
  rcases eq_or_ne j i with rfl | hne
  · simp
  · simp [slotTuple_of_ne i _ hne]

/-- Order isomorphism property of `slotAnticode i` when all factor dimensions are positive:
`slotAnticode i W₁ ≤ slotAnticode i W₂ ↔ W₁ ≤ W₂`. -/
theorem slotAnticode_le_slotAnticode_same_iff {Fq : Type*} [Field Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : ∀ j : Fin r, 0 < dims j) {i : Fin r}
    {W₁ W₂ : Submodule Fq (Fin (dims i) → Fq)} :
    slotAnticode i W₁ ≤ slotAnticode i W₂ ↔ W₁ ≤ W₂ := by
  rcases eq_or_ne W₁ ⊥ with rfl | hne
  · simp
  · have hbot : closureSubspace (slotTuple i W₁) ≠ ⊥ := by
      rw [← slotAnticode_eq_closureSubspace_slotTuple]
      exact mt (slotAnticode_eq_bot_iff hdims).mp hne
    rw [slotAnticode_eq_closureSubspace_slotTuple, slotAnticode_eq_closureSubspace_slotTuple,
      closureSubspace_le_iff hbot]
    refine ⟨fun h ↦ by simpa using h i, fun hW j ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hji
    · simpa using hW
    · simp [slotTuple_of_ne i _ hji]

/-- Two single-slot anticodes in distinct slots coincide only when both factor subspaces are
zero or both are full. -/
theorem slotAnticode_eq_slotAnticode_of_ne {Fq : Type*} [Field Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : ∀ j : Fin r, 0 < dims j) {i₁ i₂ : Fin r} (hne : i₁ ≠ i₂)
    {W₁ : Submodule Fq (Fin (dims i₁) → Fq)} {W₂ : Submodule Fq (Fin (dims i₂) → Fq)}
    (heq : slotAnticode i₁ W₁ = slotAnticode i₂ W₂) :
    (W₁ = ⊥ ∧ W₂ = ⊥) ∨ (W₁ = ⊤ ∧ W₂ = ⊤) := by
  rcases eq_or_ne W₁ ⊥ with rfl | hW₁
  · rw [slotAnticode_bot, eq_comm, slotAnticode_eq_bot_iff hdims] at heq
    exact Or.inl ⟨rfl, heq⟩
  · have hbot : closureSubspace (slotTuple i₁ W₁) ≠ ⊥ := by
      rw [← slotAnticode_eq_closureSubspace_slotTuple]
      exact mt (slotAnticode_eq_bot_iff hdims).mp hW₁
    rw [slotAnticode_eq_closureSubspace_slotTuple,
      slotAnticode_eq_closureSubspace_slotTuple] at heq
    have hfun := closureSubspace_inj_of_ne_bot hbot heq
    have h1 := congr_fun hfun i₁
    rw [slotTuple_self, slotTuple_of_ne i₂ W₂ hne] at h1
    have h2 := congr_fun hfun i₂
    rw [slotTuple_of_ne i₁ W₁ hne.symm, slotTuple_self] at h2
    exact Or.inr ⟨h1, h2.symm⟩

private theorem dotProductBilin_nondegenerate (Fq : Type*) [Field Fq] (m : ℕ) :
    (dotProductBilin Fq Fq : LinearMap.BilinForm Fq (Fin m → Fq)).Nondegenerate := by
  let B : LinearMap.BilinForm Fq (Fin m → Fq) := dotProductBilin Fq Fq
  have : B.IsPerfPair := TauCeti.dotProductBilin_isPerfPair Fq (Fin m)
  refine ⟨fun x hx ↦ (LinearMap.IsPerfPair.bijective_left B).1
    (LinearMap.ext fun y ↦ by simp [B, hx y]),
    fun x hx ↦ (LinearMap.IsPerfPair.bijective_right B).1
    (LinearMap.ext fun y ↦ by simp [B, hx y])⟩

private theorem orthogonal_dotProduct_orthogonal {Fq : Type*} [Field Fq] {m : ℕ}
    (W : Submodule Fq (Fin m → Fq)) :
    LinearMap.BilinForm.orthogonal (dotProductBilin Fq Fq)
      (LinearMap.BilinForm.orthogonal (dotProductBilin Fq Fq) W) = W := by
  have hrefl : (dotProductBilin Fq Fq : LinearMap.BilinForm Fq (Fin m → Fq)).IsRefl :=
    fun x y h ↦ (TauCeti.isSymm_dotProductBilin.eq x y).symm.trans h
  exact LinearMap.BilinForm.orthogonal_orthogonal (dotProductBilin_nondegenerate Fq m) hrefl W

/-- Orthogonal dual of a single-slot anticode:
$(\mathrm{slotAnticode}\,i\,W)^\perp = \mathrm{slotAnticode}\,i\,W^\perp$. -/
theorem dualCode_slotAnticode {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (i : Fin r) (W : Submodule Fq (Fin (dims i) → Fq)) :
    dualCode (slotAnticode i W) =
      slotAnticode i (LinearMap.BilinForm.orthogonal (dotProductBilin Fq Fq) W) := by
  let Wperp := LinearMap.BilinForm.orthogonal (dotProductBilin Fq Fq) W
  have hle : slotAnticode i Wperp ≤ dualCode (slotAnticode i W) := by
    rw [slotAnticode_eq_closureSubspace_slotTuple, closureSubspace_def, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_dualCode_iff]
    intro Y hY
    have hY_le : slotAnticode i W ≤
        LinearMap.ker ((tensorDot Fq dims).flip (⨂ₜ[Fq] j, x j)) := by
      rw [slotAnticode_eq_closureSubspace_slotTuple, closureSubspace_def, Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      change tensorDot Fq dims (⨂ₜ[Fq] j, y j) (⨂ₜ[Fq] j, x j) = 0
      rw [tensorDot_tprod]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hxi : x i ∈ Wperp := by simpa using hx i
      have hyi : y i ∈ W := by simpa using hy i
      exact hxi (y i) hyi
    exact hY_le hY
  by_cases hdims : ∀ j : Fin r, 0 < dims j
  · refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    rw [finrank_dualCode, finrank_slotAnticode hdims, finrank_slotAnticode hdims,
      LinearMap.BilinForm.finrank_orthogonal (dotProductBilin_nondegenerate Fq (dims i)),
      Module.finrank_fin_fun, Nat.mul_sub]
    have htot : (totalDim dims / dims i) * dims i = totalDim dims := by
      rw [totalDim_def, ← Finset.mul_prod_erase Finset.univ dims (Finset.mem_univ i),
        Nat.mul_div_right _ (hdims i), mul_comm]
    rw [htot]
  · push Not at hdims
    obtain ⟨j, hj⟩ := hdims
    have htot0 : Module.finrank Fq (TensorSpace Fq dims) = 0 := by
      rw [finrank_tensorSpace, totalDim_def]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (Nat.le_zero.mp hj)
    have h1 : dualCode (slotAnticode i W) = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.le_zero.mp (htot0 ▸ Submodule.finrank_le _))
    have h2 : slotAnticode i Wperp = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.le_zero.mp (htot0 ▸ Submodule.finrank_le _))
    rw [h1, h2]

private theorem dualCode_iSup {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    {ι : Type*} (S : ι → TensorCode Fq dims) :
    dualCode (⨆ i : ι, S i) = ⨅ i : ι, dualCode (S i) := by
  apply le_antisymm
  · refine le_iInf fun i ↦ ?_
    rw [le_dualCode_iff]
    exact (le_iSup S i).trans (le_dualCode_iff.mp le_rfl)
  · rw [le_dualCode_iff]
    refine iSup_le fun i ↦ ?_
    rw [← le_dualCode_iff]
    exact iInf_le (fun j ↦ dualCode (S j)) i

/-- Orthogonal dual of a closure-type anticode:
$(\bigotimes_{i=1}^r U_i)^\perp = \sum_{i=1}^r \mathrm{slotAnticode}\,i\,U_i^\perp$. -/
theorem dualCode_closureSubspace {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (U : ∀ i : Fin r, Submodule Fq (Fin (dims i) → Fq)) :
    dualCode (closureSubspace U) =
      ⨆ i : Fin r,
        slotAnticode i (LinearMap.BilinForm.orthogonal (dotProductBilin Fq Fq) (U i)) := by
  have hdual : dualCode (⨆ i : Fin r,
      slotAnticode i (LinearMap.BilinForm.orthogonal (dotProductBilin Fq Fq) (U i))) =
      closureSubspace U := by
    rw [dualCode_iSup, closureSubspace_eq_iInf_slotAnticode]
    refine iInf_congr fun i ↦ ?_
    rw [dualCode_slotAnticode, orthogonal_dotProduct_orthogonal]
  rw [← hdual, dualCode_dualCode]

/-- Characterization of the dual closure-type anticode family
$\overline{\mathcal{A}^{\mathrm{cl}}}$. -/
theorem mem_dualAnticodeFamily_closure_iff {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} {B : TensorCode Fq dims} :
    B ∈ dualAnticodeFamily (closureAnticodes Fq dims) ↔
      ∃ A : ∀ i : Fin r, Submodule Fq (Fin (dims i) → Fq),
        (⨆ i : Fin r, slotAnticode i (A i)) = B := by
  rw [mem_dualAnticodeFamily_iff]
  constructor
  · rintro ⟨A', hA', rfl⟩
    obtain ⟨U, rfl⟩ := mem_closureAnticodes_iff.mp hA'
    exact ⟨fun i ↦ LinearMap.BilinForm.orthogonal (dotProductBilin Fq Fq) (U i),
      (dualCode_closureSubspace U).symm⟩
  · rintro ⟨A, rfl⟩
    refine ⟨closureSubspace fun i ↦ LinearMap.BilinForm.orthogonal (dotProductBilin Fq Fq) (A i),
      mem_closureAnticodes_iff.mpr ⟨_, rfl⟩, ?_⟩
    rw [dualCode_closureSubspace]
    exact iSup_congr fun i ↦ by rw [orthogonal_dotProduct_orthogonal]

/-- Every dual closure-type anticode in $\overline{\mathcal{A}^{\mathrm{cl}}}$ is a perfect
subspace. -/
theorem dualAnticodeFamily_closure_subset_perfect {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    (dims : Fin r → ℕ) :
    dualAnticodeFamily (closureAnticodes Fq dims) ⊆ perfectAnticodes Fq dims := by
  intro B hB
  rw [mem_perfectAnticodes_iff]
  obtain ⟨A, rfl⟩ := mem_dualAnticodeFamily_closure_iff.mp hB
  let S : Fin r → Set (TensorSpace Fq dims) := fun i ↦
    { X : TensorSpace Fq dims | ∃ x : ∀ j : Fin r, Fin (dims j) → Fq,
      (∀ j : Fin r, x j ∈ slotTuple i (A i) j) ∧ (⨂ₜ[Fq] j, x j) = X }
  have hspan : Submodule.span Fq (⋃ i : Fin r, S i) = ⨆ i : Fin r, slotAnticode i (A i) := by
    rw [Submodule.span_iUnion]
    exact iSup_congr fun i ↦
      (closureSubspace_def (slotTuple i (A i))).symm.trans
        (slotAnticode_eq_closureSubspace_slotTuple i (A i)).symm
  refine isPerfectSubspace_of_span_decomposable hspan ?_
  rintro X hX
  obtain ⟨i, x, _, rfl⟩ := Set.mem_iUnion.mp hX
  exact PiTensorProduct.isDecomposable_tprod x

/-- Self-duality $\overline{\mathcal{A}^{\mathrm{D}}} = \mathcal{A}^{\mathrm{D}}$ of the
Delsarte-type anticode family. -/
theorem dualAnticodeFamily_delsarte_eq {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    (dims : Fin r → ℕ) :
    dualAnticodeFamily (delsarteAnticodes Fq dims) = delsarteAnticodes Fq dims := by
  ext B
  rw [mem_dualAnticodeFamily_iff]
  constructor
  · rintro ⟨A', hA', rfl⟩
    obtain ⟨p, hp, i, hip, W, rfl⟩ := mem_delsarteAnticodes_iff.mp hA'
    rw [dualCode_slotAnticode, mem_delsarteAnticodes_iff]
    exact ⟨p, hp, i, hip, _, rfl⟩
  · intro hB
    obtain ⟨p, hp, i, hip, W, rfl⟩ := mem_delsarteAnticodes_iff.mp hB
    refine ⟨slotAnticode i (LinearMap.BilinForm.orthogonal (dotProductBilin Fq Fq) W),
      mem_delsarteAnticodes_iff.mpr ⟨p, hp, i, hip, _, rfl⟩, ?_⟩
    rw [dualCode_slotAnticode, orthogonal_dotProduct_orthogonal]

/-- Self-duality $\overline{\mathcal{A}^{\mathrm{R}}} = \mathcal{A}^{\mathrm{R}}$ of the
Ravagnani-type anticode family. -/
theorem dualAnticodeFamily_ravagnani_eq {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    (dims : Fin r → ℕ) :
    dualAnticodeFamily (ravagnaniAnticodes Fq dims) = ravagnaniAnticodes Fq dims := by
  ext B
  rw [mem_dualAnticodeFamily_iff]
  constructor
  · rintro ⟨A', hA', rfl⟩
    obtain ⟨i, hi, W, rfl⟩ := mem_ravagnaniAnticodes_iff.mp hA'
    rw [dualCode_slotAnticode, mem_ravagnaniAnticodes_iff]
    exact ⟨i, hi, _, rfl⟩
  · intro hB
    obtain ⟨i, hi, W, rfl⟩ := mem_ravagnaniAnticodes_iff.mp hB
    refine ⟨slotAnticode i (LinearMap.BilinForm.orthogonal (dotProductBilin Fq Fq) W),
      mem_ravagnaniAnticodes_iff.mpr ⟨i, hi, _, rfl⟩, ?_⟩
    rw [dualCode_slotAnticode, orthogonal_dotProduct_orthogonal]

private theorem closureAnticodes_subset_perfectAnticodes {Fq : Type*} [Field Fq] [Fintype Fq]
    {r : ℕ} (dims : Fin r → ℕ) :
    closureAnticodes Fq dims ⊆ perfectAnticodes Fq dims := by
  intro B hB
  obtain ⟨U, rfl⟩ := mem_closureAnticodes_iff.mp hB
  exact mem_perfectAnticodes_iff.mpr (isPerfectSubspace_closureSubspace U)

private theorem delsarteAnticodes_subset_closureAnticodes {Fq : Type*} [Field Fq] [Fintype Fq]
    {r : ℕ} (dims : Fin r → ℕ) :
    delsarteAnticodes Fq dims ⊆ closureAnticodes Fq dims := by
  intro B hB
  obtain ⟨_, _, i, _, W, rfl⟩ := mem_delsarteAnticodes_iff.mp hB
  exact mem_closureAnticodes_iff.mpr ⟨slotTuple i W,
    (slotAnticode_eq_closureSubspace_slotTuple i W).symm⟩

private theorem ravagnaniAnticodes_subset_delsarteAnticodes {Fq : Type*} [Field Fq] [Fintype Fq]
    {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims) :
    ravagnaniAnticodes Fq dims ⊆ delsarteAnticodes Fq dims := by
  obtain ⟨hr, _, hmin, hmax⟩ := isTensorDims_iff.mp hdims
  have hr0 : 0 < r := by omega
  intro B hB
  obtain ⟨i, hi, W, rfl⟩ := mem_ravagnaniAnticodes_iff.mp hB
  rw [mem_delsarteAnticodes_iff]
  let iLast : Fin r := ⟨r - 1, Nat.sub_lt hr0 Nat.one_pos⟩
  rcases ne_or_eq i iLast with hne | rfl
  · exact ⟨iLast, (lastDim_of_pos dims hr0).symm, i, hne, W, rfl⟩
  · let iFirst : Fin r := ⟨0, hr0⟩
    have hlast_eq_first : lastDim dims = firstDim dims := by
      rw [lastDim_of_pos dims hr0, hi]
    have hp : dims iFirst = lastDim dims :=
      le_antisymm (hmax iFirst) (hlast_eq_first ▸ hmin iFirst)
    have hne : iLast ≠ iFirst := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [iLast, iFirst] at hval
      omega
    exact ⟨iFirst, hp, iLast, hne, W, rfl⟩

/-- Every dual Delsarte-type anticode belongs to $\mathcal{A}^{\mathrm{ps}}$. -/
theorem dualAnticodeFamily_delsarte_subset_perfect {Fq : Type*} [Field Fq] [Fintype Fq]
    {r : ℕ} (dims : Fin r → ℕ) :
    dualAnticodeFamily (delsarteAnticodes Fq dims) ⊆ perfectAnticodes Fq dims := by
  rw [dualAnticodeFamily_delsarte_eq]
  exact (delsarteAnticodes_subset_closureAnticodes dims).trans
    (closureAnticodes_subset_perfectAnticodes dims)

/-- Every dual Ravagnani-type anticode belongs to $\mathcal{A}^{\mathrm{ps}}$. -/
theorem dualAnticodeFamily_ravagnani_subset_perfect {Fq : Type*} [Field Fq] [Fintype Fq]
    {r : ℕ} (dims : Fin r → ℕ) :
    dualAnticodeFamily (ravagnaniAnticodes Fq dims) ⊆ perfectAnticodes Fq dims := by
  rw [dualAnticodeFamily_ravagnani_eq]
  intro B hB
  obtain ⟨i, _, W, rfl⟩ := mem_ravagnaniAnticodes_iff.mp hB
  rw [slotAnticode_eq_closureSubspace_slotTuple]
  exact mem_perfectAnticodes_iff.mpr (isPerfectSubspace_closureSubspace (slotTuple i W))

private theorem tensorWeight_le_of_mem {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    {A : Finset (TensorCode Fq dims)} {C B : TensorCode Fq dims} {j : ℕ}
    (hBA : B ∈ A) (hjB : j ≤ Module.finrank Fq ↥(C ⊓ B)) :
    tensorWeight A C j ≤ Module.finrank Fq ↥B := by
  rw [tensorWeight_def, ite_eq_left ⟨B, hBA, hjB⟩]
  exact Nat.sInf_le ⟨B, hBA, hjB, rfl⟩

private theorem tensorWeight_le_fallback {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (A : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims) (j : ℕ) :
    tensorWeight A C j ≤ totalDim dims + ravagnaniStep dims := by
  rw [tensorWeight_def]
  split_ifs with hex
  · obtain ⟨B, hBA, hjB⟩ := hex
    have h1 :
        sInf { d : ℕ | ∃ B ∈ A, j ≤ Module.finrank Fq ↥(C ⊓ B) ∧ Module.finrank Fq ↥B = d } ≤
          Module.finrank Fq ↥B := Nat.sInf_le ⟨B, hBA, hjB, rfl⟩
    have h2 : Module.finrank Fq ↥B ≤ totalDim dims := by
      simpa [finrank_tensorSpace] using Submodule.finrank_le B
    omega
  · exact le_rfl

private theorem tensorWeight_anti_family {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    {A₁ A₂ : Finset (TensorCode Fq dims)} (hsub : A₁ ⊆ A₂) (C : TensorCode Fq dims) (j : ℕ) :
    tensorWeight A₂ C j ≤ tensorWeight A₁ C j := by
  by_cases hex₁ : ∃ B ∈ A₁, j ≤ Module.finrank Fq ↥(C ⊓ B)
  · rw [tensorWeight_def A₁ C j, ite_eq_left hex₁]
    obtain ⟨B₁, hB₁, hj₁⟩ := hex₁
    refine le_csInf ⟨Module.finrank Fq ↥B₁, B₁, hB₁, hj₁, rfl⟩ ?_
    rintro d ⟨B, hB, hj, rfl⟩
    exact tensorWeight_le_of_mem (hsub hB) hj
  · rw [tensorWeight_def A₁ C j, ite_eq_right hex₁]
    exact tensorWeight_le_fallback A₂ C j

/-- Monotonicity $t_j(\mathcal{C}) \le t_{j+1}(\mathcal{C})$ of generalized tensor weights
in $j$. -/
theorem tensorWeight_mono_j {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (A : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims) (j : ℕ) :
    tensorWeight A C j ≤ tensorWeight A C (j + 1) := by
  by_cases hex : ∃ B ∈ A, j + 1 ≤ Module.finrank Fq ↥(C ⊓ B)
  · rw [tensorWeight_def A C (j + 1), ite_eq_left hex]
    obtain ⟨B₀, hB₀, hj₀⟩ := hex
    refine le_csInf ⟨Module.finrank Fq ↥B₀, B₀, hB₀, hj₀, rfl⟩ ?_
    rintro d ⟨B, hB, hj, rfl⟩
    exact tensorWeight_le_of_mem hB (Nat.le_of_succ_le hj)
  · rw [tensorWeight_def A C (j + 1), ite_eq_right hex]
    exact tensorWeight_le_fallback A C j

/-- Monotonicity $s_j(\mathcal{C}) \le s_{j+1}(\mathcal{C})$ of dual generalized tensor weights
in $j$. -/
theorem dualTensorWeight_mono_j {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (A : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims) (j : ℕ) :
    dualTensorWeight A C j ≤ dualTensorWeight A C (j + 1) := by
  rw [dualTensorWeight_def, dualTensorWeight_def]
  exact tensorWeight_mono_j (dualAnticodeFamily A) C j

/-- Hierarchy inequality $t_j^{\mathrm{ps}}(\mathcal{C}) \le t_j^{\mathrm{cl}}(\mathcal{C})$. -/
theorem tensorWeight_ps_le_cl {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (C : TensorCode Fq dims) (j : ℕ) :
    tensorWeight (perfectAnticodes Fq dims) C j ≤
      tensorWeight (closureAnticodes Fq dims) C j :=
  tensorWeight_anti_family (closureAnticodes_subset_perfectAnticodes dims) C j

/-- Hierarchy inequality $t_j^{\mathrm{cl}}(\mathcal{C}) \le t_j^{\mathrm{D}}(\mathcal{C})$. -/
theorem tensorWeight_cl_le_D {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (C : TensorCode Fq dims) (j : ℕ) :
    tensorWeight (closureAnticodes Fq dims) C j ≤
      tensorWeight (delsarteAnticodes Fq dims) C j :=
  tensorWeight_anti_family (delsarteAnticodes_subset_closureAnticodes dims) C j

/-- Hierarchy inequality $t_j^{\mathrm{D}}(\mathcal{C}) \le t_j^{\mathrm{R}}(\mathcal{C})$ under
standing tensor dimension assumptions. -/
theorem tensorWeight_D_le_R {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) (j : ℕ) :
    tensorWeight (delsarteAnticodes Fq dims) C j ≤
      tensorWeight (ravagnaniAnticodes Fq dims) C j :=
  tensorWeight_anti_family (ravagnaniAnticodes_subset_delsarteAnticodes hdims) C j

/-- Equality $s_j^{\mathrm{D}}(\mathcal{C}) = t_j^{\mathrm{D}}(\mathcal{C})$ of dual and primal
Delsarte-type tensor weights. -/
theorem dualTensorWeight_delsarte_eq {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (C : TensorCode Fq dims) (j : ℕ) :
    dualTensorWeight (delsarteAnticodes Fq dims) C j =
      tensorWeight (delsarteAnticodes Fq dims) C j := by
  rw [dualTensorWeight_def, dualAnticodeFamily_delsarte_eq]

/-- Equality $s_j^{\mathrm{R}}(\mathcal{C}) = t_j^{\mathrm{R}}(\mathcal{C})$ of dual and primal
Ravagnani-type tensor weights. -/
theorem dualTensorWeight_ravagnani_eq {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (C : TensorCode Fq dims) (j : ℕ) :
    dualTensorWeight (ravagnaniAnticodes Fq dims) C j = ravagnaniWeight C j := by
  rw [dualTensorWeight_def, dualAnticodeFamily_ravagnani_eq, ravagnaniWeight_def]

/-! ### 4. Binomial-Moment / Weight-Distribution Inversion & Boundary Moments
(`prop:oldBaWb`, `prop:Badetermied`) -/

private theorem inf'_mem_of_inf_closed {α : Type*} [SemilatticeInf α] {M s : Finset α}
    (hInf : ∀ x ∈ M, ∀ y ∈ M, x ⊓ y ∈ M) (hsub : s ⊆ M) (hs : s.Nonempty) :
    s.inf' hs id ∈ M := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hsub (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    rw [Finset.inf'_cons ht]
    exact hInf a (hsub (Finset.mem_cons_self a t)) _
      (ih (Finset.Subset.trans (Finset.subset_cons _) hsub))

/-- Poset-level decomposition of per-anticode binomial moments over a $\sqcap$-closed anticode
family: for $B \in \mathcal{A}$, $B_B^{(j)}(\mathcal{C}) = \sum_{B' \in \mathcal{A},\, B' \le B}
W_{B'}^{(j)}(\mathcal{C})$. -/
theorem binomMomentAt_eq_sum_weightDistAt {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} [DecidableEq (TensorCode Fq dims)] {A : Finset (TensorCode Fq dims)}
    (hInf : ∀ B₁ ∈ A, ∀ B₂ ∈ A, B₁ ⊓ B₂ ∈ A)
    (C : TensorCode Fq dims) {B : TensorCode Fq dims} (hB : B ∈ A) (j : ℕ) :
    binomMomentAt C B j =
      ∑ B' ∈ Finset.Iic (⟨B, hB⟩ : { x // x ∈ A }), weightDistAt A C B'.1 j := by
  classical
  have hfin : Finite (TensorCode Fq dims) :=
    have : Finite (TensorSpace Fq dims) := Module.finite_of_finite Fq
    inferInstance
  let _ : Fintype (TensorCode Fq dims) := Fintype.ofFinite _
  let S : Finset (TensorCode Fq dims) :=
    Finset.univ.filter fun D ↦ D ≤ C ⊓ B ∧ Module.finrank Fq ↥D = j
  let F (B' : TensorCode Fq dims) : Finset (TensorCode Fq dims) :=
    Finset.univ.filter fun D ↦
      D ≤ C ⊓ B' ∧ Module.finrank Fq ↥D = j ∧ ∀ B'' ∈ A, D ≤ B'' → B'' ≤ B' → B'' = B'
  have hB_moment : binomMomentAt C B j = (S.card : ℚ) := by
    have hcard := Submodule.natCard_le_and_finrank_eq (C ⊓ B) j
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_of_subtype S (by simp [S])] at hcard
    rw [binomMomentAt_apply, hcard]
    exact ((Nat.castRingHom ℚ).map_qBinom (Fintype.card Fq) (Module.finrank Fq ↥(C ⊓ B)) j).symm
  have hW_card : ∀ B' : TensorCode Fq dims, weightDistAt A C B' j = ((F B').card : ℚ) := fun B' ↦ by
    rw [weightDistAt_def]
    have hset : { D : TensorCode Fq dims | D ≤ C ⊓ B' ∧ Module.finrank Fq ↥D = j ∧
        ∀ B'' ∈ A, D ≤ B'' → B'' ≤ B' → B'' = B' } = (F B' : Set (TensorCode Fq dims)) := by
      ext D; simp [F]
    rw [hset, Set.ncard_coe_finset]
  have hpart : S = (A.filter fun B' ↦ B' ≤ B).biUnion F := by
    ext D
    simp only [S, F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    refine ⟨?_, fun ⟨B', ⟨_, hB'B⟩, hDCB', hDj, _⟩ ↦
      ⟨hDCB'.trans (inf_le_inf_left C hB'B), hDj⟩⟩
    rintro ⟨hDCB, hDj⟩
    let M := A.filter fun B'' ↦ D ≤ B'' ∧ B'' ≤ B
    have hBM : B ∈ M := Finset.mem_filter.mpr ⟨hB, (le_inf_iff.mp hDCB).2, le_rfl⟩
    have hM_inf : ∀ x ∈ M, ∀ y ∈ M, x ⊓ y ∈ M := fun x hx y hy ↦ by
      rcases Finset.mem_filter.mp hx with ⟨hxA, hDx, hxB⟩
      rcases Finset.mem_filter.mp hy with ⟨hyA, hDy, _⟩
      exact Finset.mem_filter.mpr ⟨hInf x hxA y hyA, le_inf hDx hDy, inf_le_left.trans hxB⟩
    let B₀ := M.inf' ⟨B, hBM⟩ id
    rcases Finset.mem_filter.mp (inf'_mem_of_inf_closed hM_inf Finset.Subset.rfl ⟨B, hBM⟩) with
      ⟨hB₀A, hDB₀, hB₀B⟩
    refine ⟨B₀, ⟨hB₀A, hB₀B⟩, le_inf (le_inf_iff.mp hDCB).1 hDB₀, hDj, fun B'' hB''A hDB'' hle ↦ ?_⟩
    exact le_antisymm hle (Finset.inf'_le id (Finset.mem_filter.mpr ⟨hB''A, hDB'', hle.trans hB₀B⟩))
  have hdisj : (↑(A.filter fun B' ↦ B' ≤ B) : Set (TensorCode Fq dims)).PairwiseDisjoint F := by
    intro B₁ hB₁ B₂ hB₂ hne
    refine Finset.disjoint_left.mpr fun D hD₁ hD₂ ↦ hne ?_
    simp only [Finset.mem_coe, Finset.mem_filter] at hB₁ hB₂
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hD₁ hD₂
    have hInfMem : B₁ ⊓ B₂ ∈ A := hInf B₁ hB₁.1 B₂ hB₂.1
    have hD_le : D ≤ B₁ ⊓ B₂ := le_inf (le_inf_iff.mp hD₁.1).2 (le_inf_iff.mp hD₂.1).2
    exact (hD₁.2.2 _ hInfMem hD_le inf_le_left).symm.trans (hD₂.2.2 _ hInfMem hD_le inf_le_right)
  rw [hB_moment, hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
  refine (Finset.sum_congr rfl fun B' _ ↦ (hW_card B').symm).trans (Finset.sum_bij
    (fun Y _ ↦ ⟨Y, (Finset.mem_filter.mp ‹_›).1⟩)
    (fun Y hY ↦ Finset.mem_Iic.mpr (Finset.mem_filter.mp hY).2)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun Y hY ↦ ⟨Y.1, Finset.mem_filter.mpr ⟨Y.2, (Finset.mem_Iic.mp hY : Y ≤ ⟨B, hB⟩)⟩, rfl⟩)
    fun _ _ ↦ rfl)

/-- Poset Möbius inversion recovering per-anticode weight counts from per-anticode binomial
moments on any $\sqcap$-closed anticode family $\mathcal{A}$. -/
theorem weightDistAt_eq_sum_moebius_binomMomentAt {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} [DecidableEq (TensorCode Fq dims)] {A : Finset (TensorCode Fq dims)}
    (hInf : ∀ B₁ ∈ A, ∀ B₂ ∈ A, B₁ ⊓ B₂ ∈ A)
    (C : TensorCode Fq dims) (B : { x // x ∈ A }) (j : ℕ) :
    weightDistAt A C B.1 j =
      ∑ B' ∈ Finset.Iic B, IncidenceAlgebra.mu ℚ B' B * binomMomentAt C B'.1 j :=
  moebius_inversion (f := fun X : { x // x ∈ A } ↦ weightDistAt A C X.1 j)
    (g := fun X : { x // x ∈ A } ↦ binomMomentAt C X.1 j)
    (fun X ↦ binomMomentAt_eq_sum_weightDistAt hInf C X.2 j) B

/-- Fiber-regular level aggregation identity: if $\mathcal{A}$ is $\sqcap$-closed and every
$B' \in \mathcal{A}_b$ ($b \le a$) lies in exactly $c(b, a)$ anticodes $B \in \mathcal{A}_a$,
then $B_a^{(j)}(\mathcal{C}) = \sum_{b=0}^a W_b^{(j)}(\mathcal{C}) \, c(b, a)$. -/
theorem binomMoment_eq_sum_weightDist_mul_fiber {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} {A : Finset (TensorCode Fq dims)}
    (hInf : ∀ B₁ ∈ A, ∀ B₂ ∈ A, B₁ ⊓ B₂ ∈ A)
    (C : TensorCode Fq dims) (j a : ℕ) {c : ℕ → ℕ → ℕ}
    (hc : ∀ b ≤ a, ∀ B' ∈ anticodesOfDim A b,
      ({ B : TensorCode Fq dims | B ∈ anticodesOfDim A a ∧ B' ≤ B }).ncard = c b a) :
    binomMoment A C j a =
      ∑ b ∈ Finset.range (a + 1), weightDist A C j b * (c b a : ℚ) := by
  classical
  rw [binomMoment_def]
  have hexpand : ∑ B ∈ anticodesOfDim A a, binomMomentAt C B j =
      ∑ B ∈ anticodesOfDim A a, ∑ B' ∈ A.filter (· ≤ B), weightDistAt A C B' j :=
    Finset.sum_congr rfl fun B hB ↦ by
      have hBA := (mem_anticodesOfDim_iff.mp hB).1
      rw [binomMomentAt_eq_sum_weightDistAt hInf C hBA j]
      exact Finset.sum_bij (fun Y _ ↦ Y.1)
        (fun Y hY ↦ Finset.mem_filter.mpr ⟨Y.2, (Finset.mem_Iic.mp hY : Y ≤ ⟨B, hBA⟩)⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun Y hY ↦ ⟨⟨Y, (Finset.mem_filter.mp hY).1⟩,
          Finset.mem_Iic.mpr (Finset.mem_filter.mp hY).2, rfl⟩) (fun _ _ ↦ rfl)
  rw [hexpand, Finset.sum_comm'
    (t' := A.filter fun B' : TensorCode Fq dims ↦ Module.finrank Fq ↥B' ≤ a)
    (s' := fun B' ↦ (anticodesOfDim A a).filter (B' ≤ ·)) fun B B' ↦ by
      simp only [mem_anticodesOfDim_iff, Finset.mem_filter]
      exact ⟨fun ⟨⟨hBA, hBdim⟩, hB'A, hB'B⟩ ↦
        ⟨⟨⟨hBA, hBdim⟩, hB'B⟩, hB'A, (Submodule.finrank_mono hB'B).trans hBdim.le⟩,
        fun ⟨⟨⟨hBA, hBdim⟩, hB'B⟩, hB'A, _⟩ ↦ ⟨⟨hBA, hBdim⟩, hB'A, hB'B⟩⟩]
  have hpart : (A.filter fun B' : TensorCode Fq dims ↦ Module.finrank Fq ↥B' ≤ a) =
      (Finset.range (a + 1)).biUnion fun b ↦ anticodesOfDim A b := by
    ext B'
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, mem_anticodesOfDim_iff]
    exact ⟨fun ⟨hB'A, hle⟩ ↦ ⟨Module.finrank Fq ↥B', by omega, hB'A, rfl⟩,
      fun ⟨b, hb, hB'A, hdim⟩ ↦ ⟨hB'A, by omega⟩⟩
  have hdisj : (↑(Finset.range (a + 1)) : Set ℕ).PairwiseDisjoint (anticodesOfDim A) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((mem_anticodesOfDim_iff.mp h₁).2.symm.trans (mem_anticodesOfDim_iff.mp h₂).2)
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [weightDist_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun B' hB' ↦ ?_
  have hnc : ((anticodesOfDim A a).filter (B' ≤ ·)).card =
      ({ B : TensorCode Fq dims | B ∈ anticodesOfDim A a ∧ B' ≤ B }).ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext B; simp
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm, hnc,
    hc b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) B' hB']

private abbrev ceDims : Fin 2 → ℕ := ![2, 3]

private theorem ceDims_pos : ∀ j : Fin 2, 0 < ceDims j := fun j ↦ by fin_cases j <;> decide

private noncomputable def ceLine : Submodule (ZMod 2) (Fin (ceDims 0) → ZMod 2) :=
  Submodule.span (ZMod 2) {(![1, 0] : Fin 2 → ZMod 2)}

private theorem finrank_ceLine : Module.finrank (ZMod 2) ↥ceLine = 1 :=
  finrank_span_singleton fun h ↦ by have h0 := congr_fun h 0; revert h0; decide

private noncomputable def ceCode : TensorCode (ZMod 2) ceDims := slotAnticode 0 ceLine

private theorem mem_ravagnani_ceDims_iff {B : TensorCode (ZMod 2) ceDims} :
    B ∈ ravagnaniAnticodes (ZMod 2) ceDims ↔
      ∃ W : Submodule (ZMod 2) (Fin (ceDims 0) → ZMod 2), slotAnticode 0 W = B := by
  rw [mem_ravagnaniAnticodes_iff]
  refine ⟨fun ⟨i, hi, W, hW⟩ ↦ ?_, fun ⟨W, hW⟩ ↦ ⟨0, by simp [ceDims], W, hW⟩⟩
  fin_cases i
  · exact ⟨W, hW⟩
  · exfalso; revert hi; simp [ceDims]

private theorem slotAnticode_zero_ceDims_inj :
    Function.Injective (slotAnticode (Fq := ZMod 2) (dims := ceDims) 0) :=
  fun _ _ h ↦ le_antisymm
    ((slotAnticode_le_slotAnticode_same_iff ceDims_pos).mp h.le)
    ((slotAnticode_le_slotAnticode_same_iff ceDims_pos).mp h.ge)

private theorem finrank_slotAnticode_zero_ceDims
    (W : Submodule (ZMod 2) (Fin (ceDims 0) → ZMod 2)) :
    Module.finrank (ZMod 2) ↥(slotAnticode (dims := ceDims) 0 W) =
      3 * Module.finrank (ZMod 2) ↥W := by
  rw [finrank_slotAnticode ceDims_pos 0 W,
    show totalDim ceDims / ceDims 0 = 3 by simp [totalDim_def, Fin.prod_univ_two, ceDims]]

private theorem anticodesOfDim_ceDims_six :
    anticodesOfDim (ravagnaniAnticodes (ZMod 2) ceDims) 6 = {⊤} := by
  ext B
  rw [mem_anticodesOfDim_iff, Finset.mem_singleton, mem_ravagnani_ceDims_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨W, rfl⟩, hdim⟩
    rw [finrank_slotAnticode_zero_ceDims] at hdim
    have hW2 : Module.finrank (ZMod 2) ↥W = 2 := by omega
    rw [Submodule.eq_top_of_finrank_eq (hW2.trans (Module.finrank_fin_fun (ZMod 2)).symm),
      slotAnticode_top]
  · rintro rfl
    refine ⟨⟨⊤, slotAnticode_top 0⟩, ?_⟩
    rw [finrank_top, finrank_tensorSpace]
    simp [totalDim_def, Fin.prod_univ_two, ceDims]

private theorem card_anticodesOfDim_ceDims_three :
    (anticodesOfDim (ravagnaniAnticodes (ZMod 2) ceDims) 3).card = 3 := by
  classical
  have himg : anticodesOfDim (ravagnaniAnticodes (ZMod 2) ceDims) 3 =
      (Finset.univ.filter fun W : Submodule (ZMod 2) (Fin (ceDims 0) → ZMod 2) ↦
        Module.finrank (ZMod 2) ↥W = 1).image (slotAnticode (dims := ceDims) 0) := by
    ext B
    rw [mem_anticodesOfDim_iff, mem_ravagnani_ceDims_iff, Finset.mem_image]
    refine ⟨fun ⟨⟨W, hWB⟩, hdim⟩ ↦ ?_, fun ⟨W, hW, hWB⟩ ↦ ?_⟩
    · subst hWB; rw [finrank_slotAnticode_zero_ceDims] at hdim
      exact ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ W, by omega⟩, rfl⟩
    · subst hWB
      exact ⟨⟨W, rfl⟩, by rw [finrank_slotAnticode_zero_ceDims, (Finset.mem_filter.mp hW).2]⟩
  rw [himg, Finset.card_image_of_injective _ slotAnticode_zero_ceDims_inj]
  have hcard : (Finset.univ.filter fun W : Submodule (ZMod 2) (Fin (ceDims 0) → ZMod 2) ↦
      Module.finrank (ZMod 2) ↥W = 1).card =
      qBinom (Fintype.card (ZMod 2)) (Module.finrank (ZMod 2) (Fin (ceDims 0) → ZMod 2)) 1 :=
    Submodule.card_finrank_eq 1
  rw [hcard, ZMod.card 2, Module.finrank_fin_fun, show ceDims 0 = 2 from rfl]
  simp [qBinom_one_right]

/-- Concrete counterexample on $\mathbb{F}_2^2 \otimes \mathbb{F}_2^3$ (`dims = ![2, 3]`,
$\mathcal{A} = \mathcal{A}^{\mathrm{R}}$, $j = 1$, $a = 6$) to the level-pair formula in
`prop:oldBaWb`: for a $3$-dimensional code $\mathcal{C}$, $B_6^{(1)}(\mathcal{C}) = 7$, whereas
multiplying $W_b^{(1)}(\mathcal{C})$ by $|\{(A', A) \in \mathcal{A}_b \times \mathcal{A}_6 :
A' \le A\}|$ yields $21$. -/
theorem counterexample_prop_oldBaWb :
    let dims : Fin 2 → ℕ := ![2, 3]
    let A := ravagnaniAnticodes (ZMod 2) dims
    ∃ C : TensorCode (ZMod 2) dims,
      IsTensorDims dims ∧
      Module.finrank (ZMod 2) ↥C = 3 ∧
      binomMoment A C 1 6 = 7 ∧
      (∑ b ∈ Finset.range 7,
        weightDist A C 1 b *
          ({ p : TensorCode (ZMod 2) dims × TensorCode (ZMod 2) dims |
            p.1 ∈ anticodesOfDim A b ∧ p.2 ∈ anticodesOfDim A 6 ∧ p.1 ≤ p.2 }.ncard : ℚ)) = 21 ∧
      binomMoment A C 1 6 ≠
        ∑ b ∈ Finset.range 7,
          weightDist A C 1 b *
            ({ p : TensorCode (ZMod 2) dims × TensorCode (ZMod 2) dims |
              p.1 ∈ anticodesOfDim A b ∧ p.2 ∈ anticodesOfDim A 6 ∧ p.1 ≤ p.2 }.ncard : ℚ) := by
  classical
  let A := ravagnaniAnticodes (ZMod 2) ceDims
  have hInf : ∀ B₁ ∈ A, ∀ B₂ ∈ A, B₁ ⊓ B₂ ∈ A := fun B₁ hB₁ B₂ hB₂ ↦ by
    obtain ⟨W₁, rfl⟩ := mem_ravagnani_ceDims_iff.mp hB₁
    obtain ⟨W₂, rfl⟩ := mem_ravagnani_ceDims_iff.mp hB₂
    exact slotAnticode_inf_same 0 W₁ W₂ ▸ mem_ravagnani_ceDims_iff.mpr ⟨W₁ ⊓ W₂, rfl⟩
  have hdims : IsTensorDims ceDims := by
    rw [isTensorDims_iff, firstDim_of_pos ceDims (by decide), lastDim_of_pos ceDims (by decide)]
    refine ⟨by decide, by decide, fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> decide
  have hC_dim : Module.finrank (ZMod 2) ↥ceCode = 3 := by
    rw [ceCode, finrank_slotAnticode_zero_ceDims, finrank_ceLine]
  have hB6 : binomMoment A ceCode 1 6 = 7 := by
    rw [binomMoment_def, show anticodesOfDim A 6 = {⊤} from anticodesOfDim_ceDims_six,
      Finset.sum_singleton, binomMomentAt_apply, inf_top_eq, hC_dim, ZMod.card 2]
    norm_num [qBinom_one_right, Finset.sum_range_succ]
  have hAt_nonneg : ∀ B, 0 ≤ weightDistAt A ceCode B 1 := fun B ↦ by
    rw [weightDistAt_def]; positivity
  have hW_nonneg : ∀ b, 0 ≤ weightDist A ceCode 1 b := fun b ↦ by
    rw [weightDist_def]; exact Finset.sum_nonneg fun B _ ↦ hAt_nonneg B
  have hsum_W : ∑ b ∈ Finset.range 7, weightDist A ceCode 1 b = 7 := by
    have hfib := binomMoment_eq_sum_weightDist_mul_fiber hInf ceCode 1 6 (c := fun _ _ ↦ 1)
      fun b _ B' _ ↦ by
        rw [show { B : TensorCode (ZMod 2) ceDims | B ∈ anticodesOfDim A 6 ∧ B' ≤ B } = {⊤} from
          Set.ext fun B ↦ by
            rw [show anticodesOfDim A 6 = {⊤} from anticodesOfDim_ceDims_six]
            exact ⟨fun h ↦ by simpa using h.1,
              fun h ↦ ⟨by simpa using h, by simpa using h ▸ le_top⟩⟩,
          Set.ncard_singleton]
    simpa [hB6] using hfib.symm
  have hbot_A : (⊥ : TensorCode (ZMod 2) ceDims) ∈ A :=
    mem_ravagnani_ceDims_iff.mpr ⟨⊥, slotAnticode_bot 0⟩
  have hAt_bot : weightDistAt A ceCode ⊥ 1 = 0 := by
    have h0 := binomMomentAt_eq_sum_weightDistAt hInf ceCode hbot_A 1
    rw [binomMomentAt_apply, inf_bot_eq, finrank_bot,
      qBinom_eq_zero_of_lt _ Nat.zero_lt_one] at h0
    have hmem : (⟨⊥, hbot_A⟩ : { x // x ∈ A }) ∈ Finset.Iic ⟨⊥, hbot_A⟩ :=
      Finset.mem_Iic.mpr le_rfl
    exact le_antisymm
      ((Finset.single_le_sum (fun B _ ↦ hAt_nonneg B.1) hmem).trans h0.symm.le) (hAt_nonneg ⊥)
  have hC_A : ceCode ∈ A := mem_ravagnani_ceDims_iff.mpr ⟨ceLine, rfl⟩
  have hAt_C : weightDistAt A ceCode ceCode 1 = 7 := by
    have hfilt_iic : Finset.Iic (⟨ceCode, hC_A⟩ : { x // x ∈ A }) =
        {⟨⊥, hbot_A⟩, ⟨ceCode, hC_A⟩} := by
      ext X; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
      refine ⟨fun hle ↦ ?_, ?_⟩
      · obtain ⟨W', hW'eq⟩ := mem_ravagnani_ceDims_iff.mp X.2
        have hW' : W' ≤ ceLine := (slotAnticode_le_slotAnticode_same_iff ceDims_pos).mp
          (hW'eq ▸ (hle : X.1 ≤ ceCode))
        have hle1 := (Submodule.finrank_mono hW').trans finrank_ceLine.le
        rcases eq_or_ne (Module.finrank (ZMod 2) ↥W') 0 with h0 | hne0
        · left; rw [← hW'eq, Submodule.finrank_eq_zero.mp h0, slotAnticode_bot]
        · right; rw [← hW'eq]
          exact congrArg (slotAnticode 0) (Submodule.eq_of_le_of_finrank_eq hW'
            ((by omega : Module.finrank (ZMod 2) ↥W' = 1).trans finrank_ceLine.symm))
      · rintro (h | h) <;> change X.1 ≤ ceCode <;> rw [h]; exact bot_le
    have hbot_ne : (⟨⊥, hbot_A⟩ : { x // x ∈ A }) ≠ ⟨ceCode, hC_A⟩ := fun h ↦ by
      have h' : (⊥ : TensorCode (ZMod 2) ceDims) = ceCode := congrArg Subtype.val h
      rw [← h', finrank_bot] at hC_dim; omega
    have hC_mom : binomMomentAt ceCode ceCode 1 = 7 := by
      rw [binomMomentAt_apply, inf_idem, hC_dim, ZMod.card 2]
      norm_num [qBinom_one_right, Finset.sum_range_succ]
    have hsum_C := binomMomentAt_eq_sum_weightDistAt hInf ceCode hC_A 1
    rw [hC_mom, hfilt_iic, Finset.sum_pair hbot_ne, hAt_bot, zero_add] at hsum_C
    exact hsum_C.symm
  have hW3_ge : 7 ≤ weightDist A ceCode 1 3 := by
    rw [weightDist_def, ← hAt_C]
    exact Finset.single_le_sum (fun B _ ↦ hAt_nonneg B)
      (mem_anticodesOfDim_iff.mpr ⟨hC_A, hC_dim⟩)
  have herase := Finset.add_sum_erase (Finset.range 7) (fun b ↦ weightDist A ceCode 1 b)
    (by decide : 3 ∈ Finset.range 7)
  have herase_nonneg : 0 ≤ ∑ b ∈ (Finset.range 7).erase 3, weightDist A ceCode 1 b :=
    Finset.sum_nonneg fun b _ ↦ hW_nonneg b
  have hW3 : weightDist A ceCode 1 3 = 7 := by linarith
  have hW_other : ∀ b ∈ (Finset.range 7).erase 3, weightDist A ceCode 1 b = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hW_nonneg b).mp (by linarith)
  have hpair3 : ({ p : TensorCode (ZMod 2) ceDims × TensorCode (ZMod 2) ceDims |
      p.1 ∈ anticodesOfDim A 3 ∧ p.2 ∈ anticodesOfDim A 6 ∧ p.1 ≤ p.2 }.ncard : ℚ) = 3 := by
    have hset : { p : TensorCode (ZMod 2) ceDims × TensorCode (ZMod 2) ceDims |
        p.1 ∈ anticodesOfDim A 3 ∧ p.2 ∈ anticodesOfDim A 6 ∧ p.1 ≤ p.2 } =
        ((anticodesOfDim A 3 ×ˢ ({⊤} : Finset (TensorCode (ZMod 2) ceDims)) :
          Finset _) : Set _) := by
      rw [show anticodesOfDim A 6 = {⊤} from anticodesOfDim_ceDims_six]
      ext ⟨p₁, p₂⟩
      simp only [Set.mem_ofPred, Finset.mem_singleton, Finset.coe_product, Set.mem_prod,
        Finset.mem_coe]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, h2.symm ▸ le_top⟩⟩
    rw [hset, Set.ncard_coe_finset, Finset.card_product, Finset.card_singleton, mul_one,
      card_anticodesOfDim_ceDims_three]
    norm_num
  have hsum21 : ∑ b ∈ Finset.range 7,
      weightDist A ceCode 1 b *
        ({ p : TensorCode (ZMod 2) ceDims × TensorCode (ZMod 2) ceDims |
          p.1 ∈ anticodesOfDim A b ∧ p.2 ∈ anticodesOfDim A 6 ∧ p.1 ≤ p.2 }.ncard : ℚ) = 21 := by
    rw [Finset.sum_eq_single 3]
    · rw [hW3, hpair3]; norm_num
    · intro b hb hb3; rw [hW_other b (Finset.mem_erase.mpr ⟨hb3, hb⟩), zero_mul]
    · simp
  refine ⟨ceCode, hdims, hC_dim, hB6, hsum21, ?_⟩
  change binomMoment A ceCode 1 6 ≠ _; rw [hB6, hsum21]; norm_num

/-- Lower vanishing of tensor binomial moments: if $a < t_j(\mathcal{C})$, then
$B_a^{(j)}(\mathcal{C}) = 0$. -/
theorem binomMoment_eq_zero_of_lt_tensorWeight {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (A : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims)
    {j a : ℕ} (ha : a < tensorWeight A C j) :
    binomMoment A C j a = 0 := by
  rw [binomMoment_def]
  refine Finset.sum_eq_zero fun B hB ↦ ?_
  rcases mem_anticodesOfDim_iff.mp hB with ⟨hBA, hBdim⟩
  have hlt : Module.finrank Fq ↥(C ⊓ B) < j := by
    by_contra! hjB; have := tensorWeight_le_of_mem hBA hjB; omega
  rw [binomMomentAt_apply, qBinom_eq_zero_of_lt _ hlt]

private theorem intQBinom_natCast_local {q : ℚ} (hq : 1 < q) (m j : ℕ) :
    intQBinom q (m : ℤ) (j : ℤ) = qBinom q m j := by
  induction j with
  | zero => rw [Nat.cast_zero, intQBinom_zero_right, qBinom_zero_right]
  | succ j ih =>
    have hstep : intQBinom q (m : ℤ) ((j + 1 : ℕ) : ℤ) =
        intQBinom q (m : ℤ) (j : ℤ) *
          ((q ^ ((m : ℤ) - (j : ℤ)) - 1) / (q ^ ((j : ℤ) + 1) - 1)) := by
      rw [intQBinom_def, intQBinom_def, ite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [Int.toNat_natCast, Finset.prod_range_succ]
    rw [hstep, ih]
    rcases lt_or_ge m j with hlt | hjm
    · rw [qBinom_eq_zero_of_lt _ hlt, qBinom_eq_zero_of_lt _ (Nat.lt_succ_of_lt hlt), zero_mul]
    · have hsub : (m : ℤ) - (j : ℤ) = ((m - j : ℕ) : ℤ) := (Int.ofNat_sub hjm).symm
      have hden_ne : q ^ (j + 1) - 1 ≠ 0 :=
        sub_ne_zero.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero j)).ne'
      rw [hsub, zpow_natCast, show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; rfl,
        zpow_natCast, ← mul_div_assoc, div_eq_iff hden_ne]
      exact (qBinom_mul_pow_sub_one_ring q m j).symm

/-- Upper closed form of tensor binomial moments: for $a \le n$ with
$a > n - s_1(\mathcal{C}^\perp)$,
$B_a^{(j)}(\mathcal{C}) = \begin{bmatrix} \dim \mathcal{C} + a - n \\ j \end{bmatrix}_q
|\mathcal{A}_a|$. -/
theorem binomMoment_eq_of_gt_sub_dualTensorWeight {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (A : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims)
    (j : ℕ) {a : ℕ} (ha_le : a ≤ totalDim dims)
    (ha_gt : (totalDim dims : ℤ) - (dualTensorWeight A (dualCode C) 1 : ℤ) < (a : ℤ)) :
    binomMoment A C j a =
      intQBinom (Fintype.card Fq : ℚ)
        ((Module.finrank Fq ↥C : ℤ) + (a : ℤ) - (totalDim dims : ℤ)) (j : ℤ) *
        ((anticodesOfDim A a).card : ℚ) := by
  rw [binomMoment_def]
  have hq1 : (1 : ℚ) < (Fintype.card Fq : ℚ) := by exact_mod_cast Fintype.one_lt_card
  have hconst : ∀ B ∈ anticodesOfDim A a,
      binomMomentAt C B j =
        intQBinom (Fintype.card Fq : ℚ)
          ((Module.finrank Fq ↥C : ℤ) + (a : ℤ) - (totalDim dims : ℤ)) (j : ℤ) := by
    intro B hB
    rcases mem_anticodesOfDim_iff.mp hB with ⟨hBA, hBdim⟩
    have hdual_mem : dualCode B ∈ dualAnticodeFamily A :=
      mem_dualAnticodeFamily_iff.mpr ⟨B, hBA, rfl⟩
    have hdual_dim : Module.finrank Fq ↥(dualCode B) = totalDim dims - a := by
      rw [finrank_dualCode, hBdim]
    have hlt_s1 : Module.finrank Fq ↥(dualCode B) < dualTensorWeight A (dualCode C) 1 := by omega
    have hinf_dual0 : Module.finrank Fq ↥(dualCode C ⊓ dualCode B) = 0 := by
      by_contra hne0
      have hge1 : 1 ≤ Module.finrank Fq ↥(dualCode C ⊓ dualCode B) := Nat.pos_of_ne_zero hne0
      rw [dualTensorWeight_def] at hlt_s1
      have := tensorWeight_le_of_mem hdual_mem hge1; omega
    have hdim_eq := finrank_inf_add_totalDim C B
    rw [hBdim, hinf_dual0, add_zero] at hdim_eq
    have hint_eq : (Module.finrank Fq ↥C : ℤ) + (a : ℤ) - (totalDim dims : ℤ) =
        (Module.finrank Fq ↥(C ⊓ B) : ℤ) := by omega
    rw [hint_eq, intQBinom_natCast_local hq1, binomMomentAt_apply]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

end Papers.arxiv_2212_06249

