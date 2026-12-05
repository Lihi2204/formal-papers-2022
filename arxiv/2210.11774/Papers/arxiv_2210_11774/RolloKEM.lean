module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martino Borello, Paolo Santonastaso,
   Ferdinando Zullo, "Left ideal LRPC codes and a ROLLO-type cryptosystem based on group
   algebras", arXiv:2210.11774 (v1), https://arxiv.org/abs/2210.11774. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Operations
public import Papers.arxiv_2210_11774.LeftIdealLRPC

/-!
# Group-Algebra ROLLO-I KEM, Algebraic RSR Decoding, and Indistinguishability

This module formalizes Section 4 of *Left ideal LRPC codes and a ROLLO-type cryptosystem based on
group algebras* by Martino Borello, Paolo Santonastaso, and Ferdinando Zullo (`arXiv:2210.11774v1`),
under standard Lean axioms.

Working over a field extension $K / F$ (generalizing $\mathbb{F}_{q^m} / \mathbb{F}_q$) and a
finite group $G$ of order $n$ with an ordering $g : \mathrm{Fin}\, n \simeq G$, we use Mathlib's
canonical submodule product `E_sub * F_sub` (`Mathlib.Algebra.Algebra.Operations`) and
`RankMetric.colSupport` (`PaperLib.InformationTheory.Coding.LinearizedGabidulin`) to formalize:

1. **Group-Algebra ROLLO-I KeyGen, Encap, and Decap**:
   * Secret-key specification `IsROLLOSecretKey`, public key `rolloPublicKey` ($\Psi(h) =
     \Psi(y)\Psi(x)^{-1}$), error specification `IsROLLOError`, ciphertext `rolloEncapCiphertext`
     ($\Psi(c) = \Psi(e_1) + \Psi(e_2)\Psi(h)$), and decapsulation syndrome `rolloDecapSyndrome`
     ($\Psi(c)\Psi(x)$).
   * The decapsulation identity $\Psi(c)\Psi(x) = \Psi(e_1)\Psi(x) + \Psi(e_2)\Psi(y)$, its
     parity-check syndrome presentation
     $\Psi^{-1}(\Psi(c)\Psi(x)) = H_{\Psi(x), \Psi(y)} *_{\mathrm{v}} (e_1 \mid e_2)$, and
     containment of the syndrome support in the canonical product subspace
     $\mathcal{E} \cdot \mathcal{F}$ (`E_sub * F_sub`).

2. **Concrete Algebraic Rank Support Recovery (RSR) Intersection**:
   * Given an $F$-basis $b$ of $\mathcal{F}$ and a syndrome vector $s \in K^n$, the concrete RSR
     subspace intersection `rsrSubspace F b s := ⨅ j, (b j)⁻¹ · colSupport(s)`.
   * Deterministic containment $\mathcal{E} \le \mathrm{rsrSubspace}(b, s)$ whenever the syndrome
     support saturates $\mathcal{E} \cdot \mathcal{F}$, and exact key recovery
     `rolloDecap_recovers_key` when the basis intersection isolates $\mathcal{E}$.

3. **Indistinguishability Characterization (Problem 4.1)**:
   * Non-tautological equivalence `isROLLOSystematicElement_iff_isLeftIdealLRPCCode` (and its flat
     counterpart `isROLLOSystematicElement_iff_isLeftIdealLRPCCodeFin`) proving that for any
     $h \in K[G]$, the systematic code `leftIdealCode g 1 h` is a left ideal LRPC code of subspace
     dimension $\lambda$ if and only if $h = h_2 h_1^{-1}$ for some $h_1, h_2 \in K[G]$ with $h_1$
     invertible and $\dim_F(\mathrm{pairEntrySpan}\, F\, g\, h_1\, h_2) = \lambda$.

## Main declarations

* `Papers.arxiv_2210_11774.IsROLLOSecretKey`, `Papers.arxiv_2210_11774.rolloPublicKey`,
  `Papers.arxiv_2210_11774.IsROLLOError`, `Papers.arxiv_2210_11774.rolloEncapCiphertext`,
  `Papers.arxiv_2210_11774.rolloDecapSyndrome`: ROLLO-I key generation, encapsulation, and
  decapsulation.
* `Papers.arxiv_2210_11774.rolloDecapSyndrome_eq`,
  `Papers.arxiv_2210_11774.rolloDecapSyndrome_coeff_mem_mul`,
  `Papers.arxiv_2210_11774.colSupport_rolloDecapSyndrome_le_mul`: decapsulation algebra,
  parity-check syndrome presentation, and product-subspace syndrome containment.
* `Papers.arxiv_2210_11774.rsrSubspace`, `Papers.arxiv_2210_11774.mem_rsrSubspace_iff`,
  `Papers.arxiv_2210_11774.le_rsrSubspace_of_mul_le`,
  `Papers.arxiv_2210_11774.rolloDecap_rsrSubspace_eq`,
  `Papers.arxiv_2210_11774.rolloDecap_recovers_key`: concrete algebraic RSR support intersection
  and ROLLO-I decapsulation key recovery.
* `Papers.arxiv_2210_11774.IsROLLOSystematicElement`,
  `Papers.arxiv_2210_11774.isROLLOSystematicElement_iff_isLeftIdealLRPCCode`,
  `Papers.arxiv_2210_11774.isROLLOSystematicElement_iff_isLeftIdealLRPCCodeFin`: structural
  equivalence of Problem 4.1.

## Source correspondence

* Section 4, ROLLO-I KeyGen / Encap / Decap (`main.tex` lines 221–248).
* Section 4, Problem 4.1 (`main.tex` lines 250–257): equivalence between systematic left ideal
  LRPC codes with parity-check matrix $H_{1, h}$ and quotients $h = h_2 h_1^{-1}$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix BigOperators
open TauCeti (LinearCode)

namespace Papers.arxiv_2210_11774

/-! ### Section 4.1: ROLLO-I KeyGen, Encap, and Decap -/

/-- Specification of a ROLLO-I secret key $(x, y) \in K^n \times K^n$ with respect to an
$F$-subspace $\mathcal{F} \subseteq K$ of dimension $\lambda$ and an ordering
$g : \mathrm{Fin}\, n \simeq G$:
* $\dim_F(\mathcal{F}) = \lambda$,
* $x \in \mathcal{F}^n$ and $y \in \mathcal{F}^n$,
* the $F$-span of the components of $x$ and $y$ is $\mathcal{F}$, and
* $\Psi(x)$ is invertible in $K[G]$. -/
def IsROLLOSecretKey (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    {G : Type*} [Group G] {n : ℕ} (g : Fin n ≃ G) (F_sub : Submodule F K) (lam : ℕ)
    (x y : Fin n → K) : Prop :=
  Module.finrank F F_sub = lam ∧
    (∀ i, x i ∈ F_sub) ∧
    (∀ i, y i ∈ F_sub) ∧
    pairEntrySpan F g (psiLinearEquiv K g x) (psiLinearEquiv K g y) = F_sub ∧
    IsUnit (psiLinearEquiv K g x)

/-- Unfolding characterization of `IsROLLOSecretKey`. -/
theorem isROLLOSecretKey_iff (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    {G : Type*} [Group G] {n : ℕ} (g : Fin n ≃ G) (F_sub : Submodule F K) (lam : ℕ)
    (x y : Fin n → K) :
    IsROLLOSecretKey F g F_sub lam x y ↔
      Module.finrank F F_sub = lam ∧
        (∀ i, x i ∈ F_sub) ∧
        (∀ i, y i ∈ F_sub) ∧
        pairEntrySpan F g (psiLinearEquiv K g x) (psiLinearEquiv K g y) = F_sub ∧
        IsUnit (psiLinearEquiv K g x) :=
  Iff.rfl

/-- The ROLLO-I public key vector $h \in K^n$ computed during `KeyGen` from a secret key $(x, y)$
with $\Psi(x)$ invertible via $\Psi(h) = \Psi(y)\Psi(x)^{-1}$. -/
def rolloPublicKey {K G : Type*} [CommRing K] [Group G] {n : ℕ}
    (g : Fin n ≃ G) (x y : Fin n → K) (hx : IsUnit (psiLinearEquiv K g x)) : Fin n → K :=
  (psiLinearEquiv K g).symm
    (psiLinearEquiv K g y * (↑hx.unit⁻¹ : MonoidAlgebra K G))

/-- Definitional unfolding of `rolloPublicKey`. -/
theorem rolloPublicKey_def {K G : Type*} [CommRing K] [Group G] {n : ℕ}
    (g : Fin n ≃ G) (x y : Fin n → K) (hx : IsUnit (psiLinearEquiv K g x)) :
    rolloPublicKey g x y hx =
      (psiLinearEquiv K g).symm
        (psiLinearEquiv K g y * (↑hx.unit⁻¹ : MonoidAlgebra K G)) := by
  rfl

/-- Applying $\Psi$ to `rolloPublicKey g x y hx` gives $\Psi(y)\Psi(x)^{-1}$ in $K[G]$. -/
@[simp]
theorem psiLinearEquiv_rolloPublicKey {K G : Type*} [CommRing K] [Group G] {n : ℕ}
    (g : Fin n ≃ G) (x y : Fin n → K) (hx : IsUnit (psiLinearEquiv K g x)) :
    psiLinearEquiv K g (rolloPublicKey g x y hx) =
      psiLinearEquiv K g y * (↑hx.unit⁻¹ : MonoidAlgebra K G) :=
  (psiLinearEquiv K g).apply_symm_apply _

/-- Fundamental public-key relation in $K[G]$: $\Psi(h)\Psi(x) = \Psi(y)$. -/
theorem psiLinearEquiv_rolloPublicKey_mul {K G : Type*} [CommRing K] [Group G] {n : ℕ}
    (g : Fin n ≃ G) (x y : Fin n → K) (hx : IsUnit (psiLinearEquiv K g x)) :
    psiLinearEquiv K g (rolloPublicKey g x y hx) * psiLinearEquiv K g x =
      psiLinearEquiv K g y := by
  rw [psiLinearEquiv_rolloPublicKey, mul_assoc]
  have hinv : (↑hx.unit⁻¹ : MonoidAlgebra K G) * psiLinearEquiv K g x = 1 :=
    hx.unit.inv_mul
  rw [hinv, mul_one]

/-- The public key $h = \mathrm{rolloPublicKey}\, g\, x\, y\, hx$ determines the systematic
parity-check matrix $H_{1, \Psi(h)} = \begin{pmatrix} I_n & \mathcal{LIM}(\Psi(h))^\top
\end{pmatrix}$ of the secret left ideal LRPC code $H_{\Psi(x), \Psi(y)}$. -/
theorem checkedBy_leftIdealParityCheckMatrix_rolloPublicKey
    {K G : Type*} [Field K] [Group G] {n : ℕ} (g : Fin n ≃ G)
    (x y : Fin n → K) (hx : IsUnit (psiLinearEquiv K g x)) :
    (leftIdealParityCheckMatrix g 1 (psiLinearEquiv K g (rolloPublicKey g x y hx))).checkedBy =
      (leftIdealParityCheckMatrix g (psiLinearEquiv K g x) (psiLinearEquiv K g y)).checkedBy := by
  rw [psiLinearEquiv_rolloPublicKey]
  exact checkedBy_leftIdealParityCheckMatrix_systematic g hx (psiLinearEquiv K g y)

/-- Every ROLLO-I secret key $(x, y)$ defines a left ideal LRPC code
`leftIdealCode g (Ψ x) (Ψ y)` whose systematic parity-check matrix is $H_{1, \Psi(h)}$. -/
theorem IsROLLOSecretKey.isLeftIdealLRPCCode
    {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K] {G : Type*} [Group G] {n : ℕ}
    {g : Fin n ≃ G} {F_sub : Submodule F K} {lam : ℕ} {x y : Fin n → K}
    (hsk : IsROLLOSecretKey F g F_sub lam x y) :
    IsLeftIdealLRPCCode F g F_sub lam
      (leftIdealCode g (psiLinearEquiv K g x) (psiLinearEquiv K g y)) := by
  rcases hsk with ⟨hdim, _, _, hspan, hx⟩
  rw [isLeftIdealLRPCCode_iff, leftIdealCode_def]
  exact ⟨hdim, psiLinearEquiv K g x, psiLinearEquiv K g y, hspan, Or.inl hx,
    Matrix.isParityCheckMatrix_checkedBy _⟩

/-- Every ROLLO-I secret key $(x, y)$ defines a flat left ideal LRPC code
`leftIdealCodeFin g (Ψ x) (Ψ y)` with parameters $(\lambda, n, 2n)$. -/
theorem IsROLLOSecretKey.isLeftIdealLRPCCodeFin
    {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K] {G : Type*} [Group G] {n : ℕ}
    {g : Fin n ≃ G} {F_sub : Submodule F K} {lam : ℕ} {x y : Fin n → K}
    (hsk : IsROLLOSecretKey F g F_sub lam x y) :
    IsLeftIdealLRPCCodeFin F g F_sub lam
      (leftIdealCodeFin g (psiLinearEquiv K g x) (psiLinearEquiv K g y)) := by
  rcases hsk with ⟨hdim, _, _, hspan, hx⟩
  rw [isLeftIdealLRPCCodeFin_iff, leftIdealCodeFin_def]
  exact ⟨hdim, psiLinearEquiv K g x, psiLinearEquiv K g y, hspan, Or.inl hx,
    Matrix.isParityCheckMatrix_checkedBy _⟩

/-- Specification of a ROLLO-I encapsulation error pair $(e_1, e_2) \in K^n \times K^n$ with
respect to an $F$-subspace $\mathcal{E} \subseteq K$ of dimension $r$:
$\dim_F(\mathcal{E}) = r$ and the $F$-span `RankMetric.colSupport F K eᵢ` of the components of
$e_i$ equals $\mathcal{E}$ for each $i \in \{1, 2\}$. -/
def IsROLLOError (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    {n : ℕ} (E_sub : Submodule F K) (r : ℕ) (e₁ e₂ : Fin n → K) : Prop :=
  Module.finrank F E_sub = r ∧
    RankMetric.colSupport F K e₁ = E_sub ∧
    RankMetric.colSupport F K e₂ = E_sub

/-- Unfolding characterization of `IsROLLOError`. -/
theorem isROLLOError_iff (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    {n : ℕ} (E_sub : Submodule F K) (r : ℕ) (e₁ e₂ : Fin n → K) :
    IsROLLOError F E_sub r e₁ e₂ ↔
      Module.finrank F E_sub = r ∧
        RankMetric.colSupport F K e₁ = E_sub ∧
        RankMetric.colSupport F K e₂ = E_sub :=
  Iff.rfl

/-- Every coordinate of $e_1$ and $e_2$ in a ROLLO-I error pair belongs to the error support
subspace $\mathcal{E}$. -/
theorem IsROLLOError.mem_subspace {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]
    {n : ℕ} {E_sub : Submodule F K} {r : ℕ} {e₁ e₂ : Fin n → K}
    (herr : IsROLLOError F E_sub r e₁ e₂) (i : Fin n) :
    e₁ i ∈ E_sub ∧ e₂ i ∈ E_sub := by
  rcases herr with ⟨_, he₁, he₂⟩
  refine ⟨?_, ?_⟩
  · rw [← he₁, RankMetric.colSupport_def]
    exact Submodule.subset_span ⟨i, rfl⟩
  · rw [← he₂, RankMetric.colSupport_def]
    exact Submodule.subset_span ⟨i, rfl⟩

/-- The ROLLO-I encapsulation ciphertext vector $c \in K^n$ computed from public key $h \in K^n$ and
error vectors $e_1, e_2 \in K^n$ via $\Psi(c) = \Psi(e_1) + \Psi(e_2)\Psi(h)$. -/
def rolloEncapCiphertext {K G : Type*} [CommSemiring K] [Group G] {n : ℕ}
    (g : Fin n ≃ G) (h e₁ e₂ : Fin n → K) : Fin n → K :=
  (psiLinearEquiv K g).symm
    (psiLinearEquiv K g e₁ + psiLinearEquiv K g e₂ * psiLinearEquiv K g h)

/-- Definitional unfolding of `rolloEncapCiphertext`. -/
theorem rolloEncapCiphertext_def {K G : Type*} [CommSemiring K] [Group G] {n : ℕ}
    (g : Fin n ≃ G) (h e₁ e₂ : Fin n → K) :
    rolloEncapCiphertext g h e₁ e₂ =
      (psiLinearEquiv K g).symm
        (psiLinearEquiv K g e₁ + psiLinearEquiv K g e₂ * psiLinearEquiv K g h) := by
  rfl

/-- Applying $\Psi$ to `rolloEncapCiphertext g h e₁ e₂` gives $\Psi(e_1) + \Psi(e_2)\Psi(h)$. -/
@[simp]
theorem psiLinearEquiv_rolloEncapCiphertext {K G : Type*} [CommSemiring K] [Group G] {n : ℕ}
    (g : Fin n ≃ G) (h e₁ e₂ : Fin n → K) :
    psiLinearEquiv K g (rolloEncapCiphertext g h e₁ e₂) =
      psiLinearEquiv K g e₁ + psiLinearEquiv K g e₂ * psiLinearEquiv K g h :=
  (psiLinearEquiv K g).apply_symm_apply _

/-- Vector-matrix formula for the ROLLO-I ciphertext:
$c = e_1 + e_2 \, \mathcal{LIM}(\Psi(h))$. -/
theorem rolloEncapCiphertext_eq_add_vecMul {K G : Type*} [CommSemiring K] [Group G] {n : ℕ}
    (g : Fin n ≃ G) (h e₁ e₂ : Fin n → K) :
    rolloEncapCiphertext g h e₁ e₂ =
      e₁ + e₂ ᵥ* leftIdealMatrix g (psiLinearEquiv K g h) := by
  rw [rolloEncapCiphertext_def, map_add, LinearEquiv.symm_apply_apply,
    psiLinearEquiv_symm_mul_eq_vecMul_leftIdealMatrix]

/-- Syndrome presentation of the ROLLO-I ciphertext: $c$ is the syndrome of the block error vector
$(e_1 \mid e_2)$ under the systematic public parity-check matrix
$H_{1, \Psi(h)} = \begin{pmatrix} I_n & \mathcal{LIM}(\Psi(h))^\top \end{pmatrix}$. -/
theorem rolloEncapCiphertext_eq_systematic_mulVec {K G : Type*} [CommSemiring K] [Group G] {n : ℕ}
    (g : Fin n ≃ G) (h e₁ e₂ : Fin n → K) :
    rolloEncapCiphertext g h e₁ e₂ =
      leftIdealParityCheckMatrix g 1 (psiLinearEquiv K g h) *ᵥ Sum.elim e₁ e₂ := by
  rw [rolloEncapCiphertext_eq_add_vecMul, leftIdealParityCheckMatrix_mulVec_sumElim,
    leftIdealMatrix_one, Matrix.vecMul_one]

/-- The ROLLO-I decapsulation syndrome element $\Psi(c)\Psi(x) \in K[G]$ computed from a ciphertext
$c \in K^n$ and the first secret-key component $x \in K^n$. -/
def rolloDecapSyndrome {K G : Type*} [CommSemiring K] [Group G] {n : ℕ}
    (g : Fin n ≃ G) (c x : Fin n → K) : MonoidAlgebra K G :=
  psiLinearEquiv K g c * psiLinearEquiv K g x

/-- Definitional unfolding of `rolloDecapSyndrome`. -/
theorem rolloDecapSyndrome_def {K G : Type*} [CommSemiring K] [Group G] {n : ℕ}
    (g : Fin n ≃ G) (c x : Fin n → K) :
    rolloDecapSyndrome g c x = psiLinearEquiv K g c * psiLinearEquiv K g x := by
  rfl

/-- Fundamental ROLLO-I decapsulation identity in $K[G]$: for public key $h$ with
$\Psi(h) = \Psi(y)\Psi(x)^{-1}$ and ciphertext $c$ with $\Psi(c) = \Psi(e_1) + \Psi(e_2)\Psi(h)$,
the decapsulation product expands as $\Psi(c)\Psi(x) = \Psi(e_1)\Psi(x) + \Psi(e_2)\Psi(y)$. -/
theorem rolloDecapSyndrome_eq {K G : Type*} [CommRing K] [Group G] {n : ℕ}
    (g : Fin n ≃ G) (x y : Fin n → K) (hx : IsUnit (psiLinearEquiv K g x))
    (e₁ e₂ : Fin n → K) :
    rolloDecapSyndrome g (rolloEncapCiphertext g (rolloPublicKey g x y hx) e₁ e₂) x =
      psiLinearEquiv K g e₁ * psiLinearEquiv K g x +
        psiLinearEquiv K g e₂ * psiLinearEquiv K g y := by
  rw [rolloDecapSyndrome_def, psiLinearEquiv_rolloEncapCiphertext, add_mul, mul_assoc,
    psiLinearEquiv_rolloPublicKey_mul]

/-- Vector form of the ROLLO-I decapsulation syndrome: applying $\Psi^{-1}$ to the decapsulation
syndrome $\Psi(c)\Psi(x)$ yields
$e_1 \, \mathcal{LIM}(\Psi(x)) + e_2 \, \mathcal{LIM}(\Psi(y))$. -/
theorem psiLinearEquiv_symm_rolloDecapSyndrome_eq_add_vecMul
    {K G : Type*} [CommRing K] [Group G] {n : ℕ}
    (g : Fin n ≃ G) (x y : Fin n → K) (hx : IsUnit (psiLinearEquiv K g x))
    (e₁ e₂ : Fin n → K) :
    (psiLinearEquiv K g).symm
      (rolloDecapSyndrome g (rolloEncapCiphertext g (rolloPublicKey g x y hx) e₁ e₂) x) =
      e₁ ᵥ* leftIdealMatrix g (psiLinearEquiv K g x) +
        e₂ ᵥ* leftIdealMatrix g (psiLinearEquiv K g y) := by
  rw [rolloDecapSyndrome_eq, map_add, psiLinearEquiv_symm_mul_eq_vecMul_leftIdealMatrix,
    psiLinearEquiv_symm_mul_eq_vecMul_leftIdealMatrix]

/-- Parity-check syndrome identity for ROLLO-I decapsulation: $\Psi^{-1}(\Psi(c)\Psi(x))$ is
precisely the syndrome $H_{\Psi(x), \Psi(y)} *_{\mathrm{v}} (e_1 \mid e_2)$ of the error vector
$(e_1 \mid e_2)$ with respect to the secret left ideal LRPC parity-check matrix
$H_{\Psi(x), \Psi(y)}$. -/
theorem psiLinearEquiv_symm_rolloDecapSyndrome_eq_leftIdealParityCheckMatrix_mulVec
    {K G : Type*} [CommRing K] [Group G] {n : ℕ}
    (g : Fin n ≃ G) (x y : Fin n → K) (hx : IsUnit (psiLinearEquiv K g x))
    (e₁ e₂ : Fin n → K) :
    (psiLinearEquiv K g).symm
      (rolloDecapSyndrome g (rolloEncapCiphertext g (rolloPublicKey g x y hx) e₁ e₂) x) =
      leftIdealParityCheckMatrix g (psiLinearEquiv K g x) (psiLinearEquiv K g y) *ᵥ
        Sum.elim e₁ e₂ := by
  rw [psiLinearEquiv_symm_rolloDecapSyndrome_eq_add_vecMul,
    leftIdealParityCheckMatrix_mulVec_sumElim]

/-! ### Section 4.2: Product subspace containment and concrete algebraic RSR decoding -/

/-- If $u \in \mathcal{E}^n$ and $v \in \mathcal{F}^n$, then every coefficient of $\Psi(u)\Psi(v)$
in $K[G]$ belongs to the canonical product $F$-subspace `E_sub * F_sub` ($\mathcal{E}\cdot
\mathcal{F}$). -/
theorem coeff_psiLinearEquiv_mul_mem_mul (F : Type*) [CommSemiring F] {K : Type*}
    [CommSemiring K] [Algebra F K] {G : Type*} [Group G] {n : ℕ}
    (g : Fin n ≃ G) {E_sub F_sub : Submodule F K} {u v : Fin n → K}
    (hu : ∀ i, u i ∈ E_sub) (hv : ∀ i, v i ∈ F_sub) (z : G) :
    (psiLinearEquiv K g u * psiLinearEquiv K g v).coeff z ∈ E_sub * F_sub := by
  rw [coeff_mul_eq_sum_ordering g]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [psiLinearEquiv_apply_coeff, psiLinearEquiv_apply_coeff_symm]
  exact Submodule.mul_mem_mul (hu i) (hv _)

/-- In ROLLO-I decapsulation, if $x, y \in \mathcal{F}^n$ and $e_1, e_2 \in \mathcal{E}^n$, then
every coefficient of the decapsulation syndrome $\Psi(c)\Psi(x)$ lies in the canonical product
subspace `E_sub * F_sub` ($\mathcal{E}\cdot\mathcal{F}$). -/
theorem rolloDecapSyndrome_coeff_mem_mul (F : Type*) [Field F] {K : Type*} [Field K]
    [Algebra F K] {G : Type*} [Group G] {n : ℕ}
    (g : Fin n ≃ G) {E_sub F_sub : Submodule F K} {x y e₁ e₂ : Fin n → K}
    (hx_mem : ∀ i, x i ∈ F_sub) (hy_mem : ∀ i, y i ∈ F_sub)
    (he₁_mem : ∀ i, e₁ i ∈ E_sub) (he₂_mem : ∀ i, e₂ i ∈ E_sub)
    (hx : IsUnit (psiLinearEquiv K g x)) (z : G) :
    (rolloDecapSyndrome g (rolloEncapCiphertext g (rolloPublicKey g x y hx) e₁ e₂) x).coeff z ∈
      E_sub * F_sub := by
  rw [rolloDecapSyndrome_eq, MonoidAlgebra.coeff_add]
  exact Submodule.add_mem _
    (coeff_psiLinearEquiv_mul_mem_mul F g he₁_mem hx_mem z)
    (coeff_psiLinearEquiv_mul_mem_mul F g he₂_mem hy_mem z)

/-- The $F$-subspace generated by the coordinates of the ROLLO-I decapsulation syndrome vector
$\Psi^{-1}(\Psi(c)\Psi(x))$ is contained in `E_sub * F_sub`. -/
theorem colSupport_rolloDecapSyndrome_le_mul (F : Type*) [Field F] {K : Type*} [Field K]
    [Algebra F K] {G : Type*} [Group G] {n : ℕ}
    (g : Fin n ≃ G) {E_sub F_sub : Submodule F K} {x y e₁ e₂ : Fin n → K}
    (hx_mem : ∀ i, x i ∈ F_sub) (hy_mem : ∀ i, y i ∈ F_sub)
    (he₁_mem : ∀ i, e₁ i ∈ E_sub) (he₂_mem : ∀ i, e₂ i ∈ E_sub)
    (hx : IsUnit (psiLinearEquiv K g x)) :
    RankMetric.colSupport F K
      ((psiLinearEquiv K g).symm
        (rolloDecapSyndrome g (rolloEncapCiphertext g (rolloPublicKey g x y hx) e₁ e₂) x)) ≤
      E_sub * F_sub := by
  rw [RankMetric.colSupport_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [psiLinearEquiv_symm_apply]
  exact rolloDecapSyndrome_coeff_mem_mul F g hx_mem hy_mem he₁_mem he₂_mem hx (g i)

/-- The concrete algebraic Rank Support Recovery (RSR) subspace intersection (Gaborit–Murat–
Ruatta–Zémor): given an $F$-basis $b = (f_j)_{j \in \iota}$ of the parity-check support
$\mathcal{F} \le K$ and a syndrome vector $s \in K^n$ with syndrome space $\mathcal{S} =
\mathrm{colSupport}_F(s)$, return $\bigcap_{j \in \iota} f_j^{-1} \mathcal{S}$. -/
def rsrSubspace (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    {ι : Type*} {n : ℕ} {F_sub : Submodule F K} (b : Module.Basis ι F F_sub)
    (s : Fin n → K) : Submodule F K :=
  ⨅ j : ι, (RankMetric.colSupport F K s).map (LinearMap.mulLeft F (b j : K)⁻¹)

/-- Definitional unfolding of `rsrSubspace`. -/
theorem rsrSubspace_def (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    {ι : Type*} {n : ℕ} {F_sub : Submodule F K} (b : Module.Basis ι F F_sub)
    (s : Fin n → K) :
    rsrSubspace F b s =
      ⨅ j : ι, (RankMetric.colSupport F K s).map (LinearMap.mulLeft F (b j : K)⁻¹) := by
  rfl

/-- Membership characterization for `rsrSubspace`: an element $z \in K$ lies in the RSR
intersection $\bigcap_j f_j^{-1} \mathcal{S}$ if and only if $f_j z \in \mathcal{S}$ for every
basis vector $f_j$ of $\mathcal{F}$. -/
@[simp]
theorem mem_rsrSubspace_iff (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    {ι : Type*} {n : ℕ} {F_sub : Submodule F K} (b : Module.Basis ι F F_sub)
    (s : Fin n → K) (z : K) :
    z ∈ rsrSubspace F b s ↔ ∀ j : ι, (b j : K) * z ∈ RankMetric.colSupport F K s := by
  rw [rsrSubspace_def, Submodule.mem_iInf]
  refine forall_congr' fun j ↦ ?_
  have hbj : (b j : K) ≠ 0 := by
    intro h0
    exact b.ne_zero j (Subtype.ext h0)
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, hwz⟩
    change (b j : K)⁻¹ * w = z at hwz
    have hmul : (b j : K) * z = w := by
      rw [← hwz, mul_inv_cancel_left₀ hbj]
    rwa [hmul]
  · intro hz
    refine ⟨(b j : K) * z, hz, ?_⟩
    change (b j : K)⁻¹ * ((b j : K) * z) = z
    exact inv_mul_cancel_left₀ hbj z

/-- Deterministic algebraic containment for RSR: whenever the syndrome support $\mathcal{S} =
\mathrm{colSupport}_F(s)$ contains the product space $\mathcal{E} \cdot \mathcal{F}$, the true
error support $\mathcal{E}$ is contained in `rsrSubspace F b s`. -/
theorem le_rsrSubspace_of_mul_le (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    {ι : Type*} {n : ℕ} {E_sub F_sub : Submodule F K} (b : Module.Basis ι F F_sub)
    {s : Fin n → K} (hs : E_sub * F_sub ≤ RankMetric.colSupport F K s) :
    E_sub ≤ rsrSubspace F b s := by
  intro z hz
  rw [mem_rsrSubspace_iff]
  intro j
  rw [mul_comm]
  exact hs (Submodule.mul_mem_mul hz (b j).2)

/-- Exact algebraic RSR support recovery: if the decapsulation syndrome saturates the product
subspace ($\mathrm{colSupport}_F(\Psi^{-1}(\Psi(c)\Psi(x))) = \mathcal{E} \cdot \mathcal{F}$) and
the basis intersection isolates $\mathcal{E}$ ($\{z \in K \mid \forall j,\, f_j z \in
\mathcal{E}\cdot\mathcal{F}\} \subseteq \mathcal{E}$), then `rsrSubspace` recovers $\mathcal{E}$
exactly from the ROLLO-I decapsulation syndrome. -/
theorem rolloDecap_rsrSubspace_eq (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    {G ι : Type*} [Group G] {n : ℕ} (g : Fin n ≃ G) {E_sub F_sub : Submodule F K}
    (b : Module.Basis ι F F_sub) (x y : Fin n → K) (hx : IsUnit (psiLinearEquiv K g x))
    (e₁ e₂ : Fin n → K)
    (hsat : RankMetric.colSupport F K
        ((psiLinearEquiv K g).symm
          (rolloDecapSyndrome g (rolloEncapCiphertext g (rolloPublicKey g x y hx) e₁ e₂) x)) =
      E_sub * F_sub)
    (huniq : ∀ z : K, (∀ j : ι, (b j : K) * z ∈ E_sub * F_sub) → z ∈ E_sub) :
    rsrSubspace F b
        ((psiLinearEquiv K g).symm
          (rolloDecapSyndrome g (rolloEncapCiphertext g (rolloPublicKey g x y hx) e₁ e₂) x)) =
      E_sub := by
  apply le_antisymm
  · intro z hz
    rw [mem_rsrSubspace_iff, hsat] at hz
    exact huniq z hz
  · exact le_rsrSubspace_of_mul_le F b hsat.ge

/-- End-to-end algebraic ROLLO-I key recovery via the concrete RSR intersection operator
`rsrSubspace`: under syndrome saturation and unique basis intersection, decapsulating
$c = \mathrm{rolloEncapCiphertext}\, g\, (\mathrm{rolloPublicKey}\, g\, x\, y\, hx)\, e_1\, e_2$
recovers the encapsulated key $K = \mathrm{hash}(\mathcal{E})$. -/
theorem rolloDecap_recovers_key (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    {G ι κ : Type*} [Group G] {n : ℕ} (g : Fin n ≃ G) {E_sub F_sub : Submodule F K}
    (b : Module.Basis ι F F_sub) (x y : Fin n → K) (hx : IsUnit (psiLinearEquiv K g x))
    (e₁ e₂ : Fin n → K) (hash : Submodule F K → κ)
    (hsat : RankMetric.colSupport F K
        ((psiLinearEquiv K g).symm
          (rolloDecapSyndrome g (rolloEncapCiphertext g (rolloPublicKey g x y hx) e₁ e₂) x)) =
      E_sub * F_sub)
    (huniq : ∀ z : K, (∀ j : ι, (b j : K) * z ∈ E_sub * F_sub) → z ∈ E_sub) :
    hash (rsrSubspace F b
      ((psiLinearEquiv K g).symm
        (rolloDecapSyndrome g
          (rolloEncapCiphertext g (rolloPublicKey g x y hx) e₁ e₂) x))) =
      hash E_sub := by
  rw [rolloDecap_rsrSubspace_eq F g b x y hx e₁ e₂ hsat huniq]

/-! ### Section 4.3: Indistinguishability equivalence (Problem 4.1) -/

/-- An element $h \in K[G]$ arises from the ROLLO-I structured key distribution with subspace
dimension $\lambda$ if $h = h_2 h_1^{-1}$ for some $h_1, h_2 \in K[G]$ with $h_1$ invertible and
$\dim_F(\mathrm{pairEntrySpan}\, F\, g\, h_1\, h_2) = \lambda$. -/
def IsROLLOSystematicElement (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    {G : Type*} [Group G] {n : ℕ} (g : Fin n ≃ G) (lam : ℕ) (h : MonoidAlgebra K G) : Prop :=
  ∃ (h₁ h₂ : MonoidAlgebra K G) (hu₁ : IsUnit h₁),
    pairEntryWeight F g h₁ h₂ = lam ∧
    h = h₂ * (↑hu₁.unit⁻¹ : MonoidAlgebra K G)

/-- Definitional unfolding of `IsROLLOSystematicElement`. -/
theorem isROLLOSystematicElement_def (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    {G : Type*} [Group G] {n : ℕ} (g : Fin n ≃ G) (lam : ℕ) (h : MonoidAlgebra K G) :
    IsROLLOSystematicElement F g lam h ↔
      ∃ (h₁ h₂ : MonoidAlgebra K G) (hu₁ : IsUnit h₁),
        pairEntryWeight F g h₁ h₂ = lam ∧
        h = h₂ * (↑hu₁.unit⁻¹ : MonoidAlgebra K G) :=
  Iff.rfl

/-- Structural equivalence of Problem 4.1 (block form): an element $h \in K[G]$ satisfies
`IsROLLOSystematicElement F g lam h` ($h = h_2 h_1^{-1}$ with $h_1$ invertible and $\lambda =
\dim_F(\mathrm{pairEntrySpan}\, F\, g\, h_1\, h_2)$) if and only if the systematic code
`leftIdealCode g 1 h` checked by $H_{1, h} = \begin{pmatrix} I_n & \mathcal{LIM}(h)^\top
\end{pmatrix}$ is a left ideal LRPC code of subspace dimension $\lambda$. -/
theorem isROLLOSystematicElement_iff_isLeftIdealLRPCCode (F : Type*) [Field F] {K : Type*}
    [Field K] [Algebra F K] {G : Type*} [Group G] {n : ℕ}
    (g : Fin n ≃ G) (lam : ℕ) (h : MonoidAlgebra K G) :
    IsROLLOSystematicElement F g lam h ↔
      ∃ F_sub : Submodule F K, IsLeftIdealLRPCCode F g F_sub lam (leftIdealCode g 1 h) := by
  constructor
  · rintro ⟨h₁, h₂, hu₁, hlam, rfl⟩
    rw [pairEntryWeight_def] at hlam
    refine ⟨pairEntrySpan F g h₁ h₂,
      (isLeftIdealLRPCCode_iff ..).mpr ⟨hlam, h₁, h₂, rfl, Or.inl hu₁, ?_⟩⟩
    rw [LinearCode.isParityCheckMatrix_def, leftIdealCode_def,
      checkedBy_leftIdealParityCheckMatrix_systematic g hu₁ h₂]
  · rintro ⟨F_sub, hC⟩
    rcases (isLeftIdealLRPCCode_iff ..).mp hC with ⟨hdim, h₁, h₂, hspan, _, hCH⟩
    rw [LinearCode.isParityCheckMatrix_def, leftIdealCode_def] at hCH
    obtain ⟨hu₁, hh⟩ := eq_mul_inv_of_checkedBy_leftIdealParityCheckMatrix_eq_one g hCH
    refine ⟨h₁, h₂, hu₁, ?_, hh⟩
    rw [pairEntryWeight_def, hspan, hdim]

/-- Structural equivalence of Problem 4.1 (flat `Fin (2 * n)` form): an element $h \in K[G]$
satisfies `IsROLLOSystematicElement F g lam h` if and only if `leftIdealCodeFin g 1 h` is a left
ideal LRPC code of subspace dimension $\lambda$. -/
theorem isROLLOSystematicElement_iff_isLeftIdealLRPCCodeFin (F : Type*) [Field F] {K : Type*}
    [Field K] [Algebra F K] {G : Type*} [Group G] {n : ℕ}
    (g : Fin n ≃ G) (lam : ℕ) (h : MonoidAlgebra K G) :
    IsROLLOSystematicElement F g lam h ↔
      ∃ F_sub : Submodule F K, IsLeftIdealLRPCCodeFin F g F_sub lam (leftIdealCodeFin g 1 h) := by
  rw [isROLLOSystematicElement_iff_isLeftIdealLRPCCode]
  refine exists_congr fun F_sub ↦ ?_
  rw [isLeftIdealLRPCCode_iff, isLeftIdealLRPCCodeFin_iff]
  refine and_congr_right fun _ ↦
    exists_congr fun h₁ ↦ exists_congr fun h₂ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ?_
  rw [LinearCode.isParityCheckMatrix_def, LinearCode.isParityCheckMatrix_def,
    ← leftIdealCode_def, ← leftIdealCodeFin_def, leftIdealCodeFin_eq_map, leftIdealCodeFin_eq_map]
  have hinj : Function.Injective
      (LinearEquiv.funCongrLeft K K (finSumFinEquivFinTwoMul n).symm).toLinearMap :=
    (LinearEquiv.funCongrLeft K K (finSumFinEquivFinTwoMul n).symm).injective
  exact (Submodule.map_injective_of_injective hinj).eq_iff.symm

end Papers.arxiv_2210_11774
