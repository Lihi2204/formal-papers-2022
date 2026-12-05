module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
   "Non-Archimedean Welch Bounds and Non-Archimedean Zauner Conjecture",
   arXiv:2210.07062 (v1), https://arxiv.org/abs/2210.07062. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.SymmetricPower.Pairing
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2210_07062.FieldWitnesses

import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Trace

/-!
# Non-Archimedean Welch Bounds (`arXiv:2210.07062v1`, Section 2)

This module formalizes the non-Archimedean inner product, frame operator, symmetric-power
bilinear form, and first- and higher-order non-Archimedean Welch bounds in Section 2 (and the
Abstract) of K. Mahesh Krishna, *"Non-Archimedean Welch Bounds and Non-Archimedean Zauner
Conjecture"* (`arXiv:2210.07062v1`):

1. **Non-Archimedean inner product, frame operator, and diagonalizability**:
   `stdNonArchInner` defines $\langle a, b \rangle = \sum_{j=1}^d a_j b_j$ on $\mathbb{K}^d$,
   `frameOperator` defines $S_\tau(x) = \sum_{j=1}^n B(x, \tau_j) \tau_j$, and
   `iSup_eigenspace_eq_top_iff_exists_eigenbasis` characterizes diagonalizability via an
   eigenbasis.
2. **Symmetric tensor powers and induced symmetric bilinear form (Theorem 2.2)**:
   `finrank_symPower` proves $\dim(\mathrm{Sym}^m(\mathcal{V})) = \binom{d+m-1}{m}$, and
   `symPowerBilinearForm` constructs the canonical symmetric bilinear form on
   $\mathrm{Sym}^m(\mathcal{V})$ satisfying
   $\langle u^{\otimes m}, v^{\otimes m} \rangle = \langle u, v \rangle^m$.
3. **First- and higher-order non-Archimedean Welch bounds (Theorems 2.1, 2.3 & Remark 2.4)**:
   `first_order_nonArch_welch_bound`, `first_order_nonArch_welch_bound_unit`,
   `higher_order_nonArch_welch_bound`, `higher_order_nonArch_welch_bound_unit`, and their abstract
   $d$-dimensional extensions (`first_order_nonArch_welch_bound_hilbert`,
   `higher_order_nonArch_welch_bound_hilbert`).

## Main declarations

- `Papers.arxiv_2210_07062.stdNonArchInner`
- `Papers.arxiv_2210_07062.stdNonArchInner_apply`
- `Papers.arxiv_2210_07062.stdNonArchInner_symm`
- `Papers.arxiv_2210_07062.frameOperator`
- `Papers.arxiv_2210_07062.frameOperator_apply`
- `Papers.arxiv_2210_07062.stdFrameOperator`
- `Papers.arxiv_2210_07062.iSup_eigenspace_eq_top_iff_exists_eigenbasis`
- `Papers.arxiv_2210_07062.finrank_symPower`
- `Papers.arxiv_2210_07062.finrank_symPower_fin`
- `Papers.arxiv_2210_07062.symPowerBilinearForm`
- `Papers.arxiv_2210_07062.symPowerBilinearForm_tprod_const`
- `Papers.arxiv_2210_07062.symPowerBilinearForm_symm`
- `Papers.arxiv_2210_07062.nonArchWelchMax`
- `Papers.arxiv_2210_07062.nonArchWelchMax_def`
- `Papers.arxiv_2210_07062.le_nonArchWelchMax_diag`
- `Papers.arxiv_2210_07062.le_nonArchWelchMax_offDiag`
- `Papers.arxiv_2210_07062.nonArchWelchMax_le_iff`
- `Papers.arxiv_2210_07062.nonArchWelchMax_one`
- `Papers.arxiv_2210_07062.first_order_nonArch_welch_bound`
- `Papers.arxiv_2210_07062.first_order_nonArch_welch_bound_unit`
- `Papers.arxiv_2210_07062.first_order_nonArch_welch_bound_hilbert`
- `Papers.arxiv_2210_07062.higher_order_nonArch_welch_bound_hilbert`
- `Papers.arxiv_2210_07062.higher_order_nonArch_welch_bound`
- `Papers.arxiv_2210_07062.higher_order_nonArch_welch_bound_unit`

## Source correspondence

- Standard non-Archimedean inner product on $\mathbb{K}^d$ (`WELCH.tex:141`):
  `Papers.arxiv_2210_07062.stdNonArchInner`.
- Theorem 2.1 (`\label{WELCHNON1}`, `WELCH.tex:144-155`):
  `Papers.arxiv_2210_07062.first_order_nonArch_welch_bound`,
  `Papers.arxiv_2210_07062.first_order_nonArch_welch_bound_unit`.
- Theorem 2.2 (`\label{SYMMETRICTENSORDIMENSION}`, `WELCH.tex:177-182`):
  `Papers.arxiv_2210_07062.finrank_symPower`, `Papers.arxiv_2210_07062.finrank_symPower_fin`.
- Theorem 2.3 (`\label{WELCHNON2}`, `WELCH.tex:184-195`) & Abstract `\eqref{WELCHNONABSTRACT}`
  (`WELCH.tex:89-91`): `Papers.arxiv_2210_07062.higher_order_nonArch_welch_bound`,
  `Papers.arxiv_2210_07062.higher_order_nonArch_welch_bound_unit`.
- Remark 2.4 (`WELCH.tex:214-216`):
  `Papers.arxiv_2210_07062.first_order_nonArch_welch_bound_hilbert`,
  `Papers.arxiv_2210_07062.higher_order_nonArch_welch_bound_hilbert`.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2210_07062

/-! ### 1. Standard Non-Archimedean Inner Product, Frame Operator, and Diagonalizability -/

section InnerAndFrame

/-- The standard non-Archimedean inner product on $\mathbb{K}^d$ (`WELCH.tex:141`):
$\langle (a_j)_{j=1}^d, (b_j)_{j=1}^d \rangle \coloneqq \sum_{j=1}^d a_j b_j$. -/
def stdNonArchInner (K : Type*) [CommSemiring K] (d : ℕ) :
    (Fin d → K) →ₗ[K] (Fin d → K) →ₗ[K] K where
  toFun a :=
    { toFun := fun b ↦ ∑ j : Fin d, a j * b j
      map_add' := fun b₁ b₂ ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c b ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  map_add' a₁ a₂ := by
    refine LinearMap.ext fun b ↦ ?_
    change (∑ j : Fin d, (a₁ j + a₂ j) * b j) =
      (∑ j : Fin d, a₁ j * b j) + (∑ j : Fin d, a₂ j * b j)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ add_mul (a₁ j) (a₂ j) (b j)
  map_smul' c a := by
    refine LinearMap.ext fun b ↦ ?_
    change (∑ j : Fin d, (c * a j) * b j) = c * ∑ j : Fin d, a j * b j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_assoc c (a j) (b j)

/-- Pointwise evaluation of `stdNonArchInner`. -/
@[simp, grind =]
theorem stdNonArchInner_apply {K : Type*} [CommSemiring K] {d : ℕ} (a b : Fin d → K) :
    stdNonArchInner K d a b = ∑ j : Fin d, a j * b j := rfl

/-- Symmetry of `stdNonArchInner`. -/
theorem stdNonArchInner_symm {K : Type*} [CommSemiring K] {d : ℕ} (a b : Fin d → K) :
    stdNonArchInner K d a b = stdNonArchInner K d b a := by
  simp only [stdNonArchInner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- The frame-type operator $S_\tau : V \to V$ associated with a bilinear form $B$ and vectors
$\tau_1, \dots, \tau_n \in V$, given by $S_\tau(x) = \sum_{j=1}^n B(x, \tau_j) \tau_j$. -/
def frameOperator {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) {n : ℕ} (τ : Fin n → V) : V →ₗ[K] V :=
  ∑ j : Fin n, LinearMap.toSpanSingleton K V (τ j) ∘ₗ B.flip (τ j)

/-- Pointwise evaluation of `frameOperator`:
$S_\tau(x) = \sum_{j=1}^n B(x, \tau_j) \tau_j$. -/
@[simp, grind =]
theorem frameOperator_apply {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) {n : ℕ} (τ : Fin n → V) (x : V) :
    frameOperator B τ x = ∑ j : Fin n, B x (τ j) • τ j := by
  simp [frameOperator, LinearMap.sum_apply]

/-- The standard frame operator $S_\tau : \mathbb{K}^d \to \mathbb{K}^d$,
$S_\tau(x) = \sum_{j=1}^n \langle x, \tau_j \rangle \tau_j$, for `stdNonArchInner K d`. -/
abbrev stdFrameOperator (K : Type*) [CommSemiring K] (d : ℕ) {n : ℕ}
    (τ : Fin n → (Fin d → K)) : (Fin d → K) →ₗ[K] (Fin d → K) :=
  frameOperator (stdNonArchInner K d) τ

/-- On a finite-dimensional vector space $V$ of dimension $d$ over a field $K$, a linear
endomorphism $f : V \to V$ is diagonalizable (`⨆ μ, Module.End.eigenspace f μ = ⊤`) if and only
if $V$ admits a basis indexed by `Fin d` consisting of eigenvectors of $f$. -/
theorem iSup_eigenspace_eq_top_iff_exists_eigenbasis {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] {d : ℕ}
    (hdim : Module.finrank K V = d) (f : Module.End K V) :
    (⨆ μ : K, Module.End.eigenspace f μ) = ⊤ ↔
      ∃ (b : Module.Basis (Fin d) K V) (lam : Fin d → K), ∀ i : Fin d, f (b i) = lam i • b i := by
  constructor
  · intro htop
    classical
    have hds := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      f.eigenspaces_iSupIndep htop
    let bμ : ∀ μ : K, Module.Basis (Module.Free.ChooseBasisIndex K (f.eigenspace μ)) K
        (f.eigenspace μ) := fun μ ↦ Module.Free.chooseBasis K (f.eigenspace μ)
    let bAll := hds.collectedBasis bμ
    have hfin : Finite (Σ μ : K, Module.Free.ChooseBasisIndex K (f.eigenspace μ)) :=
      Module.Finite.finite_basis bAll
    cases nonempty_fintype (Σ μ : K, Module.Free.ChooseBasisIndex K (f.eigenspace μ))
    have hcard : Fintype.card (Σ μ : K, Module.Free.ChooseBasisIndex K (f.eigenspace μ)) = d := by
      rw [← Module.finrank_eq_card_basis bAll, hdim]
    let e : (Σ μ : K, Module.Free.ChooseBasisIndex K (f.eigenspace μ)) ≃ Fin d :=
      Fintype.equivFinOfCardEq hcard
    refine ⟨bAll.reindex e, fun i ↦ (e.symm i).1, fun i ↦ ?_⟩
    rw [Module.Basis.reindex_apply]
    have hmem : bAll (e.symm i) ∈ f.eigenspace (e.symm i).1 := by
      rw [hds.collectedBasis_coe]
      exact (bμ (e.symm i).1 (e.symm i).2).2
    exact Module.End.mem_eigenspace_iff.mp hmem
  · rintro ⟨b, lam, hlam⟩
    refine (Submodule.eq_top_iff_forall_basis_mem b).mpr fun i ↦ ?_
    exact Submodule.mem_iSup_of_mem (lam i) (Module.End.mem_eigenspace_iff.mpr (hlam i))

private lemma trace_toSpanSingleton_comp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (u : V) (φ : Module.Dual K V) :
    LinearMap.trace K V (LinearMap.toSpanSingleton K V u ∘ₗ φ) = φ u := by
  classical
  let b := Module.Free.chooseBasis K V
  rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
    LinearMap.toSpanSingleton_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
    mul_comm (φ (b _))]
  simp_rw [← smul_eq_mul, ← map_smul]
  rw [← map_sum, Module.Basis.sum_repr b u]

private lemma toSpanSingleton_comp_comp {K V : Type*} [CommSemiring K]
    [AddCommMonoid V] [Module K V] (u v : V) (φ ψ : Module.Dual K V) :
    (LinearMap.toSpanSingleton K V u ∘ₗ φ) ∘ₗ (LinearMap.toSpanSingleton K V v ∘ₗ ψ) =
      LinearMap.toSpanSingleton K V u ∘ₗ (φ v • ψ) := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  rw [← mul_smul, mul_comm]

private lemma trace_frameOperator {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (B : V →ₗ[K] V →ₗ[K] K) {n : ℕ} (τ : Fin n → V) :
    LinearMap.trace K V (frameOperator B τ) = ∑ j : Fin n, B (τ j) (τ j) := by
  simp only [frameOperator, map_sum, trace_toSpanSingleton_comp, LinearMap.flip_apply]

private lemma trace_frameOperator_sq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (B : V →ₗ[K] V →ₗ[K] K) {n : ℕ} (τ : Fin n → V) :
    LinearMap.trace K V (frameOperator B τ * frameOperator B τ) =
      ∑ j : Fin n, ∑ k : Fin n, B (τ j) (τ k) * B (τ k) (τ j) := by
  rw [frameOperator, Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  change LinearMap.trace K V
    ((LinearMap.toSpanSingleton K V (τ j) ∘ₗ B.flip (τ j)) ∘ₗ
      (LinearMap.toSpanSingleton K V (τ k) ∘ₗ B.flip (τ k))) = _
  rw [toSpanSingleton_comp_comp, trace_toSpanSingleton_comp, LinearMap.smul_apply,
    LinearMap.flip_apply, LinearMap.flip_apply, smul_eq_mul, mul_comm]

private lemma trace_of_eigenbasis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} (b : Module.Basis (Fin d) K V) (f : Module.End K V) (lam : Fin d → K)
    (hlam : ∀ i : Fin d, f (b i) = lam i • b i) :
    LinearMap.trace K V f = ∑ i : Fin d, lam i := by
  rw [LinearMap.trace_eq_matrix_trace K b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, hlam, map_smul,
    Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

private lemma trace_sq_of_eigenbasis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} (b : Module.Basis (Fin d) K V) (f : Module.End K V) (lam : Fin d → K)
    (hlam : ∀ i : Fin d, f (b i) = lam i • b i) :
    LinearMap.trace K V (f * f) = ∑ i : Fin d, lam i ^ 2 := by
  refine trace_of_eigenbasis b (f * f) (fun i ↦ lam i ^ 2) fun i ↦ ?_
  change f (f (b i)) = lam i ^ 2 • b i
  simp [hlam, map_smul, smul_smul, sq]

end InnerAndFrame

/-! ### 2. Symmetric Tensor Powers and Induced Symmetric Bilinear Form -/

section SymmetricPowerForm

/-- Dimension of the $m$-th symmetric power: if $\mathcal{V}$ is a vector space
of dimension $d$, then $\dim(\mathrm{Sym}^m(\mathcal{V})) = \binom{d + m - 1}{m}$ for all
$m \in \mathbb{N}$. -/
theorem finrank_symPower (K : Type) {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (d m : ℕ) (hd : Module.finrank K V = d) :
    Module.finrank K (Sym[K]^m V) = (d + m - 1).choose m := by
  rw [SymmetricPower.finrank_eq, hd, Nat.multichoose_eq]

/-- Specialization of `finrank_symPower` to $\mathcal{V} = \mathbb{K}^d$:
$\dim(\mathrm{Sym}^m(\mathbb{K}^d)) = \binom{d + m - 1}{m}$. -/
theorem finrank_symPower_fin (K : Type) [Field K] (d m : ℕ) :
    Module.finrank K (Sym[K]^m (Fin d → K)) = (d + m - 1).choose m :=
  finrank_symPower K d m (by simp)

/-- The canonical bilinear form on the $m$-th symmetric power $\mathrm{Sym}^m(\mathcal{V})$ induced
by a bilinear form $B : \mathcal{V} \to \mathcal{V} \to \mathbb{K}$, normalized by $(m!)^{-1}$ so
that $\langle u^{\otimes m}, v^{\otimes m} \rangle = B(u, v)^m$. -/
noncomputable def symPowerBilinearForm {K : Type} {V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (B : V →ₗ[K] V →ₗ[K] K) (m : ℕ) :
    Sym[K]^m V →ₗ[K] Sym[K]^m V →ₗ[K] K :=
  ((m.factorial : K)⁻¹) •
    ((SymmetricPower.pairingDual K (Fin m) V).comp (SymmetricPower.map (ι := Fin m) B))

/-- Evaluation of `symPowerBilinearForm` on pure symmetric powers:
$\langle u^{\otimes m}, v^{\otimes m} \rangle = B(u, v)^m$. -/
theorem symPowerBilinearForm_tprod_const {K : Type} {V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (B : V →ₗ[K] V →ₗ[K] K) (m : ℕ) (u v : V) :
    symPowerBilinearForm B m (⨂ₛ[K] _ : Fin m, u) (⨂ₛ[K] _ : Fin m, v) = (B u v) ^ m := by
  simp only [symPowerBilinearForm, LinearMap.smul_apply, LinearMap.comp_apply,
    SymmetricPower.map_tprod, SymmetricPower.pairingDual_tprod_tprod, smul_eq_mul]
  have hperm : (Matrix.of fun _ _ : Fin m ↦ B u v).permanent = (m.factorial : K) * (B u v) ^ m := by
    rw [Matrix.permanent]
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [hperm, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_mul]

/-- Symmetry of `symPowerBilinearForm` whenever $B$ is symmetric. -/
theorem symPowerBilinearForm_symm {K : Type} {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) (hB : ∀ x y, B x y = B y x) (m : ℕ)
    (x y : Sym[K]^m V) :
    symPowerBilinearForm B m x y = symPowerBilinearForm B m y x := by
  classical
  suffices h : (symPowerBilinearForm B m) = (symPowerBilinearForm B m).flip from
    LinearMap.congr_fun₂ h x y
  refine SymmetricPower.ext fun u ↦ SymmetricPower.ext fun v ↦ ?_
  simp only [symPowerBilinearForm, LinearMap.smul_apply, LinearMap.comp_apply,
    SymmetricPower.map_tprod, SymmetricPower.pairingDual_tprod_tprod, LinearMap.flip_apply,
    smul_eq_mul]
  congr 1
  rw [← Matrix.permanent_transpose (Matrix.of fun i j : Fin m ↦ B (v i) (u j))]
  congr 1
  ext i j
  exact hB (u i) (v j)

end SymmetricPowerForm

/-! ### 3. First- and Higher-Order Non-Archimedean Welch Bounds -/

section NonArchWelchBounds

/-- The maximum expression
$\max_{1 \le j, k \le n, j \neq k} \{\mathrm{diagTerm}, \mathrm{offDiagTerm}(j, k)\}$
appearing on the left-hand side of the non-Archimedean Welch bounds (`WELCH.tex:149, 189`),
defined cleanly for all $n \ge 0$ (reducing to `diagTerm` when $n \le 1$). -/
noncomputable def nonArchWelchMax {n : ℕ} (diagTerm : ℝ) (offDiagTerm : Fin n → Fin n → ℝ) : ℝ :=
  (insert diagTerm
    ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).image
      fun p ↦ offDiagTerm p.1 p.2)).max'
    (Finset.insert_nonempty _ _)

/-- Definitional unfolding of `nonArchWelchMax`. -/
theorem nonArchWelchMax_def {n : ℕ} (diagTerm : ℝ) (offDiagTerm : Fin n → Fin n → ℝ) :
    nonArchWelchMax diagTerm offDiagTerm =
      (insert diagTerm
        ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).image
          fun p ↦ offDiagTerm p.1 p.2)).max'
        (Finset.insert_nonempty _ _) := rfl

/-- The diagonal term is bounded above by `nonArchWelchMax`. -/
theorem le_nonArchWelchMax_diag {n : ℕ} (diagTerm : ℝ) (offDiagTerm : Fin n → Fin n → ℝ) :
    diagTerm ≤ nonArchWelchMax diagTerm offDiagTerm :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

/-- Every off-diagonal term ($j \neq k$) is bounded above by `nonArchWelchMax`. -/
theorem le_nonArchWelchMax_offDiag {n : ℕ} (diagTerm : ℝ) (offDiagTerm : Fin n → Fin n → ℝ)
    {j k : Fin n} (hjk : j ≠ k) :
    offDiagTerm j k ≤ nonArchWelchMax diagTerm offDiagTerm := by
  rw [nonArchWelchMax_def]
  exact Finset.le_max'
    (insert diagTerm
      ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).image
        fun p ↦ offDiagTerm p.1 p.2))
    (offDiagTerm j k)
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩))

/-- Characterization of upper bounds on `nonArchWelchMax`. -/
theorem nonArchWelchMax_le_iff {n : ℕ} (diagTerm : ℝ) (offDiagTerm : Fin n → Fin n → ℝ)
    {M : ℝ} :
    nonArchWelchMax diagTerm offDiagTerm ≤ M ↔
      diagTerm ≤ M ∧ ∀ j k : Fin n, j ≠ k → offDiagTerm j k ≤ M := by
  rw [nonArchWelchMax_def]
  constructor
  · intro h
    refine ⟨(le_nonArchWelchMax_diag diagTerm offDiagTerm).trans h, fun j k hjk ↦ ?_⟩
    exact (le_nonArchWelchMax_offDiag diagTerm offDiagTerm hjk).trans h
  · rintro ⟨hd, hoff⟩
    refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hd
    · rcases Finset.mem_image.mp hy' with ⟨⟨j, k⟩, hjk, rfl⟩
      exact hoff j k (Finset.mem_filter.mp hjk).2

/-- At $n = 1$, there are no off-diagonal pairs and `nonArchWelchMax` equals `diagTerm`. -/
@[simp]
theorem nonArchWelchMax_one (diagTerm : ℝ) (offDiagTerm : Fin 1 → Fin 1 → ℝ) :
    nonArchWelchMax diagTerm offDiagTerm = diagTerm := by
  refine le_antisymm ?_ (le_nonArchWelchMax_diag _ _)
  rw [nonArchWelchMax_le_iff]
  exact ⟨le_rfl, fun j k hjk ↦ absurd (Subsingleton.elim j k) hjk⟩

private lemma norm_sum_le_of_nonneg {K ι : Type*} [SeminormedAddCommGroup K]
    [IsUltrametricDist K] {s : Finset ι} {f : ι → K} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ‖∑ i ∈ s, f i‖ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma norm_sum_sq_gram_le_nonArchWelchMax {K V : Type*}
    [NormedField K] [IsUltrametricDist K]
    [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) (hB : ∀ x y, B x y = B y x)
    {n : ℕ} (τ : Fin n → V) :
    ‖∑ j : Fin n, ∑ k : Fin n, B (τ j) (τ k) * B (τ k) (τ j)‖ ≤
      nonArchWelchMax ‖∑ l : Fin n, B (τ l) (τ l) ^ 2‖
        (fun j k ↦ ‖B (τ j) (τ k)‖ ^ 2) := by
  classical
  have hprod :
      (∑ j : Fin n, ∑ k : Fin n, B (τ j) (τ k) * B (τ k) (τ j)) =
        ∑ p : Fin n × Fin n, B (τ p.1) (τ p.2) * B (τ p.2) (τ p.1) :=
    (Fintype.sum_prod_type (fun p : Fin n × Fin n ↦ B (τ p.1) (τ p.2) * B (τ p.2) (τ p.1))).symm
  have hpair :
      (∑ j : Fin n, ∑ k : Fin n, B (τ j) (τ k) * B (τ k) (τ j)) =
        (∑ l : Fin n, B (τ l) (τ l) ^ 2) +
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
            B (τ p.1) (τ p.2) ^ 2 := by
    rw [hprod,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n ↦ p.1 = p.2)]
    congr 1
    · refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h12 ↦ by
          have e1 := (Finset.mem_filter.mp hp₁).2
          have e2 := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext h12 (e1.symm.trans (h12.trans e2)))
        (fun l _ ↦ ⟨(l, l), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        (fun p hp ↦ by
          have e := (Finset.mem_filter.mp hp).2
          simp [e, sq])
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hB (τ p.2) (τ p.1), sq]
  rw [hpair]
  set M := nonArchWelchMax ‖∑ l : Fin n, B (τ l) (τ l) ^ 2‖ (fun j k ↦ ‖B (τ j) (τ k)‖ ^ 2)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (le_nonArchWelchMax_diag _ _)
  have hdiag_le : ‖∑ l : Fin n, B (τ l) (τ l) ^ 2‖ ≤ M := le_nonArchWelchMax_diag _ _
  have hoff_le : ‖∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
      B (τ p.1) (τ p.2) ^ 2‖ ≤ M := by
    refine norm_sum_le_of_nonneg hM0 fun p hp ↦ ?_
    rw [norm_pow]
    exact le_nonArchWelchMax_offDiag ‖∑ l : Fin n, B (τ l) (τ l) ^ 2‖
      (fun j k ↦ ‖B (τ j) (τ k)‖ ^ 2) (j := p.1) (k := p.2) (Finset.mem_filter.mp hp).2
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hdiag_le hoff_le)

private lemma general_nonArch_welch_bound {K V : Type*}
    [NormedField K] [IsUltrametricDist K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (hFU : HasSumSqNormEqMax K)
    (B : V →ₗ[K] V →ₗ[K] K) (hB : ∀ x y, B x y = B y x)
    {d n : ℕ} (hd : 1 ≤ d) (hdim : Module.finrank K V = d)
    (τ : Fin n → V)
    (hdiag : ⨆ μ : K, Module.End.eigenspace (frameOperator B τ) μ = ⊤) :
    (1 / ‖(d : K)‖) * ‖∑ j : Fin n, B (τ j) (τ j)‖ ^ 2 ≤
      nonArchWelchMax ‖∑ l : Fin n, B (τ l) (τ l) ^ 2‖
        (fun j k ↦ ‖B (τ j) (τ k)‖ ^ 2) := by
  obtain ⟨b, lam, hlam⟩ := (iSup_eigenspace_eq_top_iff_exists_eigenbasis hdim _).mp hdiag
  have htr1 : LinearMap.trace K V (frameOperator B τ) = ∑ j : Fin n, B (τ j) (τ j) :=
    trace_frameOperator B τ
  have htr1_eig : LinearMap.trace K V (frameOperator B τ) = ∑ i : Fin d, lam i :=
    trace_of_eigenbasis b _ lam hlam
  have htr2 : LinearMap.trace K V (frameOperator B τ * frameOperator B τ) =
      ∑ j : Fin n, ∑ k : Fin n, B (τ j) (τ k) * B (τ k) (τ j) :=
    trace_frameOperator_sq B τ
  have htr2_eig : LinearMap.trace K V (frameOperator B τ * frameOperator B τ) =
      ∑ i : Fin d, lam i ^ 2 :=
    trace_sq_of_eigenbasis b _ lam hlam
  have hcs := norm_sum_sq_le_of_hasSumSqNormEqMax hFU d lam
  rw [← htr1_eig, htr1, ← htr2_eig, htr2] at hcs
  have hd_norm : ‖(d : K)‖ = 1 := norm_natCast_eq_one_of_hasSumSqNormEqMax hFU hd
  rw [hd_norm, one_mul] at hcs
  rw [hd_norm, div_one, one_mul]
  exact hcs.trans (norm_sum_sq_gram_le_nonArchWelchMax B hB τ)

/-- **First-Order Non-Archimedean Welch Bound**:
if $\mathbb{K}$ satisfies `HasSumSqNormEqMax K` and $\{\tau_j\}_{j=1}^n$ in $\mathbb{K}^d$
($d \ge 1$) has diagonalizable frame operator $S_\tau$, then
$$
  \max_{1 \le j, k \le n, j \neq k}
    \left\{ \left|\sum_{l=1}^n \langle \tau_l, \tau_l \rangle^2\right|,
      |\langle \tau_j, \tau_k \rangle|^2 \right\}
    \ge \frac{1}{|d|} \left|\sum_{j=1}^n \langle \tau_j, \tau_j \rangle\right|^2.
$$ -/
theorem first_order_nonArch_welch_bound {K : Type*} [NormedField K] [IsUltrametricDist K]
    (hFU : HasSumSqNormEqMax K) {d n : ℕ} (hd : 1 ≤ d)
    (τ : Fin n → (Fin d → K))
    (hdiag : ⨆ μ : K, Module.End.eigenspace (stdFrameOperator K d τ) μ = ⊤) :
    (1 / ‖(d : K)‖) * ‖∑ j : Fin n, stdNonArchInner K d (τ j) (τ j)‖ ^ 2 ≤
      nonArchWelchMax ‖∑ l : Fin n, stdNonArchInner K d (τ l) (τ l) ^ 2‖
        (fun j k ↦ ‖stdNonArchInner K d (τ j) (τ k)‖ ^ 2) :=
  general_nonArch_welch_bound hFU (stdNonArchInner K d) stdNonArchInner_symm hd
    (by simp) τ hdiag

/-- **First-Order Non-Archimedean Welch Bound (Unit-Vector Specialization)**:
under the hypotheses of `first_order_nonArch_welch_bound`, if $\langle \tau_j, \tau_j \rangle = 1$
for all $j$, then
$$
  \max_{1 \le j, k \le n, j \neq k} \{ |n|, |\langle \tau_j, \tau_k \rangle|^2 \}
    \ge \frac{|n|^2}{|d|}.
$$ -/
theorem first_order_nonArch_welch_bound_unit {K : Type*} [NormedField K] [IsUltrametricDist K]
    (hFU : HasSumSqNormEqMax K) {d n : ℕ} (hd : 1 ≤ d)
    (τ : Fin n → (Fin d → K))
    (hunit : ∀ j : Fin n, stdNonArchInner K d (τ j) (τ j) = 1)
    (hdiag : ⨆ μ : K, Module.End.eigenspace (stdFrameOperator K d τ) μ = ⊤) :
    ‖(n : K)‖ ^ 2 / ‖(d : K)‖ ≤
      nonArchWelchMax ‖(n : K)‖ (fun j k ↦ ‖stdNonArchInner K d (τ j) (τ k)‖ ^ 2) := by
  have h := first_order_nonArch_welch_bound hFU hd τ hdiag
  have hsum1 : (∑ j : Fin n, stdNonArchInner K d (τ j) (τ j)) = (n : K) := by
    simp [hunit]
  have hsum2 : (∑ l : Fin n, stdNonArchInner K d (τ l) (τ l) ^ 2) = (n : K) := by
    simp [hunit]
  rw [hsum1, hsum2] at h
  linarith [show (1 / ‖(d : K)‖) * ‖(n : K)‖ ^ 2 = ‖(n : K)‖ ^ 2 / ‖(d : K)‖ by ring]

/-- **Abstract $d$-Dimensional First-Order Non-Archimedean Welch Bound**:
on any $d$-dimensional vector space $\mathcal{V}$ ($d \ge 1$) over $\mathbb{K}$ equipped with a
symmetric bilinear form $B$, if the frame operator $S_\tau$ is diagonalizable, then the first-order
non-Archimedean Welch bound holds for $B$. -/
theorem first_order_nonArch_welch_bound_hilbert {K V : Type*}
    [NormedField K] [IsUltrametricDist K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (hFU : HasSumSqNormEqMax K)
    (B : V →ₗ[K] V →ₗ[K] K) (hB : ∀ x y, B x y = B y x)
    {d n : ℕ} (hd : 1 ≤ d) (hdim : Module.finrank K V = d)
    (τ : Fin n → V)
    (hdiag : ⨆ μ : K, Module.End.eigenspace (frameOperator B τ) μ = ⊤) :
    (1 / ‖(d : K)‖) * ‖∑ j : Fin n, B (τ j) (τ j)‖ ^ 2 ≤
      nonArchWelchMax ‖∑ l : Fin n, B (τ l) (τ l) ^ 2‖
        (fun j k ↦ ‖B (τ j) (τ k)‖ ^ 2) :=
  general_nonArch_welch_bound hFU B hB hd hdim τ hdiag

/-- **Abstract $d$-Dimensional Higher-Order Non-Archimedean Welch Bound**:
on the $m$-th symmetric power $\mathrm{Sym}^m(\mathcal{V})$ of any $d$-dimensional vector space
$\mathcal{V}$ ($d \ge 1$) over $\mathbb{K}$ equipped with a symmetric bilinear form $B$, if the
frame operator of $\{\tau_j^{\otimes m}\}_{j=1}^n$ is diagonalizable, then the $m$-th order
non-Archimedean Welch bound holds for $B$. -/
theorem higher_order_nonArch_welch_bound_hilbert {K : Type} {V : Type*}
    [NormedField K] [IsUltrametricDist K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (hFU : HasSumSqNormEqMax K)
    (B : V →ₗ[K] V →ₗ[K] K) (hB : ∀ x y, B x y = B y x)
    {d n : ℕ} (hd : 1 ≤ d) (hdim : Module.finrank K V = d) (m : ℕ)
    (τ : Fin n → V)
    (hdiag : ⨆ μ : K, Module.End.eigenspace
      (frameOperator (symPowerBilinearForm B m) (fun j ↦ ⨂ₛ[K] _ : Fin m, τ j)) μ = ⊤) :
    (1 / ‖((d + m - 1).choose m : K)‖) * ‖∑ j : Fin n, B (τ j) (τ j) ^ m‖ ^ 2 ≤
      nonArchWelchMax ‖∑ l : Fin n, B (τ l) (τ l) ^ (2 * m)‖
        (fun j k ↦ ‖B (τ j) (τ k)‖ ^ (2 * m)) := by
  have : CharZero K := charZero_of_hasSumSqNormEqMax hFU
  have hchoose_pos : 1 ≤ (d + m - 1).choose m := by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · exact Nat.choose_pos (by omega)
  have h := general_nonArch_welch_bound hFU
    (symPowerBilinearForm B m) (symPowerBilinearForm_symm B hB m)
    hchoose_pos (finrank_symPower K d m hdim)
    (fun j ↦ ⨂ₛ[K] _ : Fin m, τ j) hdiag
  simp only [symPowerBilinearForm_tprod_const B m, ← pow_mul, mul_comm m 2, norm_pow]
    at h
  exact h

/-- **Higher-Order Non-Archimedean Welch Bounds**:
if $\mathbb{K}$ satisfies `HasSumSqNormEqMax K`, $d \ge 1$, $m \in \mathbb{N}$, and
$\{\tau_j\}_{j=1}^n$ in $\mathbb{K}^d$ has diagonalizable frame operator $S_\tau$ on
$\mathrm{Sym}^m(\mathbb{K}^d)$, then
$$
  \max_{1 \le j, k \le n, j \neq k}
    \left\{ \left|\sum_{l=1}^n \langle \tau_l, \tau_l \rangle^{2m}\right|,
      |\langle \tau_j, \tau_k \rangle|^{2m} \right\}
    \ge \frac{1}{\left|\binom{d+m-1}{m}\right|}
      \left|\sum_{j=1}^n \langle \tau_j, \tau_j \rangle^m\right|^2.
$$ -/
theorem higher_order_nonArch_welch_bound {K : Type} [NormedField K] [IsUltrametricDist K]
    (hFU : HasSumSqNormEqMax K) {d n : ℕ} (hd : 1 ≤ d) (m : ℕ)
    (τ : Fin n → (Fin d → K))
    (hdiag : ⨆ μ : K, Module.End.eigenspace
      (frameOperator (symPowerBilinearForm (stdNonArchInner K d) m)
        (fun j ↦ ⨂ₛ[K] _ : Fin m, τ j)) μ = ⊤) :
    (1 / ‖((d + m - 1).choose m : K)‖) *
        ‖∑ j : Fin n, stdNonArchInner K d (τ j) (τ j) ^ m‖ ^ 2 ≤
      nonArchWelchMax ‖∑ l : Fin n, stdNonArchInner K d (τ l) (τ l) ^ (2 * m)‖
        (fun j k ↦ ‖stdNonArchInner K d (τ j) (τ k)‖ ^ (2 * m)) :=
  higher_order_nonArch_welch_bound_hilbert hFU (stdNonArchInner K d) stdNonArchInner_symm
    hd (by simp) m τ hdiag

/-- **Higher-Order Non-Archimedean Welch Bounds (Unit-Vector Specialization)**:
under the hypotheses of `higher_order_nonArch_welch_bound`, if $\langle \tau_j, \tau_j \rangle = 1$
for all $j$, then
$$
  \max_{1 \le j, k \le n, j \neq k} \{ |n|, |\langle \tau_j, \tau_k \rangle|^{2m} \}
    \ge \frac{|n|^2}{\left|\binom{d+m-1}{m}\right|}.
$$ -/
theorem higher_order_nonArch_welch_bound_unit {K : Type} [NormedField K] [IsUltrametricDist K]
    (hFU : HasSumSqNormEqMax K) {d n : ℕ} (hd : 1 ≤ d) (m : ℕ)
    (τ : Fin n → (Fin d → K))
    (hunit : ∀ j : Fin n, stdNonArchInner K d (τ j) (τ j) = 1)
    (hdiag : ⨆ μ : K, Module.End.eigenspace
      (frameOperator (symPowerBilinearForm (stdNonArchInner K d) m)
        (fun j ↦ ⨂ₛ[K] _ : Fin m, τ j)) μ = ⊤) :
    ‖(n : K)‖ ^ 2 / ‖((d + m - 1).choose m : K)‖ ≤
      nonArchWelchMax ‖(n : K)‖ (fun j k ↦ ‖stdNonArchInner K d (τ j) (τ k)‖ ^ (2 * m)) := by
  have h := higher_order_nonArch_welch_bound hFU hd m τ hdiag
  have hsum1 : (∑ j : Fin n, stdNonArchInner K d (τ j) (τ j) ^ m) = (n : K) := by
    simp [hunit]
  have hsum2 : (∑ l : Fin n, stdNonArchInner K d (τ l) (τ l) ^ (2 * m)) = (n : K) := by
    simp [hunit]
  rw [hsum1, hsum2] at h
  linarith [show (1 / ‖((d + m - 1).choose m : K)‖) * ‖(n : K)‖ ^ 2 =
    ‖(n : K)‖ ^ 2 / ‖((d + m - 1).choose m : K)‖ by ring]

end NonArchWelchBounds

end Papers.arxiv_2210_07062
