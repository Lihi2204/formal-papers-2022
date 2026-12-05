module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Stoneham, "Constructing Well-bounded
   Operators not of type (B) on a Class of Inductive Limits", arXiv:2208.08633 (v1),
   https://arxiv.org/abs/2208.08633. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.WellBounded
public import Papers.arxiv_2208_08633.PisierSpace

import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Topology.Algebra.Module.Complement

/-!
# Uniformly Bounded Increasing Sequences of Projections on Pisier's One-Step Extension $\tilde{E}$

This module constructs uniformly bounded increasing sequences of continuous linear projections on
Pisier's one-step Kisljakov extension `PisierStep E` ($\tilde{E}$) for every nontrivial complex
Banach space $E$, under standard Lean axioms:

1. **Finite-dimensional case** (`exists_increasingProjSeq_pisierStep_of_finiteDimensional`):
   When $E$ is finite-dimensional and nontrivial, $j_E(E)$ is complemented in $\tilde{E}$ by the
   Hahn–Banach theorem, and $\tilde{E} / j_E(E)$ is linearly isometric to
   $\ell^1(B_\alpha / S_\alpha)_{\alpha \in A(E)}$ (`pisierStepQuotientEquiv`). Projecting onto
   finite initial segments of an infinite sequence of distinct coordinate indices in block $1$
   ($B_2 / S_2 = L^1(\mathbb{T}) / H^1(\mathbb{T})$) yields a contractive increasing projection
   sequence on $\tilde{E} / j_E(E)$, which lifts across the topological complement to $\tilde{E}$.
2. **General coupled-coordinate projections on $B(E)$** (`pisierGeneralBProj`,
   `isIncreasingProjSeq_pisierGeneralBProj`,
   `isIncreasingProjSeq_pisierGeneralBProj_of_idempotent`):
   Given a building-block operator $p \in \mathcal{B}(B_i, S_i)$ and a norm-bounded sequence
   $\{\alpha_m\} \subset F(S_i, E)$ with nonzero distinct composites $\alpha_m p$, we construct
   the coupled coordinate operators $Q_n \in \mathcal{B}(B(E))$ preserving $(\alpha_m p)$-th
   coordinates and setting $\alpha_m$-th coordinates to $-\|\alpha_m\| p x_{\alpha_m p}$ for
   $m \le n$, and prove they form a uniformly bounded increasing sequence of projections.
3. **Concrete Hardy-mean projections on $B(E)$** (`circleMeanProj`, `pisierInfDimAlpha`,
   `pisierInfDimBProj`, `isIncreasingProjSeq_pisierInfDimBProj`):
   Using the circle Haar mean projection $p : L^1(\mathbb{T}) \to H^1(\mathbb{T})$ and a sequence
   of linearly independent unit vectors $\{e_m\} \subset E$ in an infinite-dimensional Banach
   space, we instantiate $\alpha_m(f) = (\hat{f}(0) + \hat{f}(1)) e_m$ and obtain an increasing
   projection sequence $\{Q_n\}$ on $B(E)$ with $\|Q_n\| \le 3$.
4. **Infinite-dimensional and unified results on $\tilde{E}$**
   (`exists_increasingProjSeq_pisierStep_of_infiniteDimensional`,
   `exists_increasingProjSeq_pisierStep`):
   Each $Q_n$ maps $S(E)$ into $\ker u_E$, so $Q_n \oplus 0$ leaves the antidiagonal graph of
   $u_E$ invariant and descends to an increasing projection sequence $\{P_n\}$ on $\tilde{E}$ with
   $\|P_n\| \le 3$. Combining both cases yields the existence of a uniformly bounded increasing
   projection sequence on $\tilde{E}$ for every nontrivial Banach space $E$.

## Source correspondence

-  (`main.tex:432-444`): `pisierStepQuotientEquiv` and
  `exists_increasingProjSeq_pisierStep_of_finiteDimensional` (with `[Nontrivial E]` added tacitly
  so the index set $A(E)$ is nonempty).
-  (`main.tex:511-555`): `circleMeanProj`, `pisierInfDimAlpha`,
  `pisierInfDimBProj`, and `isIncreasingProjSeq_pisierInfDimBProj` (using `0`-based indexing on
  $\mathbb{N}$ and block index `1 : Fin 3` for $(B_2, S_2) = (L^1(\mathbb{T}), H^1(\mathbb{T}))$).
- Remark 3.8 (`main.tex:557-559`): `pisierComposedBlockIndex`, `pisierGeneralBProj`,
  `norm_pisierGeneralBProj_le`, `isIncreasingProjSeq_pisierGeneralBProj`, and
  `isIncreasingProjSeq_pisierGeneralBProj_of_idempotent`.
-  (`main.tex:563-574`): `pisierInfDimBProj_graph_invariant`,
  `pisierInfDimStepProj`, `isIncreasingProjSeq_pisierInfDimStepProj`,
  `exists_increasingProjSeq_pisierStep_of_infiniteDimensional`, and the unified dichotomy
  `exists_increasingProjSeq_pisierStep`.

## Formalization Notes

- Remark 3.8 (`main.tex:557-559`, `arXiv:2208.08633v1`): states $p \in B(X_i, S_i)$ in place of
  $p \in B(B_i, S_i)$ and omits $\alpha_m p \neq 0$ as well as off-diagonal disjointness
  $\alpha_m p \neq \alpha_k$ for $m \neq k$ (or idempotence of $p|_{S_i}$). See
  `Papers/arxiv_2208_08633/GeneralBProjCounterexample.lean` for a compiling counterexample and
  `isIncreasingProjSeq_pisierGeneralBProj` /
  `isIncreasingProjSeq_pisierGeneralBProj_of_idempotent` above for sharp repairs.
-/

public section

open Filter Function MeasureTheory NormedSpace Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2208_08633

universe u

/-! ### Part 1: Quotient Isometry and Finite-Dimensional Case on $\tilde{E}$ -/

section IndicatorProjectionsAndLifting

private theorem injective_of_lt_ne {α : Type*} (f : ℕ → α)
    (hlt : ∀ {k l : ℕ}, k < l → f k ≠ f l) : Function.Injective f := fun k l heq ↦
  (lt_trichotomy k l).elim (fun h ↦ (hlt h heq).elim)
    (fun h ↦ h.elim (fun h' ↦ h') (fun h ↦ (hlt h heq.symm).elim))

private theorem lp_finset_sum_apply {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    {α : Type*} (S : Finset α) (f : α → lp G 1) (i : ι) :
    (∑ a ∈ S, f a) i = ∑ a ∈ S, f a i :=
  map_sum (lp.evalCLM ℂ G 1 i) f S

private noncomputable def lpIndicatorCLM {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)] (S : Set ι) :
    lp G 1 →L[ℂ] lp G 1 := by
  classical
  refine LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun i ↦ if i ∈ S then x i else 0,
        x.2.mono' fun i ↦ by split_ifs <;> simp⟩
      map_add' := fun x y ↦ by
        ext i
        change (if i ∈ S then (x + y) i else 0) =
          (if i ∈ S then x i else 0) + (if i ∈ S then y i else 0)
        rw [lp.coeFn_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext i
        change (if i ∈ S then (c • x) i else 0) = c • (if i ∈ S then x i else 0)
        rw [lp.coeFn_smul, Pi.smul_apply]
        split_ifs <;> simp }
    1 (fun x ↦ by
      rw [one_mul, lp_one_norm_eq_tsum, lp_one_norm_eq_tsum]
      have hle : ∀ i : ι,
          ‖(⟨fun j ↦ if j ∈ S then x j else 0,
            x.2.mono' fun j ↦ by split_ifs <;> simp⟩ : lp G 1) i‖ ≤ ‖x i‖ := fun i ↦ by
        change ‖if i ∈ S then x i else 0‖ ≤ ‖x i‖
        split_ifs <;> simp
      exact Summable.tsum_le_tsum hle
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle (lp_one_summable_norm x))
        (lp_one_summable_norm x))

private theorem lpIndicatorCLM_apply_mem {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    {S : Set ι} (x : lp G 1) {i : ι} (hi : i ∈ S) :
    lpIndicatorCLM S x i = x i := by
  classical
  change (if i ∈ S then x i else 0) = x i
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hi)

private theorem lpIndicatorCLM_apply_notMem {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    {S : Set ι} (x : lp G 1) {i : ι} (hi : i ∉ S) :
    lpIndicatorCLM S x i = 0 := by
  classical
  change (if i ∈ S then x i else 0) = 0
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hi h)

private theorem norm_lpIndicatorCLM_le {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)] (S : Set ι) :
    ‖lpIndicatorCLM (G := G) S‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private theorem lpIndicatorCLM_comp {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)] (S₁ S₂ : Set ι) :
    (lpIndicatorCLM (G := G) S₁).comp (lpIndicatorCLM S₂) = lpIndicatorCLM (S₁ ∩ S₂) := by
  ext x i
  rw [ContinuousLinearMap.comp_apply]
  by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂
  · rw [lpIndicatorCLM_apply_mem _ h1, lpIndicatorCLM_apply_mem _ h2,
      lpIndicatorCLM_apply_mem (S := S₁ ∩ S₂) _ ⟨h1, h2⟩]
  · rw [lpIndicatorCLM_apply_mem _ h1, lpIndicatorCLM_apply_notMem _ h2,
      lpIndicatorCLM_apply_notMem (S := S₁ ∩ S₂) _ fun h ↦ h2 h.2]
  all_goals rw [lpIndicatorCLM_apply_notMem _ h1,
    lpIndicatorCLM_apply_notMem (S := S₁ ∩ S₂) _ fun h ↦ h1 h.1]

private theorem exists_increasingProjSeq_lp_one {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    (γ : ℕ → ι) (hγ : Function.Injective γ) (hnt : ∀ n, Nontrivial (G (γ n))) :
    ∃ R : ℕ → lp G 1 →L[ℂ] lp G 1,
      ContinuousLinearMap.IsIncreasingProjSeq R ∧ ∀ n, ‖R n‖ ≤ 1 := by
  let R : ℕ → lp G 1 →L[ℂ] lp G 1 := fun n ↦ lpIndicatorCLM (γ '' Set.Iic n)
  have hcomp : ∀ k l : ℕ, (R k).comp (R l) = R (min k l) := fun k l ↦ by
    dsimp only [R]; rw [lpIndicatorCLM_comp, ← Set.image_inter hγ, Set.Iic_inter_Iic]
  have hidem : ∀ k : ℕ, IsIdempotentElem (R k) := fun k ↦ by
    change (R k).comp (R k) = R k; rw [hcomp, min_self]
  have hinj : Function.Injective R := injective_of_lt_ne R fun {k l} hkl heq ↦ by
    obtain ⟨v, hv⟩ := exists_ne (0 : G (γ l))
    let z : lp G 1 := lp.singleLI (𝕜 := ℂ) (γ l) v
    have hval := congrArg (fun T : lp G 1 →L[ℂ] lp G 1 ↦ T z (γ l)) heq
    have hnotMem : γ l ∉ γ '' Set.Iic k := by
      rintro ⟨m, hm, hml⟩; have h1 : m = l := hγ hml; have h2 : m ≤ k := hm; omega
    have hMem : γ l ∈ γ '' Set.Iic l := ⟨l, Set.mem_Iic.mpr le_rfl, rfl⟩
    simp only [R, lpIndicatorCLM_apply_notMem z hnotMem,
      lpIndicatorCLM_apply_mem z hMem, z, lp.singleLI_apply_self] at hval
    exact hv hval.symm
  exact ⟨R, ContinuousLinearMap.isIncreasingProjSeq_iff.mpr ⟨hidem, hcomp, hinj⟩,
    fun _ ↦ norm_lpIndicatorCLM_le _⟩

private theorem isIncreasingProjSeq_conj_equiv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : X ≃L[ℂ] Y) {R : ℕ → Y →L[ℂ] Y}
    (hR : ContinuousLinearMap.IsIncreasingProjSeq R)
    (hbdd : BddAbove (Set.range fun n ↦ ‖R n‖)) :
    let P : ℕ → X →L[ℂ] X := fun n ↦
      e.symm.toContinuousLinearMap.comp ((R n).comp e.toContinuousLinearMap)
    ContinuousLinearMap.IsIncreasingProjSeq P ∧ BddAbove (Set.range fun n ↦ ‖P n‖) := by
  intro P
  have hcomp : ∀ k l : ℕ, (P k).comp (P l) = P (min k l) := fun k l ↦ by
    ext x
    simp only [P, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      e.apply_symm_apply]
    have hkl := congrArg (fun T : Y →L[ℂ] Y ↦ T (e x)) (hR.comp_eq_min k l)
    simpa using congrArg e.symm hkl
  have hidem : ∀ k : ℕ, IsIdempotentElem (P k) := fun k ↦ by
    change (P k).comp (P k) = P k
    rw [hcomp, min_self]
  have hinj : Function.Injective P := fun k l heq ↦ by
    apply hR.injective
    ext y
    have hval := congrArg (fun T : X →L[ℂ] X ↦ e (T (e.symm y))) heq
    simpa [P] using hval
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨ContinuousLinearMap.isIncreasingProjSeq_iff.mpr ⟨hidem, hcomp, hinj⟩,
    ⟨‖e.symm.toContinuousLinearMap‖ * (max C 0 * ‖e.toContinuousLinearMap‖), ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  have hRn : ‖R n‖ ≤ max C 0 := (hC ⟨n, rfl⟩).trans (le_max_left C 0)
  calc
    ‖P n‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖(R n).comp e.toContinuousLinearMap‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * (‖R n‖ * ‖e.toContinuousLinearMap‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * (max C 0 * ‖e.toContinuousLinearMap‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hRn (norm_nonneg _)) (norm_nonneg _)

private theorem isIncreasingProjSeq_lift_rightInverse {Z Q : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (q : Z →L[ℂ] Q) (σ : Q →L[ℂ] Z) (hqσ : q.comp σ = ContinuousLinearMap.id ℂ Q)
    {R : ℕ → Q →L[ℂ] Q} (hR : ContinuousLinearMap.IsIncreasingProjSeq R)
    (hbdd : BddAbove (Set.range fun n ↦ ‖R n‖)) :
    let P : ℕ → Z →L[ℂ] Z := fun n ↦ σ.comp ((R n).comp q)
    ContinuousLinearMap.IsIncreasingProjSeq P ∧ BddAbove (Set.range fun n ↦ ‖P n‖) := by
  intro P
  have hqσ_apply : ∀ y : Q, q (σ y) = y := fun y ↦ congrArg (fun T : Q →L[ℂ] Q ↦ T y) hqσ
  have hcomp : ∀ k l : ℕ, (P k).comp (P l) = P (min k l) := fun k l ↦ by
    ext z
    simp only [P, ContinuousLinearMap.comp_apply, hqσ_apply]
    have hkl := congrArg (fun T : Q →L[ℂ] Q ↦ T (q z)) (hR.comp_eq_min k l)
    simpa using congrArg σ hkl
  have hidem : ∀ k : ℕ, IsIdempotentElem (P k) := fun k ↦ by
    change (P k).comp (P k) = P k; rw [hcomp, min_self]
  have hinj : Function.Injective P := fun k l heq ↦ by
    apply hR.injective; ext y
    have hval := congrArg (fun T : Z →L[ℂ] Z ↦ q (T (σ y))) heq
    simpa [P, hqσ_apply] using hval
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨ContinuousLinearMap.isIncreasingProjSeq_iff.mpr ⟨hidem, hcomp, hinj⟩,
    ⟨‖σ‖ * (max C 0 * ‖q‖), ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  have hRn : ‖R n‖ ≤ max C 0 := (hC ⟨n, rfl⟩).trans (le_max_left C 0)
  calc
    ‖P n‖ ≤ ‖σ‖ * ‖(R n).comp q‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖σ‖ * (‖R n‖ * ‖q‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖σ‖ * (max C 0 * ‖q‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hRn (norm_nonneg _)) (norm_nonneg _)

end IndicatorProjectionsAndLifting

section BlockOneEquiv

/-- Canonical linear isometric equivalence identifying block `1` ambient space with
$B_2 = L^1(\mathbb{T})$. -/
noncomputable def pisierBlockB1Equiv : pisierBlockB 1 ≃ₗᵢ[ℂ] pisierB2 where
  toLinearEquiv := LinearEquiv.refl ℂ pisierB2
  norm_map' _ := rfl

/-- Canonical linear isometric equivalence identifying block `1` subspace with
$S_2 = H^1(\mathbb{T})$. -/
noncomputable def pisierBlockS1Equiv : pisierBlockS 1 ≃ₗᵢ[ℂ] pisierS2 where
  toLinearEquiv := LinearEquiv.refl ℂ pisierS2
  norm_map' _ := rfl

@[simp, grind =]
theorem coe_pisierBlockS1Equiv (s : pisierBlockS 1) :
    (pisierBlockS1Equiv s : pisierB2) = pisierBlockB1Equiv (s : pisierBlockB 1) := by rfl

@[simp, grind =]
theorem pisierBlockB1Equiv_coe_symm (s : pisierS2) :
    pisierBlockB1Equiv ((pisierBlockS1Equiv.symm s : pisierBlockS 1) : pisierBlockB 1) =
      (s : pisierB2) := by rfl

private theorem pisierBlockB1Equiv_symm_negOneMode_notMem :
    pisierBlockB1Equiv.symm negOneMode ∉ pisierBlockS 1 :=
  negOneMode_notMem_pisierS2

end BlockOneEquiv

section FiniteDimensionalStep

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem sigma_mk_inj_right {i : Fin 3} {x y : PisierBlockIndex i E}
    (h : (⟨i, x⟩ : PisierIndex E) = ⟨i, y⟩) : x = y :=
  eq_of_heq (Sigma.mk.inj_iff.mp h).2

private noncomputable def quotientEquivOfEqₗᵢ {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {M₁ M₂ : Submodule ℂ X} (h : M₁ = M₂) :
    (X ⧸ M₁) ≃ₗᵢ[ℂ] (X ⧸ M₂) where
  toLinearEquiv := Submodule.quotEquivOfEq M₁ M₂ h
  norm_map' q := by
    subst h
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective M₁ q
    rfl

/-- Canonical linear isometric equivalence identifying $\tilde{E} / j_E(E)$ with the
$\ell^1$-direct sum $\ell^1(B_\alpha / S_\alpha)_{\alpha \in A(E)}$. -/
noncomputable def pisierStepQuotientEquiv [CompleteSpace E] :
    (PisierStep E ⧸ LinearMap.range (pisierEmbed E).toLinearMap) ≃ₗᵢ[ℂ]
      lp (fun α : PisierIndex E ↦ pisierFiberB E α ⧸ pisierFiberS E α) 1 :=
  let hM : LinearMap.range (pisierEmbed E).toLinearMap =
      LinearMap.range (kisljakovEmbed (pisierSSubmodule E) (pisierOp E)
        (norm_pisierOp_le_one E)).toLinearMap := by rw [pisierEmbed_def]
  ((quotientEquivOfEqₗᵢ hM).trans
    (kisljakovQuotientEquiv (pisierSSubmodule E) (pisierOp E)
      (norm_pisierOp_le_one E)).symm).trans
    (lpOneQuotientEquiv (pisierFiberS E))

theorem pisierStepQuotientEquiv_apply_mk_quot [CompleteSpace E]
    (b : PisierBSpace E) (v : E) :
    pisierStepQuotientEquiv E (Submodule.Quotient.mk (pisierQuot E (WithLp.toLp 1 (b, v)))) =
      lpOneQuotientEquiv (pisierFiberS E) (Submodule.Quotient.mk b) := by
  dsimp only [pisierStepQuotientEquiv, quotientEquivOfEqₗᵢ]
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_mk,
    Submodule.quotEquivOfEq_mk]
  rw [pisierQuot_def, kisljakovQuotientEquiv_symm_apply_mk_quot]

@[simp, grind =]
theorem pisierStepQuotientEquiv_apply_mk_ext [CompleteSpace E] (b : PisierBSpace E) :
    pisierStepQuotientEquiv E (Submodule.Quotient.mk (pisierExt E b)) =
      lpOneQuotientEquiv (pisierFiberS E) (Submodule.Quotient.mk b) := by
  rw [pisierExt_apply, pisierStepQuotientEquiv_apply_mk_quot]

private noncomputable def pisierFourierModeIndex {e₀ : E} (he₀ : e₀ ≠ 0) (m : ℕ) :
    PisierBlockIndex 1 E :=
  let φ : StrongDual ℂ (pisierBlockS 1) :=
    ((circleFourierCLM (m : ℤ)).comp pisierS2.subtypeL).comp
      pisierBlockS1Equiv.toLinearIsometry.toContinuousLinearMap
  let T : pisierBlockS 1 →L[ℂ] E := φ.smulRight e₀
  have hT_apply : ∀ k : ℕ,
      T (pisierBlockS1Equiv.symm (fourierModeInS2 k)) = if m = k then e₀ else 0 := fun k ↦ by
    simp only [T, φ, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.apply_symm_apply, Submodule.subtypeL_apply,
      circleFourierCLM_fourierModeInS2]
    by_cases hmk : m = k <;> simp [hmk]
  have hne : T ≠ 0 := by
    intro h0
    have hval := congrArg
      (fun L : pisierBlockS 1 →L[ℂ] E ↦ L (pisierBlockS1Equiv.symm (fourierModeInS2 m))) h0
    rw [hT_apply m, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), zero_apply] at hval
    exact he₀ hval
  have hfd : FiniteDimensional ℂ (LinearMap.range (T : pisierBlockS 1 →ₗ[ℂ] E)) := by
    have hle : LinearMap.range (T : pisierBlockS 1 →ₗ[ℂ] E) ≤ Submodule.span ℂ {e₀} := by
      rintro _ ⟨s, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨φ s, rfl⟩
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  ⟨T, hne, hfd⟩

private theorem pisierFourierModeIndex_apply {e₀ : E} (he₀ : e₀ ≠ 0) (m k : ℕ) :
    (pisierFourierModeIndex E he₀ m).1 (pisierBlockS1Equiv.symm (fourierModeInS2 k)) =
      if m = k then e₀ else 0 := by
  change circleFourierCLM (m : ℤ)
      (pisierS2.subtypeL (pisierBlockS1Equiv (pisierBlockS1Equiv.symm (fourierModeInS2 k)))) •
      e₀ =
    if m = k then e₀ else 0
  rw [LinearIsometryEquiv.apply_symm_apply, Submodule.subtypeL_apply,
    circleFourierCLM_fourierModeInS2]
  by_cases hmk : m = k <;> simp [hmk]

private theorem injective_pisierFourierModeIndex {e₀ : E} (he₀ : e₀ ≠ 0) :
    Function.Injective (pisierFourierModeIndex E he₀) := by
  intro m k heq
  have hop : (pisierFourierModeIndex E he₀ m).1 = (pisierFourierModeIndex E he₀ k).1 :=
    congrArg Subtype.val heq
  have hval := congrArg
    (fun L : pisierBlockS 1 →L[ℂ] E ↦ L (pisierBlockS1Equiv.symm (fourierModeInS2 m))) hop
  rw [pisierFourierModeIndex_apply, pisierFourierModeIndex_apply,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)] at hval
  by_contra hmk
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hmk h.symm)] at hval
  exact he₀ hval

/-- If $E$ is a nontrivial finite-dimensional Banach space, then Pisier's one-step extension
$\tilde{E}$ admits a uniformly bounded increasing sequence of continuous linear projections. -/
theorem exists_increasingProjSeq_pisierStep_of_finiteDimensional
    [CompleteSpace E] [FiniteDimensional ℂ E] [Nontrivial E] :
    ∃ P : ℕ → PisierStep E →L[ℂ] PisierStep E,
      ContinuousLinearMap.IsIncreasingProjSeq P ∧ BddAbove (Set.range fun k ↦ ‖P k‖) := by
  let M : Submodule ℂ (PisierStep E) := LinearMap.range (pisierEmbed E).toLinearMap
  have hM_compl : M.ClosedComplemented := Submodule.ClosedComplemented.of_finiteDimensional M
  obtain ⟨K, hMK⟩ := hM_compl.exists_isTopCompl
  let q : PisierStep E →L[ℂ] (PisierStep E ⧸ M) := M.mkQL
  let σ : (PisierStep E ⧸ M) →L[ℂ] PisierStep E :=
    K.subtypeL.comp (M.quotientEquivOfIsTopCompl K hMK).toContinuousLinearMap
  have hqσ : q.comp σ = ContinuousLinearMap.id ℂ (PisierStep E ⧸ M) := by
    ext x
    change M.mkQ (K.subtypeL (M.quotientEquivOfIsTopCompl K hMK x)) = x
    rw [Submodule.subtypeL_apply, ← Submodule.quotientEquivOfIsTopCompl_symm_apply hMK]
    exact (M.quotientEquivOfIsTopCompl K hMK).symm_apply_apply x
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  let γ : ℕ → PisierIndex E := fun n ↦ ⟨1, pisierFourierModeIndex E he₀ n⟩
  have hγ : Function.Injective γ := fun _ _ heq ↦
    injective_pisierFourierModeIndex E he₀ (sigma_mk_inj_right E heq)
  have hnt : ∀ n : ℕ, Nontrivial (pisierFiberB E (γ n) ⧸ pisierFiberS E (γ n)) := fun _ ↦
    ⟨⟨pisierS2.mkQ negOneMode, 0, mkQ_negOneMode_ne_zero⟩⟩
  obtain ⟨R₀, hR₀_inc, hR₀_norm⟩ :=
    exists_increasingProjSeq_lp_one
      (G := fun α : PisierIndex E ↦ pisierFiberB E α ⧸ pisierFiberS E α) γ hγ hnt
  have hR₀_bdd : BddAbove (Set.range fun n ↦ ‖R₀ n‖) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact hR₀_norm n⟩
  obtain ⟨hR₁_inc, hR₁_bdd⟩ :=
    isIncreasingProjSeq_conj_equiv (pisierStepQuotientEquiv E).toContinuousLinearEquiv
      hR₀_inc hR₀_bdd
  obtain ⟨hP_inc, hP_bdd⟩ := isIncreasingProjSeq_lift_rightInverse q σ hqσ hR₁_inc hR₁_bdd
  exact ⟨_, hP_inc, hP_bdd⟩

end FiniteDimensionalStep

/-! ### Part 2: General Coupled-Coordinate Projections on $B(E)$ -/

section GeneralBProjections

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Composition $\alpha \circ p|_{S_i} \in F(S_i, E)$ of a nonzero finite-rank operator
$\alpha \in F(S_i, E)$ with $p \in \mathcal{B}(B_i, S_i)$ whenever the composite is nonzero. -/
noncomputable def pisierComposedBlockIndex (i : Fin 3)
    (p : pisierBlockB i →L[ℂ] pisierBlockS i) (α : PisierBlockIndex i E)
    (hne : α.1.comp (p.comp (pisierBlockS i).subtypeL) ≠ 0) :
    PisierBlockIndex i E :=
  ⟨α.1.comp (p.comp (pisierBlockS i).subtypeL), hne, by
    have hle :
        LinearMap.range ((α.1.comp (p.comp (pisierBlockS i).subtypeL)) : pisierBlockS i →ₗ[ℂ] E) ≤
          LinearMap.range (α.1 : pisierBlockS i →ₗ[ℂ] E) := by
      rintro _ ⟨s, rfl⟩
      exact ⟨p (s : pisierBlockB i), rfl⟩
    have _ : FiniteDimensional ℂ (LinearMap.range (α.1 : pisierBlockS i →ₗ[ℂ] E)) := α.2.2
    exact Module.Finite.of_injective
      (Submodule.inclusion hle) (Submodule.inclusion_injective hle)⟩

@[simp, grind =]
theorem pisierComposedBlockIndex_val (i : Fin 3)
    (p : pisierBlockB i →L[ℂ] pisierBlockS i) (α : PisierBlockIndex i E)
    (hne : α.1.comp (p.comp (pisierBlockS i).subtypeL) ≠ 0) :
    (pisierComposedBlockIndex i p α hne).1 =
      α.1.comp (p.comp (pisierBlockS i).subtypeL) := by rfl

private noncomputable def pisierGeneralBTerm (i : Fin 3)
    (p : pisierBlockB i →L[ℂ] pisierBlockS i) (α : PisierBlockIndex i E)
    (hne : α.1.comp (p.comp (pisierBlockS i).subtypeL) ≠ 0) :
    PisierBSpace E →L[ℂ] PisierBSpace E :=
  let β' : PisierIndex E := ⟨i, pisierComposedBlockIndex i p α hne⟩
  let β : PisierIndex E := ⟨i, α⟩
  let evalβ' : PisierBSpace E →L[ℂ] pisierBlockB i :=
    lp.evalCLM (𝕜 := ℂ) (E := pisierFiberB E) (p := 1) β'
  let singleβ' : pisierBlockB i →L[ℂ] PisierBSpace E :=
    (lp.singleLI (𝕜 := ℂ) (E := pisierFiberB E) β').toContinuousLinearMap
  let singleβ : pisierBlockB i →L[ℂ] PisierBSpace E :=
    (lp.singleLI (𝕜 := ℂ) (E := pisierFiberB E) β).toContinuousLinearMap
  singleβ'.comp evalβ' -
    (‖α.1‖ : ℂ) • (singleβ.comp (((pisierBlockS i).subtypeL.comp p).comp evalβ'))

private theorem pisierGeneralBTerm_apply (i : Fin 3)
    (p : pisierBlockB i →L[ℂ] pisierBlockS i) (α : PisierBlockIndex i E)
    (hne : α.1.comp (p.comp (pisierBlockS i).subtypeL) ≠ 0) (x : PisierBSpace E) :
    pisierGeneralBTerm i p α hne x =
      lp.singleLI (𝕜 := ℂ) (E := pisierFiberB E) ⟨i, pisierComposedBlockIndex i p α hne⟩
        (x ⟨i, pisierComposedBlockIndex i p α hne⟩) -
      (‖α.1‖ : ℂ) • lp.singleLI (𝕜 := ℂ) (E := pisierFiberB E) ⟨i, α⟩
        ((pisierBlockS i).subtypeL (p (x ⟨i, pisierComposedBlockIndex i p α hne⟩))) := by
  rfl

private theorem norm_pisierGeneralBTerm_apply_le (i : Fin 3)
    (p : pisierBlockB i →L[ℂ] pisierBlockS i) (α : PisierBlockIndex i E)
    (hne : α.1.comp (p.comp (pisierBlockS i).subtypeL) ≠ 0) (x : PisierBSpace E) :
    ‖pisierGeneralBTerm i p α hne x‖ ≤
      (1 + ‖α.1‖ * ‖p‖) * ‖x ⟨i, pisierComposedBlockIndex i p α hne⟩‖ := by
  let β' : PisierIndex E := ⟨i, pisierComposedBlockIndex i p α hne⟩
  let β : PisierIndex E := ⟨i, α⟩
  let y₁ : PisierBSpace E := lp.singleLI (𝕜 := ℂ) (E := pisierFiberB E) β' (x β')
  let y₂ : PisierBSpace E := lp.singleLI (𝕜 := ℂ) (E := pisierFiberB E) β
    ((pisierBlockS i).subtypeL (p (x β')))
  have hy₁ : ‖y₁‖ = ‖x β'‖ := LinearIsometry.norm_map _ _
  have hy₂ : ‖(‖α.1‖ : ℂ) • y₂‖ = ‖α.1‖ * ‖p (x β')‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    have h1 : ‖y₂‖ = ‖(pisierBlockS i).subtypeL (p (x β'))‖ := LinearIsometry.norm_map _ _
    rw [h1, Submodule.subtypeL_apply, Submodule.norm_coe]
  have hsub : pisierGeneralBTerm i p α hne x = y₁ - (‖α.1‖ : ℂ) • y₂ := rfl
  rw [hsub]
  calc
    ‖y₁ - (‖α.1‖ : ℂ) • y₂‖ ≤ ‖y₁‖ + ‖(‖α.1‖ : ℂ) • y₂‖ := norm_sub_le _ _
    _ = ‖x β'‖ + ‖α.1‖ * ‖p (x β')‖ := by rw [hy₁, hy₂]
    _ ≤ ‖x β'‖ + ‖α.1‖ * (‖p‖ * ‖x β'‖) :=
        add_le_add_right
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm p (x β')) (norm_nonneg _)) _
    _ = (1 + ‖α.1‖ * ‖p‖) * ‖x β'‖ := by ring

/-- Coupled-coordinate operator $Q_n \in \mathcal{B}(B(E))$ associated to
$p \in \mathcal{B}(B_i, S_i)$ and a sequence $\alpha : \mathbb{N} \to F(S_i, E)$ with nonzero
composites $\alpha_m p$. -/
noncomputable def pisierGeneralBProj (i : Fin 3)
    (p : pisierBlockB i →L[ℂ] pisierBlockS i) (α : ℕ → PisierBlockIndex i E)
    (hne : ∀ m, (α m).1.comp (p.comp (pisierBlockS i).subtypeL) ≠ 0) (n : ℕ) :
    PisierBSpace E →L[ℂ] PisierBSpace E :=
  ∑ m ∈ Finset.range (n + 1), pisierGeneralBTerm i p (α m) (hne m)

theorem pisierGeneralBProj_def (i : Fin 3)
    (p : pisierBlockB i →L[ℂ] pisierBlockS i) (α : ℕ → PisierBlockIndex i E)
    (hne : ∀ m, (α m).1.comp (p.comp (pisierBlockS i).subtypeL) ≠ 0) (n : ℕ) :
    pisierGeneralBProj i p α hne n =
      ∑ m ∈ Finset.range (n + 1),
        (lp.singleLI (𝕜 := ℂ) (E := pisierFiberB E)
            ⟨i, pisierComposedBlockIndex i p (α m) (hne m)⟩).toContinuousLinearMap.comp
          (lp.evalCLM (𝕜 := ℂ) (E := pisierFiberB E) (p := 1)
            ⟨i, pisierComposedBlockIndex i p (α m) (hne m)⟩) -
        ∑ m ∈ Finset.range (n + 1),
          (‖(α m).1‖ : ℂ) •
            ((lp.singleLI (𝕜 := ℂ) (E := pisierFiberB E) ⟨i, α m⟩).toContinuousLinearMap.comp
              (((pisierBlockS i).subtypeL.comp p).comp
                (lp.evalCLM (𝕜 := ℂ) (E := pisierFiberB E) (p := 1)
                  ⟨i, pisierComposedBlockIndex i p (α m) (hne m)⟩))) := by
  simp_rw [pisierGeneralBProj, pisierGeneralBTerm, Finset.sum_sub_distrib]

/-- Coordinatewise evaluation of `pisierGeneralBProj` at $\langle i, \alpha_m p \rangle$ for
$m \le n$. -/
@[simp]
theorem pisierGeneralBProj_apply_composed_le (i : Fin 3)
    (p : pisierBlockB i →L[ℂ] pisierBlockS i) (α : ℕ → PisierBlockIndex i E)
    (hne : ∀ m, (α m).1.comp (p.comp (pisierBlockS i).subtypeL) ≠ 0)
    (hinj_p : Function.Injective fun m ↦ pisierComposedBlockIndex i p (α m) (hne m))
    (hdisj : ∀ m k, pisierComposedBlockIndex i p (α m) (hne m) ≠ α k)
    {n m : ℕ} (hmn : m ≤ n) (x : PisierBSpace E) :
    pisierGeneralBProj i p α hne n x ⟨i, pisierComposedBlockIndex i p (α m) (hne m)⟩ =
      x ⟨i, pisierComposedBlockIndex i p (α m) (hne m)⟩ := by
  rw [pisierGeneralBProj, sum_apply, lp_finset_sum_apply]
  rw [Finset.sum_eq_single m]
  · rw [pisierGeneralBTerm_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
      lp.singleLI_apply_self, lp.singleLI_apply_ne]
    · simp
    · intro heq
      exact hdisj m m (sigma_mk_inj_right E heq)
  · intro k _ hkm
    rw [pisierGeneralBTerm_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
      lp.singleLI_apply_ne, lp.singleLI_apply_ne]
    · simp
    · intro heq
      exact hdisj m k (sigma_mk_inj_right E heq)
    · intro heq
      exact hkm.symm (hinj_p (sigma_mk_inj_right E heq))
  · intro hm
    exact False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)))

/-- Coordinatewise evaluation of `pisierGeneralBProj` at $\langle i, \alpha_m \rangle$ for
$m \le n$. -/
@[simp]
theorem pisierGeneralBProj_apply_alpha_le (i : Fin 3)
    (p : pisierBlockB i →L[ℂ] pisierBlockS i) (α : ℕ → PisierBlockIndex i E)
    (hne : ∀ m, (α m).1.comp (p.comp (pisierBlockS i).subtypeL) ≠ 0)
    (hinj : Function.Injective α)
    (hdisj : ∀ m k, pisierComposedBlockIndex i p (α m) (hne m) ≠ α k)
    {n m : ℕ} (hmn : m ≤ n) (x : PisierBSpace E) :
    pisierGeneralBProj i p α hne n x ⟨i, α m⟩ =
      -((‖(α m).1‖ : ℂ) • (pisierBlockS i).subtypeL
        (p (x ⟨i, pisierComposedBlockIndex i p (α m) (hne m)⟩))) := by
  rw [pisierGeneralBProj, sum_apply, lp_finset_sum_apply]
  rw [Finset.sum_eq_single m]
  · rw [pisierGeneralBTerm_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
      lp.singleLI_apply_ne, lp.singleLI_apply_self, zero_sub]
    intro heq
    exact hdisj m m (sigma_mk_inj_right E heq.symm)
  · intro k _ hkm
    rw [pisierGeneralBTerm_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
      lp.singleLI_apply_ne, lp.singleLI_apply_ne]
    · simp
    · intro heq
      exact hkm.symm (hinj (sigma_mk_inj_right E heq))
    · intro heq
      exact hdisj k m (sigma_mk_inj_right E heq.symm)
  · intro hm
    exact False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)))

/-- Coordinatewise vanishing of `pisierGeneralBProj` outside
$\{\langle i, \alpha_m p \rangle : m \le n\} \cup \{\langle i, \alpha_m \rangle : m \le n\}$. -/
theorem pisierGeneralBProj_apply_other (i : Fin 3)
    (p : pisierBlockB i →L[ℂ] pisierBlockS i) (α : ℕ → PisierBlockIndex i E)
    (hne : ∀ m, (α m).1.comp (p.comp (pisierBlockS i).subtypeL) ≠ 0)
    {n : ℕ} {β : PisierIndex E}
    (hnot_p : ∀ m ≤ n, β ≠ ⟨i, pisierComposedBlockIndex i p (α m) (hne m)⟩)
    (hnot_a : ∀ m ≤ n, β ≠ ⟨i, α m⟩) (x : PisierBSpace E) :
    pisierGeneralBProj i p α hne n x β = 0 := by
  rw [pisierGeneralBProj, sum_apply, lp_finset_sum_apply]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [pisierGeneralBTerm_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
    lp.singleLI_apply_ne _ _ (hnot_p m hmn), lp.singleLI_apply_ne _ _ (hnot_a m hmn)]
  simp

private theorem pisierGeneralBTerm_comp_apply (i : Fin 3)
    (p : pisierBlockB i →L[ℂ] pisierBlockS i) (α : ℕ → PisierBlockIndex i E)
    (hne : ∀ m, (α m).1.comp (p.comp (pisierBlockS i).subtypeL) ≠ 0)
    (hinj_p : Function.Injective fun m ↦ pisierComposedBlockIndex i p (α m) (hne m))
    (hdisj : ∀ m k, pisierComposedBlockIndex i p (α m) (hne m) ≠ α k)
    (m l : ℕ) (x : PisierBSpace E) :
    pisierGeneralBTerm i p (α m) (hne m) (pisierGeneralBTerm i p (α l) (hne l) x) =
      if m = l then pisierGeneralBTerm i p (α m) (hne m) x else 0 := by
  let β'_m : PisierIndex E := ⟨i, pisierComposedBlockIndex i p (α m) (hne m)⟩
  let β_m : PisierIndex E := ⟨i, α m⟩
  let F : pisierBlockB i → PisierBSpace E := fun v ↦
    lp.singleLI (𝕜 := ℂ) (E := pisierFiberB E) β'_m v -
      (‖(α m).1‖ : ℂ) • lp.singleLI (𝕜 := ℂ) (E := pisierFiberB E) β_m
        ((pisierBlockS i).subtypeL (p v))
  let y := pisierGeneralBTerm i p (α l) (hne l) x
  have hy : y β'_m = if m = l then x β'_m else 0 := by
    dsimp only [y]
    rw [pisierGeneralBTerm_apply, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply]
    have hne_a : β'_m ≠ ⟨i, α l⟩ := fun heq ↦ hdisj m l (sigma_mk_inj_right E heq)
    rw [lp.singleLI_apply_ne _ _ hne_a, smul_zero, sub_zero]
    by_cases hml : m = l
    · subst hml
      simp [β'_m]
    · have hne_p : β'_m ≠ ⟨i, pisierComposedBlockIndex i p (α l) (hne l)⟩ := fun heq ↦
        hml (hinj_p (sigma_mk_inj_right E heq))
      simp [hml, lp.singleLI_apply_ne _ _ hne_p]
  change F (y β'_m) = if m = l then F (x β'_m) else 0
  by_cases hml : m = l
  · subst hml
    simp only [↓reduceIte] at hy ⊢
    exact congrArg F hy
  · simp only [hml, ↓reduceIte] at hy ⊢
    refine (congrArg F hy).trans ?_
    dsimp only [F]
    simp only [map_zero, smul_zero, sub_self]

/-- Operator norm bound $\|Q_n\| \le 1 + M \|p\|$ whenever $\|\alpha_m\| \le M$ for all
$m \le n$. -/
theorem norm_pisierGeneralBProj_le (i : Fin 3)
    (p : pisierBlockB i →L[ℂ] pisierBlockS i) (α : ℕ → PisierBlockIndex i E)
    (hne : ∀ m, (α m).1.comp (p.comp (pisierBlockS i).subtypeL) ≠ 0)
    (hinj_p : Function.Injective fun m ↦ pisierComposedBlockIndex i p (α m) (hne m))
    {M : ℝ} (hM_nn : 0 ≤ M) {n : ℕ} (hM : ∀ m ≤ n, ‖(α m).1‖ ≤ M) :
    ‖pisierGeneralBProj i p α hne n‖ ≤ 1 + M * ‖p‖ := by
  classical
  have hconst_nn : 0 ≤ 1 + M * ‖p‖ := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hconst_nn fun x ↦ ?_
  let β' : ℕ → PisierIndex E := fun m ↦ ⟨i, pisierComposedBlockIndex i p (α m) (hne m)⟩
  have hinj_β' : Function.Injective β' := fun m k heq ↦
    hinj_p (sigma_mk_inj_right E heq)
  rw [pisierGeneralBProj, sum_apply]
  calc
    ‖∑ m ∈ Finset.range (n + 1), pisierGeneralBTerm i p (α m) (hne m) x‖
      ≤ ∑ m ∈ Finset.range (n + 1), ‖pisierGeneralBTerm i p (α m) (hne m) x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range (n + 1), (1 + M * ‖p‖) * ‖x (β' m)‖ := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        exact (norm_pisierGeneralBTerm_apply_le i p (α m) (hne m) x).trans
          (mul_le_mul_of_nonneg_right
            (add_le_add_right
              (mul_le_mul_of_nonneg_right (hM m hmn) (norm_nonneg p)) 1)
            (norm_nonneg _))
    _ = (1 + M * ‖p‖) * ∑ m ∈ Finset.range (n + 1), ‖x (β' m)‖ :=
        (Finset.mul_sum _ _ _).symm
    _ = (1 + M * ‖p‖) * ∑ β ∈ (Finset.range (n + 1)).image β', ‖x β‖ := by
        rw [Finset.sum_image (f := fun β : PisierIndex E ↦ ‖x β‖) hinj_β'.injOn]
    _ ≤ (1 + M * ‖p‖) * ∑' β : PisierIndex E, ‖x β‖ :=
        mul_le_mul_of_nonneg_left
          (Summable.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _) (lp_one_summable_norm x)) hconst_nn
    _ = (1 + M * ‖p‖) * ‖x‖ := by rw [lp_one_norm_eq_tsum]

/-- General construction of a uniformly bounded increasing sequence of projections on $B(E)$ from
$p \in \mathcal{B}(B_i, S_i)$ and a norm-bounded sequence $\{\alpha_m\} \subset F(S_i, E)$ with
injective composite family $\{\alpha_m p\}$ disjoint from $\{\alpha_k\}$. -/
theorem isIncreasingProjSeq_pisierGeneralBProj (i : Fin 3)
    (p : pisierBlockB i →L[ℂ] pisierBlockS i) (α : ℕ → PisierBlockIndex i E)
    (hne : ∀ m, (α m).1.comp (p.comp (pisierBlockS i).subtypeL) ≠ 0)
    (hbdd : BddAbove (Set.range fun m ↦ ‖(α m).1‖))
    (hinj_p : Function.Injective fun m ↦ pisierComposedBlockIndex i p (α m) (hne m))
    (hdisj : ∀ m k, pisierComposedBlockIndex i p (α m) (hne m) ≠ α k) :
    ContinuousLinearMap.IsIncreasingProjSeq (pisierGeneralBProj i p α hne) ∧
      BddAbove (Set.range fun n ↦ ‖pisierGeneralBProj i p α hne n‖) := by
  let Q := pisierGeneralBProj i p α hne
  have hcomp : ∀ k l : ℕ, (Q k).comp (Q l) = Q (min k l) := fun k l ↦ by
    ext x : 1
    simp only [ContinuousLinearMap.comp_apply, Q, pisierGeneralBProj, sum_apply, map_sum]
    rw [Finset.sum_comm]
    simp_rw [pisierGeneralBTerm_comp_apply i p α hne hinj_p hdisj]
    have hinner : ∀ m ∈ Finset.range (k + 1),
        (∑ j ∈ Finset.range (l + 1),
          if m = j then pisierGeneralBTerm i p (α m) (hne m) x else 0) =
          if m ∈ Finset.range (l + 1) then pisierGeneralBTerm i p (α m) (hne m) x else 0 := by
      intro m _
      by_cases hml : m ∈ Finset.range (l + 1)
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hml), Finset.sum_eq_single m]
        · simp
        · intro j _ hjm; simp [Ne.symm hjm]
        · intro hm'; exact False.elim (hm' hml)
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hml h)]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hmj : m ≠ j := fun h ↦ hml (h ▸ hj)
        simp [hmj]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have hidem : ∀ k : ℕ, IsIdempotentElem (Q k) := fun k ↦ by
    change (Q k).comp (Q k) = Q k; rw [hcomp, min_self]
  have hinj_Q : Function.Injective Q := injective_of_lt_ne Q fun {k l} hkl heq ↦ by
    have hαl : (α l).1 ≠ 0 := (α l).2.1
    obtain ⟨s, hs⟩ : ∃ s : pisierBlockS i, (α l).1 s ≠ 0 := by
      by_contra! hall; exact hαl (ContinuousLinearMap.ext hall)
    have hs_coe : (s : pisierBlockB i) ≠ 0 := fun h0 ↦ by
      have hs0 : s = 0 := Subtype.ext h0
      rw [hs0, map_zero] at hs; exact hs rfl
    let β' : PisierIndex E := ⟨i, pisierComposedBlockIndex i p (α l) (hne l)⟩
    let z : PisierBSpace E := lp.singleLI (𝕜 := ℂ) (E := pisierFiberB E) β' (s : pisierBlockB i)
    have hval := congrArg (fun T : PisierBSpace E →L[ℂ] PisierBSpace E ↦ T z β') heq
    have hQl : Q l z β' = (s : pisierBlockB i) := by
      rw [pisierGeneralBProj_apply_composed_le i p α hne hinj_p hdisj le_rfl z,
        lp.singleLI_apply_self]
    have hQk : Q k z β' = 0 := by
      refine pisierGeneralBProj_apply_other i p α hne (fun m hm heq' ↦ ?_)
        (fun m _ heq' ↦ ?_) z
      · have hlm : l = m := hinj_p (sigma_mk_inj_right E heq'); omega
      · exact hdisj l m (sigma_mk_inj_right E heq')
    rw [hQk, hQl] at hval; exact hs_coe hval.symm
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨ContinuousLinearMap.isIncreasingProjSeq_iff.mpr ⟨hidem, hcomp, hinj_Q⟩,
    ⟨1 + max M 0 * ‖p‖, by
      rintro _ ⟨n, rfl⟩
      exact norm_pisierGeneralBProj_le i p α hne hinj_p (le_max_right M 0)
        fun m _ ↦ (hM ⟨m, rfl⟩).trans (le_max_left M 0)⟩⟩

/-- When $p|_{S_i}$ is idempotent, $\alpha_m p \neq \alpha_m$ and injectivity of
$m \mapsto \alpha_m p$ automatically imply disjointness $\alpha_m p \neq \alpha_k$, yielding an
increasing sequence of uniformly bounded projections on $B(E)$. -/
theorem isIncreasingProjSeq_pisierGeneralBProj_of_idempotent (i : Fin 3)
    (p : pisierBlockB i →L[ℂ] pisierBlockS i)
    (hidem : IsIdempotentElem (p.comp (pisierBlockS i).subtypeL))
    (α : ℕ → PisierBlockIndex i E)
    (hne : ∀ m, (α m).1.comp (p.comp (pisierBlockS i).subtypeL) ≠ 0)
    (hbdd : BddAbove (Set.range fun m ↦ ‖(α m).1‖))
    (hne_self : ∀ m, (α m).1.comp (p.comp (pisierBlockS i).subtypeL) ≠ (α m).1)
    (hinj_p : Function.Injective fun m ↦ (α m).1.comp (p.comp (pisierBlockS i).subtypeL)) :
    ContinuousLinearMap.IsIncreasingProjSeq (pisierGeneralBProj i p α hne) ∧
      BddAbove (Set.range fun n ↦ ‖pisierGeneralBProj i p α hne n‖) := by
  have hinj_idx_p : Function.Injective fun m ↦ pisierComposedBlockIndex i p (α m) (hne m) :=
    fun m k heq ↦ hinj_p (congrArg Subtype.val heq)
  have hdisj : ∀ m k, pisierComposedBlockIndex i p (α m) (hne m) ≠ α k := by
    intro m k heq
    have hop : (α m).1.comp (p.comp (pisierBlockS i).subtypeL) = (α k).1 :=
      congrArg Subtype.val heq
    have hcomp :
        ((α m).1.comp (p.comp (pisierBlockS i).subtypeL)).comp
          (p.comp (pisierBlockS i).subtypeL) =
          (α k).1.comp (p.comp (pisierBlockS i).subtypeL) :=
      congrArg (fun T : pisierBlockS i →L[ℂ] E ↦ T.comp (p.comp (pisierBlockS i).subtypeL)) hop
    have hidem_eq :
        (p.comp (pisierBlockS i).subtypeL).comp (p.comp (pisierBlockS i).subtypeL) =
          p.comp (pisierBlockS i).subtypeL := hidem
    rw [ContinuousLinearMap.comp_assoc, hidem_eq] at hcomp
    have hmk : m = k := hinj_p hcomp
    subst hmk
    exact hne_self m hop
  exact isIncreasingProjSeq_pisierGeneralBProj i p α hne hbdd hinj_idx_p hdisj

private theorem pisierGeneralBTerm_mem_pisierSSubmodule (i : Fin 3)
    (p : pisierBlockB i →L[ℂ] pisierBlockS i) (α : PisierBlockIndex i E)
    (hne : α.1.comp (p.comp (pisierBlockS i).subtypeL) ≠ 0) (s : pisierSSubmodule E) :
    pisierGeneralBTerm i p α hne (s : PisierBSpace E) ∈ pisierSSubmodule E := by
  rw [pisierGeneralBTerm_apply]
  refine Submodule.sub_mem (pisierSSubmodule E) ?_ (Submodule.smul_mem (pisierSSubmodule E) _ ?_)
  · rw [mem_lpSubmodule_iff]
    intro β
    by_cases hβ : β = ⟨i, pisierComposedBlockIndex i p α hne⟩
    · subst hβ; rw [lp.singleLI_apply_self]; exact mem_lpSubmodule_iff.mp s.2 _
    · rw [lp.singleLI_apply_ne _ _ hβ]; exact (pisierFiberS E β).zero_mem
  · rw [mem_lpSubmodule_iff]
    intro β
    by_cases hβ : β = ⟨i, α⟩
    · subst hβ; rw [lp.singleLI_apply_self]
      exact (p (s.1 ⟨i, pisierComposedBlockIndex i p α hne⟩)).2
    · rw [lp.singleLI_apply_ne _ _ hβ]; exact (pisierFiberS E β).zero_mem

/-- Invariance of $S(E)$ under `pisierGeneralBProj`. -/
theorem pisierGeneralBProj_mem_pisierSSubmodule (i : Fin 3)
    (p : pisierBlockB i →L[ℂ] pisierBlockS i) (α : ℕ → PisierBlockIndex i E)
    (hne : ∀ m, (α m).1.comp (p.comp (pisierBlockS i).subtypeL) ≠ 0)
    (n : ℕ) (s : pisierSSubmodule E) :
    pisierGeneralBProj i p α hne n (s : PisierBSpace E) ∈ pisierSSubmodule E := by
  rw [pisierGeneralBProj, sum_apply]
  exact Submodule.sum_mem (pisierSSubmodule E) fun m _ ↦
    pisierGeneralBTerm_mem_pisierSSubmodule i p (α m) (hne m) s

private theorem singleLI_mem_pisierSSubmodule (β : PisierIndex E)
    (b : pisierFiberB E β) (hb : b ∈ pisierFiberS E β) :
    lp.singleLI (𝕜 := ℂ) (E := pisierFiberB E) β b ∈ pisierSSubmodule E := by
  rw [mem_lpSubmodule_iff]
  intro γ
  by_cases hγ : γ = β
  · subst hγ; simpa using hb
  · rw [lp.singleLI_apply_ne _ _ hγ]; exact (pisierFiberS E γ).zero_mem

private theorem pisierOp_singleLI [CompleteSpace E] (β : PisierIndex E)
    (b : pisierFiberB E β) (hb : b ∈ pisierFiberS E β) :
    pisierOp E ⟨lp.singleLI (𝕜 := ℂ) (E := pisierFiberB E) β b,
      singleLI_mem_pisierSSubmodule β b hb⟩ =
      (‖β.op‖⁻¹ : ℝ) • β.op ⟨b, hb⟩ := by
  let s₀ : pisierSSubmodule E :=
    ⟨lp.singleLI (𝕜 := ℂ) (E := pisierFiberB E) β b, singleLI_mem_pisierSSubmodule β b hb⟩
  change pisierOp E s₀ = (‖β.op‖⁻¹ : ℝ) • β.op ⟨b, hb⟩
  rw [pisierOp_apply_tsum_term, tsum_eq_single β]
  · rw [pisierOpTerm_def]; congr 2; exact Subtype.ext (lp.singleLI_apply_self β b)
  · intro γ hγ
    rw [pisierOpTerm_def]
    have h0 :
        (⟨(s₀ : PisierBSpace E) γ, mem_lpSubmodule_iff.mp s₀.2 γ⟩ : pisierBlockS γ.block) = 0 :=
      Subtype.ext (lp.singleLI_apply_ne β b hγ)
    change (‖γ.op‖⁻¹ : ℝ) • γ.op ⟨(s₀ : PisierBSpace E) γ, mem_lpSubmodule_iff.mp s₀.2 γ⟩ = 0
    rw [h0, map_zero, smul_zero]

/-- Vanishing of $u_E \circ Q_n$ on $S(E)$ whenever $\|\alpha_m p\| = 1$ for all $m \le n$. -/
theorem pisierOp_pisierGeneralBProj_eq_zero [CompleteSpace E] (i : Fin 3)
    (p : pisierBlockB i →L[ℂ] pisierBlockS i) (α : ℕ → PisierBlockIndex i E)
    (hne : ∀ m, (α m).1.comp (p.comp (pisierBlockS i).subtypeL) ≠ 0)
    {n : ℕ} (hnorm : ∀ m ≤ n, ‖(pisierComposedBlockIndex i p (α m) (hne m)).1‖ = 1)
    (s : pisierSSubmodule E) :
    pisierOp E ⟨pisierGeneralBProj i p α hne n (s : PisierBSpace E),
      pisierGeneralBProj_mem_pisierSSubmodule i p α hne n s⟩ = 0 := by
  let termSub : ℕ → pisierSSubmodule E := fun m ↦
    ⟨pisierGeneralBTerm i p (α m) (hne m) (s : PisierBSpace E),
      pisierGeneralBTerm_mem_pisierSSubmodule i p (α m) (hne m) s⟩
  have hsum_eq :
      (⟨pisierGeneralBProj i p α hne n (s : PisierBSpace E),
        pisierGeneralBProj_mem_pisierSSubmodule i p α hne n s⟩ : pisierSSubmodule E) =
        ∑ m ∈ Finset.range (n + 1), termSub m := by
    apply Subtype.ext
    change pisierGeneralBProj i p α hne n (s : PisierBSpace E) =
      (pisierSSubmodule E).subtype (∑ m ∈ Finset.range (n + 1), termSub m)
    rw [pisierGeneralBProj, sum_apply, map_sum]; rfl
  rw [hsum_eq, map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  let αp := pisierComposedBlockIndex i p (α m) (hne m)
  let β' : PisierIndex E := ⟨i, αp⟩
  let β : PisierIndex E := ⟨i, α m⟩
  let b₁ : pisierBlockB i := (s : PisierBSpace E) β'
  have hb₁ : b₁ ∈ pisierBlockS i := mem_lpSubmodule_iff.mp s.2 β'
  let b₂ : pisierBlockB i := (pisierBlockS i).subtypeL (p b₁)
  have hb₂ : b₂ ∈ pisierBlockS i := (p b₁).2
  let s₁ : pisierSSubmodule E :=
    ⟨lp.singleLI (𝕜 := ℂ) (E := pisierFiberB E) β' b₁, singleLI_mem_pisierSSubmodule β' b₁ hb₁⟩
  let s₂ : pisierSSubmodule E :=
    ⟨lp.singleLI (𝕜 := ℂ) (E := pisierFiberB E) β b₂, singleLI_mem_pisierSSubmodule β b₂ hb₂⟩
  have hsub : termSub m = s₁ - (‖(α m).1‖ : ℂ) • s₂ :=
    Subtype.ext (pisierGeneralBTerm_apply i p (α m) (hne m) (s : PisierBSpace E))
  rw [hsub, map_sub, map_smul]
  have hu₁ : pisierOp E s₁ = (α m).1 (p b₁) := by
    rw [pisierOp_singleLI β' b₁ hb₁]
    have hn1 : ‖β'.op‖ = 1 := hnorm m hmn
    rw [hn1, inv_one, one_smul]; rfl
  have hu₂ : (‖(α m).1‖ : ℂ) • pisierOp E s₂ = (α m).1 (p b₁) := by
    rw [pisierOp_singleLI β b₂ hb₂, Complex.coe_smul, smul_smul]
    have hnorm_β : ‖(α m).1‖ * ‖β.op‖⁻¹ = 1 := mul_inv_cancel₀ β.norm_ne_zero
    rw [hnorm_β, one_smul]; rfl
  rw [hu₁, hu₂, sub_self]

end GeneralBProjections

/-! ### Part 3: Circle Mean Projection and Concrete Projections on $B(E)$ -/

section CircleMeanAndInfiniteDimBProj

private theorem circleFourierCLM_block1_mode (k : ℤ) (n : ℕ) :
    circleFourierCLM k
        (pisierBlockB1Equiv ((pisierBlockS1Equiv.symm (fourierModeInS2 n) : pisierBlockS 1) :
          pisierBlockB 1)) =
      if k = (n : ℤ) then 1 else 0 := by
  rw [pisierBlockB1Equiv_coe_symm, circleFourierCLM_fourierModeInS2]

/-- Continuous linear projection $p : B_2 \to_L[\mathbb{C}] S_2$ sending $f \in L^1(\mathbb{T})$
to its constant Haar mean $\hat{f}(0) \cdot 1 \in H^1(\mathbb{T})$. -/
noncomputable def circleMeanProj : pisierBlockB 1 →L[ℂ] pisierBlockS 1 :=
  ((circleFourierCLM 0).comp pisierBlockB1Equiv.toLinearIsometry.toContinuousLinearMap).smulRight
    (pisierBlockS1Equiv.symm (fourierModeInS2 0))

theorem circleMeanProj_def :
    circleMeanProj =
      ((circleFourierCLM 0).comp
        pisierBlockB1Equiv.toLinearIsometry.toContinuousLinearMap).smulRight
        (pisierBlockS1Equiv.symm (fourierModeInS2 0)) := by rfl

@[simp, grind =]
theorem circleMeanProj_apply (f : pisierBlockB 1) :
    circleMeanProj f =
      circleFourierCLM 0 (pisierBlockB1Equiv f) •
        pisierBlockS1Equiv.symm (fourierModeInS2 0) := by rfl

/-- Representation of the $0$-th Fourier functional `circleFourierCLM 0` as the normalized
interval mean $\frac{1}{2\pi} \int_0^{2\pi} f(\theta)\,d\theta$. -/
theorem circleFourierCLM_zero_eq_intervalIntegral (f : pisierB2) :
    circleFourierCLM 0 f =
      (1 / (2 * Real.pi)) • ∫ θ in (0 : ℝ)..(2 * Real.pi), (f : UnitCircle → ℂ) θ := by
  let _ := instFactTwoPiPos
  rw [circleFourierCLM_apply, fourierCoeff_eq_intervalIntegral (f : UnitCircle → ℂ) 0 0, zero_add]
  simp

theorem circleMeanProj_fourierModeInS2 (k : ℕ) :
    circleMeanProj
        ((pisierBlockS1Equiv.symm (fourierModeInS2 k) : pisierBlockS 1) : pisierBlockB 1) =
      if k = 0 then pisierBlockS1Equiv.symm (fourierModeInS2 0) else 0 := by
  rw [circleMeanProj_apply, circleFourierCLM_block1_mode]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk, show (0 : ℤ) ≠ k by omega]

/-- Idempotence of `circleMeanProj` restricted to $S_2 = H^1(\mathbb{T})$. -/
theorem isIdempotentElem_circleMeanProj_restrict :
    IsIdempotentElem (circleMeanProj.comp (pisierBlockS 1).subtypeL) := by
  change (circleMeanProj.comp (pisierBlockS 1).subtypeL).comp
      (circleMeanProj.comp (pisierBlockS 1).subtypeL) =
    circleMeanProj.comp (pisierBlockS 1).subtypeL
  ext s : 1
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, circleMeanProj_apply,
    map_smul, pisierBlockB1Equiv_coe_symm, circleFourierCLM_fourierModeInS2,
    Nat.cast_zero, ↓reduceIte, one_smul]

/-- Exact operator norm $\|p\| = 1$ of `circleMeanProj`. -/
@[simp]
theorem norm_circleMeanProj : ‖circleMeanProj‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [circleMeanProj_apply, norm_smul]
    have hmode : ‖pisierBlockS1Equiv.symm (fourierModeInS2 0)‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, norm_fourierModeInS2]
    rw [hmode, mul_one, one_mul]
    exact (ContinuousLinearMap.le_opNorm (circleFourierCLM 0) (pisierBlockB1Equiv f)).trans
      ((mul_le_mul_of_nonneg_right (norm_circleFourierCLM_le 0) (norm_nonneg _)).trans_eq
        (by rw [LinearIsometryEquiv.norm_map, one_mul]))
  · let f₀ : pisierBlockB 1 :=
      ((pisierBlockS1Equiv.symm (fourierModeInS2 0) : pisierBlockS 1) : pisierBlockB 1)
    have h1 : ‖circleMeanProj f₀‖ ≤ ‖circleMeanProj‖ * ‖f₀‖ :=
      ContinuousLinearMap.le_opNorm circleMeanProj f₀
    have hf₀ : ‖f₀‖ = 1 := by
      change ‖pisierBlockS1Equiv.symm (fourierModeInS2 0)‖ = 1
      rw [LinearIsometryEquiv.norm_map, norm_fourierModeInS2]
    have hpf₀ : ‖circleMeanProj f₀‖ = 1 := by
      dsimp only [f₀]
      rw [circleMeanProj_fourierModeInS2, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl),
        LinearIsometryEquiv.norm_map, norm_fourierModeInS2]
    rw [hf₀, hpf₀, mul_one] at h1
    exact h1

/-- Every infinite-dimensional complex normed space contains a sequence of linearly independent
unit vectors. -/
theorem exists_linearIndependent_norm_eq_one {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (hinf : ¬ FiniteDimensional ℂ E) :
    ∃ e : ℕ → E, LinearIndependent ℂ e ∧ ∀ m, ‖e m‖ = 1 := by
  have hrank : ∀ n : ℕ, (n : Cardinal) < Module.rank ℂ E := fun n ↦ by
    have hge : Cardinal.aleph0 ≤ Module.rank ℂ E := by
      by_contra! hlt
      exact hinf (Module.rank_lt_aleph0_iff.mp hlt)
    exact (Cardinal.lt_aleph0.mpr ⟨n, rfl⟩).trans_le hge
  let fam : ∀ n : ℕ, {f : Fin n → E // LinearIndependent ℂ f} :=
    Nat.rec ⟨Fin.elim0, linearIndependent_empty_type⟩ fun n ih ↦
      ⟨Fin.snoc ih.1 (Classical.choose (exists_linearIndependent_snoc_of_lt_rank ih.2 (hrank n))),
        Classical.choose_spec (exists_linearIndependent_snoc_of_lt_rank ih.2 (hrank n))⟩
  have hcast : ∀ (n : ℕ) (i : Fin n), (fam (n + 1)).1 i.castSucc = (fam n).1 i := fun n i ↦ by
    dsimp only [fam]
    exact Fin.snoc_castSucc _ _ i
  let raw : ℕ → E := fun m ↦ (fam (m + 1)).1 (Fin.last m)
  have hcompat : ∀ {m k : ℕ} (hmk : m < k), (fam k).1 ⟨m, hmk⟩ = raw m := by
    intro m k hmk
    induction k, Nat.succ_le_of_lt hmk using Nat.le_induction with
    | base => rfl
    | succ l hml ih =>
      have hlt : m < l := hml
      have hidx : (⟨m, Nat.lt_succ_of_lt hlt⟩ : Fin (l + 1)) = (⟨m, hlt⟩ : Fin l).castSucc := rfl
      rw [hidx, hcast l ⟨m, hlt⟩, ih]
  have hraw_li : LinearIndependent ℂ raw := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    let N : ℕ := s.sup id + 1
    let emb : s → Fin N := fun x ↦
      ⟨x.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) x.2)⟩
    have hemb_inj : Function.Injective emb := fun x y hxy ↦
      Subtype.ext (congrArg Fin.val hxy)
    have hcomp_eq : (raw ∘ Subtype.val : s → E) = (fam N).1 ∘ emb := by
      ext x
      exact (hcompat (Nat.lt_succ_of_le (Finset.le_sup (f := id) x.2))).symm
    rw [hcomp_eq]
    exact (fam N).2.comp emb hemb_inj
  have hraw_ne : ∀ m : ℕ, raw m ≠ 0 := fun m ↦ hraw_li.ne_zero m
  let u : ℕ → ℂˣ := fun m ↦ Units.mk0 ((‖raw m‖ : ℂ)⁻¹)
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hraw_ne m))))
  let e : ℕ → E := fun m ↦ (u m : ℂ) • raw m
  refine ⟨e, hraw_li.units_smul u, fun m ↦ ?_⟩
  dsimp only [e, u]
  rw [Units.val_mk0, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hraw_ne m))]

section ConcreteInfiniteDimConstruction

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Rank-one operator $\alpha_m \in F(S_2, E)$ sending $f \in H^1(\mathbb{T})$ to
$(\hat{f}(0) + \hat{f}(1)) e_m$, corresponding to
$\left(\frac{1}{2\pi} \int_0^{2\pi} f(e^{i\theta})(1 + e^{-i\theta})\,d\theta\right) e_m$. -/
noncomputable def pisierInfDimAlpha (e : ℕ → E) (he : LinearIndependent ℂ e) (m : ℕ) :
    PisierBlockIndex 1 E :=
  let φ : StrongDual ℂ (pisierBlockS 1) :=
    ((circleFourierCLM 0 + circleFourierCLM 1).comp
      pisierBlockB1Equiv.toLinearIsometry.toContinuousLinearMap).comp (pisierBlockS 1).subtypeL
  let T : pisierBlockS 1 →L[ℂ] E := φ.smulRight (e m)
  ⟨T, by
    intro h0
    have hval := congrArg
      (fun L : pisierBlockS 1 →L[ℂ] E ↦ L (pisierBlockS1Equiv.symm (fourierModeInS2 0))) h0
    simp only [T, φ, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      add_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, Submodule.subtypeL_apply,
      pisierBlockB1Equiv_coe_symm, circleFourierCLM_fourierModeInS2, Nat.cast_zero,
      ite_true, zero_apply] at hval
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (one_ne_zero h), add_zero, one_smul] at hval
    exact he.ne_zero m hval, by
    have hle : LinearMap.range (T : pisierBlockS 1 →ₗ[ℂ] E) ≤ Submodule.span ℂ {e m} := by
      rintro _ ⟨s, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨φ s, rfl⟩
    exact Module.Finite.of_injective (Submodule.inclusion hle)
      (Submodule.inclusion_injective hle)⟩

theorem pisierInfDimAlpha_val_def (e : ℕ → E) (he : LinearIndependent ℂ e) (m : ℕ) :
    (pisierInfDimAlpha e he m).1 =
      (((circleFourierCLM 0 + circleFourierCLM 1).comp
        pisierBlockB1Equiv.toLinearIsometry.toContinuousLinearMap).comp
          (pisierBlockS 1).subtypeL).smulRight (e m) := by rfl

@[simp, grind =]
theorem pisierInfDimAlpha_apply (e : ℕ → E) (he : LinearIndependent ℂ e) (m : ℕ)
    (s : pisierBlockS 1) :
    (pisierInfDimAlpha e he m).1 s =
      (circleFourierCLM 0 (pisierBlockB1Equiv (s : pisierBlockB 1)) +
        circleFourierCLM 1 (pisierBlockB1Equiv (s : pisierBlockB 1))) • e m := by rfl

theorem pisierInfDimAlpha_comp_circleMeanProj_eq (e : ℕ → E) (he : LinearIndependent ℂ e)
    (m : ℕ) :
    (pisierInfDimAlpha e he m).1.comp (circleMeanProj.comp (pisierBlockS 1).subtypeL) =
      (((circleFourierCLM 0).comp
        pisierBlockB1Equiv.toLinearIsometry.toContinuousLinearMap).comp
        (pisierBlockS 1).subtypeL).smulRight (e m) := by
  ext s : 1
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, circleMeanProj_apply,
    map_smul, pisierInfDimAlpha_apply, pisierBlockB1Equiv_coe_symm,
    circleFourierCLM_fourierModeInS2, ContinuousLinearMap.smulRight_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  simp

theorem pisierInfDimAlpha_comp_circleMeanProj_ne_zero (e : ℕ → E) (he : LinearIndependent ℂ e)
    (m : ℕ) :
    (pisierInfDimAlpha e he m).1.comp (circleMeanProj.comp (pisierBlockS 1).subtypeL) ≠ 0 := by
  intro h0
  have hval := congrArg
    (fun L : pisierBlockS 1 →L[ℂ] E ↦ L (pisierBlockS1Equiv.symm (fourierModeInS2 0))) h0
  rw [pisierInfDimAlpha_comp_circleMeanProj_eq] at hval
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, pisierBlockB1Equiv_coe_symm,
    circleFourierCLM_fourierModeInS2, zero_apply] at hval
  rw [Nat.cast_zero, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), one_smul] at hval
  exact he.ne_zero m hval

theorem pisierInfDimAlpha_comp_circleMeanProj_ne_self (e : ℕ → E) (he : LinearIndependent ℂ e)
    (m : ℕ) :
    (pisierInfDimAlpha e he m).1.comp (circleMeanProj.comp (pisierBlockS 1).subtypeL) ≠
      (pisierInfDimAlpha e he m).1 := by
  intro heq
  have hval := congrArg
    (fun L : pisierBlockS 1 →L[ℂ] E ↦ L (pisierBlockS1Equiv.symm (fourierModeInS2 1))) heq
  rw [pisierInfDimAlpha_comp_circleMeanProj_eq] at hval
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, pisierInfDimAlpha_apply,
    pisierBlockB1Equiv_coe_symm, circleFourierCLM_fourierModeInS2] at hval
  rw [Nat.cast_one, ite_eq_right_iff.mpr fun h ↦ False.elim (by omega),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), zero_smul, zero_add, one_smul] at hval
  exact he.ne_zero m hval.symm

theorem injective_pisierInfDimAlpha_comp_circleMeanProj (e : ℕ → E)
    (he : LinearIndependent ℂ e) :
    Function.Injective fun m ↦
      (pisierInfDimAlpha e he m).1.comp (circleMeanProj.comp (pisierBlockS 1).subtypeL) := by
  intro m k heq
  have hval := congrArg
    (fun L : pisierBlockS 1 →L[ℂ] E ↦ L (pisierBlockS1Equiv.symm (fourierModeInS2 0))) heq
  simp only [pisierInfDimAlpha_comp_circleMeanProj_eq, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    pisierBlockB1Equiv_coe_symm, circleFourierCLM_fourierModeInS2] at hval
  rw [Nat.cast_zero, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), one_smul, one_smul] at hval
  exact he.injective hval

theorem injective_pisierInfDimAlpha (e : ℕ → E) (he : LinearIndependent ℂ e) :
    Function.Injective (pisierInfDimAlpha e he) := fun _ _ heq ↦
  injective_pisierInfDimAlpha_comp_circleMeanProj e he
    (congrArg (fun x : PisierBlockIndex 1 E ↦
      x.1.comp (circleMeanProj.comp (pisierBlockS 1).subtypeL)) heq)

theorem pisierInfDimAlpha_comp_circleMeanProj_disjoint (e : ℕ → E)
    (he : LinearIndependent ℂ e) (m k : ℕ) :
    pisierComposedBlockIndex 1 circleMeanProj (pisierInfDimAlpha e he m)
      (pisierInfDimAlpha_comp_circleMeanProj_ne_zero e he m) ≠
      pisierInfDimAlpha e he k := by
  intro heq
  have hop :
      (pisierInfDimAlpha e he m).1.comp (circleMeanProj.comp (pisierBlockS 1).subtypeL) =
        (pisierInfDimAlpha e he k).1 :=
    congrArg Subtype.val heq
  have hcomp_eq :
      ((pisierInfDimAlpha e he m).1.comp (circleMeanProj.comp (pisierBlockS 1).subtypeL)).comp
        (circleMeanProj.comp (pisierBlockS 1).subtypeL) =
        (pisierInfDimAlpha e he k).1.comp (circleMeanProj.comp (pisierBlockS 1).subtypeL) :=
    congrArg (fun T : pisierBlockS 1 →L[ℂ] E ↦
      T.comp (circleMeanProj.comp (pisierBlockS 1).subtypeL)) hop
  have hidem_eq :
      (circleMeanProj.comp (pisierBlockS 1).subtypeL).comp
        (circleMeanProj.comp (pisierBlockS 1).subtypeL) =
        circleMeanProj.comp (pisierBlockS 1).subtypeL :=
    isIdempotentElem_circleMeanProj_restrict
  rw [ContinuousLinearMap.comp_assoc, hidem_eq] at hcomp_eq
  have hmk : m = k := injective_pisierInfDimAlpha_comp_circleMeanProj e he hcomp_eq
  subst hmk
  exact pisierInfDimAlpha_comp_circleMeanProj_ne_self e he m hop

/-- Operator norm bound $\|\alpha_m\| \le 2$ for unit vectors $e_m$. -/
theorem norm_pisierInfDimAlpha_le_two (e : ℕ → E) (he : LinearIndependent ℂ e)
    (hnorm : ∀ m, ‖e m‖ = 1) (m : ℕ) :
    ‖(pisierInfDimAlpha e he m).1‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun s ↦ ?_
  rw [pisierInfDimAlpha_apply, norm_smul, hnorm m, mul_one]
  let f : pisierB2 := pisierBlockB1Equiv (s : pisierBlockB 1)
  have hf_norm : ‖f‖ = ‖s‖ := by
    change ‖pisierBlockB1Equiv (s : pisierBlockB 1)‖ = ‖s‖
    rw [LinearIsometryEquiv.norm_map, Submodule.norm_coe]
  calc
    ‖circleFourierCLM 0 (pisierBlockB1Equiv (s : pisierBlockB 1)) +
        circleFourierCLM 1 (pisierBlockB1Equiv (s : pisierBlockB 1))‖
      = ‖circleFourierCLM 0 f + circleFourierCLM 1 f‖ := rfl
    _ ≤ ‖circleFourierCLM 0 f‖ + ‖circleFourierCLM 1 f‖ := norm_add_le _ _
    _ ≤ ‖circleFourierCLM 0‖ * ‖f‖ + ‖circleFourierCLM 1‖ * ‖f‖ :=
        add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ 1 * ‖f‖ + 1 * ‖f‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (norm_circleFourierCLM_le 0) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (norm_circleFourierCLM_le 1) (norm_nonneg _))
    _ = 2 * ‖s‖ := by rw [hf_norm]; ring

/-- Exact operator norm $\|\alpha_m p\| = 1$ for unit vectors $e_m$. -/
theorem norm_pisierInfDimAlpha_comp_circleMeanProj (e : ℕ → E) (he : LinearIndependent ℂ e)
    (hnorm : ∀ m, ‖e m‖ = 1) (m : ℕ) :
    ‖(pisierComposedBlockIndex 1 circleMeanProj (pisierInfDimAlpha e he m)
        (pisierInfDimAlpha_comp_circleMeanProj_ne_zero e he m)).1‖ = 1 := by
  rw [pisierComposedBlockIndex_val, pisierInfDimAlpha_comp_circleMeanProj_eq]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, norm_smul, hnorm m, mul_one, one_mul]
    let f : pisierB2 := pisierBlockB1Equiv (s : pisierBlockB 1)
    have hf : ‖circleFourierCLM 0 f‖ ≤ 1 * ‖f‖ :=
      (ContinuousLinearMap.le_opNorm (circleFourierCLM 0) f).trans
        (mul_le_mul_of_nonneg_right (norm_circleFourierCLM_le 0) (norm_nonneg f))
    have hfn : ‖f‖ = ‖s‖ := by
      change ‖pisierBlockB1Equiv (s : pisierBlockB 1)‖ = ‖s‖
      rw [LinearIsometryEquiv.norm_map, Submodule.norm_coe]
    simpa [f, hfn] using hf
  · let L : pisierBlockS 1 →L[ℂ] E :=
      (((circleFourierCLM 0).comp
        pisierBlockB1Equiv.toLinearIsometry.toContinuousLinearMap).comp
        (pisierBlockS 1).subtypeL).smulRight (e m)
    let s₀ : pisierBlockS 1 := pisierBlockS1Equiv.symm (fourierModeInS2 0)
    have h1 : ‖L s₀‖ ≤ ‖L‖ * ‖s₀‖ := ContinuousLinearMap.le_opNorm L s₀
    have hL0 : L s₀ = e m := by simp [L, s₀]
    have hs₀ : ‖s₀‖ = 1 := by
      change ‖pisierBlockS1Equiv.symm (fourierModeInS2 0)‖ = 1
      rw [LinearIsometryEquiv.norm_map, norm_fourierModeInS2]
    rw [hL0, hnorm m, hs₀, mul_one] at h1
    exact h1

/-- Concrete sequence $\{Q_n\}_{n=0}^\infty$ of coupled-coordinate projections on $B(E)$
constructed from the circle Haar mean projection $p$ and linearly independent vectors
$\{e_m\} \subset E$. -/
noncomputable def pisierInfDimBProj (e : ℕ → E) (he : LinearIndependent ℂ e) (n : ℕ) :
    PisierBSpace E →L[ℂ] PisierBSpace E :=
  pisierGeneralBProj 1 circleMeanProj (pisierInfDimAlpha e he)
    (pisierInfDimAlpha_comp_circleMeanProj_ne_zero e he) n

theorem pisierInfDimBProj_def (e : ℕ → E) (he : LinearIndependent ℂ e) (n : ℕ) :
    pisierInfDimBProj e he n =
      pisierGeneralBProj 1 circleMeanProj (pisierInfDimAlpha e he)
        (pisierInfDimAlpha_comp_circleMeanProj_ne_zero e he) n := by rfl

/-- For any linearly independent sequence of unit vectors $\{e_m\} \subset E$, the operators
`pisierInfDimBProj e he` form an increasing sequence of projections on $B(E)$ with operator norm
at most $3$. -/
theorem isIncreasingProjSeq_pisierInfDimBProj (e : ℕ → E) (he : LinearIndependent ℂ e)
    (hnorm : ∀ m, ‖e m‖ = 1) :
    ContinuousLinearMap.IsIncreasingProjSeq (pisierInfDimBProj e he) ∧
      ∀ n, ‖pisierInfDimBProj e he n‖ ≤ 3 := by
  have hbdd : BddAbove (Set.range fun m ↦ ‖(pisierInfDimAlpha e he m).1‖) :=
    ⟨2, by rintro _ ⟨m, rfl⟩; exact norm_pisierInfDimAlpha_le_two e he hnorm m⟩
  have hinc :=
    (isIncreasingProjSeq_pisierGeneralBProj_of_idempotent 1 circleMeanProj
      isIdempotentElem_circleMeanProj_restrict (pisierInfDimAlpha e he)
      (pisierInfDimAlpha_comp_circleMeanProj_ne_zero e he) hbdd
      (pisierInfDimAlpha_comp_circleMeanProj_ne_self e he)
      (injective_pisierInfDimAlpha_comp_circleMeanProj e he)).1
  refine ⟨hinc, fun n ↦ ?_⟩
  have hinj_idx_p :
      Function.Injective fun m ↦
        pisierComposedBlockIndex 1 circleMeanProj (pisierInfDimAlpha e he m)
          (pisierInfDimAlpha_comp_circleMeanProj_ne_zero e he m) :=
    fun m k heq ↦
      injective_pisierInfDimAlpha_comp_circleMeanProj e he (congrArg Subtype.val heq)
  calc
    ‖pisierInfDimBProj e he n‖
      ≤ 1 + 2 * ‖circleMeanProj‖ :=
        norm_pisierGeneralBProj_le 1 circleMeanProj (pisierInfDimAlpha e he)
          (pisierInfDimAlpha_comp_circleMeanProj_ne_zero e he) hinj_idx_p (by positivity)
          (fun m _ ↦ norm_pisierInfDimAlpha_le_two e he hnorm m)
    _ = 3 := by rw [norm_circleMeanProj]; norm_num

/-- Existential form of the uniformly bounded increasing projection sequence on $B(E)$ when $E$ is
infinite-dimensional. -/
theorem exists_increasingProjSeq_pisierBSpace_of_infiniteDimensional
    (hinf : ¬ FiniteDimensional ℂ E) :
    ∃ Q : ℕ → PisierBSpace E →L[ℂ] PisierBSpace E,
      ContinuousLinearMap.IsIncreasingProjSeq Q ∧ ∀ n, ‖Q n‖ ≤ 3 := by
  obtain ⟨e, he, hnorm⟩ := exists_linearIndependent_norm_eq_one hinf
  exact ⟨pisierInfDimBProj e he, isIncreasingProjSeq_pisierInfDimBProj e he hnorm⟩

/-! ### Part 4: Infinite-Dimensional and Unified Results on $\tilde{E}$ -/

/-- Invariance of the antidiagonal graph of $u_E$ under `pisierInfDimBProj e he n` $\oplus\; 0$.
-/
theorem pisierInfDimBProj_graph_invariant [CompleteSpace E]
    (e : ℕ → E) (he : LinearIndependent ℂ e) (hnorm : ∀ m, ‖e m‖ = 1) (n : ℕ) :
    ∀ s : pisierSSubmodule E,
      ∃ s' : pisierSSubmodule E,
        pisierInfDimBProj e he n (s : PisierBSpace E) = (s' : PisierBSpace E) ∧
          (0 : E →L[ℂ] E) (pisierOp E s) = pisierOp E s' := fun s ↦
  ⟨⟨pisierGeneralBProj 1 circleMeanProj (pisierInfDimAlpha e he)
        (pisierInfDimAlpha_comp_circleMeanProj_ne_zero e he) n (s : PisierBSpace E),
      pisierGeneralBProj_mem_pisierSSubmodule 1 circleMeanProj (pisierInfDimAlpha e he)
        (pisierInfDimAlpha_comp_circleMeanProj_ne_zero e he) n s⟩,
    rfl,
    by
      rw [zero_apply]
      exact (pisierOp_pisierGeneralBProj_eq_zero 1 circleMeanProj (pisierInfDimAlpha e he)
        (pisierInfDimAlpha_comp_circleMeanProj_ne_zero e he)
        (fun m _ ↦ norm_pisierInfDimAlpha_comp_circleMeanProj e he hnorm m) s).symm⟩

/-- Quotient projection $P_n \in \mathcal{B}(\tilde{E})$ descended from
`pisierInfDimBProj e he n` $\oplus\; 0$ on $B(E) \oplus_1 E$. -/
noncomputable def pisierInfDimStepProj [CompleteSpace E]
    (e : ℕ → E) (he : LinearIndependent ℂ e) (hnorm : ∀ m, ‖e m‖ = 1) (n : ℕ) :
    PisierStep E →L[ℂ] PisierStep E :=
  kisljakovMap (pisierSSubmodule E) (pisierOp E) (pisierInfDimBProj e he n) 0
    (pisierInfDimBProj_graph_invariant e he hnorm n)

theorem pisierInfDimStepProj_def [CompleteSpace E]
    (e : ℕ → E) (he : LinearIndependent ℂ e) (hnorm : ∀ m, ‖e m‖ = 1) (n : ℕ) :
    pisierInfDimStepProj e he hnorm n =
      kisljakovMap (pisierSSubmodule E) (pisierOp E) (pisierInfDimBProj e he n) 0
        (pisierInfDimBProj_graph_invariant e he hnorm n) := by rfl

@[simp, grind =]
theorem pisierInfDimStepProj_apply_mk [CompleteSpace E]
    (e : ℕ → E) (he : LinearIndependent ℂ e) (hnorm : ∀ m, ‖e m‖ = 1) (n : ℕ)
    (b : PisierBSpace E) (v : E) :
    pisierInfDimStepProj e he hnorm n (Submodule.Quotient.mk (WithLp.toLp 1 (b, v))) =
      Submodule.Quotient.mk (WithLp.toLp 1 (pisierInfDimBProj e he n b, 0)) := by
  rw [pisierInfDimStepProj_def, kisljakovMap_mk, WithLp.toLp_fst, zero_apply]

theorem pisierInfDimStepProj_apply_quot [CompleteSpace E]
    (e : ℕ → E) (he : LinearIndependent ℂ e) (hnorm : ∀ m, ‖e m‖ = 1) (n : ℕ)
    (b : PisierBSpace E) (v : E) :
    pisierInfDimStepProj e he hnorm n (pisierQuot E (WithLp.toLp 1 (b, v))) =
      pisierQuot E (WithLp.toLp 1 (pisierInfDimBProj e he n b, 0)) := by
  rw [pisierInfDimStepProj_def, pisierQuot_def, kisljakovMap_quot, zero_apply]

@[simp, grind =]
theorem pisierInfDimStepProj_apply_ext [CompleteSpace E]
    (e : ℕ → E) (he : LinearIndependent ℂ e) (hnorm : ∀ m, ‖e m‖ = 1) (n : ℕ)
    (b : PisierBSpace E) :
    pisierInfDimStepProj e he hnorm n (pisierExt E b) =
      pisierExt E (pisierInfDimBProj e he n b) := by
  rw [pisierExt_apply, pisierInfDimStepProj_apply_quot, ← pisierExt_apply]

@[simp, grind =]
theorem pisierInfDimStepProj_apply_embed [CompleteSpace E]
    (e : ℕ → E) (he : LinearIndependent ℂ e) (hnorm : ∀ m, ‖e m‖ = 1) (n : ℕ) (v : E) :
    pisierInfDimStepProj e he hnorm n (pisierEmbed E v) = 0 := by
  rw [pisierEmbed_apply, pisierInfDimStepProj_apply_quot, map_zero,
    show WithLp.toLp 1 ((0 : PisierBSpace E), (0 : E)) = 0 from by simp, map_zero]

/-- The quotient operators `pisierInfDimStepProj e he hnorm` form an increasing sequence of
projections on $\tilde{E}$ with $\|P_n\| \le 3$. -/
theorem isIncreasingProjSeq_pisierInfDimStepProj [CompleteSpace E]
    (e : ℕ → E) (he : LinearIndependent ℂ e) (hnorm : ∀ m, ‖e m‖ = 1) :
    ContinuousLinearMap.IsIncreasingProjSeq (pisierInfDimStepProj e he hnorm) ∧
      ∀ n, ‖pisierInfDimStepProj e he hnorm n‖ ≤ 3 := by
  obtain ⟨hQ_inc, hQ_norm⟩ := isIncreasingProjSeq_pisierInfDimBProj e he hnorm
  let P := pisierInfDimStepProj e he hnorm
  have hcomp : ∀ k l : ℕ, (P k).comp (P l) = P (min k l) := fun k l ↦ by
    dsimp only [P, pisierInfDimStepProj]
    rw [kisljakovMap_comp]
    apply ContinuousLinearMap.ext fun w ↦ ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective
      (kisljakovKernel (pisierSSubmodule E) (pisierOp E)) w
    simp only [kisljakovMap_mk, ContinuousLinearMap.comp_apply, zero_apply]
    have hkl := congrArg (fun T : PisierBSpace E →L[ℂ] PisierBSpace E ↦ T z.fst)
      (hQ_inc.comp_eq_min k l)
    simp only [ContinuousLinearMap.comp_apply] at hkl
    rw [hkl]
  have hidem : ∀ k : ℕ, IsIdempotentElem (P k) := fun k ↦ by
    change (P k).comp (P k) = P k; rw [hcomp, min_self]
  have hinj_idx_p :
      Function.Injective fun m ↦
        pisierComposedBlockIndex 1 circleMeanProj (pisierInfDimAlpha e he m)
          (pisierInfDimAlpha_comp_circleMeanProj_ne_zero e he m) :=
    fun _ _ heq ↦
      injective_pisierInfDimAlpha_comp_circleMeanProj e he (congrArg Subtype.val heq)
  have hinj_P : Function.Injective P := injective_of_lt_ne P fun {k l} hkl heq ↦ by
    let αp_l := pisierComposedBlockIndex 1 circleMeanProj (pisierInfDimAlpha e he l)
      (pisierInfDimAlpha_comp_circleMeanProj_ne_zero e he l)
    let β' : PisierIndex E := ⟨1, αp_l⟩
    let b₀ : pisierFiberB E β' := pisierBlockB1Equiv.symm negOneMode
    let x₀ : PisierBSpace E := lp.singleLI (𝕜 := ℂ) (E := pisierFiberB E) β' b₀
    let w : PisierStep E := pisierExt E x₀
    have hval := congrArg (fun T : PisierStep E →L[ℂ] PisierStep E ↦ T w) heq
    have hPk : P k w = 0 := by
      dsimp only [P, w]
      rw [pisierInfDimStepProj_apply_ext]
      have hQk : pisierInfDimBProj e he k x₀ = 0 := by
        change (∑ m ∈ Finset.range (k + 1),
          pisierGeneralBTerm 1 circleMeanProj (pisierInfDimAlpha e he m)
            (pisierInfDimAlpha_comp_circleMeanProj_ne_zero e he m)) x₀ = 0
        rw [sum_apply]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        let β'_m : PisierIndex E :=
          ⟨1, pisierComposedBlockIndex 1 circleMeanProj (pisierInfDimAlpha e he m)
            (pisierInfDimAlpha_comp_circleMeanProj_ne_zero e he m)⟩
        have hne_β' : β'_m ≠ β' := fun heq' ↦ by
          have hml : m = l := hinj_idx_p (sigma_mk_inj_right E heq'); omega
        have hx₀_m : x₀ β'_m = 0 := by
          dsimp only [x₀]; exact lp.singleLI_apply_ne β' b₀ hne_β'
        let F : pisierBlockB 1 → PisierBSpace E := fun v ↦
          lp.singleLI (𝕜 := ℂ) (E := pisierFiberB E) β'_m v -
            (‖(pisierInfDimAlpha e he m).1‖ : ℂ) •
              lp.singleLI (𝕜 := ℂ) (E := pisierFiberB E) ⟨1, pisierInfDimAlpha e he m⟩
                ((pisierBlockS 1).subtypeL (circleMeanProj v))
        change F (x₀ β'_m) = 0
        refine (congrArg F hx₀_m).trans ?_
        dsimp only [F]
        simp only [map_zero, smul_zero, sub_self]
      rw [hQk, map_zero]
    have hPl_ne : P l w ≠ 0 := by
      intro hPl0
      dsimp only [P, w] at hPl0
      rw [pisierInfDimStepProj_apply_ext, pisierExt_apply, pisierQuot_apply,
        Submodule.Quotient.mk_eq_zero, toLp_mem_kisljakovKernel_iff] at hPl0
      obtain ⟨hmem, _⟩ := hPl0
      have hcoord : pisierInfDimBProj e he l x₀ β' ∈ pisierBlockS 1 :=
        mem_lpSubmodule_iff.mp hmem β'
      have hval_β' : pisierInfDimBProj e he l x₀ β' = pisierBlockB1Equiv.symm negOneMode := by
        dsimp only [β', αp_l]
        rw [pisierInfDimBProj_def,
          pisierGeneralBProj_apply_composed_le 1 circleMeanProj (pisierInfDimAlpha e he)
            (pisierInfDimAlpha_comp_circleMeanProj_ne_zero e he) hinj_idx_p
            (pisierInfDimAlpha_comp_circleMeanProj_disjoint e he) le_rfl x₀]
        dsimp only [x₀, β', αp_l, b₀]
        exact lp.singleLI_apply_self _ _
      rw [hval_β'] at hcoord
      exact pisierBlockB1Equiv_symm_negOneMode_notMem hcoord
    rw [hPk] at hval; exact hPl_ne hval.symm
  refine ⟨ContinuousLinearMap.isIncreasingProjSeq_iff.mpr ⟨hidem, hcomp, hinj_P⟩, fun n ↦ ?_⟩
  calc
    ‖pisierInfDimStepProj e he hnorm n‖
      ≤ max ‖pisierInfDimBProj e he n‖ ‖(0 : E →L[ℂ] E)‖ := norm_kisljakovMap_le _ _ _ _ _
    _ = ‖pisierInfDimBProj e he n‖ := by rw [norm_zero, max_eq_left (norm_nonneg _)]
    _ ≤ 3 := hQ_norm n

end ConcreteInfiniteDimConstruction

/-- If $E$ is an infinite-dimensional Banach space, then Pisier's one-step extension $\tilde{E}$
admits a uniformly bounded increasing sequence of continuous linear projections. -/
theorem exists_increasingProjSeq_pisierStep_of_infiniteDimensional
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (hinf : ¬ FiniteDimensional ℂ E) :
    ∃ P : ℕ → PisierStep E →L[ℂ] PisierStep E,
      ContinuousLinearMap.IsIncreasingProjSeq P ∧ BddAbove (Set.range fun k ↦ ‖P k‖) := by
  obtain ⟨e, he, hnorm⟩ := exists_linearIndependent_norm_eq_one hinf
  obtain ⟨hP_inc, hP_norm⟩ := isIncreasingProjSeq_pisierInfDimStepProj e he hnorm
  exact ⟨pisierInfDimStepProj e he hnorm, hP_inc, ⟨3, by rintro _ ⟨n, rfl⟩; exact hP_norm n⟩⟩

/-- For every nontrivial Banach space $E$, Pisier's one-step extension $\tilde{E}$ admits a
uniformly bounded increasing sequence of continuous linear projections. -/
theorem exists_increasingProjSeq_pisierStep
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E] :
    ∃ P : ℕ → PisierStep E →L[ℂ] PisierStep E,
      ContinuousLinearMap.IsIncreasingProjSeq P ∧ BddAbove (Set.range fun k ↦ ‖P k‖) := by
  by_cases hfd : FiniteDimensional ℂ E
  · exact exists_increasingProjSeq_pisierStep_of_finiteDimensional E
  · exact exists_increasingProjSeq_pisierStep_of_infiniteDimensional E hfd

end CircleMeanAndInfiniteDimBProj

end Papers.arxiv_2208_08633
