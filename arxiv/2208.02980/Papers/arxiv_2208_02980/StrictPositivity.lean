module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michio Seto, "A Fock space approach to the
   theory of strictly positive kernels", arXiv:2208.02980, https://arxiv.org/abs/2208.02980.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02980.FockRKHS
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Multiplication Operators and Strict Positivity of Power-Series Kernels

Formalization of Section 3 of Michio Seto, *An unbounded approach to the theory of kernel
functions* (`arXiv:2208.02980v2`):

## Main declarations

- `Papers.«arxiv-2208.02980».multOpDomain`,
  `Papers.«arxiv-2208.02980».mem_multOpDomain_iff`,
  `Papers.«arxiv-2208.02980».multOp`: the unbounded multiplication operator $M_\psi$ on
  $\varphi(\mathcal{H}_k)$ with symbol $\psi \in \mathcal{H}_k$.
- `Papers.«arxiv-2208.02980».dense_multOp_domain`,
  `Papers.«arxiv-2208.02980».isClosable_multOp`,
  `Papers.«arxiv-2208.02980».dense_adjoint_multOp_domain`,
  `Papers.«arxiv-2208.02980».isClosed_adjoint_multOp`,
  `Papers.«arxiv-2208.02980».adjoint_multOp_kerFun`,
  `Papers.«arxiv-2208.02980».kerFun_phiRKHS_ne_zero`: Lemma 3.1 (`lem:3-1`), proving $M_\psi$ is
  densely defined and closable, $M_\psi^*$ is densely defined and closed, and every nonzero
  $\varphi(k_x)$ is an eigenfunction of $M_\psi^*$ with eigenvalue $\overline{\psi(x)}$.
- `Papers.«arxiv-2208.02980».isStrictlyPosDef_powerSeriesKernel_of_isFinitelySeparated`,
  `Papers.«arxiv-2208.02980».isStrictlyPosDef_powerSeriesKernel`:
  Theorem 3.3 (`thm:3-1`), proving that if $X$ is finitely separated by $\mathcal{H}_k$, then
  $\varphi(k)$ (`TauCeti.powerSeriesKernel`) is strictly positive definite.
- `Papers.«arxiv-2208.02980».isStrictlyPosDef_exp_neg_mul_norm_sq_kerFun`,
  `Papers.«arxiv-2208.02980».isStrictlyPosDef_exp_neg_mul_norm_sq_kerFun_real`: Lemma 3.4
  (`lem:3-2`), proving that strict positivity of $\exp(t k)$ implies strict positivity of
  $\exp(-t \|k_x - k_y\|_{\mathcal{H}_k}^2)$ (both complex and real RKHS forms).
- `Papers.«arxiv-2208.02980».isStrictlyPosDef_exp_mul_inner`,
  `Papers.«arxiv-2208.02980».isStrictlyPosDef_exp_neg_mul_norm_sq`: Theorem 3.5 (`thm:3-2`),
  proving that for any injective map $\Phi : X \to \mathcal{H}$ into a Hilbert space and any
  $t > 0$, both $\exp(t \langle \Phi(y), \Phi(x) \rangle_{\mathcal{H}})$ and
  $\exp(-t \|\Phi(x) - \Phi(y)\|_{\mathcal{H}}^2)$ are strictly positive definite.
- `Papers.«arxiv-2208.02980».strictPositivity_nonvacuity_witness`: unconditional joint witness on
  $\mathbb{C}$ and `EuclideanSpace ℝ (Fin 2)` simultaneously inhabiting Lemma 3.1, Theorem 3.3,
  Lemma 3.4, and Theorem 3.5.
-/

public section

namespace Papers.arxiv_2208_02980

open ComplexConjugate Filter
open scoped ComplexOrder ENNReal InnerProductSpace LinearPMap Matrix Topology

/-! ### Multiplication operator $M_\psi$ on $\varphi(\mathcal{H}_k)$ (Lemma 3.1) -/

section MultiplicationOperator

variable {𝕜 H X : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable [RKHS 𝕜 H X 𝕜]
variable (H) (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n)

/-- Maximal multiplication domain
$\{f \in \varphi(\mathcal{H}_k) : \psi f \in \varphi(\mathcal{H}_k)\}$
for $\psi \in \mathcal{H}_k$. -/
noncomputable def multOpDomain
    (ha_sum : ∀ x, Summable (fun n => a n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (ψ : H) : Submodule 𝕜 (PhiRKHS 𝕜 H X a ha_pos ha_sum) where
  carrier := {f | ∃ g : PhiRKHS 𝕜 H X a ha_pos ha_sum, ∀ x : X, g x = ψ x * f x}
  zero_mem' := ⟨0, fun x => by simp only [RKHS.coe_zero, Pi.zero_apply, mul_zero]⟩
  add_mem' := by
    rintro f₁ f₂ ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
    refine ⟨g₁ + g₂, fun x => ?_⟩
    rw [RKHS.coe_add, Pi.add_apply, RKHS.coe_add, Pi.add_apply, hg₁ x, hg₂ x, mul_add]
  smul_mem' := by
    rintro c f ⟨g, hg⟩
    refine ⟨c • g, fun x => ?_⟩
    rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
      hg x]
    ring

@[simp]
theorem mem_multOpDomain_iff
    (ha_sum : ∀ x, Summable (fun n => a n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (ψ : H) (f : PhiRKHS 𝕜 H X a ha_pos ha_sum) :
    f ∈ multOpDomain H a ha_pos ha_sum ψ ↔
      ∃ g : PhiRKHS 𝕜 H X a ha_pos ha_sum, ∀ x : X, g x = ψ x * f x :=
  Iff.rfl

/-- The unbounded multiplication operator $M_\psi$ with symbol $\psi \in \mathcal{H}_k$ acting on
$\varphi(\mathcal{H}_k)$. -/
noncomputable def multOp
    (ha_sum : ∀ x, Summable (fun n => a n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (ψ : H) :
    PhiRKHS 𝕜 H X a ha_pos ha_sum →ₗ.[𝕜] PhiRKHS 𝕜 H X a ha_pos ha_sum where
  domain := multOpDomain H a ha_pos ha_sum ψ
  toFun :=
    { toFun := fun f => Classical.choose f.property
      map_add' := fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ => by
        refine RKHS.ext fun x => ?_
        have hu12 : (u₁ + u₂) ∈ multOpDomain H a ha_pos ha_sum ψ :=
          (multOpDomain H a ha_pos ha_sum ψ).add_mem hu₁ hu₂
        change (Classical.choose hu12) x = (Classical.choose hu₁ + Classical.choose hu₂) x
        calc (Classical.choose hu12) x
            = ψ x * (u₁ + u₂) x := Classical.choose_spec hu12 x
          _ = ψ x * (u₁ x + u₂ x) := by rw [RKHS.coe_add, Pi.add_apply]
          _ = ψ x * u₁ x + ψ x * u₂ x := by ring
          _ = (Classical.choose hu₁) x + (Classical.choose hu₂) x := by
              rw [Classical.choose_spec hu₁ x, Classical.choose_spec hu₂ x]
          _ = (Classical.choose hu₁ + Classical.choose hu₂) x := by
              rw [RKHS.coe_add, Pi.add_apply]
      map_smul' := fun c ⟨u, hu⟩ => by
        refine RKHS.ext fun x => ?_
        have hcu : (c • u) ∈ multOpDomain H a ha_pos ha_sum ψ :=
          (multOpDomain H a ha_pos ha_sum ψ).smul_mem c hu
        change (Classical.choose hcu) x = (c • Classical.choose hu) x
        calc (Classical.choose hcu) x
            = ψ x * (c • u) x := Classical.choose_spec hcu x
          _ = ψ x * (c * u x) := by rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
          _ = c * (ψ x * u x) := by ring
          _ = c * (Classical.choose hu) x := by rw [Classical.choose_spec hu x]
          _ = (c • Classical.choose hu) x := by
              rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul] }

theorem multOp_apply
    (ha_sum : ∀ x, Summable (fun n => a n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (ψ : H) (f : (multOp H a ha_pos ha_sum ψ).domain) (x : X) :
    multOp H a ha_pos ha_sum ψ f x = ψ x * (f : PhiRKHS 𝕜 H X a ha_pos ha_sum) x :=
  Classical.choose_spec f.property x

theorem gammaProjection_fockTrunc_mem_multOpDomain
    (ha_sum : ∀ x, Summable (fun n => a n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (ψ : H) (N : ℕ) (F : FockSpace 𝕜 H X a ha_pos) :
    gammaProjection 𝕜 H X a ha_pos ha_sum (fockTrunc N F) ∈
      (multOp H a ha_pos ha_sum ψ).domain := by
  let G : FockSpace 𝕜 H X a ha_pos :=
    ∑ n ∈ Finset.range (N + 1),
      lp.single (2 : ℝ≥0∞) (n + 1)
        (⟨((a n / a (n + 1) : ℝ) : 𝕜) • mulDiag 𝕜 H X n ψ (F n).val⟩ :
          WeightedDiag 𝕜 (DiagRKHS 𝕜 H X) a ha_pos (n + 1))
  refine ⟨gammaProjection 𝕜 H X a ha_pos ha_sum G, fun x => ?_⟩
  rw [gammaProjection_apply, gammaCLM_apply, gammaProjection_apply, gammaCLM_apply]
  have hG_eq : ∀ m : ℕ, (a m : 𝕜) * (G m).val x =
      if m ∈ Finset.image (· + 1) (Finset.range (N + 1)) then
        (a (m - 1) : 𝕜) * (ψ x * (F (m - 1)).val x)
      else 0 := by
    intro m
    by_cases hm : m ∈ Finset.image (· + 1) (Finset.range (N + 1))
    · simp only [hm, ↓reduceIte]
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      have hval : (G (n + 1)).val =
          ((a n / a (n + 1) : ℝ) : 𝕜) • mulDiag 𝕜 H X n ψ (F n).val := by
        dsimp only [G]
        rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single n]
        · simp [lp.single_apply]
        · intro k _ hkn
          have hne : k + 1 ≠ n + 1 := Nat.succ_injective.ne hkn
          simp [lp.single_apply, Pi.single_eq_of_ne hne.symm]
        · intro hnot
          exact absurd hn hnot
      rw [hval, Nat.add_sub_cancel, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, mulDiag_apply]
      have hcoeff : (a (n + 1) : 𝕜) * ((a n / a (n + 1) : ℝ) : 𝕜) = (a n : 𝕜) := by
        rw [← RCLike.ofReal_mul, mul_div_cancel₀ _ (ha_pos (n + 1)).ne']
      rw [← mul_assoc, hcoeff]
    · simp only [hm, ↓reduceIte]
      have hval0 : (G m).val = 0 := by
        dsimp only [G]
        rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_zero]
        · exact WeightedDiag.val_zero
        · intro n hn
          have hne : n + 1 ≠ m := fun h => hm (Finset.mem_image.mpr ⟨n, hn, h⟩)
          simp [lp.single_apply, hne]
      rw [hval0, RKHS.coe_zero, Pi.zero_apply, mul_zero]
  simp_rw [hG_eq]
  rw [tsum_eq_sum (s := Finset.image (· + 1) (Finset.range (N + 1)))]
  · rw [Finset.sum_image (fun i _ j _ h => Nat.succ_injective h)]
    have htrunc : (∑' n : ℕ, (a n : 𝕜) * (fockTrunc N F n).val x) =
        ∑ n ∈ Finset.range (N + 1), (a n : 𝕜) * (F n).val x := by
      rw [tsum_eq_sum (s := Finset.range (N + 1))]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        rw [fockTrunc_apply_of_le N F hnN]
      · intro n hn
        have hnN : N < n := Nat.not_le.mp (fun h => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
        rw [fockTrunc_apply_of_gt N F hnN, WeightedDiag.val_zero, RKHS.coe_zero, Pi.zero_apply,
          mul_zero]
    rw [htrunc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hmem : n + 1 ∈ Finset.image (· + 1) (Finset.range (N + 1)) :=
      Finset.mem_image_of_mem _ hn
    simp only [hmem, ↓reduceIte, Nat.succ_sub_one]
    ring
  · intro m hm
    simp only [hm, ↓reduceIte]

/-- Lemma 3.1 (Seto): $M_\psi$ is densely defined in $\varphi(\mathcal{H}_k)$ for every
$\psi \in \mathcal{H}_k$. -/
theorem dense_multOp_domain
    (ha_sum : ∀ x, Summable (fun n => a n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (ψ : H) :
    Dense ((multOp H a ha_pos ha_sum ψ).domain : Set (PhiRKHS 𝕜 H X a ha_pos ha_sum)) := by
  rw [dense_iff_closure_eq]
  ext f
  simp only [Set.mem_univ, iff_true]
  have hproj : gammaProjection 𝕜 H X a ha_pos ha_sum (phiRKHStoFock 𝕜 H X a ha_pos ha_sum f) = f :=
    gammaProjection_phiRKHStoFock ha_sum f
  have htend : Tendsto
      (fun N => gammaProjection 𝕜 H X a ha_pos ha_sum
        (fockTrunc N (phiRKHStoFock 𝕜 H X a ha_pos ha_sum f)))
      atTop (𝓝 f) := by
    conv_rhs => rw [← hproj]
    exact ((gammaProjection 𝕜 H X a ha_pos ha_sum).continuous.tendsto
      (phiRKHStoFock 𝕜 H X a ha_pos ha_sum f)).comp
      (tendsto_fockTrunc (phiRKHStoFock 𝕜 H X a ha_pos ha_sum f))
  exact mem_closure_of_tendsto htend (Eventually.of_forall fun N =>
    gammaProjection_fockTrunc_mem_multOpDomain H a ha_pos ha_sum ψ N
      (phiRKHStoFock 𝕜 H X a ha_pos ha_sum f))

/-- Lemma 3.1 (Seto): every reproducing kernel vector $\varphi(k_x)$ lies in the domain of the
adjoint $M_\psi^*$. -/
theorem mem_adjoint_multOp_domain_kerFun
    (ha_sum : ∀ x, Summable (fun n => a n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (ψ : H) (x : X) :
    RKHS.kerFun (PhiRKHS 𝕜 H X a ha_pos ha_sum) x 1 ∈
      (multOp H a ha_pos ha_sum ψ)†.domain := by
  refine LinearPMap.mem_adjoint_domain_of_exists _
    ⟨starRingEnd 𝕜 (ψ x) • RKHS.kerFun (PhiRKHS 𝕜 H X a ha_pos ha_sum) x 1, fun f => ?_⟩
  rw [inner_smul_left, starRingEnd_self_apply, RKHS.kerFun_inner, RKHS.kerFun_inner]
  simp only [RCLike.inner_apply, map_one, mul_one]
  exact (multOp_apply H a ha_pos ha_sum ψ f x).symm

/-- Lemma 3.1 (Seto): every reproducing kernel vector $\varphi(k_x)$ is an eigenvector of
$M_\psi^*$ with eigenvalue $\overline{\psi(x)}$. -/
theorem adjoint_multOp_kerFun
    (ha_sum : ∀ x, Summable (fun n => a n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (ψ : H) (x : X) :
    (multOp H a ha_pos ha_sum ψ)†
      ⟨RKHS.kerFun (PhiRKHS 𝕜 H X a ha_pos ha_sum) x 1,
        mem_adjoint_multOp_domain_kerFun H a ha_pos ha_sum ψ x⟩ =
      starRingEnd 𝕜 (ψ x) • RKHS.kerFun (PhiRKHS 𝕜 H X a ha_pos ha_sum) x 1 := by
  refine LinearPMap.adjoint_apply_eq (dense_multOp_domain H a ha_pos ha_sum ψ) _ fun f => ?_
  rw [inner_smul_left, starRingEnd_self_apply, RKHS.kerFun_inner, RKHS.kerFun_inner]
  simp only [RCLike.inner_apply, map_one, mul_one]
  exact (multOp_apply H a ha_pos ha_sum ψ f x).symm

/-- Non-degeneracy of the reproducing kernel eigenfunctions $\varphi(k_x)$ in
$\varphi(\mathcal{H}_k)$: because $\varphi(\mathcal{H}_k)$ contains the nonzero constant function
$a_0 \cdot 1$, $\varphi(k_x) \neq 0$ for every $x \in X$. -/
theorem kerFun_phiRKHS_ne_zero
    (ha_sum : ∀ x, Summable (fun n => a n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (x : X) :
    RKHS.kerFun (PhiRKHS 𝕜 H X a ha_pos ha_sum) x 1 ≠ 0 := by
  intro hzero
  have hinner :
      ⟪RKHS.kerFun (PhiRKHS 𝕜 H X a ha_pos ha_sum) x 1,
        constOnePhiRKHS 𝕜 H X a ha_pos ha_sum⟫_𝕜 = 0 := by
    rw [hzero, inner_zero_left]
  rw [inner_phiRKHS_kerFun, constOnePhiRKHS_apply] at hinner
  exact RCLike.ofReal_ne_zero.mpr (ha_pos 0).ne' hinner

/-- Lemma 3.1 (Seto): the adjoint $M_\psi^*$ is densely defined because its domain contains all
reproducing kernel vectors $\varphi(k_x)$. -/
theorem dense_adjoint_multOp_domain
    (ha_sum : ∀ x, Summable (fun n => a n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (ψ : H) :
    Dense ((multOp H a ha_pos ha_sum ψ)†.domain : Set (PhiRKHS 𝕜 H X a ha_pos ha_sum)) := by
  let S := Submodule.span 𝕜
    (Set.range fun x : X => RKHS.kerFun (PhiRKHS 𝕜 H X a ha_pos ha_sum) x 1)
  have hle : S ≤ (multOp H a ha_pos ha_sum ψ)†.domain := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    exact mem_adjoint_multOp_domain_kerFun H a ha_pos ha_sum ψ x
  have hker_le : Submodule.span 𝕜
      {u : PhiRKHS 𝕜 H X a ha_pos ha_sum |
        ∃ x, ∃ v : 𝕜, RKHS.kerFun (PhiRKHS 𝕜 H X a ha_pos ha_sum) x v = u} ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, v, rfl⟩
    have hv : RKHS.kerFun (PhiRKHS 𝕜 H X a ha_pos ha_sum) x v =
        v • RKHS.kerFun (PhiRKHS 𝕜 H X a ha_pos ha_sum) x 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hv]
    exact S.smul_mem v (Submodule.subset_span ⟨x, rfl⟩)
  have htop : (multOp H a ha_pos ha_sum ψ)†.domain.topologicalClosure = ⊤ := by
    rw [eq_top_iff,
      ← RKHS.kerFun_dense (𝕜 := 𝕜) (H := PhiRKHS 𝕜 H X a ha_pos ha_sum) (X := X) (V := 𝕜)]
    exact Submodule.topologicalClosure_mono (hker_le.trans hle)
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr htop

/-- Lemma 3.1 (Seto): the adjoint operator $M_\psi^*$ is closed in $\varphi(\mathcal{H}_k)$. -/
theorem isClosed_adjoint_multOp
    (ha_sum : ∀ x, Summable (fun n => a n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (ψ : H) :
    (multOp H a ha_pos ha_sum ψ)†.IsClosed :=
  LinearPMap.adjoint_isClosed (dense_multOp_domain H a ha_pos ha_sum ψ)

/-- Lemma 3.1 (Seto): for every $\psi \in \mathcal{H}_k$, the multiplication operator $M_\psi$ is
closable in $\varphi(\mathcal{H}_k)$. -/
theorem isClosable_multOp
    (ha_sum : ∀ x, Summable (fun n => a n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (ψ : H) :
    (multOp H a ha_pos ha_sum ψ).IsClosable := by
  have hT := dense_multOp_domain H a ha_pos ha_sum ψ
  have hTadj := dense_adjoint_multOp_domain H a ha_pos ha_sum ψ
  refine LinearPMap.isClosable_iff_exists_closed_extension.mpr
    ⟨(multOp H a ha_pos ha_sum ψ)††, LinearPMap.adjoint_isClosed hTadj, ?_⟩
  exact LinearPMap.IsFormalAdjoint.le_adjoint hTadj (LinearPMap.adjoint_isFormalAdjoint hT)

/-! ### Theorem 3.3: Strict positivity of $\varphi(k)$ under finite separation -/

include ha_pos in
/-- Theorem 3.3 (Seto): if $X$ is finitely separated by $\mathcal{H}_k$, then $\varphi(k)$ is
strictly positive definite. -/
theorem isStrictlyPosDef_powerSeriesKernel_of_isFinitelySeparated
    (ha_sum : ∀ x, Summable (fun n => a n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (hsep : IsFinitelySeparated 𝕜 H X) :
    Matrix.IsStrictlyPosDef
      (fun x y => TauCeti.powerSeriesKernel a (fun u v => RKHS.kernel H u v 1) x y) := by
  have hker_eq : (fun x y => TauCeti.powerSeriesKernel a (fun u v => RKHS.kernel H u v 1) x y) =
      fun x y => RKHS.kernel (PhiRKHS 𝕜 H X a ha_pos ha_sum) x y 1 := by
    ext x y
    exact (kernel_phiRKHS ha_sum x y).symm
  rw [hker_eq]
  refine isStrictlyPosDef_of_rkhs_linearIndependent (𝕜 := 𝕜)
    (H := PhiRKHS 𝕜 H X a ha_pos ha_sum) fun {n} {x} hx => ?_
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [isFinitelySeparated_def] at hsep
  obtain ⟨ψ, hψ⟩ := hsep n x hx
  let v : Fin n → 𝕜 := fun j => starRingEnd 𝕜 (ψ (x j))
  have hv : Function.Injective v := fun i j hij => hψ ((starRingEnd 𝕜).injective hij)
  have hstep : ∀ d : Fin n → 𝕜,
      (∑ j : Fin n, d j • RKHS.kerFun (PhiRKHS 𝕜 H X a ha_pos ha_sum) (x j) 1 = 0) →
      ∑ j : Fin n, (v j * d j) • RKHS.kerFun (PhiRKHS 𝕜 H X a ha_pos ha_sum) (x j) 1 = 0 := by
    intro d hd
    let u : (multOp H a ha_pos ha_sum ψ)†.domain :=
      ∑ j : Fin n, d j •
        (⟨RKHS.kerFun (PhiRKHS 𝕜 H X a ha_pos ha_sum) (x j) 1,
          mem_adjoint_multOp_domain_kerFun H a ha_pos ha_sum ψ (x j)⟩ :
          (multOp H a ha_pos ha_sum ψ)†.domain)
    have hu0 : u = 0 := by
      apply Subtype.ext
      simpa [u] using hd
    have hmap : (multOp H a ha_pos ha_sum ψ)†.toFun
        (∑ j : Fin n, d j •
          (⟨RKHS.kerFun (PhiRKHS 𝕜 H X a ha_pos ha_sum) (x j) 1,
            mem_adjoint_multOp_domain_kerFun H a ha_pos ha_sum ψ (x j)⟩ :
            (multOp H a ha_pos ha_sum ψ)†.domain)) = 0 := by
      change (multOp H a ha_pos ha_sum ψ)† u = 0
      rw [hu0]
      exact map_zero _
    rw [map_sum] at hmap
    simpa only [LinearPMap.toFun_eq_coe, map_smul, adjoint_multOp_kerFun, smul_smul,
      mul_comm] using hmap
  have hpow : ∀ m : ℕ,
      ∑ j : Fin n, (v j ^ m * c j) • RKHS.kerFun (PhiRKHS 𝕜 H X a ha_pos ha_sum) (x j) 1 =
        0 := by
    intro m
    induction m with
    | zero => simpa using hc
    | succ m ih =>
        have h1 := hstep (fun j => v j ^ m * c j) ih
        simpa only [pow_succ', mul_assoc] using h1
  let M : Matrix (Fin n) (Fin n) 𝕜 := (Matrix.vandermonde v)ᵀ
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde, Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    exact sub_ne_zero.mpr (hv.ne hij.symm)
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (Ne.isUnit hdet)
  intro j₀
  have hvanish : c j₀ • RKHS.kerFun (PhiRKHS 𝕜 H X a ha_pos ha_sum) (x j₀) 1 = 0 := by
    refine RKHS.ext fun y => ?_
    let w : Fin n → 𝕜 := fun j =>
      c j * RKHS.kerFun (PhiRKHS 𝕜 H X a ha_pos ha_sum) (x j) 1 y
    have hMw : M.mulVec w = 0 := by
      ext i
      simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
        Pi.zero_apply, w]
      have hev := congrArg (fun f : PhiRKHS 𝕜 H X a ha_pos ha_sum => RKHS.coeCLM 𝕜 f y) (hpow i.1)
      rw [map_sum, Finset.sum_apply, map_zero, Pi.zero_apply] at hev
      have hterm_ev : ∀ j : Fin n,
          RKHS.coeCLM 𝕜 ((v j ^ i.1 * c j) •
            RKHS.kerFun (𝕜 := 𝕜) (V := 𝕜) (PhiRKHS 𝕜 H X a ha_pos ha_sum) (x j) 1) y =
            (v j ^ i.1 * c j) *
              RKHS.kerFun (𝕜 := 𝕜) (V := 𝕜) (PhiRKHS 𝕜 H X a ha_pos ha_sum) (x j) 1 y := by
        intro j
        rw [(RKHS.coeCLM 𝕜).map_smul, Pi.smul_apply, smul_eq_mul]
        rfl
      simp_rw [hterm_ev] at hev
      rw [← hev]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hw0 : w = 0 := by
      calc
        w = (1 : Matrix (Fin n) (Fin n) 𝕜).mulVec w := (Matrix.one_mulVec w).symm
        _ = (M⁻¹ * M).mulVec w := by rw [hinv]
        _ = M⁻¹.mulVec (M.mulVec w) := (Matrix.mulVec_mulVec w M⁻¹ M).symm
        _ = 0 := by rw [hMw, Matrix.mulVec_zero]
    have hwj₀ : w j₀ = 0 := congrFun hw0 j₀
    rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, RKHS.coe_zero, Pi.zero_apply]
    exact hwj₀
  exact (smul_eq_zero.mp hvanish).resolve_right (kerFun_phiRKHS_ne_zero H a ha_pos ha_sum (x j₀))

end MultiplicationOperator

/-- Theorem 3.3 (Seto, kernel-first form): if `k` is a positive-semidefinite kernel whose canonical
Kolmogorov RKHS `KernelRKHS hk` finitely separates `X`, then `TauCeti.powerSeriesKernel a k` is
strictly positive definite. -/
theorem isStrictlyPosDef_powerSeriesKernel
    {𝕜 X : Type*} [RCLike 𝕜] {k : X → X → 𝕜} (hk : Matrix.PosSemidef k)
    (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n)
    (ha_sum : ∀ x, Summable (fun n => a n * (RCLike.re (k x x)) ^ n))
    (hsep : IsFinitelySeparated 𝕜 (KernelRKHS hk) X) :
    Matrix.IsStrictlyPosDef (TauCeti.powerSeriesKernel a k) := by
  have ha_sum' : ∀ x, Summable
      (fun n => a n * (RCLike.re (RKHS.kernel (KernelRKHS hk) x x 1)) ^ n) := by
    intro x
    simpa only [kernel_kernelRKHS hk] using ha_sum x
  have hspd := isStrictlyPosDef_powerSeriesKernel_of_isFinitelySeparated
    (KernelRKHS hk) a ha_pos ha_sum' hsep
  have heq : TauCeti.powerSeriesKernel a k =
      fun x y => TauCeti.powerSeriesKernel a
        (fun u v => RKHS.kernel (KernelRKHS hk) u v 1) x y := by
    ext x y
    simp only [kernel_kernelRKHS hk]
  rw [heq]
  exact hspd

/-! ### Exponential kernels and injective Hilbert embeddings (Lemma 3.4 and Theorem 3.5) -/

section ExponentialKernels

private theorem isStrictlyPosDef_diag_scale {𝕜 X : Type*} [RCLike 𝕜]
    {K : X → X → 𝕜} (hK : Matrix.IsStrictlyPosDef K) (g : X → 𝕜) (hg : ∀ x, g x ≠ 0) :
    Matrix.IsStrictlyPosDef (fun x y => conj (g x) * K x y * g y) := by
  rw [Matrix.isStrictlyPosDef_iff_sum_pos] at hK ⊢
  refine ⟨fun x y => ?_, fun n x hx c hc => ?_⟩
  · simp [hK.1 x y, mul_comm, mul_left_comm]
  · let c' : Fin n → 𝕜 := fun i => g (x i) * c i
    have hc' : c' ≠ 0 := by
      intro h
      apply hc
      ext i
      exact mul_left_cancel₀ (hg (x i)) (by simpa [c'] using congrFun h i)
    have hpos := hK.2 n x hx c' hc'
    have hsum : (∑ i, ∑ j, conj (c' i) * K (x i) (x j) * c' j) =
        ∑ i, ∑ j, conj (c i) * (conj (g (x i)) * K (x i) (x j) * g (x j)) * c j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [c', map_mul]
      ring
    rwa [hsum] at hpos

/-- Lemma 3.4 (Seto): if $\exp(t k)$ is strictly positive definite, then so is
$\exp(-t \|k_x - k_y\|_{\mathcal{H}_k}^2)$ (as a complex-valued kernel). -/
theorem isStrictlyPosDef_exp_neg_mul_norm_sq_kerFun_complex
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H X ℂ] {t : ℝ}
    (hexp : Matrix.IsStrictlyPosDef (fun x y => Complex.exp ((t : ℂ) * RKHS.kernel H x y 1))) :
    Matrix.IsStrictlyPosDef
      (fun x y => Complex.exp ((-t : ℂ) * ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ ^ 2)) := by
  have hconj := hexp.conj
  have hhad : Matrix.IsStrictlyPosDef
      (fun x y => conj (Complex.exp ((t : ℂ) * RKHS.kernel H x y 1)) *
        Complex.exp ((t : ℂ) * RKHS.kernel H x y 1)) :=
    hconj.hadamard_posSemidef hexp.posSemidef hexp.re_diag_pos
  have hscale := isStrictlyPosDef_diag_scale hhad
    (fun x => Complex.exp ((-t : ℂ) * ‖RKHS.kerFun H x 1‖ ^ 2))
    (fun x => Complex.exp_ne_zero _)
  have heq : (fun x y => Complex.exp ((-t : ℂ) * ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ ^ 2)) =
      fun x y =>
        conj (Complex.exp ((-t : ℂ) * ‖RKHS.kerFun H x 1‖ ^ 2)) *
          (conj (Complex.exp ((t : ℂ) * RKHS.kernel H x y 1)) *
            Complex.exp ((t : ℂ) * RKHS.kernel H x y 1)) *
          Complex.exp ((-t : ℂ) * ‖RKHS.kerFun H y 1‖ ^ 2) := by
    ext x y
    rw [← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    have hnorm : (‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ ^ 2 : ℂ) =
        (‖RKHS.kerFun H x 1‖ ^ 2 : ℂ) -
          2 * (RCLike.re ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_ℂ : ℂ) +
          (‖RKHS.kerFun H y 1‖ ^ 2 : ℂ) := by
      exact_mod_cast norm_sub_sq (𝕜 := ℂ) (RKHS.kerFun H x 1) (RKHS.kerFun H y 1)
    have hinner : ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_ℂ = RKHS.kernel H x y 1 := by
      rw [RKHS.kerFun_inner, RKHS.kerFun_apply]
      simp only [RCLike.inner_apply, map_one, mul_one]
    have hre2 : 2 * (RCLike.re (RKHS.kernel H x y 1) : ℂ) =
        RKHS.kernel H x y 1 + conj (RKHS.kernel H x y 1) := by
      rw [RCLike.re_to_complex, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
      exact (Complex.add_conj (RKHS.kernel H x y 1)).symm
    rw [hnorm, hinner, hre2]
    simp only [map_mul, map_neg, map_pow, Complex.conj_ofReal]
    ring
  rw [heq]
  exact hscale

/-- Lemma 3.4 (Seto, real-valued form): if $\exp(t k)$ is strictly positive definite, then the
real-valued Gaussian-type kernel $\exp(-t \|k_x - k_y\|_{\mathcal{H}_k}^2)$ is strictly positive
definite. -/
theorem isStrictlyPosDef_exp_neg_mul_norm_sq_kerFun
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H X ℂ] {t : ℝ}
    (hexp : Matrix.IsStrictlyPosDef (fun x y => Complex.exp ((t : ℂ) * RKHS.kernel H x y 1))) :
    Matrix.IsStrictlyPosDef
      (fun x y => Real.exp (-t * ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ ^ 2)) := by
  have hcomp := isStrictlyPosDef_exp_neg_mul_norm_sq_kerFun_complex hexp
  rw [← Matrix.isStrictlyPosDef_ofReal_iff (𝕜 := ℂ)]
  simpa [Complex.ofReal_exp] using hcomp

/-- Lemma 3.4 (Seto, real RKHS companion): if $\exp(t k)$ is strictly positive definite for a
real RKHS, then $\exp(-t \|k_x - k_y\|_{\mathcal{H}_k}^2)$ is strictly positive definite. -/
theorem isStrictlyPosDef_exp_neg_mul_norm_sq_kerFun_real
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {t : ℝ}
    (hexp : Matrix.IsStrictlyPosDef (fun x y => Real.exp (t * RKHS.kernel H x y 1))) :
    Matrix.IsStrictlyPosDef
      (fun x y => Real.exp (-t * ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ ^ 2)) := by
  have hhad : Matrix.IsStrictlyPosDef
      (fun x y => Real.exp (t * RKHS.kernel H x y 1) * Real.exp (t * RKHS.kernel H x y 1)) :=
    hexp.hadamard_posSemidef hexp.posSemidef hexp.re_diag_pos
  have hscale := isStrictlyPosDef_diag_scale hhad
    (fun x => Real.exp (-t * ‖RKHS.kerFun H x 1‖ ^ 2))
    (fun x => Real.exp_ne_zero _)
  have heq : (fun x y => Real.exp (-t * ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ ^ 2)) =
      fun x y =>
        conj (Real.exp (-t * ‖RKHS.kerFun H x 1‖ ^ 2)) *
          (Real.exp (t * RKHS.kernel H x y 1) * Real.exp (t * RKHS.kernel H x y 1)) *
          Real.exp (-t * ‖RKHS.kerFun H y 1‖ ^ 2) := by
    ext x y
    simp only [starRingEnd_apply, star_trivial, ← Real.exp_add]
    congr 1
    have hnorm : ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ ^ 2 =
        ‖RKHS.kerFun H x 1‖ ^ 2 - 2 * ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_ℝ +
          ‖RKHS.kerFun H y 1‖ ^ 2 :=
      norm_sub_sq_real (RKHS.kerFun H x 1) (RKHS.kerFun H y 1)
    have hinner : ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_ℝ = RKHS.kernel H x y 1 := by
      rw [RKHS.kerFun_inner, RKHS.kerFun_apply]
      simp only [RCLike.inner_apply, map_one, mul_one]
    rw [hnorm, hinner]
    ring
  rw [heq]
  exact hscale

/-- Any injective map $\Phi : X \to \mathcal{H}$ into a Hilbert space makes $X$ finitely
separated by the RKHS of $k(x, y) = \langle \Phi(y), \Phi(x) \rangle_{\mathcal{H}}$. -/
theorem isFinitelySeparated_kernelRKHS_inner
    {𝕜 H X : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {Φ : X → H} (hΦ : Function.Injective Φ) :
    IsFinitelySeparated 𝕜 (KernelRKHS (posSemidef_inner_swap (𝕜 := 𝕜) Φ)) X := by
  let Hk := KernelRKHS (posSemidef_inner_swap (𝕜 := 𝕜) Φ)
  rw [isFinitelySeparated_def]
  intro n x hx
  obtain ⟨z, _, hz⟩ := exists_linearFunctional_injective (𝕜 := 𝕜) (hΦ.comp hx)
  let M : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range fun j : Fin n => Φ (x j))
  have : FiniteDimensional 𝕜 M :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  let zM : H := (M.orthogonalProjectionOnto z : H)
  have hzM_mem : zM ∈ M := (M.orthogonalProjectionOnto z).property
  obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hzM_mem
  rw [Finsupp.sum_fintype d (fun i a => a • Φ (x i)) (fun _ => zero_smul _ _)] at hd
  let c : Fin n → 𝕜 := fun m => starRingEnd 𝕜 (d m)
  refine ⟨∑ j : Fin n, c j • RKHS.kerFun (𝕜 := 𝕜) (V := 𝕜) Hk (x j) 1, fun i j hij => ?_⟩
  have hev : ∀ l : Fin n,
      (∑ m : Fin n, c m • RKHS.kerFun (𝕜 := 𝕜) (V := 𝕜) Hk (x m) 1) (x l) =
        ⟪z, Φ (x l)⟫_𝕜 := by
    intro l
    have hcl : (∑ m : Fin n, c m • RKHS.kerFun (𝕜 := 𝕜) (V := 𝕜) Hk (x m) 1) (x l) =
        ∑ m : Fin n, c m * RKHS.kerFun (𝕜 := 𝕜) (V := 𝕜) Hk (x m) 1 (x l) := by
      change RKHS.coeCLM (𝕜 := 𝕜) (V := 𝕜)
          (∑ m : Fin n, c m • RKHS.kerFun (𝕜 := 𝕜) (V := 𝕜) Hk (x m) 1) (x l) =
        ∑ m : Fin n, c m * RKHS.coeCLM (𝕜 := 𝕜) (V := 𝕜)
          (RKHS.kerFun (𝕜 := 𝕜) (V := 𝕜) Hk (x m) 1) (x l)
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [hcl]
    have hker : ∀ m : Fin n,
        RKHS.kerFun (𝕜 := 𝕜) (V := 𝕜) Hk (x m) 1 (x l) = ⟪Φ (x m), Φ (x l)⟫_𝕜 := fun m => by
      rw [kerFun_kernelRKHS_apply]
    simp_rw [hker, c, ← inner_smul_left, ← sum_inner, hd]
    have hmeml : Φ (x l) ∈ M := Submodule.subset_span (Set.mem_range.mpr ⟨l, rfl⟩)
    have horth : ⟪z - zM, Φ (x l)⟫_𝕜 = 0 :=
      Submodule.inner_left_of_mem_orthogonal hmeml (Submodule.sub_starProjection_mem_orthogonal z)
    exact (sub_eq_zero.mp (by simpa [inner_sub_left] using horth)).symm
  dsimp only at hij
  rw [hev i, hev j] at hij
  exact hz hij

/-- Theorem 3.5 (Seto, first part): if $\Phi : X \to \mathcal{H}$ is an injective map into a
complex inner-product space and $t > 0$, then
$\exp(t \langle \Phi(y), \Phi(x) \rangle_{\mathcal{H}})$ is strictly positive definite. -/
theorem isStrictlyPosDef_exp_mul_inner_complex
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Φ : X → H} (hΦ : Function.Injective Φ) {t : ℝ} (ht : 0 < t) :
    Matrix.IsStrictlyPosDef (fun x y => Complex.exp ((t : ℂ) * ⟪Φ y, Φ x⟫_ℂ)) := by
  let hk := posSemidef_inner_swap (𝕜 := ℂ) Φ
  let Hk := KernelRKHS hk
  let a : ℕ → ℝ := fun n => t ^ n / (n.factorial : ℝ)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n =>
    div_pos (pow_pos ht n) (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have ha_sum : ∀ x : X,
      Summable (fun n => a n * (RCLike.re (RKHS.kernel (𝕜 := ℂ) (V := ℂ) Hk x x 1)) ^ n) := by
    intro x
    have hterm : ∀ n : ℕ, a n * (RCLike.re (RKHS.kernel (𝕜 := ℂ) (V := ℂ) Hk x x 1)) ^ n =
        (t * RCLike.re (RKHS.kernel (𝕜 := ℂ) (V := ℂ) Hk x x 1)) ^ n / (n.factorial : ℝ) :=
      fun n => by simp only [a, div_mul_eq_mul_div, mul_pow]
    simp_rw [hterm]
    exact Real.summable_pow_div_factorial _
  have hphi := isStrictlyPosDef_powerSeriesKernel_of_isFinitelySeparated Hk a ha_pos ha_sum
    (isFinitelySeparated_kernelRKHS_inner hΦ)
  have heq : (fun x y => Complex.exp ((t : ℂ) * ⟪Φ y, Φ x⟫_ℂ)) =
      fun x y =>
        TauCeti.powerSeriesKernel a (fun u v => RKHS.kernel (𝕜 := ℂ) (V := ℂ) Hk u v 1) x y := by
    ext x y
    rw [TauCeti.powerSeriesKernel_def, kernel_kernelRKHS]
    have hterm : ∀ n : ℕ, RCLike.ofReal (a n) * ⟪Φ y, Φ x⟫_ℂ ^ n =
        ((t : ℂ) * ⟪Φ y, Φ x⟫_ℂ) ^ n / (n.factorial : ℂ) := fun n => by
      simp [a, div_mul_eq_mul_div, mul_pow]
    simp_rw [hterm]
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [heq]
  exact hphi

/-- Theorem 3.5 (Seto, first part, conjugate inner-product order): if $\Phi : X \to \mathcal{H}$
is injective into a complex inner-product space and $t > 0$, then
$\exp(t \langle \Phi(x), \Phi(y) \rangle_{\mathcal{H}})$ is strictly positive definite. -/
theorem isStrictlyPosDef_exp_mul_inner_complex_conj
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Φ : X → H} (hΦ : Function.Injective Φ) {t : ℝ} (ht : 0 < t) :
    Matrix.IsStrictlyPosDef (fun x y => Complex.exp ((t : ℂ) * ⟪Φ x, Φ y⟫_ℂ)) := by
  have heq : (fun x y => Complex.exp ((t : ℂ) * ⟪Φ x, Φ y⟫_ℂ)) =
      fun x y => conj (Complex.exp ((t : ℂ) * ⟪Φ y, Φ x⟫_ℂ)) := by
    ext x y
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, inner_conj_symm]
  rw [heq]
  exact (isStrictlyPosDef_exp_mul_inner_complex hΦ ht).conj

/-- Theorem 3.5 (Seto, second part, complex inner-product space): if $\Phi : X \to \mathcal{H}$
is injective and $t > 0$, then $\exp(-t \|\Phi(x) - \Phi(y)\|_{\mathcal{H}}^2)$ is strictly
positive definite. -/
theorem isStrictlyPosDef_exp_neg_mul_norm_sq_complex
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Φ : X → H} (hΦ : Function.Injective Φ) {t : ℝ} (ht : 0 < t) :
    Matrix.IsStrictlyPosDef (fun x y => Real.exp (-t * ‖Φ x - Φ y‖ ^ 2)) := by
  let hk := posSemidef_inner_swap (𝕜 := ℂ) Φ
  let Hk := KernelRKHS hk
  have hexp : Matrix.IsStrictlyPosDef
      (fun x y => Complex.exp ((t : ℂ) * RKHS.kernel (𝕜 := ℂ) (V := ℂ) Hk x y 1)) := by
    have heq : (fun x y => Complex.exp ((t : ℂ) * RKHS.kernel (𝕜 := ℂ) (V := ℂ) Hk x y 1)) =
        fun x y => Complex.exp ((t : ℂ) * ⟪Φ y, Φ x⟫_ℂ) := by
      ext x y
      rw [kernel_kernelRKHS]
    rw [heq]
    exact isStrictlyPosDef_exp_mul_inner_complex hΦ ht
  have hlem := isStrictlyPosDef_exp_neg_mul_norm_sq_kerFun hexp
  have heq : (fun x y => Real.exp (-t * ‖Φ x - Φ y‖ ^ 2)) =
      fun x y => Real.exp (-t * ‖RKHS.kerFun (𝕜 := ℂ) (V := ℂ) Hk x 1 -
        RKHS.kerFun (𝕜 := ℂ) (V := ℂ) Hk y 1‖ ^ 2) := by
    ext x y
    congr 2
    have h1 : ‖Φ x - Φ y‖ ^ 2 =
        ‖Φ x‖ ^ 2 - 2 * RCLike.re ⟪Φ x, Φ y⟫_ℂ + ‖Φ y‖ ^ 2 :=
      norm_sub_sq (𝕜 := ℂ) (Φ x) (Φ y)
    have h2 :
        ‖RKHS.kerFun (𝕜 := ℂ) (V := ℂ) Hk x 1 - RKHS.kerFun (𝕜 := ℂ) (V := ℂ) Hk y 1‖ ^ 2 =
        ‖RKHS.kerFun (𝕜 := ℂ) (V := ℂ) Hk x 1‖ ^ 2 -
          2 * RCLike.re
            ⟪RKHS.kerFun (𝕜 := ℂ) (V := ℂ) Hk x 1, RKHS.kerFun (𝕜 := ℂ) (V := ℂ) Hk y 1⟫_ℂ +
          ‖RKHS.kerFun (𝕜 := ℂ) (V := ℂ) Hk y 1‖ ^ 2 :=
      norm_sub_sq (𝕜 := ℂ) _ _
    have hnx : ‖RKHS.kerFun (𝕜 := ℂ) (V := ℂ) Hk x 1‖ ^ 2 = ‖Φ x‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
        ← rkhs_kernel_apply_one, kernel_kernelRKHS]
    have hny : ‖RKHS.kerFun (𝕜 := ℂ) (V := ℂ) Hk y 1‖ ^ 2 = ‖Φ y‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
        ← rkhs_kernel_apply_one, kernel_kernelRKHS]
    have hxy : RCLike.re ⟪RKHS.kerFun (𝕜 := ℂ) (V := ℂ) Hk x 1,
        RKHS.kerFun (𝕜 := ℂ) (V := ℂ) Hk y 1⟫_ℂ = RCLike.re ⟪Φ x, Φ y⟫_ℂ := by
      rw [RKHS.kerFun_inner, kerFun_kernelRKHS_apply]
      simp only [RCLike.inner_apply, map_one, mul_one]
      exact inner_re_symm (Φ y) (Φ x)
    rw [h1, h2, hnx, hny, hxy]
  rw [heq]
  exact hlem

/-- Theorem 3.5 (Seto, first part, real inner-product space): if $\Phi : X \to \mathcal{H}$ is an
injective map into a real inner-product space and $t > 0$, then
$\exp(t \langle \Phi(y), \Phi(x) \rangle_{\mathcal{H}})$ is strictly positive definite. -/
theorem isStrictlyPosDef_exp_mul_inner
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Φ : X → H} (hΦ : Function.Injective Φ) {t : ℝ} (ht : 0 < t) :
    Matrix.IsStrictlyPosDef (fun x y => Real.exp (t * ⟪Φ y, Φ x⟫_ℝ)) := by
  let hk := posSemidef_inner_swap (𝕜 := ℝ) Φ
  let Hk := KernelRKHS hk
  let a : ℕ → ℝ := fun n => t ^ n / (n.factorial : ℝ)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n =>
    div_pos (pow_pos ht n) (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have ha_sum : ∀ x : X,
      Summable (fun n => a n * (RCLike.re (RKHS.kernel (𝕜 := ℝ) (V := ℝ) Hk x x 1)) ^ n) := by
    intro x
    have hterm : ∀ n : ℕ, a n * (RCLike.re (RKHS.kernel (𝕜 := ℝ) (V := ℝ) Hk x x 1)) ^ n =
        (t * RCLike.re (RKHS.kernel (𝕜 := ℝ) (V := ℝ) Hk x x 1)) ^ n / (n.factorial : ℝ) :=
      fun n => by simp only [a, div_mul_eq_mul_div, mul_pow]
    simp_rw [hterm]
    exact Real.summable_pow_div_factorial _
  have hphi := isStrictlyPosDef_powerSeriesKernel_of_isFinitelySeparated Hk a ha_pos ha_sum
    (isFinitelySeparated_kernelRKHS_inner hΦ)
  have heq : (fun x y => Real.exp (t * ⟪Φ y, Φ x⟫_ℝ)) =
      fun x y =>
        TauCeti.powerSeriesKernel a (fun u v => RKHS.kernel (𝕜 := ℝ) (V := ℝ) Hk u v 1) x y := by
    ext x y
    rw [TauCeti.powerSeriesKernel_def, kernel_kernelRKHS]
    have hterm : ∀ n : ℕ, RCLike.ofReal (a n) * ⟪Φ y, Φ x⟫_ℝ ^ n =
        (t * ⟪Φ y, Φ x⟫_ℝ) ^ n / (n.factorial : ℝ) := fun n => by
      simp [a, div_mul_eq_mul_div, mul_pow]
    simp_rw [hterm]
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [heq]
  exact hphi

/-- Theorem 3.5 (Seto, second part, real inner-product space): if $\Phi : X \to \mathcal{H}$ is
injective and $t > 0$, then $\exp(-t \|\Phi(x) - \Phi(y)\|_{\mathcal{H}}^2)$ is strictly positive
definite. -/
theorem isStrictlyPosDef_exp_neg_mul_norm_sq
    {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Φ : X → H} (hΦ : Function.Injective Φ) {t : ℝ} (ht : 0 < t) :
    Matrix.IsStrictlyPosDef (fun x y => Real.exp (-t * ‖Φ x - Φ y‖ ^ 2)) := by
  have hexp := isStrictlyPosDef_exp_mul_inner hΦ ht
  have hhad : Matrix.IsStrictlyPosDef
      (fun x y => Real.exp (t * ⟪Φ y, Φ x⟫_ℝ) * Real.exp (t * ⟪Φ y, Φ x⟫_ℝ)) :=
    hexp.hadamard_posSemidef hexp.posSemidef hexp.re_diag_pos
  have hscale := isStrictlyPosDef_diag_scale hhad
    (fun x => Real.exp (-t * ‖Φ x‖ ^ 2))
    (fun x => Real.exp_ne_zero _)
  have heq : (fun x y => Real.exp (-t * ‖Φ x - Φ y‖ ^ 2)) =
      fun x y =>
        conj (Real.exp (-t * ‖Φ x‖ ^ 2)) *
          (Real.exp (t * ⟪Φ y, Φ x⟫_ℝ) * Real.exp (t * ⟪Φ y, Φ x⟫_ℝ)) *
          Real.exp (-t * ‖Φ y‖ ^ 2) := by
    ext x y
    simp only [starRingEnd_apply, star_trivial, ← Real.exp_add]
    congr 1
    have hnorm : ‖Φ x - Φ y‖ ^ 2 = ‖Φ x‖ ^ 2 - 2 * ⟪Φ x, Φ y⟫_ℝ + ‖Φ y‖ ^ 2 :=
      norm_sub_sq_real (Φ x) (Φ y)
    rw [hnorm, real_inner_comm]
    ring
  rw [heq]
  exact hscale

end ExponentialKernels

/-! ### Unconditional non-degenerate witness for Section 3 -/

private theorem strictPositivity_nonvacuity_witness_aux
    {Hk : Type*} [NormedAddCommGroup Hk] [InnerProductSpace ℂ Hk] [CompleteSpace Hk]
    [RKHS ℂ Hk ℂ ℂ]
    (hker : ∀ x y : ℂ, RKHS.kernel Hk x y 1 = ⟪y, x⟫_ℂ)
    (hsep : IsFinitelySeparated ℂ Hk ℂ) :
    let a : ℕ → ℝ := fun n => 1 / (n.factorial : ℝ)
    let ψ : Hk := RKHS.kerFun Hk (1 : ℂ) 1
    let x₀ : ℂ := 1 + Complex.I
    ∃ (ha_pos : ∀ n : ℕ, 0 < a n)
      (ha_sum : ∀ x : ℂ,
        Summable (fun n => a n * (RCLike.re (RKHS.kernel Hk x x 1)) ^ n)),
      IsFinitelySeparated ℂ Hk ℂ ∧
      Dense ((multOp Hk a ha_pos ha_sum ψ).domain : Set (PhiRKHS ℂ Hk ℂ a ha_pos ha_sum)) ∧
      (multOp Hk a ha_pos ha_sum ψ).IsClosable ∧
      Dense ((multOp Hk a ha_pos ha_sum ψ)†.domain : Set (PhiRKHS ℂ Hk ℂ a ha_pos ha_sum)) ∧
      (multOp Hk a ha_pos ha_sum ψ)†.IsClosed ∧
      (multOp Hk a ha_pos ha_sum ψ)†
        ⟨RKHS.kerFun (PhiRKHS ℂ Hk ℂ a ha_pos ha_sum) x₀ 1,
          mem_adjoint_multOp_domain_kerFun Hk a ha_pos ha_sum ψ x₀⟩ =
        starRingEnd ℂ (ψ x₀) • RKHS.kerFun (PhiRKHS ℂ Hk ℂ a ha_pos ha_sum) x₀ 1 ∧
      RKHS.kerFun (PhiRKHS ℂ Hk ℂ a ha_pos ha_sum) x₀ 1 ≠ 0 ∧
      starRingEnd ℂ (ψ x₀) ≠ 0 ∧
      Matrix.IsStrictlyPosDef
        (fun x y : ℂ =>
          TauCeti.powerSeriesKernel a (fun u v => RKHS.kernel Hk u v 1) x y) ∧
      Matrix.IsStrictlyPosDef
        (fun x y : ℂ =>
          Real.exp (-1 *
            ‖RKHS.kerFun Hk x 1 - RKHS.kerFun Hk y 1‖ ^ 2)) ∧
      Matrix.IsStrictlyPosDef (fun x y : ℂ => Complex.exp ((1 : ℂ) * ⟪y, x⟫_ℂ)) ∧
      Matrix.IsStrictlyPosDef (fun x y : EuclideanSpace ℝ (Fin 2) => Real.exp (1 * ⟪y, x⟫_ℝ)) ∧
      Matrix.IsStrictlyPosDef
        (fun x y : EuclideanSpace ℝ (Fin 2) => Real.exp (-1 * ‖x - y‖ ^ 2)) := by
  intro a ψ x₀
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n =>
    one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have ha_sum : ∀ x : ℂ,
      Summable (fun n => a n * (RCLike.re (RKHS.kernel Hk x x 1)) ^ n) := by
    intro x
    have hterm : ∀ n : ℕ, a n * (RCLike.re (RKHS.kernel Hk x x 1)) ^ n =
        (RCLike.re (RKHS.kernel Hk x x 1)) ^ n / (n.factorial : ℝ) :=
      fun n => by simp [a, div_eq_mul_inv, mul_comm]
    simp_rw [hterm]
    exact Real.summable_pow_div_factorial _
  have hexp_c : Matrix.IsStrictlyPosDef (fun x y : ℂ => Complex.exp ((1 : ℂ) * ⟪y, x⟫_ℂ)) :=
    isStrictlyPosDef_exp_mul_inner_complex Function.injective_id zero_lt_one
  have hexp_ker : Matrix.IsStrictlyPosDef
      (fun x y : ℂ => Complex.exp ((1 : ℂ) * RKHS.kernel Hk x y 1)) := by
    have heq : (fun x y : ℂ => Complex.exp ((1 : ℂ) * RKHS.kernel Hk x y 1)) =
        fun x y : ℂ => Complex.exp ((1 : ℂ) * ⟪y, x⟫_ℂ) := by
      ext x y
      rw [hker]
    exact heq ▸ hexp_c
  have hψ_val : ψ x₀ = x₀ := by
    dsimp only [ψ]
    rw [RKHS.kerFun_apply, hker]
    simp
  have hψ_ne : starRingEnd ℂ (ψ x₀) ≠ 0 := by
    rw [hψ_val, map_ne_zero]
    intro hz
    have him := congrArg Complex.im hz
    simp [x₀] at him
  refine ⟨ha_pos, ha_sum, hsep,
    dense_multOp_domain Hk a ha_pos ha_sum ψ,
    isClosable_multOp Hk a ha_pos ha_sum ψ,
    dense_adjoint_multOp_domain Hk a ha_pos ha_sum ψ,
    isClosed_adjoint_multOp Hk a ha_pos ha_sum ψ,
    adjoint_multOp_kerFun Hk a ha_pos ha_sum ψ x₀,
    kerFun_phiRKHS_ne_zero Hk a ha_pos ha_sum x₀,
    hψ_ne,
    isStrictlyPosDef_powerSeriesKernel_of_isFinitelySeparated Hk a ha_pos ha_sum hsep,
    isStrictlyPosDef_exp_neg_mul_norm_sq_kerFun hexp_ker,
    hexp_c,
    isStrictlyPosDef_exp_mul_inner Function.injective_id zero_lt_one,
    isStrictlyPosDef_exp_neg_mul_norm_sq Function.injective_id zero_lt_one⟩

/-- Unconditional joint-hypothesis witness simultaneously inhabiting Lemma 3.1 (`multOp`,
`dense_multOp_domain`, `isClosable_multOp`, `adjoint_multOp_kerFun`, `kerFun_phiRKHS_ne_zero`),
Theorem 3.3 (`IsFinitelySeparated`, `ha_pos`, `ha_sum`), Lemma 3.4, and Theorem 3.5 on the
concrete non-trivial spaces `ℂ` and `EuclideanSpace ℝ (Fin 2)` with `a n = 1 / n!` and
`t = 1 > 0`. -/
theorem strictPositivity_nonvacuity_witness :
    let a : ℕ → ℝ := fun n => 1 / (n.factorial : ℝ)
    let x₀ : ℂ := 1 + Complex.I
    ∃ (Hk : Type) (_ : NormedAddCommGroup Hk) (_ : InnerProductSpace ℂ Hk)
      (_ : CompleteSpace Hk) (_ : RKHS ℂ Hk ℂ ℂ)
      (ha_pos : ∀ n : ℕ, 0 < a n)
      (ha_sum : ∀ x : ℂ,
        Summable (fun n => a n * (RCLike.re (RKHS.kernel Hk x x 1)) ^ n)),
      let ψ : Hk := RKHS.kerFun Hk (1 : ℂ) 1
      (∀ x y : ℂ, RKHS.kernel Hk x y 1 = ⟪y, x⟫_ℂ) ∧
      IsFinitelySeparated ℂ Hk ℂ ∧
      Dense ((multOp Hk a ha_pos ha_sum ψ).domain : Set (PhiRKHS ℂ Hk ℂ a ha_pos ha_sum)) ∧
      (multOp Hk a ha_pos ha_sum ψ).IsClosable ∧
      Dense ((multOp Hk a ha_pos ha_sum ψ)†.domain : Set (PhiRKHS ℂ Hk ℂ a ha_pos ha_sum)) ∧
      (multOp Hk a ha_pos ha_sum ψ)†.IsClosed ∧
      (multOp Hk a ha_pos ha_sum ψ)†
        ⟨RKHS.kerFun (PhiRKHS ℂ Hk ℂ a ha_pos ha_sum) x₀ 1,
          mem_adjoint_multOp_domain_kerFun Hk a ha_pos ha_sum ψ x₀⟩ =
        starRingEnd ℂ (ψ x₀) • RKHS.kerFun (PhiRKHS ℂ Hk ℂ a ha_pos ha_sum) x₀ 1 ∧
      RKHS.kerFun (PhiRKHS ℂ Hk ℂ a ha_pos ha_sum) x₀ 1 ≠ 0 ∧
      starRingEnd ℂ (ψ x₀) ≠ 0 ∧
      Matrix.IsStrictlyPosDef
        (fun x y : ℂ =>
          TauCeti.powerSeriesKernel a (fun u v => RKHS.kernel Hk u v 1) x y) ∧
      Matrix.IsStrictlyPosDef
        (fun x y : ℂ =>
          Real.exp (-1 *
            ‖RKHS.kerFun Hk x 1 - RKHS.kerFun Hk y 1‖ ^ 2)) ∧
      Matrix.IsStrictlyPosDef (fun x y : ℂ => Complex.exp ((1 : ℂ) * ⟪y, x⟫_ℂ)) ∧
      Matrix.IsStrictlyPosDef (fun x y : EuclideanSpace ℝ (Fin 2) => Real.exp (1 * ⟪y, x⟫_ℝ)) ∧
      Matrix.IsStrictlyPosDef
        (fun x y : EuclideanSpace ℝ (Fin 2) => Real.exp (-1 * ‖x - y‖ ^ 2)) := by
  let Hk := KernelRKHS (posSemidef_inner_swap (𝕜 := ℂ) (id : ℂ → ℂ))
  obtain ⟨ha_pos, ha_sum, hrest⟩ :=
    strictPositivity_nonvacuity_witness_aux (Hk := Hk)
      (kernel_kernelRKHS _)
      (isFinitelySeparated_kernelRKHS_inner Function.injective_id)
  exact ⟨Hk, inferInstance, inferInstance, inferInstance, inferInstance,
    ha_pos, ha_sum, kernel_kernelRKHS _, hrest⟩

end Papers.arxiv_2208_02980
