module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shih Yu Chang, "Random Parametrization Double Tensors Integrals and Their Applications",
arXiv:2205.03523 (v2), https://arxiv.org/abs/2205.03523. Original paper copyright (c) 2022 Shih Yu
Chang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Projective Integral Symbol Spaces $\Psi$ and $\Psi_U$

Formalizes the bivariate symbol space $\Psi$, its projective integral norm $\|\cdot\|_\Psi$,
the integral-transform norm bounds and forward-kernel counterexample, and the uniformly
equicontinuous symbol subspace $\Psi_U$ with Lipschitz smoothing approximation for
parametrization double tensor integrals (`arXiv:2205.03523v2`).

## Main declarations

* `IsBoundedFunc`, `funcSupNorm`: boundedness and supremum norm
  $\|f\|_\infty = \sup_{x \in \mathbb{R}} \|f(x)\|$ for univariate factor functions
  $f : \mathbb{R} \to \mathbb{C}$.
* `IsPsiRep`, `MemPsi`, `psiRepCostSet`, `psiNorm`: measurable integral factorizations
  $\psi(x, y) = \int_\Sigma f_{A,\sigma}(x) f_{B,\sigma}(y)\,d\mu(\sigma)$, membership in the
  symbol space $\Psi$, and the projective integral norm $\|\psi\|_\Psi$.
* `memPsi_add`, `psiNorm_add_le`, `memPsi_mul`, `psiNorm_mul_le`: Banach-algebra closure and
  submultiplicative norm inequalities on $\Psi$, together with rank-one separable and finite-grid
  symbol constructors (`memPsi_mul_sep`, `memPsi_fst`, `memPsi_snd`,
  `memPsi_of_support_subset_prod_finset`).
* `thm1_psiNorm_le_l1`, `thm1_psiNorm_le_invKernel_mul_sup`, `erratum_thm1_eq20_counterexample`:
  repaired $L^1$ and inverse-kernel upper bounds on $\|\psi\|_\Psi$ for integral-transform symbols,
  paired with an explicit counterexample refuting the literal forward-kernel inequality.
* `IsPsiURep`, `MemPsiU`, `memPsiU_of_l1_continuous_family`,
  `exists_lipschitz_rep_approx_of_memPsiU`: the uniformly equicontinuous symbol subspace $\Psi_U$
  and finite-measure uniformly bounded Lipschitz approximation in $\|\cdot\|_\Psi$.

## Source correspondence

* Section 3 (`sec:Parametrizeation Double Tensor Integrals`, `eq1:def psi func`,
  `eq2:def psi func`, `eq3:def psi func`, `eq1:def norm`, lines 177–216) and Section 4 Banach
  algebra remark (`lma:homomorphism`, line 556): `IsPsiRep`, `MemPsi`, `psiNorm`, `memPsi_add`,
  `psiNorm_add_le`, `memPsi_mul`, `psiNorm_mul_le`.
* Section 3 (`thm:bound for psi norm`, `eq2:thm:bound for psi norm`,
  `eq1:thm:bound for psi norm`, lines 351–400): `thm1_psiNorm_le_l1`,
  `thm1_psiNorm_le_invKernel_mul_sup`, `erratum_thm1_eq20_counterexample`.
* Section 5 (`eq:Sigma decomp`, `eq2:lma:conv of T psi t`–`eq5:lma:conv of T psi t`,
  lines 777–883): `IsPsiURep`, `MemPsiU`, `memPsiU_of_l1_continuous_family`,
  `exists_lipschitz_rep_approx_of_memPsiU`.

## Formalization Notes

* In `thm:bound for psi norm` (`eq1:thm:bound for psi norm`, line 380, and step $\le_3$ on
  line 395 of `arXiv:2205.03523v2`), the forward transform kernel $K(s, t)$ satisfying
  $g(t) = \int_{\mathbb{R}} K(s, t) \tilde{g}(s)\,ds$ is used in place of an inverse transform
  kernel when bounding $\|\tilde{g}\|_{L^1}$ by $\|g\|_\infty$. Scaling $K$ by $1/10$ and
  $\tilde{g}$ by $10$ on $[-1, 1]$ leaves $g(t) = 2$ and $\psi \equiv 2$ unchanged while reducing
  $c_A c_B (\int_{\mathbb{R}} \|K(s, \cdot)\|_\infty\,ds) \|g\|_\infty$ to $2/5 < 2 = \|\psi\|_\Psi$
  (`erratum_thm1_eq20_counterexample`). Both the intermediate $L^1$ bound on line 393
  (`thm1_psiNorm_le_l1`, which is what the Fourier and Laplace corollaries actually invoke) and
  the inverse-kernel bound (`thm1_psiNorm_le_invKernel_mul_sup`) hold as proved below.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2205_03523

/-! ### Bounded Univariate Factor Functions -/

/-- A function $f : \mathbb{R} \to \mathbb{C}$ is bounded if the set of norms
$\{\|f(x)\| : x \in \mathbb{R}\}$ is bounded above in $\mathbb{R}$. -/
def IsBoundedFunc (f : ℝ → ℂ) : Prop :=
  BddAbove (Set.range fun x : ℝ ↦ ‖f x‖)

lemma isBoundedFunc_def (f : ℝ → ℂ) :
    IsBoundedFunc f = BddAbove (Set.range fun x : ℝ ↦ ‖f x‖) := rfl

lemma isBoundedFunc_iff {f : ℝ → ℂ} :
    IsBoundedFunc f ↔ ∃ C : ℝ, ∀ x : ℝ, ‖f x‖ ≤ C := by
  rw [isBoundedFunc_def, bddAbove_def]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun x ↦ hC ‖f x‖ ⟨x, rfl⟩⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩⟩

/-- Any function $f : \mathbb{R} \to \mathbb{C}$ satisfying a uniform pointwise norm bound is
bounded. -/
lemma isBoundedFunc_of_bound {f : ℝ → ℂ} {C : ℝ} (h : ∀ x : ℝ, ‖f x‖ ≤ C) :
    IsBoundedFunc f := isBoundedFunc_iff.mpr ⟨C, h⟩

/-- Every constant function $\mathbb{R} \to \mathbb{C}$ is bounded. -/
lemma IsBoundedFunc.const (c : ℂ) : IsBoundedFunc (fun _ ↦ c) :=
  isBoundedFunc_of_bound (C := ‖c‖) fun _ ↦ le_rfl

/-- The zero function $\mathbb{R} \to \mathbb{C}$ is bounded. -/
@[simp] lemma IsBoundedFunc.zero : IsBoundedFunc 0 :=
  isBoundedFunc_of_bound (C := 0) fun _ ↦ by simp

/-- Negation preserves boundedness of functions $\mathbb{R} \to \mathbb{C}$. -/
lemma IsBoundedFunc.neg {f : ℝ → ℂ} (hf : IsBoundedFunc f) : IsBoundedFunc (-f) := by
  obtain ⟨C, hC⟩ := isBoundedFunc_iff.mp hf
  exact isBoundedFunc_of_bound (C := C) fun x ↦ by simpa using hC x

/-- Pointwise addition preserves boundedness of functions $\mathbb{R} \to \mathbb{C}$. -/
lemma IsBoundedFunc.add {f g : ℝ → ℂ} (hf : IsBoundedFunc f) (hg : IsBoundedFunc g) :
    IsBoundedFunc (f + g) := by
  obtain ⟨Cf, hCf⟩ := isBoundedFunc_iff.mp hf; obtain ⟨Cg, hCg⟩ := isBoundedFunc_iff.mp hg
  exact isBoundedFunc_of_bound (C := Cf + Cg) fun x ↦
    (norm_add_le (f x) (g x)).trans (add_le_add (hCf x) (hCg x))

/-- Pointwise subtraction preserves boundedness of functions $\mathbb{R} \to \mathbb{C}$. -/
lemma IsBoundedFunc.sub {f g : ℝ → ℂ} (hf : IsBoundedFunc f) (hg : IsBoundedFunc g) :
    IsBoundedFunc (f - g) := by simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Pointwise multiplication preserves boundedness of functions $\mathbb{R} \to \mathbb{C}$. -/
lemma IsBoundedFunc.mul {f g : ℝ → ℂ} (hf : IsBoundedFunc f) (hg : IsBoundedFunc g) :
    IsBoundedFunc (f * g) := by
  obtain ⟨Cf, hCf⟩ := isBoundedFunc_iff.mp hf; obtain ⟨Cg, hCg⟩ := isBoundedFunc_iff.mp hg
  refine isBoundedFunc_of_bound (C := Cf * Cg) fun x ↦ ?_
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hCf x) (hCg x) (norm_nonneg _) ((norm_nonneg (f x)).trans (hCf x))

/-- Scalar multiplication preserves boundedness of functions $\mathbb{R} \to \mathbb{C}$. -/
lemma IsBoundedFunc.smul {f : ℝ → ℂ} (c : ℂ) (hf : IsBoundedFunc f) :
    IsBoundedFunc (c • f) := by
  obtain ⟨Cf, hCf⟩ := isBoundedFunc_iff.mp hf
  refine isBoundedFunc_of_bound (C := ‖c‖ * Cf) fun x ↦ ?_
  rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (hCf x) (norm_nonneg c)

/-- Precomposition with any map $\varphi : \mathbb{R} \to \mathbb{R}$ preserves boundedness. -/
lemma IsBoundedFunc.comp {f : ℝ → ℂ} (hf : IsBoundedFunc f) (φ : ℝ → ℝ) :
    IsBoundedFunc (fun x ↦ f (φ x)) := by
  obtain ⟨C, hC⟩ := isBoundedFunc_iff.mp hf
  exact isBoundedFunc_of_bound (C := C) fun x ↦ hC (φ x)

/-- The supremum norm $\|f\|_\infty = \sup_{x \in \mathbb{R}} \|f(x)\|$ of a function
$f : \mathbb{R} \to \mathbb{C}$. -/
noncomputable def funcSupNorm (f : ℝ → ℂ) : ℝ := sSup (Set.range fun x : ℝ ↦ ‖f x‖)

lemma funcSupNorm_def (f : ℝ → ℂ) : funcSupNorm f = sSup (Set.range fun x : ℝ ↦ ‖f x‖) := rfl

/-- The supremum norm of any function $f : \mathbb{R} \to \mathbb{C}$ is nonnegative. -/
lemma funcSupNorm_nonneg (f : ℝ → ℂ) : 0 ≤ funcSupNorm f :=
  Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact norm_nonneg (f x))

/-- Every value of a bounded function $f : \mathbb{R} \to \mathbb{C}$ has norm bounded by
`funcSupNorm f`. -/
lemma norm_apply_le_funcSupNorm {f : ℝ → ℂ} (hf : IsBoundedFunc f) (x : ℝ) :
    ‖f x‖ ≤ funcSupNorm f := le_csSup hf ⟨x, rfl⟩

/-- For a bounded function $f : \mathbb{R} \to \mathbb{C}$, `funcSupNorm f ≤ C` holds if and only
if $\|f(x)\| \le C$ for every $x \in \mathbb{R}$. -/
lemma funcSupNorm_le_iff {f : ℝ → ℂ} {C : ℝ} (hf : IsBoundedFunc f) :
    funcSupNorm f ≤ C ↔ ∀ x : ℝ, ‖f x‖ ≤ C := by
  rw [funcSupNorm_def, csSup_le_iff hf ⟨‖f 0‖, 0, rfl⟩]
  exact ⟨fun h x ↦ h ‖f x‖ ⟨x, rfl⟩, by rintro h _ ⟨x, rfl⟩; exact h x⟩

/-- A uniform pointwise bound implies an upper bound on `funcSupNorm`. -/
lemma funcSupNorm_le_of_bound {f : ℝ → ℂ} {C : ℝ} (h : ∀ x : ℝ, ‖f x‖ ≤ C) :
    funcSupNorm f ≤ C := (funcSupNorm_le_iff (isBoundedFunc_of_bound h)).mpr h

@[simp] lemma funcSupNorm_const (c : ℂ) : funcSupNorm (fun _ ↦ c) = ‖c‖ :=
  le_antisymm (funcSupNorm_le_of_bound fun _ ↦ le_rfl)
    (norm_apply_le_funcSupNorm (IsBoundedFunc.const c) 0)

@[simp, grind =] lemma funcSupNorm_zero : funcSupNorm 0 = 0 := by
  change funcSupNorm (fun _ ↦ (0 : ℂ)) = 0; simp

@[simp, grind =] lemma funcSupNorm_neg (f : ℝ → ℂ) : funcSupNorm (-f) = funcSupNorm f := by
  simp [funcSupNorm_def]

/-- Scalar multiplication scales `funcSupNorm` by $\|c\|$. -/
lemma funcSupNorm_smul (c : ℂ) (f : ℝ → ℂ) :
    funcSupNorm (c • f) = ‖c‖ * funcSupNorm f := by
  rw [funcSupNorm_def, funcSupNorm_def, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg (norm_nonneg c)]
  congr 1; ext r; simp [Set.mem_smul_set]

/-- Subadditivity of `funcSupNorm` on bounded functions. -/
lemma funcSupNorm_add_le {f g : ℝ → ℂ} (hf : IsBoundedFunc f) (hg : IsBoundedFunc g) :
    funcSupNorm (f + g) ≤ funcSupNorm f + funcSupNorm g :=
  funcSupNorm_le_of_bound fun x ↦ (norm_add_le (f x) (g x)).trans
    (add_le_add (norm_apply_le_funcSupNorm hf x) (norm_apply_le_funcSupNorm hg x))

/-- Submultiplicativity of `funcSupNorm` on bounded functions. -/
lemma funcSupNorm_mul_le {f g : ℝ → ℂ} (hf : IsBoundedFunc f) (hg : IsBoundedFunc g) :
    funcSupNorm (f * g) ≤ funcSupNorm f * funcSupNorm g :=
  funcSupNorm_le_of_bound fun x ↦ by
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (norm_apply_le_funcSupNorm hf x) (norm_apply_le_funcSupNorm hg x)
      (norm_nonneg _) (funcSupNorm_nonneg f)

/-! ### Symbol Space $\Psi$ and Projective Integral Norm $\|\psi\|_\Psi$ -/

/-- A measurable integral factorization
$\psi(x, y) = \int_\Sigma f_{A,\sigma}(x) f_{B,\sigma}(y)\,d\mu(\sigma)$ over a $\sigma$-finite
measure space $(\alpha, \mu)$ with bounded factors satisfying
$\int_\Sigma \|f_{A,\sigma}\|_\infty \|f_{B,\sigma}\|_\infty\,d\mu(\sigma) < \infty$. -/
def IsPsiRep {α : Type} [MeasurableSpace α] (μ : Measure α)
    (fA fB : α → ℝ → ℂ) (ψ : ℝ × ℝ → ℂ) : Prop :=
  SigmaFinite μ ∧ (∀ σ : α, IsBoundedFunc (fA σ)) ∧ (∀ σ : α, IsBoundedFunc (fB σ)) ∧
  (∀ x : ℝ, AEStronglyMeasurable (fun σ ↦ fA σ x) μ) ∧
  (∀ y : ℝ, AEStronglyMeasurable (fun σ ↦ fB σ y) μ) ∧
  Integrable (fun σ ↦ funcSupNorm (fA σ) * funcSupNorm (fB σ)) μ ∧
  ∀ x y : ℝ, ψ (x, y) = ∫ σ, fA σ x * fB σ y ∂μ

lemma isPsiRep_def {α : Type} [MeasurableSpace α] (μ : Measure α)
    (fA fB : α → ℝ → ℂ) (ψ : ℝ × ℝ → ℂ) :
    IsPsiRep μ fA fB ψ = (SigmaFinite μ ∧ (∀ σ : α, IsBoundedFunc (fA σ)) ∧
      (∀ σ : α, IsBoundedFunc (fB σ)) ∧ (∀ x : ℝ, AEStronglyMeasurable (fun σ ↦ fA σ x) μ) ∧
      (∀ y : ℝ, AEStronglyMeasurable (fun σ ↦ fB σ y) μ) ∧
      Integrable (fun σ ↦ funcSupNorm (fA σ) * funcSupNorm (fB σ)) μ ∧
      ∀ x y : ℝ, ψ (x, y) = ∫ σ, fA σ x * fB σ y ∂μ) := rfl

lemma isPsiRep_iff {α : Type} [MeasurableSpace α] {μ : Measure α}
    {fA fB : α → ℝ → ℂ} {ψ : ℝ × ℝ → ℂ} :
    IsPsiRep μ fA fB ψ ↔ SigmaFinite μ ∧ (∀ σ : α, IsBoundedFunc (fA σ)) ∧
      (∀ σ : α, IsBoundedFunc (fB σ)) ∧ (∀ x : ℝ, AEStronglyMeasurable (fun σ ↦ fA σ x) μ) ∧
      (∀ y : ℝ, AEStronglyMeasurable (fun σ ↦ fB σ y) μ) ∧
      Integrable (fun σ ↦ funcSupNorm (fA σ) * funcSupNorm (fB σ)) μ ∧
      ∀ x y : ℝ, ψ (x, y) = ∫ σ, fA σ x * fB σ y ∂μ := Iff.rfl

/-- Every evaluation integrand $\sigma \mapsto f_{A,\sigma}(x) f_{B,\sigma}(y)$ of an `IsPsiRep`
is Bochner integrable with respect to $\mu$. -/
lemma IsPsiRep.integrable_eval {α : Type} [MeasurableSpace α] {μ : Measure α}
    {fA fB : α → ℝ → ℂ} {ψ : ℝ × ℝ → ℂ} (h : IsPsiRep μ fA fB ψ) (x y : ℝ) :
    Integrable (fun σ ↦ fA σ x * fB σ y) μ := by
  obtain ⟨_, hbA, hbB, hmA, hmB, hint, _⟩ := h
  refine hint.mono' ((hmA x).mul (hmB y)) (Eventually.of_forall fun σ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul (norm_apply_le_funcSupNorm (hbA σ) x) (norm_apply_le_funcSupNorm (hbB σ) y)
    (norm_nonneg _) (funcSupNorm_nonneg _)

/-- Membership in the projective integral symbol space $\Psi$ of bivariate functions
$\psi : \mathbb{R} \times \mathbb{R} \to \mathbb{C}$ admitting an `IsPsiRep` factorization. -/
def MemPsi (ψ : ℝ × ℝ → ℂ) : Prop :=
  ∃ (α : Type) (_ : MeasurableSpace α) (μ : Measure α) (fA fB : α → ℝ → ℂ), IsPsiRep μ fA fB ψ

lemma memPsi_def (ψ : ℝ × ℝ → ℂ) :
    MemPsi ψ = ∃ (α : Type) (_ : MeasurableSpace α) (μ : Measure α) (fA fB : α → ℝ → ℂ),
      IsPsiRep μ fA fB ψ := rfl

lemma memPsi_iff {ψ : ℝ × ℝ → ℂ} :
    MemPsi ψ ↔ ∃ (α : Type) (_ : MeasurableSpace α) (μ : Measure α) (fA fB : α → ℝ → ℂ),
      IsPsiRep μ fA fB ψ := Iff.rfl

/-- Any explicit `IsPsiRep` witnesses membership in $\Psi$. -/
lemma IsPsiRep.memPsi {α : Type} [MeasurableSpace α] {μ : Measure α}
    {fA fB : α → ℝ → ℂ} {ψ : ℝ × ℝ → ℂ} (h : IsPsiRep μ fA fB ψ) : MemPsi ψ :=
  ⟨α, ‹_›, μ, fA, fB, h⟩

/-- Set of integral costs
$\int_\Sigma \|f_{A,\sigma}\|_\infty \|f_{B,\sigma}\|_\infty\,d\mu(\sigma)$
over all valid representations of $\psi$. -/
def psiRepCostSet (ψ : ℝ × ℝ → ℂ) : Set ℝ :=
  {r : ℝ | ∃ (α : Type) (_ : MeasurableSpace α) (μ : Measure α) (fA fB : α → ℝ → ℂ),
    IsPsiRep μ fA fB ψ ∧ r = ∫ σ, funcSupNorm (fA σ) * funcSupNorm (fB σ) ∂μ}

lemma psiRepCostSet_def (ψ : ℝ × ℝ → ℂ) :
    psiRepCostSet ψ =
      {r : ℝ | ∃ (α : Type) (_ : MeasurableSpace α) (μ : Measure α) (fA fB : α → ℝ → ℂ),
        IsPsiRep μ fA fB ψ ∧ r = ∫ σ, funcSupNorm (fA σ) * funcSupNorm (fB σ) ∂μ} := rfl

@[simp] lemma mem_psiRepCostSet_iff {ψ : ℝ × ℝ → ℂ} {r : ℝ} :
    r ∈ psiRepCostSet ψ ↔
      ∃ (α : Type) (_ : MeasurableSpace α) (μ : Measure α) (fA fB : α → ℝ → ℂ),
        IsPsiRep μ fA fB ψ ∧ r = ∫ σ, funcSupNorm (fA σ) * funcSupNorm (fB σ) ∂μ := Iff.rfl

private lemma bddBelow_psiRepCostSet (ψ : ℝ × ℝ → ℂ) : BddBelow (psiRepCostSet ψ) :=
  ⟨0, by rintro r ⟨_, _, μ, fA, fB, -, rfl⟩; exact integral_nonneg fun _ ↦
    mul_nonneg (funcSupNorm_nonneg _) (funcSupNorm_nonneg _)⟩

private lemma MemPsi.psiRepCostSet_nonempty {ψ : ℝ × ℝ → ℂ} (hψ : MemPsi ψ) :
    (psiRepCostSet ψ).Nonempty := by
  obtain ⟨α, mα, μ, fA, fB, h⟩ := hψ; exact ⟨_, α, mα, μ, fA, fB, h, rfl⟩

/-- The projective integral norm
$\|\psi\|_\Psi = \inf \int_\Sigma \|f_{A,\sigma}\|_\infty \|f_{B,\sigma}\|_\infty\,d\mu(\sigma)$
taken over all `IsPsiRep` factorizations of $\psi$. -/
noncomputable def psiNorm (ψ : ℝ × ℝ → ℂ) : ℝ := sInf (psiRepCostSet ψ)

lemma psiNorm_def (ψ : ℝ × ℝ → ℂ) : psiNorm ψ = sInf (psiRepCostSet ψ) := rfl

/-- The projective integral norm `psiNorm ψ` is nonnegative. -/
lemma psiNorm_nonneg (ψ : ℝ × ℝ → ℂ) : 0 ≤ psiNorm ψ :=
  Real.sInf_nonneg <| by
    rintro r ⟨_, _, _, _, _, -, rfl⟩
    exact integral_nonneg fun _ ↦ mul_nonneg (funcSupNorm_nonneg _) (funcSupNorm_nonneg _)

/-- Every representation of $\psi$ yields an upper bound on `psiNorm ψ`. -/
lemma psiNorm_le_of_isPsiRep {α : Type} [MeasurableSpace α] {μ : Measure α}
    {fA fB : α → ℝ → ℂ} {ψ : ℝ × ℝ → ℂ} (h : IsPsiRep μ fA fB ψ) :
    psiNorm ψ ≤ ∫ σ, funcSupNorm (fA σ) * funcSupNorm (fB σ) ∂μ :=
  csInf_le (bddBelow_psiRepCostSet ψ) ⟨α, ‹_›, μ, fA, fB, h, rfl⟩

/-- Every $\psi \in \Psi$ and $\varepsilon > 0$ admit a representation with integral cost strictly
less than $\|\psi\|_\Psi + \varepsilon$. -/
lemma exists_isPsiRep_lt_add_eps {ψ : ℝ × ℝ → ℂ} (hψ : MemPsi ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (α : Type) (_ : MeasurableSpace α) (μ : Measure α) (fA fB : α → ℝ → ℂ),
      IsPsiRep μ fA fB ψ ∧
      (∫ σ, funcSupNorm (fA σ) * funcSupNorm (fB σ) ∂μ) < psiNorm ψ + ε := by
  obtain ⟨r, ⟨α, mα, μ, fA, fB, hrep, rfl⟩, hr⟩ :=
    exists_lt_of_csInf_lt hψ.psiRepCostSet_nonempty (lt_add_of_pos_right (psiNorm ψ) hε)
  exact ⟨α, mα, μ, fA, fB, hrep, hr⟩

/-- Pointwise evaluation is bounded in norm by `psiNorm ψ` for every $\psi \in \Psi$. -/
lemma norm_apply_le_psiNorm {ψ : ℝ × ℝ → ℂ} (hψ : MemPsi ψ) (x y : ℝ) :
    ‖ψ (x, y)‖ ≤ psiNorm ψ := by
  refine le_csInf hψ.psiRepCostSet_nonempty ?_
  rintro r ⟨α, mα, μ, fA, fB, hrep, rfl⟩
  have hint_eval := hrep.integrable_eval x y
  obtain ⟨_, hbA, hbB, _, _, hint, heq⟩ := hrep
  rw [heq x y]
  refine (norm_integral_le_integral_norm _).trans (integral_mono hint_eval.norm hint fun σ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul (norm_apply_le_funcSupNorm (hbA σ) x) (norm_apply_le_funcSupNorm (hbB σ) y)
    (norm_nonneg _) (funcSupNorm_nonneg _)

/-- Every separable product $(x, y) \mapsto f_A(x) f_B(y)$ of bounded functions admits a
point-mass `IsPsiRep` on `Unit`. -/
lemma isPsiRep_mul_sep {fA fB : ℝ → ℂ} (hfA : IsBoundedFunc fA) (hfB : IsBoundedFunc fB) :
    IsPsiRep (Measure.dirac ()) (fun _ ↦ fA) (fun _ ↦ fB) (fun p ↦ fA p.1 * fB p.2) :=
  ⟨inferInstance, fun _ ↦ hfA, fun _ ↦ hfB, fun _ ↦ aestronglyMeasurable_const,
    fun _ ↦ aestronglyMeasurable_const, integrable_const _, fun _ _ ↦ by rw [integral_dirac]⟩

/-- Every separable product $(x, y) \mapsto f_A(x) f_B(y)$ of bounded functions belongs to
$\Psi$. -/
lemma memPsi_mul_sep {fA fB : ℝ → ℂ} (hfA : IsBoundedFunc fA) (hfB : IsBoundedFunc fB) :
    MemPsi (fun p ↦ fA p.1 * fB p.2) := (isPsiRep_mul_sep hfA hfB).memPsi

/-- The projective norm of a separable product $(x, y) \mapsto f_A(x) f_B(y)$ is bounded by
$\|f_A\|_\infty \|f_B\|_\infty$. -/
lemma psiNorm_mul_sep_le {fA fB : ℝ → ℂ} (hfA : IsBoundedFunc fA) (hfB : IsBoundedFunc fB) :
    psiNorm (fun p ↦ fA p.1 * fB p.2) ≤ funcSupNorm fA * funcSupNorm fB :=
  (psiNorm_le_of_isPsiRep (isPsiRep_mul_sep hfA hfB)).trans_eq (by rw [integral_dirac])

/-- The zero bivariate function belongs to $\Psi$. -/
@[simp] lemma memPsi_zero : MemPsi 0 := by
  convert memPsi_mul_sep IsBoundedFunc.zero IsBoundedFunc.zero using 1; ext ⟨x, y⟩; simp

@[simp, grind =] lemma psiNorm_zero : psiNorm 0 = 0 := by
  refine le_antisymm ?_ (psiNorm_nonneg 0)
  have h := psiNorm_mul_sep_le IsBoundedFunc.zero IsBoundedFunc.zero
  have hfun : (fun p : ℝ × ℝ ↦ (0 : ℝ → ℂ) p.1 * (0 : ℝ → ℂ) p.2) = 0 := by ext ⟨x, y⟩; simp
  rwa [hfun, funcSupNorm_zero, zero_mul] at h

/-- Definiteness of `psiNorm` on $\Psi$: if $\psi \in \Psi$ has zero norm, then $\psi = 0$. -/
lemma eq_zero_of_psiNorm_eq_zero {ψ : ℝ × ℝ → ℂ} (hψ : MemPsi ψ) (h0 : psiNorm ψ = 0) :
    ψ = 0 := by
  ext ⟨x, y⟩; exact norm_le_zero_iff.mp ((norm_apply_le_psiNorm hψ x y).trans_eq h0)

/-- Every constant bivariate function belongs to $\Psi$. -/
lemma memPsi_const (c : ℂ) : MemPsi (fun _ ↦ c) := by
  simpa using memPsi_mul_sep (IsBoundedFunc.const c) (IsBoundedFunc.const 1)

/-- The projective norm of a constant bivariate symbol $(x, y) \mapsto c$ equals $\|c\|$. -/
@[simp] lemma psiNorm_const (c : ℂ) : psiNorm (fun _ ↦ c) = ‖c‖ :=
  le_antisymm (by simpa using psiNorm_mul_sep_le (IsBoundedFunc.const c) (IsBoundedFunc.const 1))
    (norm_apply_le_psiNorm (memPsi_const c) 0 0)

/-- Every bounded function of the first coordinate belongs to $\Psi$. -/
lemma memPsi_fst {f : ℝ → ℂ} (hf : IsBoundedFunc f) : MemPsi (fun p ↦ f p.1) := by
  simpa using memPsi_mul_sep hf (IsBoundedFunc.const 1)

/-- Every bounded function of the second coordinate belongs to $\Psi$. -/
lemma memPsi_snd {f : ℝ → ℂ} (hf : IsBoundedFunc f) : MemPsi (fun p ↦ f p.2) := by
  simpa using memPsi_mul_sep (IsBoundedFunc.const 1) hf

/-- Scalar multiplication preserves `IsPsiRep` by scaling the left factor. -/
lemma IsPsiRep.smul {α : Type} [MeasurableSpace α] {μ : Measure α}
    {fA fB : α → ℝ → ℂ} {ψ : ℝ × ℝ → ℂ} (c : ℂ) (h : IsPsiRep μ fA fB ψ) :
    IsPsiRep μ (fun σ ↦ c • fA σ) fB (c • ψ) := by
  obtain ⟨hσ, hbA, hbB, hmA, hmB, hint, heq⟩ := h
  refine ⟨hσ, fun σ ↦ (hbA σ).smul c, hbB, fun x ↦ (hmA x).const_smul c, hmB, ?_, fun x y ↦ ?_⟩
  · have hcost : (fun σ ↦ funcSupNorm (c • fA σ) * funcSupNorm (fB σ)) =
        fun σ ↦ ‖c‖ * (funcSupNorm (fA σ) * funcSupNorm (fB σ)) := by
      ext σ; rw [funcSupNorm_smul, mul_assoc]
    rw [hcost]; exact hint.const_mul ‖c‖
  · simp only [Pi.smul_apply, smul_eq_mul, heq x y, ← integral_const_mul]; congr 1; ext σ; ring

/-- Scalar multiplication preserves membership in $\Psi$. -/
lemma memPsi_smul (c : ℂ) {ψ : ℝ × ℝ → ℂ} (h : MemPsi ψ) : MemPsi (c • ψ) := by
  obtain ⟨α, mα, μ, fA, fB, hrep⟩ := h; exact (hrep.smul c).memPsi

/-- Negation preserves membership in $\Psi$. -/
lemma memPsi_neg {ψ : ℝ × ℝ → ℂ} (h : MemPsi ψ) : MemPsi (-ψ) := by
  simpa using memPsi_smul (-1 : ℂ) h

/-- Homogeneous scaling of `psiNorm` under complex scalar multiplication. -/
lemma psiNorm_smul (c : ℂ) (ψ : ℝ × ℝ → ℂ) : psiNorm (c • ψ) = ‖c‖ * psiNorm ψ := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [psiNorm_def, psiNorm_def, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg (norm_nonneg c)]
    congr 1; ext r; simp only [Set.mem_smul_set, smul_eq_mul, mem_psiRepCostSet_iff]
    constructor
    · rintro ⟨α, mα, μ, fA, fB, hrep, rfl⟩
      refine ⟨∫ σ, funcSupNorm (c⁻¹ • fA σ) * funcSupNorm (fB σ) ∂μ,
        ⟨α, mα, μ, fun σ ↦ c⁻¹ • fA σ, fB, ?_, rfl⟩, ?_⟩
      · convert hrep.smul c⁻¹ using 1; rw [inv_smul_smul₀ hc]
      · simp_rw [funcSupNorm_smul, mul_assoc, integral_const_mul, norm_inv]
        rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]
    · rintro ⟨s, ⟨α, mα, μ, fA, fB, hrep, rfl⟩, rfl⟩
      refine ⟨α, mα, μ, fun σ ↦ c • fA σ, fB, hrep.smul c, ?_⟩
      simp_rw [funcSupNorm_smul, mul_assoc, integral_const_mul]

@[simp, grind =] lemma psiNorm_neg (ψ : ℝ × ℝ → ℂ) : psiNorm (-ψ) = psiNorm ψ := by
  simpa using psiNorm_smul (-1 : ℂ) ψ

private lemma measurableEmbedding_sumInl (α₁ α₂ : Type) [MeasurableSpace α₁] [MeasurableSpace α₂] :
    MeasurableEmbedding (@Sum.inl α₁ α₂) :=
  ⟨Sum.inl_injective, measurable_inl, fun _ hs ↦ hs.inl_image⟩

private lemma measurableEmbedding_sumInr (α₁ α₂ : Type) [MeasurableSpace α₁] [MeasurableSpace α₂] :
    MeasurableEmbedding (@Sum.inr α₁ α₂) :=
  ⟨Sum.inr_injective, measurable_inr, fun _ hs ↦ hs.inr_image⟩

private lemma sigmaFinite_sumMap {α₁ α₂ : Type} [MeasurableSpace α₁] [MeasurableSpace α₂]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) [SigmaFinite μ₁] [SigmaFinite μ₂] :
    SigmaFinite (μ₁.map Sum.inl + μ₂.map Sum.inr) := by
  let U : ℕ → Set (α₁ ⊕ α₂) := fun n ↦
    (Sum.inl '' spanningSets μ₁ n) ∪ (Sum.inr '' spanningSets μ₂ n)
  refine ⟨⟨⟨U, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · have hmeas : MeasurableSet (U n) := ((measurableSet_spanningSets μ₁ n).inl_image).union
      ((measurableSet_spanningSets μ₂ n).inr_image)
    rw [FunLike.coe_add, Pi.add_apply, Measure.map_apply measurable_inl hmeas,
      Measure.map_apply measurable_inr hmeas,
      show Sum.inl ⁻¹' U n = spanningSets μ₁ n by ext a; simp [U],
      show Sum.inr ⁻¹' U n = spanningSets μ₂ n by ext b; simp [U]]
    exact ENNReal.add_lt_top.mpr
      ⟨measure_spanningSets_lt_top μ₁ n, measure_spanningSets_lt_top μ₂ n⟩
  · ext s; simp only [mem_iUnion, mem_univ, iff_true, U, mem_union, mem_image]
    cases s with
    | inl a => exact ⟨spanningSetsIndex μ₁ a, Or.inl ⟨a, mem_spanningSetsIndex μ₁ a, rfl⟩⟩
    | inr b => exact ⟨spanningSetsIndex μ₂ b, Or.inr ⟨b, mem_spanningSetsIndex μ₂ b, rfl⟩⟩

/-- Disjoint-union sum of two `IsPsiRep` factorizations represents the sum $\psi_1 + \psi_2$
with additive integral cost. -/
lemma isPsiRep_add {α₁ α₂ : Type} [MeasurableSpace α₁] [MeasurableSpace α₂]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂}
    {fA₁ fB₁ : α₁ → ℝ → ℂ} {fA₂ fB₂ : α₂ → ℝ → ℂ} {ψ₁ ψ₂ : ℝ × ℝ → ℂ}
    (h₁ : IsPsiRep μ₁ fA₁ fB₁ ψ₁) (h₂ : IsPsiRep μ₂ fA₂ fB₂ ψ₂) :
    IsPsiRep (μ₁.map Sum.inl + μ₂.map Sum.inr)
      (Sum.elim fA₁ fA₂) (Sum.elim fB₁ fB₂) (ψ₁ + ψ₂) ∧
    (∫ σ, funcSupNorm (Sum.elim fA₁ fA₂ σ) * funcSupNorm (Sum.elim fB₁ fB₂ σ)
        ∂(μ₁.map Sum.inl + μ₂.map Sum.inr)) =
      (∫ σ₁, funcSupNorm (fA₁ σ₁) * funcSupNorm (fB₁ σ₁) ∂μ₁) +
      (∫ σ₂, funcSupNorm (fA₂ σ₂) * funcSupNorm (fB₂ σ₂) ∂μ₂) := by
  have hσ₁ := h₁.1; have hσ₂ := h₂.1
  have heInl := measurableEmbedding_sumInl α₁ α₂; have heInr := measurableEmbedding_sumInr α₁ α₂
  obtain ⟨_, hbA₁, hbB₁, hmA₁, hmB₁, hint₁, heq₁⟩ := h₁
  obtain ⟨_, hbA₂, hbB₂, hmA₂, hmB₂, hint₂, heq₂⟩ := h₂
  have hcost₁ : Integrable
      (fun σ ↦ funcSupNorm (Sum.elim fA₁ fA₂ σ) * funcSupNorm (Sum.elim fB₁ fB₂ σ))
      (μ₁.map Sum.inl) := heInl.integrable_map_iff.mpr hint₁
  have hcost₂ : Integrable
      (fun σ ↦ funcSupNorm (Sum.elim fA₁ fA₂ σ) * funcSupNorm (Sum.elim fB₁ fB₂ σ))
      (μ₂.map Sum.inr) := heInr.integrable_map_iff.mpr hint₂
  refine ⟨⟨sigmaFinite_sumMap μ₁ μ₂, ?_, ?_, ?_, ?_, hcost₁.add_measure hcost₂, ?_⟩, ?_⟩
  · rintro (σ₁ | σ₂) <;> [exact hbA₁ σ₁; exact hbA₂ σ₂]
  · rintro (σ₁ | σ₂) <;> [exact hbB₁ σ₁; exact hbB₂ σ₂]
  · exact fun x ↦ ((heInl.aestronglyMeasurable_map_iff
      (g := fun σ ↦ Sum.elim fA₁ fA₂ σ x)).mpr (hmA₁ x)).add_measure
      ((heInr.aestronglyMeasurable_map_iff (g := fun σ ↦ Sum.elim fA₁ fA₂ σ x)).mpr (hmA₂ x))
  · exact fun y ↦ ((heInl.aestronglyMeasurable_map_iff
      (g := fun σ ↦ Sum.elim fB₁ fB₂ σ y)).mpr (hmB₁ y)).add_measure
      ((heInr.aestronglyMeasurable_map_iff (g := fun σ ↦ Sum.elim fB₁ fB₂ σ y)).mpr (hmB₂ y))
  · intro x y
    have hi₁ := heInl.integrable_map_iff (g := fun σ ↦ Sum.elim fA₁ fA₂ σ x * Sum.elim fB₁ fB₂ σ y)
      |>.mpr (IsPsiRep.integrable_eval ⟨hσ₁, hbA₁, hbB₁, hmA₁, hmB₁, hint₁, heq₁⟩ x y)
    have hi₂ := heInr.integrable_map_iff (g := fun σ ↦ Sum.elim fA₁ fA₂ σ x * Sum.elim fB₁ fB₂ σ y)
      |>.mpr (IsPsiRep.integrable_eval ⟨hσ₂, hbA₂, hbB₂, hmA₂, hmB₂, hint₂, heq₂⟩ x y)
    rw [Pi.add_apply, integral_add_measure hi₁ hi₂, heInl.integral_map, heInr.integral_map]
    simp [heq₁ x y, heq₂ x y]
  · rw [integral_add_measure hcost₁ hcost₂, heInl.integral_map, heInr.integral_map]; simp

/-- Pointwise addition preserves membership in $\Psi$. -/
lemma memPsi_add {ψ₁ ψ₂ : ℝ × ℝ → ℂ} (h₁ : MemPsi ψ₁) (h₂ : MemPsi ψ₂) :
    MemPsi (ψ₁ + ψ₂) := by
  obtain ⟨_, _, _, _, _, hr₁⟩ := h₁; obtain ⟨_, _, _, _, _, hr₂⟩ := h₂
  exact (isPsiRep_add hr₁ hr₂).1.memPsi

/-- Triangle inequality for the projective integral norm `psiNorm` on $\Psi$. -/
lemma psiNorm_add_le {ψ₁ ψ₂ : ℝ × ℝ → ℂ} (h₁ : MemPsi ψ₁) (h₂ : MemPsi ψ₂) :
    psiNorm (ψ₁ + ψ₂) ≤ psiNorm ψ₁ + psiNorm ψ₂ := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨_, _, μ₁, fA₁, fB₁, hr₁, hc₁⟩ := exists_isPsiRep_lt_add_eps h₁ (half_pos hε)
  obtain ⟨_, _, μ₂, fA₂, fB₂, hr₂, hc₂⟩ := exists_isPsiRep_lt_add_eps h₂ (half_pos hε)
  obtain ⟨hr, hcost⟩ := isPsiRep_add hr₁ hr₂
  calc psiNorm (ψ₁ + ψ₂)
      ≤ ∫ σ, funcSupNorm (Sum.elim fA₁ fA₂ σ) * funcSupNorm (Sum.elim fB₁ fB₂ σ)
          ∂(μ₁.map Sum.inl + μ₂.map Sum.inr) := psiNorm_le_of_isPsiRep hr
    _ = (∫ σ₁, funcSupNorm (fA₁ σ₁) * funcSupNorm (fB₁ σ₁) ∂μ₁) +
        (∫ σ₂, funcSupNorm (fA₂ σ₂) * funcSupNorm (fB₂ σ₂) ∂μ₂) := hcost
    _ < (psiNorm ψ₁ + ε / 2) + (psiNorm ψ₂ + ε / 2) := add_lt_add hc₁ hc₂
    _ = psiNorm ψ₁ + psiNorm ψ₂ + ε := by ring

/-- Pointwise subtraction preserves membership in $\Psi$. -/
lemma memPsi_sub {ψ₁ ψ₂ : ℝ × ℝ → ℂ} (h₁ : MemPsi ψ₁) (h₂ : MemPsi ψ₂) :
    MemPsi (ψ₁ - ψ₂) := by simpa [sub_eq_add_neg] using memPsi_add h₁ (memPsi_neg h₂)

/-- Subadditivity of `psiNorm` for differences in $\Psi$. -/
lemma psiNorm_sub_le {ψ₁ ψ₂ : ℝ × ℝ → ℂ} (h₁ : MemPsi ψ₁) (h₂ : MemPsi ψ₂) :
    psiNorm (ψ₁ - ψ₂) ≤ psiNorm ψ₁ + psiNorm ψ₂ := by
  rw [sub_eq_add_neg]; exact (psiNorm_add_le h₁ (memPsi_neg h₂)).trans_eq (by rw [psiNorm_neg])

/-! #### Measurable Dominated Factorizations and Banach-Algebra Multiplication -/

private noncomputable def circleSplit (sgn M : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then ((sgn * M : ℝ) : ℂ)
  else z + (sgn : ℂ) * Complex.I * (Real.sqrt (M ^ 2 - ‖z‖ ^ 2) : ℂ) * (z / (‖z‖ : ℂ))

private lemma circleSplit_avg (M : ℝ) (z : ℂ) :
    ((1 / 2 : ℂ) * circleSplit 1 M z) + ((1 / 2 : ℂ) * circleSplit (-1) M z) = z := by
  simp only [circleSplit]; split_ifs with hz <;> [subst hz; skip] <;> push_cast <;> ring

private lemma norm_circleSplit {sgn M : ℝ} {z : ℂ} (hsgn : sgn ^ 2 = 1) (hM : 0 ≤ M)
    (hz : ‖z‖ ≤ M) : ‖circleSplit sgn M z‖ = M := by
  simp only [circleSplit]; split_ifs with h0
  · simp [show |sgn| = 1 by rw [← Real.sqrt_sq_eq_abs, hsgn, Real.sqrt_one], abs_of_nonneg hM]
  · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have hcz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnz
    have hsub : 0 ≤ M ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    rw [show z + (sgn : ℂ) * Complex.I * (Real.sqrt (M ^ 2 - ‖z‖ ^ 2) : ℂ) * (z / (‖z‖ : ℂ)) =
        ((‖z‖ : ℂ) + ((sgn * Real.sqrt (M ^ 2 - ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I) *
          (z / (‖z‖ : ℂ)) by push_cast; rw [add_mul, mul_div_cancel₀ z hcz]; ring,
      norm_mul, norm_div, Complex.norm_of_nonneg (norm_nonneg z), div_self hnz, mul_one,
      Complex.norm_add_mul_I, mul_pow, hsgn, one_mul, Real.sq_sqrt hsub]
    ring_nf; exact Real.sqrt_sq hM

private lemma measurable_circleSplit (sgn : ℝ) :
    Measurable fun p : ℝ × ℂ ↦ circleSplit sgn p.1 p.2 :=
  Measurable.ite (measurable_snd (measurableSet_singleton (0 : ℂ)))
    (Complex.measurable_ofReal.comp (measurable_const.mul measurable_fst)) (by fun_prop)

private lemma isBoundedFunc_and_funcSupNorm_of_norm_eq {f : ℝ → ℂ} {C : ℝ}
    (h : ∀ x : ℝ, ‖f x‖ = C) : IsBoundedFunc f ∧ funcSupNorm f = C := by
  have hbdd : IsBoundedFunc f := isBoundedFunc_of_bound (C := C) fun x ↦ (h x).le
  exact ⟨hbdd, le_antisymm (funcSupNorm_le_of_bound fun x ↦ (h x).le)
    ((h 0).symm.le.trans (norm_apply_le_funcSupNorm hbdd 0))⟩

private lemma exists_isPsiRep_of_dominated {α : Type} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] {uA uB : α → ℝ → ℂ} {MA MB : α → ℝ} {ψ : ℝ × ℝ → ℂ}
    (hmA : ∀ x : ℝ, AEStronglyMeasurable (fun σ ↦ uA σ x) μ)
    (hmB : ∀ y : ℝ, AEStronglyMeasurable (fun σ ↦ uB σ y) μ)
    (hMA_meas : AEStronglyMeasurable MA μ) (hMB_meas : AEStronglyMeasurable MB μ)
    (hMA_nn : ∀ σ : α, 0 ≤ MA σ) (hMB_nn : ∀ σ : α, 0 ≤ MB σ)
    (hbA : ∀ σ x, ‖uA σ x‖ ≤ MA σ) (hbB : ∀ σ y, ‖uB σ y‖ ≤ MB σ)
    (hint : Integrable (fun σ ↦ MA σ * MB σ) μ)
    (hψ : ∀ x y : ℝ, ψ (x, y) = ∫ σ, uA σ x * uB σ y ∂μ) :
    ∃ (β : Type) (_ : MeasurableSpace β) (ν : Measure β) (FA FB : β → ℝ → ℂ),
      IsPsiRep ν FA FB ψ ∧
      (∫ ω, funcSupNorm (FA ω) * funcSupNorm (FB ω) ∂ν) = ∫ σ, MA σ * MB σ ∂μ := by
  let fA : ℝ → α → ℝ → ℂ := fun sgn σ x ↦ (1 / 2 : ℂ) * circleSplit sgn (MA σ) (uA σ x)
  let fB : ℝ → α → ℝ → ℂ := fun sgn σ y ↦ (1 / 2 : ℂ) * circleSplit sgn (MB σ) (uB σ y)
  have hbranch : ∀ (sA sB : ℝ), sA ^ 2 = 1 → sB ^ 2 = 1 →
      IsPsiRep μ (fA sA) (fB sB) (fun p ↦ ∫ σ, fA sA σ p.1 * fB sB σ p.2 ∂μ) ∧
      (∫ σ, funcSupNorm (fA sA σ) * funcSupNorm (fB sB σ) ∂μ) =
        (1 / 4 : ℝ) * ∫ σ, MA σ * MB σ ∂μ := fun sA sB hsA hsB ↦ by
    have hbFA : ∀ σ, IsBoundedFunc (fA sA σ) ∧ funcSupNorm (fA sA σ) = (1 / 2) * MA σ := fun σ ↦
      isBoundedFunc_and_funcSupNorm_of_norm_eq fun x ↦ by
        simp [fA, norm_circleSplit hsA (hMA_nn σ) (hbA σ x)]
    have hbFB : ∀ σ, IsBoundedFunc (fB sB σ) ∧ funcSupNorm (fB sB σ) = (1 / 2) * MB σ := fun σ ↦
      isBoundedFunc_and_funcSupNorm_of_norm_eq fun y ↦ by
        simp [fB, norm_circleSplit hsB (hMB_nn σ) (hbB σ y)]
    have hcost : (fun σ ↦ funcSupNorm (fA sA σ) * funcSupNorm (fB sB σ)) =
        fun σ ↦ (1 / 4 : ℝ) * (MA σ * MB σ) := by ext σ; rw [(hbFA σ).2, (hbFB σ).2]; ring
    refine ⟨⟨inferInstance, fun σ ↦ (hbFA σ).1, fun σ ↦ (hbFB σ).1,
      fun x ↦ (((measurable_circleSplit sA).comp_aemeasurable
        (hMA_meas.aemeasurable.prodMk (hmA x).aemeasurable)).aestronglyMeasurable).const_mul _,
      fun y ↦ (((measurable_circleSplit sB).comp_aemeasurable
        (hMB_meas.aemeasurable.prodMk (hmB y).aemeasurable)).aestronglyMeasurable).const_mul _,
      hcost ▸ hint.const_mul (1 / 4 : ℝ), fun _ _ ↦ rfl⟩, ?_⟩
    rw [hcost, integral_const_mul]
  obtain ⟨hr₀₀, hc₀₀⟩ := hbranch 1 1 (by norm_num) (by norm_num)
  obtain ⟨hr₀₁, hc₀₁⟩ := hbranch 1 (-1) (by norm_num) (by norm_num)
  obtain ⟨hr₁₀, hc₁₀⟩ := hbranch (-1) 1 (by norm_num) (by norm_num)
  obtain ⟨hr₁₁, hc₁₁⟩ := hbranch (-1) (-1) (by norm_num) (by norm_num)
  obtain ⟨hr₀, hc₀⟩ := isPsiRep_add hr₀₀ hr₀₁
  obtain ⟨hr₁, hc₁⟩ := isPsiRep_add hr₁₀ hr₁₁
  obtain ⟨hr, hc⟩ := isPsiRep_add hr₀ hr₁
  have hψ_eq : (((fun p : ℝ × ℝ ↦ ∫ σ, fA 1 σ p.1 * fB 1 σ p.2 ∂μ) +
      fun p : ℝ × ℝ ↦ ∫ σ, fA 1 σ p.1 * fB (-1) σ p.2 ∂μ) +
      ((fun p : ℝ × ℝ ↦ ∫ σ, fA (-1) σ p.1 * fB 1 σ p.2 ∂μ) +
      fun p : ℝ × ℝ ↦ ∫ σ, fA (-1) σ p.1 * fB (-1) σ p.2 ∂μ)) = ψ := by
    ext ⟨x, y⟩; simp only [Pi.add_apply]
    have hi₀₀ := hr₀₀.integrable_eval x y; have hi₀₁ := hr₀₁.integrable_eval x y
    have hi₁₀ := hr₁₀.integrable_eval x y; have hi₁₁ := hr₁₁.integrable_eval x y
    have hi₀ : Integrable (fun σ ↦ fA 1 σ x * fB 1 σ y + fA 1 σ x * fB (-1) σ y) μ :=
      hi₀₀.add hi₀₁
    have hi₁ : Integrable (fun σ ↦ fA (-1) σ x * fB 1 σ y + fA (-1) σ x * fB (-1) σ y) μ :=
      hi₁₀.add hi₁₁
    rw [← integral_add hi₀₀ hi₀₁, ← integral_add hi₁₀ hi₁₁, ← integral_add hi₀ hi₁, hψ x y]
    congr 1; ext σ
    calc (fA 1 σ x * fB 1 σ y + fA 1 σ x * fB (-1) σ y) +
          (fA (-1) σ x * fB 1 σ y + fA (-1) σ x * fB (-1) σ y)
        = (fA 1 σ x + fA (-1) σ x) * (fB 1 σ y + fB (-1) σ y) := by ring
      _ = uA σ x * uB σ y := by
          dsimp [fA, fB]; rw [circleSplit_avg (MA σ) (uA σ x), circleSplit_avg (MB σ) (uB σ y)]
  exact ⟨_, inferInstance, _, _, _, hψ_eq ▸ hr,
    by rw [hc, hc₀, hc₁, hc₀₀, hc₀₁, hc₁₀, hc₁₁]; ring⟩

/-- Doob's countable essential supremum for a pointwise bounded family of $\mu$-measurable
functions on a $\sigma$-finite measure space. -/
private lemma exists_aemeasurable_essSup_bound {α : Type} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] {f : α → ℝ → ℂ} (hb : ∀ σ : α, IsBoundedFunc (f σ))
    (hm : ∀ x : ℝ, AEStronglyMeasurable (fun σ ↦ f σ x) μ) :
    ∃ M : α → ℝ, AEStronglyMeasurable M μ ∧ (∀ σ : α, 0 ≤ M σ) ∧
      (∀ σ : α, M σ ≤ funcSupNorm (f σ)) ∧ ∀ x : ℝ, ∀ᵐ σ ∂μ, ‖f σ x‖ ≤ M σ := by
  have hm_norm : ∀ x : ℝ, AEMeasurable (fun σ ↦ ‖f σ x‖) μ := fun x ↦ (hm x).norm.aemeasurable
  let g : ℝ → α → ℝ := fun x ↦ (hm_norm x).mk (fun σ ↦ ‖f σ x‖)
  have hg_meas : ∀ x : ℝ, Measurable (g x) := fun x ↦ (hm_norm x).measurable_mk
  have hg_ae : ∀ x : ℝ, (fun σ ↦ ‖f σ x‖) =ᵐ[μ] g x := fun x ↦ (hm_norm x).ae_eq_mk
  have hcount : ∀ q : ℚ, ∃ E : Set ℝ, E.Countable ∧
      ∀ x : ℝ, {σ : α | (q : ℝ) < g x σ} ≤ᵐ[μ] ⋃ y ∈ E, {σ : α | (q : ℝ) < g y σ} := fun q ↦ by
    let C : Set (Set α) := Set.range fun x : ℝ ↦ {σ : α | (q : ℝ) < g x σ}
    obtain ⟨D, hDC, hD_count, hD_ae⟩ := Measure.exists_ae_subset_biUnion_countable μ
      (C := C) (by rintro _ ⟨x, rfl⟩; exact measurableSet_lt measurable_const (hg_meas x))
    choose idx hidx using fun s : D ↦ hDC s.2
    have : Countable D := hD_count.to_subtype
    refine ⟨Set.range idx, Set.countable_range idx, fun x ↦
      (hD_ae _ ⟨x, rfl⟩).trans (LE.le.eventuallySubset fun σ hσ ↦ ?_)⟩
    obtain ⟨s, hsD, hσs⟩ := Set.mem_sUnion.mp hσ
    have hidx' : {σ : α | (q : ℝ) < g (idx ⟨s, hsD⟩) σ} = s := hidx ⟨s, hsD⟩
    exact Set.mem_iUnion₂.mpr ⟨idx ⟨s, hsD⟩, ⟨⟨s, hsD⟩, rfl⟩, hidx'.symm ▸ hσs⟩
  choose Eq hEq_count hEq_ae using hcount
  let E : Set ℝ := (⋃ q : ℚ, Eq q) ∪ {0}
  have hE_count : E.Countable := (Set.countable_iUnion hEq_count).union (Set.countable_singleton 0)
  have h0E : (0 : ℝ) ∈ E := Or.inr (Set.mem_singleton 0)
  have : Countable E := hE_count.to_subtype
  have : Nonempty E := ⟨⟨0, h0E⟩⟩
  let M : α → ℝ := fun σ ↦ ⨆ x : E, ‖f σ x.1‖
  have hM_bdd : ∀ σ : α, BddAbove (Set.range fun x : E ↦ ‖f σ x.1‖) := fun σ ↦
    ⟨funcSupNorm (f σ), by rintro _ ⟨x, rfl⟩; exact norm_apply_le_funcSupNorm (hb σ) x.1⟩
  refine ⟨M, (AEMeasurable.iSup fun x : E ↦ hm_norm x.1).aestronglyMeasurable,
    fun σ ↦ (norm_nonneg (f σ 0)).trans (le_ciSup (hM_bdd σ) ⟨0, h0E⟩),
    fun σ ↦ ciSup_le fun x : E ↦ norm_apply_le_funcSupNorm (hb σ) x.1, fun x ↦ ?_⟩
  filter_upwards [hg_ae x, (ae_ball_iff hE_count).mpr fun y _ ↦ hg_ae y,
    ae_all_iff.mpr fun q ↦ hEq_ae q x] with σ hσx hσE hσQ
  by_contra! hlt
  obtain ⟨q, hMq, hqx⟩ := exists_rat_btwn hlt
  obtain ⟨y, hyEq, hgy⟩ := Set.mem_iUnion₂.mp (hσQ q (by rwa [← hσx]))
  have hyE : y ∈ E := Or.inl (Set.mem_iUnion.mpr ⟨q, hyEq⟩)
  have hy_le : ‖f σ y‖ ≤ M σ := le_ciSup (hM_bdd σ) ⟨y, hyE⟩
  change (q : ℝ) < g y σ at hgy; rw [← hσE y hyE] at hgy; linarith

/-- Product of two `IsPsiRep` factorizations on $\alpha_1 \times \alpha_2$ when the product
sup-norm integrand is $\mu_1 \times \mu_2$-measurable. -/
lemma isPsiRep_mul {α₁ α₂ : Type} [MeasurableSpace α₁] [MeasurableSpace α₂]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂}
    {fA₁ fB₁ : α₁ → ℝ → ℂ} {fA₂ fB₂ : α₂ → ℝ → ℂ} {ψ₁ ψ₂ : ℝ × ℝ → ℂ}
    (h₁ : IsPsiRep μ₁ fA₁ fB₁ ψ₁) (h₂ : IsPsiRep μ₂ fA₂ fB₂ ψ₂)
    (hm : AEStronglyMeasurable (fun p : α₁ × α₂ ↦
      funcSupNorm (fA₁ p.1 * fA₂ p.2) * funcSupNorm (fB₁ p.1 * fB₂ p.2)) (μ₁.prod μ₂)) :
    IsPsiRep (μ₁.prod μ₂) (fun p ↦ fA₁ p.1 * fA₂ p.2) (fun p ↦ fB₁ p.1 * fB₂ p.2) (ψ₁ * ψ₂) := by
  have := h₁.1; have := h₂.1
  obtain ⟨_, hbA₁, hbB₁, hmA₁, hmB₁, hint₁, heq₁⟩ := h₁
  obtain ⟨_, hbA₂, hbB₂, hmA₂, hmB₂, hint₂, heq₂⟩ := h₂
  refine ⟨inferInstance, fun p ↦ (hbA₁ p.1).mul (hbA₂ p.2), fun p ↦ (hbB₁ p.1).mul (hbB₂ p.2),
    fun x ↦ ((hmA₁ x).comp_fst).mul ((hmA₂ x).comp_snd),
    fun y ↦ ((hmB₁ y).comp_fst).mul ((hmB₂ y).comp_snd), ?_, fun x y ↦ ?_⟩
  · refine (hint₁.mul_prod hint₂).mono' hm (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (funcSupNorm_nonneg _) (funcSupNorm_nonneg _))]
    calc funcSupNorm (fA₁ p.1 * fA₂ p.2) * funcSupNorm (fB₁ p.1 * fB₂ p.2)
        ≤ (funcSupNorm (fA₁ p.1) * funcSupNorm (fA₂ p.2)) *
          (funcSupNorm (fB₁ p.1) * funcSupNorm (fB₂ p.2)) :=
          mul_le_mul (funcSupNorm_mul_le (hbA₁ p.1) (hbA₂ p.2))
            (funcSupNorm_mul_le (hbB₁ p.1) (hbB₂ p.2)) (funcSupNorm_nonneg _)
            (mul_nonneg (funcSupNorm_nonneg _) (funcSupNorm_nonneg _))
      _ = (funcSupNorm (fA₁ p.1) * funcSupNorm (fB₁ p.1)) *
          (funcSupNorm (fA₂ p.2) * funcSupNorm (fB₂ p.2)) := by ring
  · rw [Pi.mul_apply, heq₁ x y, heq₂ x y, ← integral_prod_mul]
    congr 1; ext p; simp only [Pi.mul_apply]; ring

private lemma exists_clean_truncation {α : Type} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] {f : α → ℝ → ℂ} (hb : ∀ σ : α, IsBoundedFunc (f σ))
    (hm : ∀ x : ℝ, AEStronglyMeasurable (fun σ ↦ f σ x) μ) :
    ∃ (u : α → ℝ → ℂ) (M : α → ℝ), (∀ x : ℝ, AEStronglyMeasurable (fun σ ↦ u σ x) μ) ∧
      AEStronglyMeasurable M μ ∧ (∀ σ : α, 0 ≤ M σ) ∧ (∀ σ : α, M σ ≤ funcSupNorm (f σ)) ∧
      (∀ σ x, ‖u σ x‖ ≤ M σ) ∧ ∀ x : ℝ, (fun σ ↦ u σ x) =ᵐ[μ] fun σ ↦ f σ x := by
  obtain ⟨M, hmM, hnnM, hleM, haeM⟩ := exists_aemeasurable_essSup_bound μ hb hm
  let u : α → ℝ → ℂ := fun σ x ↦ if ‖f σ x‖ ≤ M σ then f σ x else 0
  have hu_ae : ∀ x : ℝ, (fun σ ↦ u σ x) =ᵐ[μ] fun σ ↦ f σ x := fun x ↦ by
    filter_upwards [haeM x] with σ hσ; simp [u, hσ]
  refine ⟨u, M, fun x ↦ (hm x).congr (hu_ae x).symm, hmM, hnnM, hleM, fun σ x ↦ ?_, hu_ae⟩
  dsimp [u]; split_ifs with h <;> [exact h; simp [hnnM σ]]

private lemma exists_isPsiRep_mul_le {α₁ α₂ : Type} [MeasurableSpace α₁] [MeasurableSpace α₂]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂}
    {fA₁ fB₁ : α₁ → ℝ → ℂ} {fA₂ fB₂ : α₂ → ℝ → ℂ} {ψ₁ ψ₂ : ℝ × ℝ → ℂ}
    (h₁ : IsPsiRep μ₁ fA₁ fB₁ ψ₁) (h₂ : IsPsiRep μ₂ fA₂ fB₂ ψ₂) :
    ∃ (β : Type) (_ : MeasurableSpace β) (ν : Measure β) (FA FB : β → ℝ → ℂ),
      IsPsiRep ν FA FB (ψ₁ * ψ₂) ∧
      (∫ ω, funcSupNorm (FA ω) * funcSupNorm (FB ω) ∂ν) ≤
        (∫ σ₁, funcSupNorm (fA₁ σ₁) * funcSupNorm (fB₁ σ₁) ∂μ₁) *
        (∫ σ₂, funcSupNorm (fA₂ σ₂) * funcSupNorm (fB₂ σ₂) ∂μ₂) := by
  have := h₁.1; have := h₂.1
  obtain ⟨_, hbA₁, hbB₁, hmA₁, hmB₁, hint₁, heq₁⟩ := h₁
  obtain ⟨_, hbA₂, hbB₂, hmA₂, hmB₂, hint₂, heq₂⟩ := h₂
  obtain ⟨uA₁, MA₁, hmuA₁, hmMA₁, hnnMA₁, hleMA₁, hbuA₁, huA₁_ae⟩ :=
    exists_clean_truncation μ₁ hbA₁ hmA₁
  obtain ⟨uB₁, MB₁, hmuB₁, hmMB₁, hnnMB₁, hleMB₁, hbuB₁, huB₁_ae⟩ :=
    exists_clean_truncation μ₁ hbB₁ hmB₁
  obtain ⟨uA₂, MA₂, hmuA₂, hmMA₂, hnnMA₂, hleMA₂, hbuA₂, huA₂_ae⟩ :=
    exists_clean_truncation μ₂ hbA₂ hmA₂
  obtain ⟨uB₂, MB₂, hmuB₂, hmMB₂, hnnMB₂, hleMB₂, hbuB₂, huB₂_ae⟩ :=
    exists_clean_truncation μ₂ hbB₂ hmB₂
  have hintM₁ : Integrable (fun σ₁ ↦ MA₁ σ₁ * MB₁ σ₁) μ₁ :=
    hint₁.mono' (hmMA₁.mul hmMB₁) (Eventually.of_forall fun σ₁ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hnnMA₁ σ₁) (hnnMB₁ σ₁))]
      exact mul_le_mul (hleMA₁ σ₁) (hleMB₁ σ₁) (hnnMB₁ σ₁) (funcSupNorm_nonneg _))
  have hintM₂ : Integrable (fun σ₂ ↦ MA₂ σ₂ * MB₂ σ₂) μ₂ :=
    hint₂.mono' (hmMA₂.mul hmMB₂) (Eventually.of_forall fun σ₂ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hnnMA₂ σ₂) (hnnMB₂ σ₂))]
      exact mul_le_mul (hleMA₂ σ₂) (hleMB₂ σ₂) (hnnMB₂ σ₂) (funcSupNorm_nonneg _))
  have hrewM : (fun p : α₁ × α₂ ↦ (MA₁ p.1 * MA₂ p.2) * (MB₁ p.1 * MB₂ p.2)) =
      fun p : α₁ × α₂ ↦ (MA₁ p.1 * MB₁ p.1) * (MA₂ p.2 * MB₂ p.2) := by ext p; ring
  obtain ⟨β, mβ, ν, FA, FB, hrep, hcost⟩ := exists_isPsiRep_of_dominated (μ₁.prod μ₂)
    (uA := fun p x ↦ uA₁ p.1 x * uA₂ p.2 x) (uB := fun p y ↦ uB₁ p.1 y * uB₂ p.2 y)
    (MA := fun p ↦ MA₁ p.1 * MA₂ p.2) (MB := fun p ↦ MB₁ p.1 * MB₂ p.2) (ψ := ψ₁ * ψ₂)
    (fun x ↦ ((hmuA₁ x).comp_fst).mul ((hmuA₂ x).comp_snd))
    (fun y ↦ ((hmuB₁ y).comp_fst).mul ((hmuB₂ y).comp_snd))
    (hmMA₁.comp_fst.mul hmMA₂.comp_snd) (hmMB₁.comp_fst.mul hmMB₂.comp_snd)
    (fun p ↦ mul_nonneg (hnnMA₁ p.1) (hnnMA₂ p.2)) (fun p ↦ mul_nonneg (hnnMB₁ p.1) (hnnMB₂ p.2))
    (fun p x ↦ by
      rw [norm_mul]; exact mul_le_mul (hbuA₁ p.1 x) (hbuA₂ p.2 x) (norm_nonneg _) (hnnMA₁ p.1))
    (fun p y ↦ by
      rw [norm_mul]; exact mul_le_mul (hbuB₁ p.1 y) (hbuB₂ p.2 y) (norm_nonneg _) (hnnMB₁ p.1))
    (hrewM ▸ hintM₁.mul_prod hintM₂)
    (fun x y ↦ by
      have hrew : (fun p : α₁ × α₂ ↦ (uA₁ p.1 x * uA₂ p.2 x) * (uB₁ p.1 y * uB₂ p.2 y)) =
          fun p : α₁ × α₂ ↦ (uA₁ p.1 x * uB₁ p.1 y) * (uA₂ p.2 x * uB₂ p.2 y) := by ext p; ring
      rw [hrew, integral_prod_mul (f := fun σ₁ ↦ uA₁ σ₁ x * uB₁ σ₁ y)
        (g := fun σ₂ ↦ uA₂ σ₂ x * uB₂ σ₂ y), Pi.mul_apply, heq₁ x y, heq₂ x y]
      congr 1
      · exact (integral_congr_ae ((huA₁_ae x).mul (huB₁_ae y))).symm
      · exact (integral_congr_ae ((huA₂_ae x).mul (huB₂_ae y))).symm)
  refine ⟨β, mβ, ν, FA, FB, hrep, hcost.le.trans ?_⟩
  rw [hrewM, integral_prod_mul (f := fun σ₁ ↦ MA₁ σ₁ * MB₁ σ₁)
    (g := fun σ₂ ↦ MA₂ σ₂ * MB₂ σ₂)]
  exact mul_le_mul
    (integral_mono hintM₁ hint₁ fun σ₁ ↦
      mul_le_mul (hleMA₁ σ₁) (hleMB₁ σ₁) (hnnMB₁ σ₁) (funcSupNorm_nonneg _))
    (integral_mono hintM₂ hint₂ fun σ₂ ↦
      mul_le_mul (hleMA₂ σ₂) (hleMB₂ σ₂) (hnnMB₂ σ₂) (funcSupNorm_nonneg _))
    (integral_nonneg fun σ₂ ↦ mul_nonneg (hnnMA₂ σ₂) (hnnMB₂ σ₂))
    (integral_nonneg fun σ₁ ↦ mul_nonneg (funcSupNorm_nonneg _) (funcSupNorm_nonneg _))

/-- Pointwise multiplication preserves membership in $\Psi$. -/
lemma memPsi_mul {ψ₁ ψ₂ : ℝ × ℝ → ℂ} (h₁ : MemPsi ψ₁) (h₂ : MemPsi ψ₂) :
    MemPsi (ψ₁ * ψ₂) := by
  obtain ⟨_, _, _, _, _, hr₁⟩ := h₁; obtain ⟨_, _, _, _, _, hr₂⟩ := h₂
  obtain ⟨_, _, _, _, _, hr, -⟩ := exists_isPsiRep_mul_le hr₁ hr₂; exact hr.memPsi

/-- Banach-algebra submultiplicativity of `psiNorm` on $\Psi$. -/
lemma psiNorm_mul_le {ψ₁ ψ₂ : ℝ × ℝ → ℂ} (h₁ : MemPsi ψ₁) (h₂ : MemPsi ψ₂) :
    psiNorm (ψ₁ * ψ₂) ≤ psiNorm ψ₁ * psiNorm ψ₂ := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let B : ℝ := psiNorm ψ₁ + psiNorm ψ₂ + 1
  have hB : 0 < B := by dsimp [B]; linarith [psiNorm_nonneg ψ₁, psiNorm_nonneg ψ₂]
  let δ : ℝ := min 1 (ε / (2 * B))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (mul_pos zero_lt_two hB))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδB : δ * B ≤ ε / 2 := by
    calc δ * B ≤ (ε / (2 * B)) * B := mul_le_mul_of_nonneg_right (min_le_right _ _) hB.le
      _ = ε / 2 := by field_simp [hB.ne']
  obtain ⟨_, _, μ₁, fA₁, fB₁, hr₁, hc₁⟩ := exists_isPsiRep_lt_add_eps h₁ hδ
  obtain ⟨_, _, μ₂, fA₂, fB₂, hr₂, hc₂⟩ := exists_isPsiRep_lt_add_eps h₂ hδ
  obtain ⟨_, _, ν, FA, FB, hr, hcost⟩ := exists_isPsiRep_mul_le hr₁ hr₂
  calc psiNorm (ψ₁ * ψ₂)
      ≤ ∫ ω, funcSupNorm (FA ω) * funcSupNorm (FB ω) ∂ν := psiNorm_le_of_isPsiRep hr
    _ ≤ (∫ σ₁, funcSupNorm (fA₁ σ₁) * funcSupNorm (fB₁ σ₁) ∂μ₁) *
        (∫ σ₂, funcSupNorm (fA₂ σ₂) * funcSupNorm (fB₂ σ₂) ∂μ₂) := hcost
    _ ≤ (psiNorm ψ₁ + δ) * (psiNorm ψ₂ + δ) := mul_le_mul hc₁.le hc₂.le
        (integral_nonneg fun _ ↦ mul_nonneg (funcSupNorm_nonneg _) (funcSupNorm_nonneg _))
        (add_nonneg (psiNorm_nonneg ψ₁) hδ.le)
    _ = psiNorm ψ₁ * psiNorm ψ₂ + δ * (psiNorm ψ₁ + psiNorm ψ₂ + δ) := by ring
    _ ≤ psiNorm ψ₁ * psiNorm ψ₂ + δ * B := by dsimp [B]; nlinarith [hδ, hδ1]
    _ < psiNorm ψ₁ * psiNorm ψ₂ + ε := by linarith

/-- Finite sums preserve membership in $\Psi$. -/
lemma memPsi_finset_sum {ι : Type*} (s : Finset ι) {Φ : ι → ℝ × ℝ → ℂ}
    (h : ∀ i ∈ s, MemPsi (Φ i)) : MemPsi (∑ i ∈ s, Φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact memPsi_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Any bivariate function supported inside a finite Cartesian grid $s_A \times s_B$ belongs to
$\Psi$. -/
lemma memPsi_of_support_subset_prod_finset {ψ : ℝ × ℝ → ℂ} (sA sB : Finset ℝ)
    (hsupp : ∀ x y : ℝ, ψ (x, y) ≠ 0 → x ∈ sA ∧ y ∈ sB) : MemPsi ψ := by
  let δ : ℝ → ℝ → ℂ := fun a x ↦ if x = a then 1 else 0
  have hδ : ∀ a : ℝ, IsBoundedFunc (δ a) := fun a ↦
    isBoundedFunc_of_bound (C := 1) fun x ↦ by dsimp [δ]; split_ifs <;> simp
  have hsum : MemPsi (∑ q ∈ sA ×ˢ sB, ψ q • (fun p : ℝ × ℝ ↦ δ q.1 p.1 * δ q.2 p.2)) :=
    memPsi_finset_sum (sA ×ˢ sB) fun q _ ↦ memPsi_smul (ψ q) (memPsi_mul_sep (hδ q.1) (hδ q.2))
  convert hsum using 1; ext ⟨x, y⟩; rw [Finset.sum_apply]
  by_cases hmem : (x, y) ∈ sA ×ˢ sB
  · rw [Finset.sum_eq_single (x, y)]
    · simp [δ]
    · intro q _ hne; simp only [Pi.smul_apply, smul_eq_mul, δ]
      split_ifs with hx hy <;> [exact absurd (Prod.ext hx.symm hy.symm) hne; ring; ring; ring]
    · exact fun habs ↦ absurd hmem habs
  · rw [Finset.sum_eq_zero]
    · by_contra hne; exact hmem (Finset.mem_product.mpr (hsupp x y hne))
    · intro q hq
      have hne : (x, y) ≠ q := fun heq ↦ hmem (heq ▸ hq)
      simp only [Pi.smul_apply, smul_eq_mul, δ]
      split_ifs with hx hy <;> [exact absurd (Prod.ext hx hy) hne; ring; ring; ring]

/-! ### Integral-Transform Bounds and Forward-Kernel Counterexample -/

/-- Repaired $L^1$ bound on the projective integral norm: if
$g(t) = \int_{\mathbb{R}} K(s, t) \tilde{g}(s)\,ds$ with
$K(s, \beta(x, y)) = f_{A,s}(x) f_{B,s}(y)$, $\|f_{A,s}\|_\infty \le c_A$,
$\|f_{B,s}\|_\infty \le c_B$, and $\tilde{g} \in L^1(\mathbb{R})$, then
$\psi(x, y) = g(\beta(x, y))$ belongs to $\Psi$ and satisfies
$\|\psi\|_\Psi \le c_A c_B \int_{\mathbb{R}} \|\tilde{g}(s)\|\,ds$. -/
theorem thm1_psiNorm_le_l1 {g gTilde : ℝ → ℂ} {K : ℝ → ℝ → ℂ} {β : ℝ × ℝ → ℝ}
    {fA fB : ℝ → ℝ → ℂ} {cA cB : ℝ} (hcA : 0 ≤ cA) (hcB : 0 ≤ cB)
    (hgTilde : Integrable gTilde volume)
    (hmA : ∀ x : ℝ, AEStronglyMeasurable (fun s ↦ fA s x) volume)
    (hmB : ∀ y : ℝ, AEStronglyMeasurable (fun s ↦ fB s y) volume)
    (hfA : ∀ s : ℝ, IsBoundedFunc (fA s) ∧ funcSupNorm (fA s) ≤ cA)
    (hfB : ∀ s : ℝ, IsBoundedFunc (fB s) ∧ funcSupNorm (fB s) ≤ cB)
    (hg : ∀ t : ℝ, g t = ∫ s : ℝ, K s t * gTilde s)
    (hK : ∀ s x y : ℝ, K s (β (x, y)) = fA s x * fB s y) :
    MemPsi (fun p ↦ g (β p)) ∧
    psiNorm (fun p ↦ g (β p)) ≤ cA * cB * ∫ s : ℝ, ‖gTilde s‖ := by
  obtain ⟨_, _, _, _, _, hrep, hcost⟩ := exists_isPsiRep_of_dominated volume
    (uA := fun s x ↦ gTilde s * fA s x) (uB := fB)
    (MA := fun s ↦ ‖gTilde s‖ * cA) (MB := fun _ ↦ cB) (ψ := fun p ↦ g (β p))
    (fun x ↦ hgTilde.aestronglyMeasurable.mul (hmA x)) hmB
    (hgTilde.norm.aestronglyMeasurable.mul_const cA) aestronglyMeasurable_const
    (fun s ↦ mul_nonneg (norm_nonneg (gTilde s)) hcA) (fun _ ↦ hcB)
    (fun s x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((norm_apply_le_funcSupNorm (hfA s).1 x).trans (hfA s).2) (norm_nonneg _))
    (fun s y ↦ (norm_apply_le_funcSupNorm (hfB s).1 y).trans (hfB s).2)
    ((hgTilde.norm.mul_const cA).mul_const cB)
    (fun x y ↦ by rw [hg (β (x, y))]; congr 1; ext s; rw [hK s x y]; ring)
  refine ⟨hrep.memPsi, (psiNorm_le_of_isPsiRep hrep).trans_eq ?_⟩
  have hrew : (fun s : ℝ ↦ (‖gTilde s‖ * cA) * cB) = fun s : ℝ ↦ (cA * cB) * ‖gTilde s‖ := by
    ext s; ring
  rw [hcost, hrew, integral_const_mul]

/-- Repaired inverse-kernel bound on `psiNorm`: if in addition $g$ is bounded and $\tilde{g}$ is
recovered via an integrable inverse transform kernel
$\tilde{g}(s) = \int_{\mathbb{R}} K_{\mathrm{inv}}(s, t) g(t)\,dt$, then
$\|\psi\|_\Psi \le c_A c_B (\int_{\mathbb{R}} \int_{\mathbb{R}} \|K_{\mathrm{inv}}(s, t)\|\,dt\,ds)
\|g\|_\infty$. -/
theorem thm1_psiNorm_le_invKernel_mul_sup {g gTilde : ℝ → ℂ} {K KInv : ℝ → ℝ → ℂ}
    {β : ℝ × ℝ → ℝ} {fA fB : ℝ → ℝ → ℂ} {cA cB : ℝ} (hcA : 0 ≤ cA) (hcB : 0 ≤ cB)
    (hg_bdd : IsBoundedFunc g) (hgTilde : Integrable gTilde volume)
    (hmA : ∀ x : ℝ, AEStronglyMeasurable (fun s ↦ fA s x) volume)
    (hmB : ∀ y : ℝ, AEStronglyMeasurable (fun s ↦ fB s y) volume)
    (hfA : ∀ s : ℝ, IsBoundedFunc (fA s) ∧ funcSupNorm (fA s) ≤ cA)
    (hfB : ∀ s : ℝ, IsBoundedFunc (fB s) ∧ funcSupNorm (fB s) ≤ cB)
    (hg : ∀ t : ℝ, g t = ∫ s : ℝ, K s t * gTilde s)
    (hK : ∀ s x y : ℝ, K s (β (x, y)) = fA s x * fB s y)
    (hgTilde_inv : ∀ s : ℝ, gTilde s = ∫ t : ℝ, KInv s t * g t)
    (hKInv_norm : ∀ s : ℝ, Integrable (fun t ↦ ‖KInv s t‖) volume)
    (hKInv_g : ∀ s : ℝ, Integrable (fun t ↦ KInv s t * g t) volume)
    (hKInv_int : Integrable (fun s ↦ ∫ t : ℝ, ‖KInv s t‖) volume) :
    MemPsi (fun p ↦ g (β p)) ∧
    psiNorm (fun p ↦ g (β p)) ≤
      cA * cB * (∫ s : ℝ, ∫ t : ℝ, ‖KInv s t‖) * funcSupNorm g := by
  obtain ⟨hmem, hle⟩ := thm1_psiNorm_le_l1 hcA hcB hgTilde hmA hmB hfA hfB hg hK
  refine ⟨hmem, hle.trans ?_⟩
  have hpt : ∀ s : ℝ, ‖gTilde s‖ ≤ (∫ t : ℝ, ‖KInv s t‖) * funcSupNorm g := fun s ↦ by
    rw [hgTilde_inv s, ← integral_mul_const]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono (hKInv_g s).norm ((hKInv_norm s).mul_const (funcSupNorm g)) fun t ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_apply_le_funcSupNorm hg_bdd t) (norm_nonneg _)
  rw [mul_assoc (cA * cB)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hcA hcB)
  rw [← integral_mul_const]
  exact integral_mono hgTilde.norm (hKInv_int.mul_const (funcSupNorm g)) hpt

/-- Explicit counterexample refuting the literal forward-kernel inequality
$\|\psi\|_\Psi \le c_A c_B (\int_{\mathbb{R}} \|K(s, \cdot)\|_\infty\,ds) \|g\|_\infty$:
taking $K(s, t) = \frac{1}{10} \mathbf{1}_{[-1, 1]}(s)$,
$\tilde{g}(s) = 10 \mathbf{1}_{[-1, 1]}(s)$, $g(t) = 2$, $\beta(x, y) = x - y$,
$f_{A,s}(x) = f_{B,s}(y) = \frac{1}{\sqrt{10}} \mathbf{1}_{[-1, 1]}(s)$, and $c_A = c_B = 1$
satisfies every hypothesis of the integral-transform bound with $\|\psi\|_\Psi = 2$, while the
literal right-hand side equals $2 / 5 < 2$. -/
theorem erratum_thm1_eq20_counterexample :
    let I : Set ℝ := Set.Icc (-1 : ℝ) 1
    let K : ℝ → ℝ → ℂ := fun s _ ↦ if s ∈ I then (1 / 10 : ℂ) else 0
    let gTilde : ℝ → ℂ := fun s ↦ if s ∈ I then (10 : ℂ) else 0
    let g : ℝ → ℂ := fun _ ↦ (2 : ℂ)
    let β : ℝ × ℝ → ℝ := fun p ↦ p.1 - p.2
    let fA : ℝ → ℝ → ℂ := fun s _ ↦ if s ∈ I then (1 / (Real.sqrt 10 : ℂ)) else 0
    let fB : ℝ → ℝ → ℂ := fun s _ ↦ if s ∈ I then (1 / (Real.sqrt 10 : ℂ)) else 0
    let cA : ℝ := 1; let cB : ℝ := 1; let ψ : ℝ × ℝ → ℂ := fun p ↦ g (β p)
    0 < cA ∧ 0 < cB ∧ Integrable gTilde volume ∧ IsBoundedFunc g ∧
    (∀ s : ℝ, IsBoundedFunc (K s)) ∧ Integrable (fun s : ℝ ↦ funcSupNorm (K s)) volume ∧
    (∀ s : ℝ, IsBoundedFunc (fA s) ∧ funcSupNorm (fA s) ≤ cA) ∧
    (∀ s : ℝ, IsBoundedFunc (fB s) ∧ funcSupNorm (fB s) ≤ cB) ∧
    (∀ t : ℝ, g t = ∫ s : ℝ, K s t * gTilde s) ∧
    (∀ s x y : ℝ, K s (β (x, y)) = fA s x * fB s y) ∧
    (∀ x y : ℝ, ψ (x, y) = ∫ s : ℝ, fA s x * fB s y * gTilde s) ∧ MemPsi ψ ∧ psiNorm ψ = 2 ∧
    cA * cB * (∫ s : ℝ, funcSupNorm (K s)) * funcSupNorm g = 2 / 5 ∧
    ¬ (psiNorm ψ ≤ cA * cB * (∫ s : ℝ, funcSupNorm (K s)) * funcSupNorm g) := by
  intro I K gTilde g β fA fB cA cB ψ
  have hvol_lt : volume I < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hvol_real : volume.real I = 2 := by rw [Measure.real_def, Real.volume_Icc]; norm_num
  have hind_sup : ∀ (c : ℂ) (s : ℝ), IsBoundedFunc (fun _ : ℝ ↦ if s ∈ I then c else 0) ∧
      funcSupNorm (fun _ : ℝ ↦ if s ∈ I then c else 0) = I.indicator (fun _ ↦ ‖c‖) s := by
    intro c s
    by_cases hs : s ∈ I <;> [rw [Set.indicator_of_mem hs]; rw [Set.indicator_of_notMem hs]]
      <;> simp [hs, IsBoundedFunc.const]
  have hgTilde_int : Integrable gTilde volume := by
    rw [show gTilde = I.indicator (fun _ ↦ (10 : ℂ)) by ext s; simp [gTilde, Set.indicator]]
    exact (integrableOn_const hvol_lt.ne).integrable_indicator measurableSet_Icc
  have hKs_sup : ∀ s : ℝ, funcSupNorm (K s) = I.indicator (fun _ ↦ (1 / 10 : ℝ)) s := fun s ↦ by
    simpa [K] using (hind_sup (1 / 10 : ℂ) s).2
  have hK_int : Integrable (fun s : ℝ ↦ funcSupNorm (K s)) volume := by
    simp_rw [hKs_sup]; exact (integrableOn_const hvol_lt.ne).integrable_indicator measurableSet_Icc
  have hf_bound : ∀ s : ℝ, IsBoundedFunc (fA s) ∧ funcSupNorm (fA s) ≤ cA := fun s ↦ by
    refine ⟨(hind_sup _ s).1, ?_⟩; rw [show funcSupNorm (fA s) = _ from (hind_sup _ s).2]
    by_cases hs : s ∈ I
    · rw [Set.indicator_of_mem hs, norm_div, norm_one, Complex.norm_of_nonneg (Real.sqrt_nonneg 10)]
      exact div_le_one_of_le₀ (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)) (Real.sqrt_nonneg _)
    · simp [Set.indicator_of_notMem hs, cA]
  have hg_eq : ∀ t : ℝ, g t = ∫ s : ℝ, K s t * gTilde s := fun t ↦ by
    rw [show (fun s : ℝ ↦ K s t * gTilde s) = I.indicator (fun _ ↦ (1 : ℂ)) by
        ext s; by_cases hs : s ∈ I <;> simp [K, gTilde, hs],
      integral_indicator measurableSet_Icc, setIntegral_const, hvol_real]; simp [g]
  have hK_sep : ∀ s x y : ℝ, K s (β (x, y)) = fA s x * fB s y := fun s x y ↦ by
    by_cases hs : s ∈ I
    · simp only [K, fA, fB, hs, ↓reduceIte]
      have hnz : (Real.sqrt 10 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
      field_simp [hnz]; rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    · simp [K, fA, fB, hs]
  have hψ_norm : psiNorm ψ = 2 := by
    change psiNorm (fun _ ↦ (2 : ℂ)) = 2; rw [psiNorm_const]; norm_num
  have hrhs : cA * cB * (∫ s : ℝ, funcSupNorm (K s)) * funcSupNorm g = 2 / 5 := by
    have hintK : (∫ s : ℝ, funcSupNorm (K s)) = 1 / 5 := by
      simp_rw [hKs_sup]; rw [integral_indicator measurableSet_Icc, setIntegral_const, hvol_real]
      norm_num
    rw [hintK, show funcSupNorm g = 2 by dsimp [g]; rw [funcSupNorm_const]; norm_num]
    norm_num [cA, cB]
  refine ⟨by norm_num [cA], by norm_num [cB], hgTilde_int, IsBoundedFunc.const 2,
    fun s ↦ (hind_sup _ s).1, hK_int, hf_bound, hf_bound, hg_eq, hK_sep, fun x y ↦ ?_,
    memPsi_const 2, hψ_norm, hrhs, by rw [hψ_norm, hrhs]; norm_num⟩
  change g (β (x, y)) = ∫ s : ℝ, fA s x * fB s y * gTilde s
  rw [hg_eq (β (x, y))]; congr 1; ext s; rw [hK_sep s x y]

/-! ### Uniformly Equicontinuous Subspace $\Psi_U$ and Lipschitz Approximation -/

/-- A measurable integral factorization on $(\alpha, \mu)$ equipped with an increasing measurable
exhaustion $\bigcup_{k \in \mathbb{N}} S_k = \Sigma$ on each piece of which the factor families
$\{f_{A,\sigma}\}_{\sigma \in S_k}$ and $\{f_{B,\sigma}\}_{\sigma \in S_k}$ are uniformly
equicontinuous. -/
def IsPsiURep {α : Type} [MeasurableSpace α] (μ : Measure α)
    (fA fB : α → ℝ → ℂ) (S : ℕ → Set α) (ψ : ℝ × ℝ → ℂ) : Prop :=
  IsPsiRep μ fA fB ψ ∧ Monotone S ∧ (∀ k : ℕ, MeasurableSet (S k)) ∧ (⋃ k : ℕ, S k) = Set.univ ∧
  (∀ k : ℕ, UniformEquicontinuous (fun (σ : S k) ↦ fA σ.1)) ∧
  (∀ k : ℕ, UniformEquicontinuous (fun (σ : S k) ↦ fB σ.1))

lemma isPsiURep_def {α : Type} [MeasurableSpace α] (μ : Measure α)
    (fA fB : α → ℝ → ℂ) (S : ℕ → Set α) (ψ : ℝ × ℝ → ℂ) :
    IsPsiURep μ fA fB S ψ = (IsPsiRep μ fA fB ψ ∧ Monotone S ∧ (∀ k : ℕ, MeasurableSet (S k)) ∧
      (⋃ k : ℕ, S k) = Set.univ ∧ (∀ k : ℕ, UniformEquicontinuous (fun (σ : S k) ↦ fA σ.1)) ∧
      (∀ k : ℕ, UniformEquicontinuous (fun (σ : S k) ↦ fB σ.1))) := rfl

lemma isPsiURep_iff {α : Type} [MeasurableSpace α] {μ : Measure α}
    {fA fB : α → ℝ → ℂ} {S : ℕ → Set α} {ψ : ℝ × ℝ → ℂ} :
    IsPsiURep μ fA fB S ψ ↔ IsPsiRep μ fA fB ψ ∧ Monotone S ∧ (∀ k : ℕ, MeasurableSet (S k)) ∧
      (⋃ k : ℕ, S k) = Set.univ ∧ (∀ k : ℕ, UniformEquicontinuous (fun (σ : S k) ↦ fA σ.1)) ∧
      (∀ k : ℕ, UniformEquicontinuous (fun (σ : S k) ↦ fB σ.1)) := Iff.rfl

/-- Membership in the uniformly equicontinuous symbol subspace $\Psi_U \subseteq \Psi$. -/
def MemPsiU (ψ : ℝ × ℝ → ℂ) : Prop :=
  ∃ (α : Type) (_ : MeasurableSpace α) (μ : Measure α)
    (fA fB : α → ℝ → ℂ) (S : ℕ → Set α), IsPsiURep μ fA fB S ψ

lemma memPsiU_def (ψ : ℝ × ℝ → ℂ) :
    MemPsiU ψ = ∃ (α : Type) (_ : MeasurableSpace α) (μ : Measure α)
      (fA fB : α → ℝ → ℂ) (S : ℕ → Set α), IsPsiURep μ fA fB S ψ := rfl

lemma memPsiU_iff {ψ : ℝ × ℝ → ℂ} :
    MemPsiU ψ ↔ ∃ (α : Type) (_ : MeasurableSpace α) (μ : Measure α)
      (fA fB : α → ℝ → ℂ) (S : ℕ → Set α), IsPsiURep μ fA fB S ψ := Iff.rfl

/-- Every symbol in $\Psi_U$ belongs to $\Psi$. -/
lemma MemPsiU.memPsi {ψ : ℝ × ℝ → ℂ} (h : MemPsiU ψ) : MemPsi ψ := by
  obtain ⟨_, _, _, _, _, _, hrep, -⟩ := h; exact hrep.memPsi

private lemma funcSupNorm_eq_iSup_rat_of_continuous {f : ℝ → ℂ}
    (hb : IsBoundedFunc f) (hc : Continuous f) :
    funcSupNorm f = ⨆ q : ℚ, ‖f q‖ := by
  have hbddQ : BddAbove (Set.range fun q : ℚ ↦ ‖f q‖) :=
    ⟨funcSupNorm f, by rintro _ ⟨q, rfl⟩; exact norm_apply_le_funcSupNorm hb q⟩
  refine le_antisymm ?_ (ciSup_le fun q : ℚ ↦ norm_apply_le_funcSupNorm hb q)
  refine (funcSupNorm_le_iff hb).mpr fun x ↦ le_of_forall_pos_lt_add fun η hη ↦ ?_
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc.continuousAt η hη
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show x - δ < x + δ by linarith)
  have hdist : dist (q : ℝ) x < δ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hfq : ‖f q - f x‖ < η := by simpa [dist_eq_norm] using hclose hdist
  have hle : ‖f q‖ ≤ ⨆ r : ℚ, ‖f r‖ := le_ciSup hbddQ q
  have htri : ‖f x‖ ≤ ‖f q‖ + ‖f q - f x‖ := by
    calc ‖f x‖ = ‖f q - (f q - f x)‖ := by ring_nf
      _ ≤ ‖f q‖ + ‖f q - f x‖ := norm_sub_le _ _
  linarith

private lemma aemeasurable_funcSupNorm_of_continuous {α : Type} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ → ℂ} (hb : ∀ σ, IsBoundedFunc (f σ))
    (hc : ∀ σ, Continuous (f σ)) (hm : ∀ x : ℝ, AEStronglyMeasurable (fun σ ↦ f σ x) μ) :
    AEMeasurable (fun σ ↦ funcSupNorm (f σ)) μ := by
  rw [show (fun σ ↦ funcSupNorm (f σ)) = fun σ ↦ ⨆ q : ℚ, ‖f σ q‖ from
    funext fun σ ↦ funcSupNorm_eq_iSup_rat_of_continuous (hb σ) (hc σ)]
  exact AEMeasurable.iSup fun q : ℚ ↦ (hm q).norm.aemeasurable

private lemma continuous_of_iUnion_uniformEquicontinuous {α : Type} {S : ℕ → Set α}
    {f : α → ℝ → ℂ} (hU : (⋃ k : ℕ, S k) = Set.univ)
    (hue : ∀ k : ℕ, UniformEquicontinuous (fun (σ : S k) ↦ f σ.1)) (σ : α) :
    Continuous (f σ) := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hU.symm ▸ Set.mem_univ σ)
  refine (Metric.uniformContinuous_iff.mpr fun η hη ↦ ?_).continuous
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformEquicontinuous_iff.mp (hue k) η hη
  exact ⟨δ, hδ, fun {x y} hxy ↦ hmod x y hxy ⟨σ, hk⟩⟩

private lemma uniformEquicontinuous_of_lipschitz {ι : Type*} {F : ι → ℝ → ℂ} {K : ℝ≥0}
    (hL : ∀ i : ι, LipschitzWith K (F i)) : UniformEquicontinuous F := by
  rw [Metric.uniformEquicontinuous_iff]; intro ε hε
  refine ⟨ε / ((K : ℝ) + 1), by positivity, fun x y hxy i ↦ ?_⟩
  calc dist (F i x) (F i y) ≤ (K : ℝ) * dist x y := (hL i).dist_le_mul x y
    _ ≤ ((K : ℝ) + 1) * dist x y := by nlinarith [dist_nonneg (x := x) (y := y)]
    _ < ((K : ℝ) + 1) * (ε / ((K : ℝ) + 1)) := mul_lt_mul_of_pos_left hxy (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Any `IsPsiRep` whose left and right factors are uniformly Lipschitz in the spatial variable
belongs to $\Psi_U$. -/
lemma memPsiU_of_isPsiRep_lipschitz {α : Type} [MeasurableSpace α] {μ : Measure α}
    {gA gB : α → ℝ → ℂ} {ψ : ℝ × ℝ → ℂ} {K : ℝ≥0}
    (hrep : IsPsiRep μ gA gB ψ)
    (hLA : ∀ σ : α, LipschitzWith K (gA σ))
    (hLB : ∀ σ : α, LipschitzWith K (gB σ)) :
    MemPsiU ψ :=
  ⟨α, ‹_›, μ, gA, gB, fun _ ↦ Set.univ, hrep, monotone_const,
    fun _ ↦ MeasurableSet.univ, Set.iUnion_const Set.univ,
    fun _ ↦ uniformEquicontinuous_of_lipschitz fun σ ↦ hLA σ.1,
    fun _ ↦ uniformEquicontinuous_of_lipschitz fun σ ↦ hLB σ.1⟩

/-- Sufficient criterion for $\Psi_U$ membership of $L^1$-weighted continuous-kernel symbols: if
$\psi(x, y) = \int_{\mathbb{R}} \tilde{g}(s) u_A(s, x) u_B(s, y)\,ds$ with
$\tilde{g} \in L^1(\mathbb{R})$, $\|u_A(s, x)\| \le c_A$, $\|u_B(s, y)\| \le c_B$, and
$\{u_A(s, \cdot)\}_{s \in [-k, k]}$, $\{u_B(s, \cdot)\}_{s \in [-k, k]}$ uniformly equicontinuous
for every $k \in \mathbb{N}$, then $\psi \in \Psi_U$. -/
theorem memPsiU_of_l1_continuous_family {gTilde : ℝ → ℂ} {uA uB : ℝ → ℝ → ℂ} {cA cB : ℝ}
    {ψ : ℝ × ℝ → ℂ} (hgTilde : Integrable gTilde volume)
    (hmA : ∀ x : ℝ, AEStronglyMeasurable (fun s ↦ uA s x) volume)
    (hmB : ∀ y : ℝ, AEStronglyMeasurable (fun s ↦ uB s y) volume)
    (hbA : ∀ s x : ℝ, ‖uA s x‖ ≤ cA) (hbB : ∀ s y : ℝ, ‖uB s y‖ ≤ cB)
    (hueA : ∀ k : ℕ, UniformEquicontinuous (fun (s : Set.Icc (-(k : ℝ)) k) ↦ uA s.1))
    (hueB : ∀ k : ℕ, UniformEquicontinuous (fun (s : Set.Icc (-(k : ℝ)) k) ↦ uB s.1))
    (hψ : ∀ x y : ℝ, ψ (x, y) = ∫ s : ℝ, gTilde s * uA s x * uB s y) : MemPsiU ψ := by
  have hcA : 0 ≤ cA := (norm_nonneg (uA 0 0)).trans (hbA 0 0)
  let w : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal ‖gTilde s‖
  let μ : Measure ℝ := volume.withDensity w
  have hfin : IsFiniteMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hfi := hgTilde.hasFiniteIntegral; rw [HasFiniteIntegral] at hfi
    simpa [w, ofReal_norm] using hfi⟩
  let phMap : ℂ → ℂ := fun z ↦ if z = 0 then 0 else z / (‖z‖ : ℂ)
  have hph_meas : Measurable phMap :=
    Measurable.ite (measurableSet_singleton (0 : ℂ)) measurable_const (by fun_prop)
  let phase : ℝ → ℂ := fun s ↦ phMap (gTilde s)
  have hphase_le : ∀ s : ℝ, ‖phase s‖ ≤ 1 := fun s ↦ by
    dsimp [phase, phMap]; split_ifs with h0 <;> [simp; rw [norm_div,
      Complex.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h0)]]
  let fA : ℝ → ℝ → ℂ := fun s x ↦ phase s * uA s x
  let S : ℕ → Set ℝ := fun k ↦ Set.Icc (-(k : ℝ)) k
  have hS_iUnion : (⋃ k : ℕ, S k) = Set.univ := by
    ext s; simp only [mem_iUnion, mem_univ, iff_true, S, mem_Icc]
    exact ⟨⌈|s|⌉₊, abs_le.mp (Nat.le_ceil |s|)⟩
  have hueFA : ∀ k : ℕ, UniformEquicontinuous (fun (s : S k) ↦ fA s.1) := fun k ↦ by
    rw [Metric.uniformEquicontinuous_iff]; intro η hη
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformEquicontinuous_iff.mp (hueA k) η hη
    refine ⟨δ, hδ, fun x y hxy s ↦ ?_⟩
    have hlt := hmod x y hxy s; rw [dist_eq_norm] at hlt ⊢
    calc ‖fA s.1 x - fA s.1 y‖ = ‖phase s.1‖ * ‖uA s.1 x - uA s.1 y‖ := by
          dsimp [fA]; rw [← mul_sub, norm_mul]
      _ ≤ 1 * ‖uA s.1 x - uA s.1 y‖ := mul_le_mul_of_nonneg_right (hphase_le s.1) (norm_nonneg _)
      _ < η := by linarith
  have hptFA : ∀ s x : ℝ, ‖fA s x‖ ≤ cA := fun s x ↦ by
    dsimp [fA]; rw [norm_mul]
    exact (mul_le_mul (hphase_le s) (hbA s x) (norm_nonneg _) zero_le_one).trans_eq (one_mul cA)
  have hbfA : ∀ s : ℝ, IsBoundedFunc (fA s) := fun s ↦ isBoundedFunc_of_bound (hptFA s)
  have hbfB : ∀ s : ℝ, IsBoundedFunc (uB s) := fun s ↦ isBoundedFunc_of_bound (hbB s)
  have hmFA : ∀ x : ℝ, AEStronglyMeasurable (fun s ↦ fA s x) μ := fun x ↦
    (((hph_meas.comp_aemeasurable hgTilde.aemeasurable).aestronglyMeasurable).mul (hmA x)).mono_ac
      (withDensity_absolutelyContinuous volume w)
  have hmFB : ∀ y : ℝ, AEStronglyMeasurable (fun s ↦ uB s y) μ := fun y ↦
    (hmB y).mono_ac (withDensity_absolutelyContinuous volume w)
  have hmSupA := (aemeasurable_funcSupNorm_of_continuous hbfA
    (continuous_of_iUnion_uniformEquicontinuous hS_iUnion hueFA) hmFA).aestronglyMeasurable
  have hmSupB := (aemeasurable_funcSupNorm_of_continuous hbfB
    (continuous_of_iUnion_uniformEquicontinuous hS_iUnion hueB) hmFB).aestronglyMeasurable
  refine ⟨ℝ, inferInstance, μ, fA, uB, S, ⟨inferInstance, hbfA, hbfB, hmFA, hmFB, ?_, ?_⟩,
    ?_, fun _ ↦ measurableSet_Icc, hS_iUnion, hueFA, hueB⟩
  · refine (integrable_const (cA * cB)).mono' (hmSupA.mul hmSupB) (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (funcSupNorm_nonneg _) (funcSupNorm_nonneg _))]
    exact mul_le_mul (funcSupNorm_le_of_bound (hptFA s)) (funcSupNorm_le_of_bound (hbB s))
      (funcSupNorm_nonneg _) hcA
  · intro x y
    rw [hψ x y, integral_withDensity_eq_integral_toReal_smul₀
      hgTilde.norm.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1; ext s; dsimp [w, fA, phase, phMap]; rw [ENNReal.toReal_ofReal (norm_nonneg _)]
    split_ifs with h0
    · simp [h0]
    · have hcz : (‖gTilde s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      calc gTilde s * uA s x * uB s y
          = ((‖gTilde s‖ : ℂ) * (gTilde s / (‖gTilde s‖ : ℂ))) * uA s x * uB s y := by
            rw [mul_div_cancel₀ _ hcz]
        _ = (‖gTilde s‖ : ℂ) * (gTilde s / (‖gTilde s‖ : ℂ) * uA s x * uB s y) := by ring
  · intro j k hjk s hs; have hle : (j : ℝ) ≤ k := Nat.cast_le.mpr hjk
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

private noncomputable def plinInterp (δ : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  let m : ℤ := ⌊x / δ⌋; let t : ℝ := x / δ - m
  ((1 - t : ℝ) : ℂ) * f (m * δ) + (t : ℂ) * f (((m : ℝ) + 1) * δ)

private lemma plinInterp_eq_on_Icc {δ : ℝ} (hδ : 0 < δ) (f : ℝ → ℂ) (m : ℤ) {x : ℝ}
    (hx : x ∈ Set.Icc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ)) :
    plinInterp δ f x =
      f (m * δ) + (((x - m * δ) / δ : ℝ) : ℂ) * (f (((m : ℝ) + 1) * δ) - f (m * δ)) := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have hdiv : ((m : ℝ) + 1) * δ / δ = ((m + 1 : ℤ) : ℝ) := by
      rw [mul_div_cancel_right₀ _ hδ.ne', Int.cast_add, Int.cast_one]
    have hsub : (((m : ℝ) + 1) * δ - (m : ℝ) * δ) / δ = 1 := by
      rw [show ((m : ℝ) + 1) * δ - (m : ℝ) * δ = δ by ring, div_self hδ.ne']
    unfold plinInterp; dsimp only
    rw [hdiv, Int.floor_intCast, sub_self, hsub]; push_cast; ring
  · have hfl : ⌊x / δ⌋ = m :=
      Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hδ).mpr hx.1, (div_lt_iff₀ hδ).mpr hlt⟩
    have hsub : x / δ - (m : ℝ) = (x - m * δ) / δ := by
      rw [sub_div, mul_div_cancel_right₀ _ hδ.ne']
    simp only [plinInterp, hfl, hsub]; push_cast; ring

private lemma norm_plinInterp_le {δ M : ℝ} {f : ℝ → ℂ} (hf : ∀ x : ℝ, ‖f x‖ ≤ M) (x : ℝ) :
    ‖plinInterp δ f x‖ ≤ M := by
  dsimp [plinInterp]; set m : ℤ := ⌊x / δ⌋; set t : ℝ := x / δ - m
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Int.floor_le (x / δ))
  have ht1 : 0 ≤ 1 - t := by linarith [Int.lt_floor_add_one (x / δ)]
  calc ‖((1 - t : ℝ) : ℂ) * f (m * δ) + (t : ℂ) * f (((m : ℝ) + 1) * δ)‖
      ≤ (1 - t) * ‖f (m * δ)‖ + t * ‖f (((m : ℝ) + 1) * δ)‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg ht1, Complex.norm_of_nonneg ht0]
    _ ≤ (1 - t) * M + t * M :=
        add_le_add (mul_le_mul_of_nonneg_left (hf _) ht1) (mul_le_mul_of_nonneg_left (hf _) ht0)
    _ = M := by ring

private lemma norm_plinInterp_sub_le {δ η : ℝ} (hδ : 0 < δ) {f : ℝ → ℂ}
    (hmod : ∀ u v : ℝ, dist u v < 2 * δ → dist (f u) (f v) < η) (x : ℝ) :
    ‖plinInterp δ f x - f x‖ ≤ η := by
  set m : ℤ := ⌊x / δ⌋; set t : ℝ := x / δ - m
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Int.floor_le (x / δ))
  have ht1 : 0 ≤ 1 - t := by linarith [Int.lt_floor_add_one (x / δ)]
  have hlo : (m : ℝ) * δ ≤ x := (le_div_iff₀ hδ).mp (Int.floor_le (x / δ))
  have hhi : x < ((m : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (x / δ))
  have hd0 : ‖f (m * δ) - f x‖ ≤ η := by
    rw [← dist_eq_norm]
    exact (hmod _ _ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).le
  have hd1 : ‖f (((m : ℝ) + 1) * δ) - f x‖ ≤ η := by
    rw [← dist_eq_norm]
    exact (hmod _ _ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).le
  rw [show plinInterp δ f x - f x =
      ((1 - t : ℝ) : ℂ) * (f (m * δ) - f x) + (t : ℂ) * (f (((m : ℝ) + 1) * δ) - f x) by
    dsimp [plinInterp, m, t]; push_cast; ring]
  calc ‖((1 - t : ℝ) : ℂ) * (f (m * δ) - f x) + (t : ℂ) * (f (((m : ℝ) + 1) * δ) - f x)‖
      ≤ (1 - t) * ‖f (m * δ) - f x‖ + t * ‖f (((m : ℝ) + 1) * δ) - f x‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg ht1, Complex.norm_of_nonneg ht0]
    _ ≤ (1 - t) * η + t * η :=
        add_le_add (mul_le_mul_of_nonneg_left hd0 ht1) (mul_le_mul_of_nonneg_left hd1 ht0)
    _ = η := by ring

private lemma lipschitzWith_plinInterp {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) {f : ℝ → ℂ}
    (hf : ∀ x : ℝ, ‖f x‖ ≤ M) :
    LipschitzWith ⟨2 * M / δ, div_nonneg (mul_nonneg zero_le_two hM) hδ.le⟩ (plinInterp δ f) := by
  have hseg : ∀ (m : ℤ) {x y : ℝ}, x ∈ Set.Icc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ) →
      y ∈ Set.Icc ((m : ℝ) * δ) (((m : ℝ) + 1) * δ) → x ≤ y →
      ‖plinInterp δ f y - plinInterp δ f x‖ ≤ (2 * M / δ) * (y - x) := by
    intro m x y hx hy hxy
    rw [plinInterp_eq_on_Icc hδ f m hx, plinInterp_eq_on_Icc hδ f m hy,
      show (f (m * δ) + (((y - m * δ) / δ : ℝ) : ℂ) * (f (((m : ℝ) + 1) * δ) - f (m * δ))) -
        (f (m * δ) + (((x - m * δ) / δ : ℝ) : ℂ) * (f (((m : ℝ) + 1) * δ) - f (m * δ))) =
        (((y - x) / δ : ℝ) : ℂ) * (f (((m : ℝ) + 1) * δ) - f (m * δ)) by push_cast; ring,
      norm_mul, Complex.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hxy) hδ.le)]
    calc (y - x) / δ * ‖f (((m : ℝ) + 1) * δ) - f (m * δ)‖
        ≤ (y - x) / δ * (2 * M) := mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans (by linarith [hf (((m : ℝ) + 1) * δ), hf (m * δ)]))
            (div_nonneg (sub_nonneg.mpr hxy) hδ.le)
      _ = (2 * M / δ) * (y - x) := by ring
  have hle_ord : ∀ {x y : ℝ}, x ≤ y →
      dist (plinInterp δ f x) (plinInterp δ f y) ≤ (2 * M / δ) * dist x y := fun {x y} hxy ↦ by
    rw [dist_comm, dist_eq_norm, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    by_cases hfar : δ ≤ y - x
    · calc ‖plinInterp δ f y - plinInterp δ f x‖ ≤ M + M :=
            (norm_sub_le _ _).trans (add_le_add (norm_plinInterp_le hf y) (norm_plinInterp_le hf x))
        _ = (2 * M / δ) * δ := by field_simp [hδ.ne']; ring
        _ ≤ (2 * M / δ) * (y - x) :=
            mul_le_mul_of_nonneg_left hfar (div_nonneg (mul_nonneg zero_le_two hM) hδ.le)
    · push Not at hfar; let m : ℤ := ⌊x / δ⌋
      have hlo : (m : ℝ) * δ ≤ x := (le_div_iff₀ hδ).mp (Int.floor_le (x / δ))
      have hhi : x < ((m : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (x / δ))
      by_cases hy : y ≤ ((m : ℝ) + 1) * δ
      · exact hseg m ⟨hlo, hhi.le⟩ ⟨hlo.trans hxy, hy⟩ hxy
      · push Not at hy; let z : ℝ := ((m : ℝ) + 1) * δ
        have hz_eq : z = ((m + 1 : ℤ) : ℝ) * δ := by simp [z]
        calc ‖plinInterp δ f y - plinInterp δ f x‖
            ≤ ‖plinInterp δ f y - plinInterp δ f z‖ + ‖plinInterp δ f z - plinInterp δ f x‖ := by
              simpa using norm_add_le (plinInterp δ f y - plinInterp δ f z)
                (plinInterp δ f z - plinInterp δ f x)
          _ ≤ (2 * M / δ) * (y - z) + (2 * M / δ) * (z - x) := add_le_add
              (hseg (m + 1) ⟨hz_eq.symm.le, by push_cast; linarith⟩
                ⟨hz_eq ▸ hy.le, by push_cast; nlinarith⟩ hy.le)
              (hseg m ⟨hlo, hhi.le⟩ ⟨hlo.trans hhi.le, le_rfl⟩ hhi.le)
          _ = (2 * M / δ) * (y - x) := by ring
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rcases le_total x y with hxy | hyx
  · exact hle_ord hxy
  · rw [dist_comm, dist_comm x y]; exact hle_ord hyx

private lemma exists_psiU_truncation_set {α : Type} [MeasurableSpace α] {μ : Measure α}
    {fA fB : α → ℝ → ℂ} {S : ℕ → Set α} {ψ : ℝ × ℝ → ℂ}
    (hu : IsPsiURep μ fA fB S ψ) {δ_tail : ℝ} (hδ_tail : 0 < δ_tail) :
    ∃ (n : ℕ) (E : Set α), MeasurableSet E ∧ E ⊆ S n ∧ μ E < ⊤ ∧
      (∀ σ ∈ E, funcSupNorm (fA σ) ≤ (n : ℝ) + 1 ∧ funcSupNorm (fB σ) ≤ (n : ℝ) + 1) ∧
      ∫ σ in Eᶜ, funcSupNorm (fA σ) * funcSupNorm (fB σ) ∂μ < δ_tail := by
  obtain ⟨⟨_, hbA, hbB, hmA, hmB, hintG, _⟩, hmonoS, hmeasS, hiUnionS, hueA, hueB⟩ := hu
  have hmSupA := aemeasurable_funcSupNorm_of_continuous hbA
    (continuous_of_iUnion_uniformEquicontinuous hiUnionS hueA) hmA
  have hmSupB := aemeasurable_funcSupNorm_of_continuous hbB
    (continuous_of_iUnion_uniformEquicontinuous hiUnionS hueB) hmB
  let mA : α → ℝ := hmSupA.mk _; let mB : α → ℝ := hmSupB.mk _
  let N₀ : Set α := toMeasurable μ
    ({σ | funcSupNorm (fA σ) ≠ mA σ} ∪ {σ | funcSupNorm (fB σ) ≠ mB σ})
  have hN₀_null : μ N₀ = 0 := by
    rw [measure_toMeasurable]
    exact measure_union_null (ae_iff.mp hmSupA.ae_eq_mk) (ae_iff.mp hmSupB.ae_eq_mk)
  have hnotN₀ : ∀ {σ : α}, σ ∉ N₀ → funcSupNorm (fA σ) = mA σ ∧ funcSupNorm (fB σ) = mB σ := by
    intro σ hσ
    have hnot : σ ∉ {σ | funcSupNorm (fA σ) ≠ mA σ} ∪ {σ | funcSupNorm (fB σ) ≠ mB σ} :=
      fun hmem ↦ hσ (subset_toMeasurable μ _ hmem)
    simpa [not_or] using hnot
  let E : ℕ → Set α := fun n ↦ ((S n \ N₀) ∩
    ((fun σ ↦ mA σ * mB σ) ⁻¹' Set.Ici (1 / ((n : ℝ) + 1)))) ∩
    ((mA ⁻¹' Set.Iic ((n : ℝ) + 1)) ∩ (mB ⁻¹' Set.Iic ((n : ℝ) + 1)))
  have hmeasE : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦
    (((hmeasS n).diff (measurableSet_toMeasurable _ _)).inter
      ((hmSupA.measurable_mk.mul hmSupB.measurable_mk) measurableSet_Ici)).inter
      ((hmSupA.measurable_mk measurableSet_Iic).inter (hmSupB.measurable_mk measurableSet_Iic))
  let G : α → ℝ := fun σ ↦ funcSupNorm (fA σ) * funcSupNorm (fB σ)
  have hG_nn : ∀ σ : α, 0 ≤ G σ := fun _ ↦ mul_nonneg (funcSupNorm_nonneg _) (funcSupNorm_nonneg _)
  have hE_lt_top : ∀ n : ℕ, μ (E n) < ⊤ := fun n ↦ by
    let c : ℝ := 1 / ((n : ℝ) + 1)
    have hc_ne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hle : ENNReal.ofReal c * μ (E n) < ⊤ := by
      rw [← lintegral_indicator_const (hmeasE n)]
      have hfi := hintG.hasFiniteIntegral; rw [HasFiniteIntegral] at hfi
      refine (lintegral_mono fun σ ↦ ?_).trans_lt hfi
      by_cases hσE : σ ∈ E n
      · obtain ⟨hAeq, hBeq⟩ := hnotN₀ hσE.1.1.2
        rw [Set.indicator_of_mem hσE, ← ofReal_norm, Real.norm_of_nonneg (hG_nn σ)]
        exact ENNReal.ofReal_le_ofReal (by dsimp [G]; rw [hAeq, hBeq]; exact hσE.1.2)
      · simp [hσE]
    by_contra htop; rw [eq_top_iff.mpr (le_of_not_gt htop), ENNReal.mul_top hc_ne] at hle
    exact lt_irrefl ⊤ hle
  have htend : Tendsto (fun n : ℕ ↦ ∫ σ, (E n)ᶜ.indicator G σ ∂μ) atTop
      (𝓝 (∫ _ : α, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence G
      (fun n ↦ hintG.aestronglyMeasurable.indicator (hmeasE n).compl) hintG
      (fun n ↦ Eventually.of_forall fun σ ↦ by
        by_cases h : σ ∈ (E n)ᶜ <;> simp [h, abs_of_nonneg (hG_nn σ), hG_nn σ]) ?_
    have hae_N₀ : ∀ᵐ σ ∂μ, σ ∉ N₀ := by rw [ae_iff]; simpa using hN₀_null
    filter_upwards [hae_N₀] with σ hσN₀
    by_cases hG0 : G σ = 0
    · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
      by_cases h : σ ∈ (E n)ᶜ <;> simp [h, hG0]
    · have hGpos : 0 < G σ := lt_of_le_of_ne (hG_nn σ) (Ne.symm hG0)
      obtain ⟨hAeq, hBeq⟩ := hnotN₀ hσN₀
      obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp (hiUnionS.symm ▸ Set.mem_univ σ)
      refine tendsto_atTop_of_eventually_const
        (i₀ := max (max k₀ ⌈(G σ)⁻¹⌉₊) (⌈mA σ⌉₊ + ⌈mB σ⌉₊)) fun n hn ↦ ?_
      have hk_le : k₀ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
      have hG_le : (⌈(G σ)⁻¹⌉₊ : ℝ) ≤ n :=
        Nat.cast_le.mpr (((le_max_right _ _).trans (le_max_left _ _)).trans hn)
      have hAB_le : ⌈mA σ⌉₊ + ⌈mB σ⌉₊ ≤ n := (le_max_right _ _).trans hn
      have hlo : 1 / ((n : ℝ) + 1) ≤ mA σ * mB σ := by
        rw [← hAeq, ← hBeq, show funcSupNorm (fA σ) * funcSupNorm (fB σ) = G σ from rfl,
          one_div_le (by positivity) hGpos, one_div]
        linarith [Nat.le_ceil (G σ)⁻¹]
      have hmA_hi : mA σ ≤ (n : ℝ) + 1 := by
        have : (⌈mA σ⌉₊ : ℝ) ≤ n := Nat.cast_le.mpr (by omega); linarith [Nat.le_ceil (mA σ)]
      have hmB_hi : mB σ ≤ (n : ℝ) + 1 := by
        have : (⌈mB σ⌉₊ : ℝ) ≤ n := Nat.cast_le.mpr (by omega); linarith [Nat.le_ceil (mB σ)]
      exact Set.indicator_of_notMem
        (not_not_intro ⟨⟨⟨hmonoS hk_le hk₀, hσN₀⟩, hlo⟩, hmA_hi, hmB_hi⟩) G
  rw [integral_zero] at htend
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hδ_tail)).exists
  rw [integral_indicator (hmeasE n).compl] at hn
  refine ⟨n, E n, hmeasE n, fun σ h ↦ h.1.1.1, hE_lt_top n, fun σ h ↦ ?_, hn⟩
  obtain ⟨hAeq, hBeq⟩ := hnotN₀ h.1.1.2; exact ⟨hAeq.symm ▸ h.2.1, hBeq.symm ▸ h.2.2⟩

private lemma plinApproxOn_props {α : Type} [MeasurableSpace α] {μ : Measure α}
    {E S_n : Set α} (hmeasE : MeasurableSet E) (hES : E ⊆ S_n)
    {M η δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) {f : α → ℝ → ℂ} (hb : ∀ σ : α, IsBoundedFunc (f σ))
    (hm : ∀ x : ℝ, AEStronglyMeasurable (fun σ ↦ f σ x) μ)
    (hsupE : ∀ σ ∈ E, funcSupNorm (f σ) ≤ M)
    (hmod : ∀ u v : ℝ, dist u v < 2 * δ → ∀ σ : S_n, dist (f σ.1 u) (f σ.1 v) < η) :
    let g : α → ℝ → ℂ := E.indicator fun σ ↦ plinInterp δ (f σ)
    (∀ σ : α, LipschitzWith ⟨2 * M / δ, div_nonneg (mul_nonneg zero_le_two hM) hδ.le⟩ (g σ)) ∧
    (∀ σ : α, IsBoundedFunc (g σ) ∧ funcSupNorm (g σ) ≤ M) ∧
    (∀ x : ℝ, AEStronglyMeasurable (fun σ ↦ g σ x) (μ.restrict E)) ∧
    (∀ x : ℝ, AEStronglyMeasurable (fun σ ↦ E.indicator (fun τ ↦ f τ x - g τ x) σ)
      (μ.restrict E)) ∧
    (∀ σ ∈ E, ∀ x : ℝ, ‖f σ x - g σ x‖ ≤ η) := by
  intro g
  have hmg : ∀ x : ℝ, AEStronglyMeasurable (fun σ ↦ g σ x) μ := fun x ↦ by
    have hm_plin : AEStronglyMeasurable (fun σ ↦ plinInterp δ (f σ) x) μ := by
      dsimp [plinInterp]; exact ((hm _).const_mul _).add ((hm _).const_mul _)
    rw [show (fun σ ↦ g σ x) = E.indicator (fun σ ↦ plinInterp δ (f σ) x) by
      ext σ; by_cases hσ : σ ∈ E <;> simp [g, hσ]]
    exact hm_plin.indicator hmeasE
  refine ⟨fun σ ↦ ?_, fun σ ↦ ?_, fun x ↦ (hmg x).restrict,
    fun x ↦ (((hm x).sub (hmg x)).indicator hmeasE).restrict, fun σ hσE x ↦ ?_⟩
  · by_cases hσE : σ ∈ E
    · rw [show g σ = plinInterp δ (f σ) from Set.indicator_of_mem hσE _]
      exact lipschitzWith_plinInterp hδ hM fun x ↦
        (norm_apply_le_funcSupNorm (hb σ) x).trans (hsupE σ hσE)
    · rw [show g σ = 0 from Set.indicator_of_notMem hσE _]; exact LipschitzWith.of_dist_le_mul
        fun _ _ ↦ by simpa using mul_nonneg (NNReal.coe_nonneg _) dist_nonneg
  · have hpt : ∀ x : ℝ, ‖g σ x‖ ≤ M := fun x ↦ by
      by_cases hσE : σ ∈ E
      · rw [show g σ = plinInterp δ (f σ) from Set.indicator_of_mem hσE _]
        exact norm_plinInterp_le (fun u ↦
          (norm_apply_le_funcSupNorm (hb σ) u).trans (hsupE σ hσE)) x
      · rw [show g σ = 0 from Set.indicator_of_notMem hσE _]; simp [hM]
    exact ⟨isBoundedFunc_of_bound hpt, funcSupNorm_le_of_bound hpt⟩
  · rw [show g σ = plinInterp δ (f σ) from Set.indicator_of_mem hσE _, norm_sub_rev]
    exact norm_plinInterp_sub_le hδ (fun u v huv ↦ hmod u v huv ⟨σ, hES hσE⟩) x

private lemma memPsi_and_psiNorm_le_on_restrict {α : Type} [MeasurableSpace α] {μ : Measure α}
    {E : Set α} (hmeasE : MeasurableSet E) [IsFiniteMeasure (μ.restrict E)]
    {uA uB : α → ℝ → ℂ} {cA cB : ℝ} (hcA : 0 ≤ cA) (hcB : 0 ≤ cB)
    (hmA : ∀ x : ℝ, AEStronglyMeasurable (fun σ ↦ E.indicator (fun τ ↦ uA τ x) σ) (μ.restrict E))
    (hmB : ∀ y : ℝ, AEStronglyMeasurable (fun σ ↦ E.indicator (fun τ ↦ uB τ y) σ) (μ.restrict E))
    (hbA : ∀ σ ∈ E, ∀ x : ℝ, ‖uA σ x‖ ≤ cA) (hbB : ∀ σ ∈ E, ∀ y : ℝ, ‖uB σ y‖ ≤ cB) :
    MemPsi (fun p ↦ ∫ σ in E, uA σ p.1 * uB σ p.2 ∂μ) ∧
    psiNorm (fun p ↦ ∫ σ in E, uA σ p.1 * uB σ p.2 ∂μ) ≤ (μ E).toReal * (cA * cB) := by
  obtain ⟨_, _, _, _, _, hr, hc⟩ := exists_isPsiRep_of_dominated (μ.restrict E)
    (uA := fun σ x ↦ E.indicator (fun τ ↦ uA τ x) σ)
    (uB := fun σ y ↦ E.indicator (fun τ ↦ uB τ y) σ)
    (MA := fun _ ↦ cA) (MB := fun _ ↦ cB) (ψ := fun p ↦ ∫ σ in E, uA σ p.1 * uB σ p.2 ∂μ)
    hmA hmB aestronglyMeasurable_const aestronglyMeasurable_const (fun _ ↦ hcA) (fun _ ↦ hcB)
    (fun σ x ↦ by
      by_cases h : σ ∈ E <;> [rw [Set.indicator_of_mem h]; simp [h, hcA]]; exact hbA σ h x)
    (fun σ y ↦ by
      by_cases h : σ ∈ E <;> [rw [Set.indicator_of_mem h]; simp [h, hcB]]; exact hbB σ h y)
    (integrable_const (cA * cB))
    (fun x y ↦ setIntegral_congr_fun hmeasE fun σ hσE ↦ by simp [Set.indicator_of_mem hσE])
  refine ⟨hr.memPsi, (psiNorm_le_of_isPsiRep hr).trans_eq ?_⟩
  rw [hc, integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul]

/-- Every symbol $\psi \in \Psi_U$ can be approximated arbitrarily closely in `psiNorm` by a
symbol $\psi_\varepsilon$ represented over a finite measure space with uniformly bounded,
uniformly Lipschitz factor functions. -/
theorem exists_lipschitz_rep_approx_of_memPsiU {ψ : ℝ × ℝ → ℂ} (hψ : MemPsiU ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (α : Type) (_ : MeasurableSpace α) (μ : Measure α)
      (gA gB : α → ℝ → ℂ) (ψ_ε : ℝ × ℝ → ℂ) (K : NNReal) (M : ℝ),
      IsFiniteMeasure μ ∧ IsPsiRep μ gA gB ψ_ε ∧
      (0 ≤ M ∧ (∀ σ, funcSupNorm (gA σ) ≤ M) ∧ (∀ σ, funcSupNorm (gB σ) ≤ M)) ∧
      ((∀ σ, LipschitzWith K (gA σ)) ∧ (∀ σ, LipschitzWith K (gB σ))) ∧
      (MemPsi (ψ - ψ_ε) ∧ psiNorm (ψ - ψ_ε) < ε) := by
  obtain ⟨α, mα, μ, fA, fB, S, hu⟩ := hψ
  obtain ⟨n, E, hmeasE, hES, hE_lt_top, hE_sup, htail_n⟩ :=
    exists_psiU_truncation_set hu (div_pos hε zero_lt_three)
  have hσ : SigmaFinite μ := hu.1.1
  obtain ⟨⟨_, hbA, hbB, hmA, hmB, hintG, heqψ⟩, -, -, -, hueA, hueB⟩ := hu
  have hfact : Fact (μ E < ⊤) := ⟨hE_lt_top⟩
  let μ' : Measure α := μ.restrict E
  let M : ℝ := (n : ℝ) + 1; have hM_pos : 0 < M := by positivity
  let C : ℝ := (μ E).toReal
  let η : ℝ := ε / (3 * (M * (C + 1))); have hη_pos : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, hmodA⟩ := Metric.uniformEquicontinuous_iff.mp (hueA n) η hη_pos
  obtain ⟨δ₂, hδ₂, hmodB⟩ := Metric.uniformEquicontinuous_iff.mp (hueB n) η hη_pos
  let δ : ℝ := min δ₁ δ₂ / 2; have hδ : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
  let K : ℝ≥0 := ⟨2 * M / δ, div_nonneg (mul_nonneg zero_le_two hM_pos.le) hδ.le⟩
  let gA : α → ℝ → ℂ := E.indicator fun σ ↦ plinInterp δ (fA σ)
  let gB : α → ℝ → ℂ := E.indicator fun σ ↦ plinInterp δ (fB σ)
  obtain ⟨hLA, hgA_sup, hmgA, hmdiffA, herrA⟩ := plinApproxOn_props hmeasE hES hM_pos.le hδ
    hbA hmA (fun σ hσE ↦ (hE_sup σ hσE).1)
    (fun u v huv σ ↦ hmodA u v (huv.trans_le (by dsimp [δ]; linarith [min_le_left δ₁ δ₂])) σ)
  obtain ⟨hLB, hgB_sup, hmgB, hmdiffB, herrB⟩ := plinApproxOn_props hmeasE hES hM_pos.le hδ
    hbB hmB (fun σ hσE ↦ (hE_sup σ hσE).2)
    (fun u v huv σ ↦ hmodB u v (huv.trans_le (by dsimp [δ]; linarith [min_le_right δ₁ δ₂])) σ)
  let ψ_ε : ℝ × ℝ → ℂ := fun p ↦ ∫ σ, gA σ p.1 * gB σ p.2 ∂μ'
  have hrep_ε : IsPsiRep μ' gA gB ψ_ε := by
    have hmSupGA := (aemeasurable_funcSupNorm_of_continuous (fun σ ↦ (hgA_sup σ).1)
      (fun σ ↦ (hLA σ).continuous) hmgA).aestronglyMeasurable
    have hmSupGB := (aemeasurable_funcSupNorm_of_continuous (fun σ ↦ (hgB_sup σ).1)
      (fun σ ↦ (hLB σ).continuous) hmgB).aestronglyMeasurable
    refine ⟨inferInstance, fun σ ↦ (hgA_sup σ).1, fun σ ↦ (hgB_sup σ).1, hmgA, hmgB, ?_,
      fun _ _ ↦ rfl⟩
    refine (integrable_const (M * M)).mono' (hmSupGA.mul hmSupGB) (Eventually.of_forall fun σ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (funcSupNorm_nonneg _) (funcSupNorm_nonneg _))]
    exact mul_le_mul (hgA_sup σ).2 (hgB_sup σ).2 (funcSupNorm_nonneg _) hM_pos.le
  let ψ₁ : ℝ × ℝ → ℂ := fun p ↦ ∫ σ in E, fA σ p.1 * (fB σ p.2 - gB σ p.2) ∂μ
  let ψ₂ : ℝ × ℝ → ℂ := fun p ↦ ∫ σ in E, (fA σ p.1 - gA σ p.1) * gB σ p.2 ∂μ
  let ψ₃ : ℝ × ℝ → ℂ := fun p ↦ ∫ σ in Eᶜ, fA σ p.1 * fB σ p.2 ∂μ
  have hcost_lt : (μ E).toReal * (M * η) < ε / 3 := by
    have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg
    calc (μ E).toReal * (M * η) < (C + 1) * (M * η) :=
          mul_lt_mul_of_pos_right (lt_add_one C) (mul_pos hM_pos hη_pos)
      _ = ε / 3 := by dsimp [η]; field_simp [(mul_pos hM_pos (by linarith : 0 < C + 1)).ne']
  obtain ⟨hmem₁, hle₁⟩ := memPsi_and_psiNorm_le_on_restrict hmeasE hM_pos.le hη_pos.le
    (fun x ↦ ((hmA x).indicator hmeasE).restrict) hmdiffB
    (fun σ hσE x ↦ (norm_apply_le_funcSupNorm (hbA σ) x).trans (hE_sup σ hσE).1) herrB
  have hmgB_ind : ∀ y : ℝ, AEStronglyMeasurable (fun σ ↦ E.indicator (fun τ ↦ gB τ y) σ) μ' :=
    fun y ↦ by
      rw [show (fun σ ↦ E.indicator (fun τ ↦ gB τ y) σ) = fun σ ↦ gB σ y by
        ext σ; by_cases h : σ ∈ E <;> simp [gB, h]]
      exact hmgB y
  obtain ⟨hmem₂, hle₂⟩ := memPsi_and_psiNorm_le_on_restrict hmeasE hη_pos.le hM_pos.le
    hmdiffA hmgB_ind herrA
    (fun σ _ y ↦ (norm_apply_le_funcSupNorm (hgB_sup σ).1 y).trans (hgB_sup σ).2)
  have hr₃ : IsPsiRep (μ.restrict Eᶜ) fA fB ψ₃ :=
    ⟨inferInstance, hbA, hbB, fun x ↦ (hmA x).restrict, fun y ↦ (hmB y).restrict,
      hintG.integrableOn, fun _ _ ↦ rfl⟩
  have hψ_diff : ψ - ψ_ε = (ψ₁ + ψ₂) + ψ₃ := by
    ext ⟨x, y⟩; simp only [Pi.sub_apply, Pi.add_apply]
    have hf_int := IsPsiRep.integrable_eval ⟨hσ, hbA, hbB, hmA, hmB, hintG, heqψ⟩ x y
    have hg_int := hrep_ε.integrable_eval x y
    have hfg_int : Integrable (fun σ ↦ fA σ x * gB σ y) μ' := by
      refine (integrable_const (M * M)).mono' ((hmA x).restrict.mul (hmgB y)) ?_
      filter_upwards [ae_restrict_mem hmeasE] with σ hσE; rw [norm_mul]
      exact mul_le_mul ((norm_apply_le_funcSupNorm (hbA σ) x).trans (hE_sup σ hσE).1)
        ((norm_apply_le_funcSupNorm (hgB_sup σ).1 y).trans (hgB_sup σ).2)
        (norm_nonneg _) hM_pos.le
    have h₁_int : Integrable (fun σ ↦ fA σ x * (fB σ y - gB σ y)) μ' := by
      rw [show (fun σ ↦ fA σ x * (fB σ y - gB σ y)) =
        fun σ ↦ fA σ x * fB σ y - fA σ x * gB σ y by ext σ; ring]
      exact hf_int.integrableOn.sub hfg_int
    have h₂_int : Integrable (fun σ ↦ (fA σ x - gA σ x) * gB σ y) μ' := by
      rw [show (fun σ ↦ (fA σ x - gA σ x) * gB σ y) =
        fun σ ↦ fA σ x * gB σ y - gA σ x * gB σ y by ext σ; ring]
      exact hfg_int.sub hg_int
    rw [heqψ x y, ← integral_add_compl hmeasE hf_int]; dsimp [ψ_ε, ψ₁, ψ₂, ψ₃, μ']
    rw [add_sub_right_comm, ← integral_sub hf_int.integrableOn hg_int, ← integral_add h₁_int h₂_int]
    congr 2; ext σ; ring
  refine ⟨α, mα, μ', gA, gB, ψ_ε, K, M, inferInstance, hrep_ε,
    ⟨hM_pos.le, fun σ ↦ (hgA_sup σ).2, fun σ ↦ (hgB_sup σ).2⟩, ⟨hLA, hLB⟩, ?_, ?_⟩
  · rw [hψ_diff]; exact memPsi_add (memPsi_add hmem₁ hmem₂) hr₃.memPsi
  · rw [hψ_diff]
    have ha₁ := psiNorm_add_le (memPsi_add hmem₁ hmem₂) hr₃.memPsi
    have ha₂ := psiNorm_add_le hmem₁ hmem₂
    have hn₁ : psiNorm ψ₁ < ε / 3 := hle₁.trans_lt hcost_lt
    have hn₂ : psiNorm ψ₂ < ε / 3 := (hle₂.trans_eq (by ring)).trans_lt hcost_lt
    have hn₃ : psiNorm ψ₃ < ε / 3 := (psiNorm_le_of_isPsiRep hr₃).trans_lt htail_n
    linarith

end Papers.arxiv_2205_03523
