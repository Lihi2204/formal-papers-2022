module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Sola, "A note on polydegree $(n,1)$
   rational inner functions, slice matrices, and singularities", arXiv:2207.08961,
   https://arxiv.org/abs/2207.08961, DOI: https://doi.org/10.1007/s00013-022-01812-3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08961.SliceMatrix

import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Local and Global $L^q$ Derivative Integrability for Polydegree $(n, 1)$ RIFs

This module develops the $L^q$ last-coordinate derivative integrability theory on the $d$-torus
$\mathbb{T}^d$ ($d = m + 1$) for rational inner functions of polydegree $(n, 1)$ with finite
boundary singularity sets. All declarations live in `namespace Papers.arxiv_2207_08961`:

1. **Torus parametrization `polydiscChar`**: character embedding
   `θ ↦ polydiscRadialPoint (fun _ ↦ 1) θ` onto `polytorus (Fin m)` and `homeomorphPolydiscChar`.
2. **Local and global $L^q$ derivative integrability**: `IsLocalLpDerivAt`, `localDerivExponents`,
   `localDerivIntegrabilityIndex`, `IsGlobalLpDeriv`, `globalDerivIntegrabilityIndex`, exponent
   monotonicity, local congruence, compactness equivalence, $L^1$ normalization
   (`lintegral_enorm_partialDeriv_last_ratInner_one = 1`), and
   `globalDerivIntegrabilityIndex_eq_iInf`.
3. **Boundary integrability criteria**: reflection-difference criterion
   `isLocalLpDerivAt_iff_eventually_lintegral_sliceRefl_diff_lt_top` (and specialization at
   $(1, \dots, 1)$) and `isLocalLpDerivAt_iff_eventually_lintegral_ball_sliceDet_lt_top`.
4. **General $1 + m / 2$ local upper bound**: $C^2$ second-order vanishing of the reflection
   difference at a singularity forces `¬ IsLocalLpDerivAt ... q` for `q ≥ 1 + (m : ℝ) / 2`, giving
   `localDerivIntegrabilityIndex ≤ (1 + (m : ℝ) / 2 : ℝ)`, plus a bidisc witness.

## Main declarations

* `polydiscChar`, `polydiscChar_mem_polytorus`, `continuous_polydiscChar`,
  `injective_polydiscChar`, `exists_polydiscChar_eq`, `homeomorphPolydiscChar`.
* `IsLocalLpDerivAt`, `localDerivExponents`, `localDerivIntegrabilityIndex`, `IsGlobalLpDeriv`,
  `globalDerivIntegrabilityIndex`, `IsLocalLpDerivAt.mono_exponent`,
  `IsGlobalLpDeriv.mono_exponent`, `IsLocalLpDerivAt.congr_near`,
  `isLocalLpDerivAt_iff_lintegral_lt_top`, `isLocalLpDerivAt_of_eval_ne_zero`,
  `localDerivIntegrabilityIndex_eq_top_of_eval_ne_zero`,
  `isGlobalLpDeriv_iff_forall_isLocalLpDerivAt`,
  `lintegral_enorm_partialDeriv_last_ratInner_one`,
  `isGlobalLpDeriv_one_of_isFiniteSingularity`, `isLocalLpDerivAt_one_of_isFiniteSingularity`,
  `one_le_localDerivIntegrabilityIndex_of_isLocalLpDerivAt`,
  `one_le_localDerivIntegrabilityIndex`, `localDerivIntegrabilityIndex_eq_coe_iff`,
  `globalDerivIntegrabilityIndex_eq_sInf`, `globalDerivIntegrabilityIndex_eq_iInf`.
* `sliceZeroPole_eq_of_eval_snoc_eq_zero`,
  `isLocalLpDerivAt_iff_eventually_lintegral_sliceRefl_diff_lt_top`,
  `isLocalLpDerivAt_one_iff_eventually_lintegral_sliceRefl_diff_lt_top`,
  `isLocalLpDerivAt_iff_exists_open_lintegral_sliceRefl_diff_lt_top`,
  `isLocalLpDerivAt_iff_eventually_lintegral_ball_sliceDet_lt_top`,
  `isLocalLpDerivAt_iff_exists_open_lintegral_sliceDet_lt_top`.
* `not_isLocalLpDerivAt_of_singularity`, `localDerivIntegrabilityIndex_le_of_singularity`,
  `localDerivIntegrabilityIndex_le_of_mem_singularitySet`, `globalDerivIntegrabilityIndex_le`,
  `localDerivIntegrabilityIndex_bidiscExample_mem_Icc`.

## Source correspondence

In `main.tex` (`arXiv:2207.08961`):

* `Definition 1` (`main.tex:152-158`): `IsLocalLpDerivAt`, `localDerivExponents`,
  `localDerivIntegrabilityIndex`, `IsGlobalLpDeriv`, `globalDerivIntegrabilityIndex`,
  `isGlobalLpDeriv_iff_forall_isLocalLpDerivAt`, `isGlobalLpDeriv_one_of_isFiniteSingularity`,
  `globalDerivIntegrabilityIndex_eq_iInf`.
* Theorem `\label{intcrit}` (`main.tex:168-173`):
  `isLocalLpDerivAt_iff_eventually_lintegral_sliceRefl_diff_lt_top`,
  `isLocalLpDerivAt_one_iff_eventually_lintegral_sliceRefl_diff_lt_top`.
* Section 2 Lemma, third assertion (`main.tex:189-193`):
  `isLocalLpDerivAt_iff_eventually_lintegral_ball_sliceDet_lt_top`,
  `isLocalLpDerivAt_iff_exists_open_lintegral_sliceDet_lt_top`.
* General $1 + (d - 1) / 2$ local integrability upper bound at boundary singularities:
  `not_isLocalLpDerivAt_of_singularity`, `localDerivIntegrabilityIndex_le_of_singularity`,
  `globalDerivIntegrabilityIndex_le`.

## Formalization Notes

* `Definition 1` (`main.tex:157`): the source defines the global $z_d$-derivative integrability
  index of a finite-singularity RIF as the *maximum* of its local $z_d$-derivative integrability
  indices. Since global $L^{\mathfrak{p}}(\mathbb{T}^d)$ membership is equivalent to local
  $L^{\mathfrak{p}}_{\mathrm{loc}}(\mathbb{T}^d)$ membership at every point of the compact torus
  $\mathbb{T}^d$ and non-singular points have local index $+\infty$, the global $z_d$-derivative
  integrability index equals the *infimum* (minimum over the finite nonempty singularity set) of
  the local indices (`globalDerivIntegrabilityIndex_eq_iInf`).
-/

@[expose] public section

namespace Papers.arxiv_2207_08961

open MvPolynomial Complex Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology

/-! ### Torus character parametrization -/

section PolydiscChar

/-- The canonical character embedding `θ ↦ (e^{2πi θ₀}, ..., e^{2πi θ_{m-1}})` from
`Fin m → AddCircle (1 : ℝ)` onto `polytorus (Fin m)`. -/
noncomputable def polydiscChar {m : ℕ} (θ : Fin m → AddCircle (1 : ℝ)) : Fin m → ℂ :=
  polydiscRadialPoint (fun _ ↦ 1) θ

theorem polydiscChar_def {m : ℕ} (θ : Fin m → AddCircle (1 : ℝ)) :
    polydiscChar θ = polydiscRadialPoint (fun _ ↦ 1) θ := rfl

@[simp]
theorem polydiscChar_apply {m : ℕ} (θ : Fin m → AddCircle (1 : ℝ)) (i : Fin m) :
    polydiscChar θ i = PolydiscHardyCore.circleChar (θ i) := by
  simp [polydiscChar_def, PolydiscHardyCore.circleChar_def]

theorem norm_polydiscChar_apply {m : ℕ} (θ : Fin m → AddCircle (1 : ℝ)) (i : Fin m) :
    ‖polydiscChar θ i‖ = 1 := by simp

@[simp]
theorem polydiscChar_zero {m : ℕ} : polydiscChar (0 : Fin m → AddCircle (1 : ℝ)) = 1 := by
  ext i; simp

@[simp]
theorem polydiscChar_snoc {m : ℕ} (θ : Fin m → AddCircle (1 : ℝ)) (φ : AddCircle (1 : ℝ)) :
    polydiscChar (Fin.snoc θ φ) = Fin.snoc (polydiscChar θ) (PolydiscHardyCore.circleChar φ) := by
  ext i; cases i using Fin.lastCases <;> simp

/-- Every point `polydiscChar θ` lies on `polytorus (Fin m)`. -/
theorem polydiscChar_mem_polytorus {m : ℕ} (θ : Fin m → AddCircle (1 : ℝ)) :
    polydiscChar θ ∈ polytorus (Fin m) :=
  polydiscRadialPoint_one_mem_polytorus θ

/-- The torus parametrization `polydiscChar` is continuous. -/
theorem continuous_polydiscChar (m : ℕ) : Continuous (polydiscChar (m := m)) :=
  continuous_polydiscRadialPoint (fun _ ↦ 1)

/-- The torus parametrization `polydiscChar` is injective. -/
theorem injective_polydiscChar (m : ℕ) : Function.Injective (polydiscChar (m := m)) := by
  intro θ₁ θ₂ h; ext i
  have hi := congrFun h i
  simp only [polydiscChar_apply, ← toCircle_eq_circleChar] at hi
  exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext hi)

/-- Every point of `polytorus (Fin m)` is of the form `polydiscChar θ`. -/
theorem exists_polydiscChar_eq {m : ℕ} {ζ : Fin m → ℂ} (hζ : ζ ∈ polytorus (Fin m)) :
    ∃ θ : Fin m → AddCircle (1 : ℝ), polydiscChar θ = ζ :=
  exists_polydiscRadialPoint_one_eq hζ

private lemma exists_circleChar_eq {η : ℂ} (hη : ‖η‖ = 1) :
    ∃ φ : AddCircle (1 : ℝ), PolydiscHardyCore.circleChar φ = η := by
  obtain ⟨θ, hθ⟩ := exists_polydiscChar_eq (m := 1) (mem_polytorus_iff.mpr fun _ ↦ hη)
  exact ⟨θ 0, by simpa using congrFun hθ 0⟩

/-- The canonical homeomorphism between `Fin m → AddCircle (1 : ℝ)` and `polytorus (Fin m)`
induced by `polydiscChar`. -/
noncomputable def homeomorphPolydiscChar (m : ℕ) :
    (Fin m → AddCircle (1 : ℝ)) ≃ₜ polytorus (Fin m) :=
  let toFun : (Fin m → AddCircle (1 : ℝ)) → polytorus (Fin m) :=
    fun θ ↦ ⟨polydiscChar θ, polydiscChar_mem_polytorus θ⟩
  have hcont : Continuous toFun :=
    (continuous_polydiscChar m).subtype_mk polydiscChar_mem_polytorus
  have hbij : Function.Bijective toFun :=
    ⟨fun _ _ h ↦ injective_polydiscChar m (congrArg Subtype.val h),
      fun ζ ↦ let ⟨θ, hθ⟩ := exists_polydiscChar_eq ζ.2; ⟨θ, Subtype.ext hθ⟩⟩
  hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toFun hbij)

@[simp]
theorem homeomorphPolydiscChar_apply {m : ℕ} (θ : Fin m → AddCircle (1 : ℝ)) :
    (homeomorphPolydiscChar m θ : Fin m → ℂ) = polydiscChar θ := rfl

@[simp]
theorem polydiscChar_homeomorphPolydiscChar_symm {m : ℕ} (ζ : polytorus (Fin m)) :
    polydiscChar ((homeomorphPolydiscChar m).symm ζ) = ζ := by
  rw [← homeomorphPolydiscChar_apply, Homeomorph.apply_symm_apply]

@[simp]
theorem homeomorphPolydiscChar_symm_polydiscChar {m : ℕ} (θ : Fin m → AddCircle (1 : ℝ)) :
    (homeomorphPolydiscChar m).symm ⟨polydiscChar θ, polydiscChar_mem_polytorus θ⟩ = θ :=
  (homeomorphPolydiscChar m).symm_apply_apply θ

private lemma exists_open_preimage_polydiscChar_eq {m : ℕ}
    {U : Set (Fin m → AddCircle (1 : ℝ))} (hU : IsOpen U) :
    ∃ W : Set (Fin m → ℂ), IsOpen W ∧ polydiscChar ⁻¹' W = U := by
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp
    ((homeomorphPolydiscChar m).isOpen_image.mpr hU)
  refine ⟨W, hW_open, ?_⟩; ext θ
  change (⟨polydiscChar θ, polydiscChar_mem_polytorus θ⟩ : polytorus (Fin m)) ∈
      Subtype.val ⁻¹' W ↔ θ ∈ U
  rw [hW_eq]; exact (homeomorphPolydiscChar m).injective.mem_set_image

end PolydiscChar

/-! ### Local and global $L^q$ derivative integrability -/

section LocalAndGlobalLp

/-- Local $L^q$ integrability of the last-coordinate partial derivative
$\partial f / \partial z_d$ at $\zeta \in \mathbb{C}^{m+1}$ with respect to
`polydiscTorusMeasure (m + 1)`. -/
def IsLocalLpDerivAt {m : ℕ} (f : (Fin (m + 1) → ℂ) → ℂ) (ζ : Fin (m + 1) → ℂ)
    (q : ℝ) : Prop :=
  ∃ U : Set (Fin (m + 1) → ℂ), IsOpen U ∧ ζ ∈ U ∧
    MemLp (fun θ : Fin (m + 1) → AddCircle (1 : ℝ) ↦
      TauCeti.partialDeriv (Fin.last m) f (polydiscChar θ))
      (ENNReal.ofReal q) ((polydiscTorusMeasure (m + 1)).restrict (polydiscChar ⁻¹' U))

theorem isLocalLpDerivAt_def {m : ℕ} (f : (Fin (m + 1) → ℂ) → ℂ) (ζ : Fin (m + 1) → ℂ) (q : ℝ) :
    IsLocalLpDerivAt f ζ q =
      (∃ U : Set (Fin (m + 1) → ℂ), IsOpen U ∧ ζ ∈ U ∧
        MemLp (fun θ : Fin (m + 1) → AddCircle (1 : ℝ) ↦
          TauCeti.partialDeriv (Fin.last m) f (polydiscChar θ))
          (ENNReal.ofReal q) ((polydiscTorusMeasure (m + 1)).restrict (polydiscChar ⁻¹' U))) := rfl

@[simp, grind =]
theorem isLocalLpDerivAt_iff {m : ℕ} {f : (Fin (m + 1) → ℂ) → ℂ} {ζ : Fin (m + 1) → ℂ}
    {q : ℝ} :
    IsLocalLpDerivAt f ζ q ↔
      (∃ U : Set (Fin (m + 1) → ℂ), IsOpen U ∧ ζ ∈ U ∧
        MemLp (fun θ : Fin (m + 1) → AddCircle (1 : ℝ) ↦
          TauCeti.partialDeriv (Fin.last m) f (polydiscChar θ))
          (ENNReal.ofReal q) ((polydiscTorusMeasure (m + 1)).restrict (polydiscChar ⁻¹' U))) :=
  Iff.rfl

/-- The set of exponents `q ≥ 1` for which `IsLocalLpDerivAt f ζ q` holds. -/
def localDerivExponents {m : ℕ} (f : (Fin (m + 1) → ℂ) → ℂ) (ζ : Fin (m + 1) → ℂ) : Set ℝ :=
  {q : ℝ | 1 ≤ q ∧ IsLocalLpDerivAt f ζ q}

theorem localDerivExponents_def {m : ℕ} (f : (Fin (m + 1) → ℂ) → ℂ) (ζ : Fin (m + 1) → ℂ) :
    localDerivExponents f ζ = {q : ℝ | 1 ≤ q ∧ IsLocalLpDerivAt f ζ q} := rfl

@[simp, grind =]
theorem mem_localDerivExponents_iff {m : ℕ} {f : (Fin (m + 1) → ℂ) → ℂ}
    {ζ : Fin (m + 1) → ℂ} {q : ℝ} :
    q ∈ localDerivExponents f ζ ↔ 1 ≤ q ∧ IsLocalLpDerivAt f ζ q := Iff.rfl

/-- The `EReal`-valued local $z_d$-derivative integrability index of `f` at `ζ`. -/
noncomputable def localDerivIntegrabilityIndex {m : ℕ} (f : (Fin (m + 1) → ℂ) → ℂ)
    (ζ : Fin (m + 1) → ℂ) : EReal :=
  sSup ((fun q : ℝ ↦ (q : EReal)) '' localDerivExponents f ζ)

theorem localDerivIntegrabilityIndex_def {m : ℕ} (f : (Fin (m + 1) → ℂ) → ℂ)
    (ζ : Fin (m + 1) → ℂ) :
    localDerivIntegrabilityIndex f ζ =
      sSup ((fun q : ℝ ↦ (q : EReal)) '' localDerivExponents f ζ) := rfl

/-- Global $L^q(\mathbb{T}^{m+1})$ integrability of the last-coordinate partial derivative
$\partial f / \partial z_d$ with respect to `polydiscTorusMeasure (m + 1)`. -/
def IsGlobalLpDeriv {m : ℕ} (f : (Fin (m + 1) → ℂ) → ℂ) (q : ℝ) : Prop :=
  MemLp (fun θ : Fin (m + 1) → AddCircle (1 : ℝ) ↦
    TauCeti.partialDeriv (Fin.last m) f (polydiscChar θ))
    (ENNReal.ofReal q) (polydiscTorusMeasure (m + 1))

theorem isGlobalLpDeriv_def {m : ℕ} (f : (Fin (m + 1) → ℂ) → ℂ) (q : ℝ) :
    IsGlobalLpDeriv f q =
      MemLp (fun θ : Fin (m + 1) → AddCircle (1 : ℝ) ↦
        TauCeti.partialDeriv (Fin.last m) f (polydiscChar θ))
        (ENNReal.ofReal q) (polydiscTorusMeasure (m + 1)) := rfl

@[simp, grind =]
theorem isGlobalLpDeriv_iff {m : ℕ} {f : (Fin (m + 1) → ℂ) → ℂ} {q : ℝ} :
    IsGlobalLpDeriv f q ↔
      MemLp (fun θ : Fin (m + 1) → AddCircle (1 : ℝ) ↦
        TauCeti.partialDeriv (Fin.last m) f (polydiscChar θ))
        (ENNReal.ofReal q) (polydiscTorusMeasure (m + 1)) := Iff.rfl

/-- The `EReal`-valued global $z_d$-derivative integrability index of `f`. -/
noncomputable def globalDerivIntegrabilityIndex {m : ℕ} (f : (Fin (m + 1) → ℂ) → ℂ) : EReal :=
  sSup ((fun q : ℝ ↦ (q : EReal)) '' {q : ℝ | 1 ≤ q ∧ IsGlobalLpDeriv f q})

theorem globalDerivIntegrabilityIndex_def {m : ℕ} (f : (Fin (m + 1) → ℂ) → ℂ) :
    globalDerivIntegrabilityIndex f =
      sSup ((fun q : ℝ ↦ (q : EReal)) '' {q : ℝ | 1 ≤ q ∧ IsGlobalLpDeriv f q}) := rfl

/-- Local $L^q$ derivative integrability is downward monotone in the exponent `q`. -/
theorem IsLocalLpDerivAt.mono_exponent {m : ℕ} {f : (Fin (m + 1) → ℂ) → ℂ}
    {ζ : Fin (m + 1) → ℂ} {q₁ q₂ : ℝ} (hf : IsLocalLpDerivAt f ζ q₂) (hq : q₁ ≤ q₂) :
    IsLocalLpDerivAt f ζ q₁ :=
  let ⟨U, hU, hζU, hmem⟩ := hf
  ⟨U, hU, hζU, MemLp.mono_exponent hmem (ENNReal.ofReal_le_ofReal hq)⟩

/-- Global $L^q$ derivative integrability is downward monotone in the exponent `q`. -/
theorem IsGlobalLpDeriv.mono_exponent {m : ℕ} {f : (Fin (m + 1) → ℂ) → ℂ} {q₁ q₂ : ℝ}
    (hf : IsGlobalLpDeriv f q₂) (hq : q₁ ≤ q₂) : IsGlobalLpDeriv f q₁ :=
  MemLp.mono_exponent hf (ENNReal.ofReal_le_ofReal hq)

private lemma isLocalLpDerivAt_congr_near_mp {m : ℕ} {f g : (Fin (m + 1) → ℂ) → ℂ}
    {ζ : Fin (m + 1) → ℂ} {q : ℝ} {V : Set (Fin (m + 1) → ℂ)}
    (hV : IsOpen V) (hζV : ζ ∈ V) (hEq : Set.EqOn f g V)
    (hf : IsLocalLpDerivAt f ζ q) : IsLocalLpDerivAt g ζ q := by
  obtain ⟨U, hU_open, hζU, hmem⟩ := hf
  refine ⟨U ∩ V, hU_open.inter hV, ⟨hζU, hζV⟩, MemLp.ae_eq ?_
    (hmem.mono_measure (Measure.restrict_mono (Set.preimage_mono Set.inter_subset_left) le_rfl))⟩
  filter_upwards [ae_restrict_mem
    ((hU_open.inter hV).preimage (continuous_polydiscChar (m + 1))).measurableSet] with θ hθ
  have hev : f =ᶠ[𝓝 (polydiscChar θ)] g := eventually_of_mem (hV.mem_nhds hθ.2) hEq
  simp only [TauCeti.partialDeriv_apply, hev.fderiv_eq]

/-- Local $L^q$ derivative integrability is invariant under agreement on an open neighborhood
of `ζ`. -/
theorem IsLocalLpDerivAt.congr_near {m : ℕ} {f g : (Fin (m + 1) → ℂ) → ℂ}
    {ζ : Fin (m + 1) → ℂ} {q : ℝ}
    (hfg : ∃ V : Set (Fin (m + 1) → ℂ), IsOpen V ∧ ζ ∈ V ∧ Set.EqOn f g V) :
    IsLocalLpDerivAt f ζ q ↔ IsLocalLpDerivAt g ζ q :=
  let ⟨_, hV, hζV, hEq⟩ := hfg
  ⟨isLocalLpDerivAt_congr_near_mp hV hζV hEq, isLocalLpDerivAt_congr_near_mp hV hζV hEq.symm⟩

private noncomputable def ratInnerPartialNum {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ)
    (c : ℂ) (k : Fin (m + 1)) (z : Fin (m + 1) → ℂ) : ℂ :=
  TauCeti.partialDeriv k (fun w ↦ c * eval w p.reflection) z * eval z p -
    (c * eval z p.reflection) * TauCeti.partialDeriv k (fun w ↦ eval w p) z

private lemma continuous_ratInnerPartialNum {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ)
    (c : ℂ) (k : Fin (m + 1)) : Continuous (ratInnerPartialNum p c k) :=
  ((TauCeti.differentiable_partialDeriv ((differentiable_eval p.reflection).const_mul c)
    k).continuous.mul (continuous_eval p)).sub
    ((continuous_const.mul (continuous_eval p.reflection)).mul
      (TauCeti.differentiable_partialDeriv (differentiable_eval p) k).continuous)

private lemma hasDerivAt_update_entire {m : ℕ} {F : (Fin (m + 1) → ℂ) → ℂ}
    (hF : Differentiable ℂ F) (k : Fin (m + 1)) (z : Fin (m + 1) → ℂ) :
    HasDerivAt (fun s : ℂ ↦ F (Function.update z k s)) (TauCeti.partialDeriv k F z) (z k) := by
  have hd : DifferentiableAt ℂ (fun s : ℂ ↦ F (Function.update z k s)) (z k) :=
    (hF (Function.update z k (z k))).comp (z k) (hasFDerivAt_update z (z k)).differentiableAt
  exact (TauCeti.partialDeriv_eq_deriv_update (hF z) k).symm ▸ hd.hasDerivAt

private lemma partialDeriv_ratInner_eq_expr {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ)
    (c : ℂ) (k : Fin (m + 1)) {z : Fin (m + 1) → ℂ} (hz : eval z p ≠ 0) :
    TauCeti.partialDeriv k (ratInner p c 0) z =
      ratInnerPartialNum p c k z / (eval z p) ^ 2 := by
  have hN : Differentiable ℂ (fun w : Fin (m + 1) → ℂ ↦ c * eval w p.reflection) :=
    (differentiable_eval p.reflection).const_mul c
  have hD : Differentiable ℂ (fun w : Fin (m + 1) → ℂ ↦ eval w p) := differentiable_eval p
  have hrat_eq : ratInner p c 0 = fun w ↦ (c * eval w p.reflection) / eval w p := by
    ext w; simp [ratInner_apply]
  have hrat_diff : DifferentiableAt ℂ (ratInner p c 0) z := by
    have hmul : ratInner p c 0 = fun w ↦ (c * eval w p.reflection) * (eval w p)⁻¹ := by
      ext w; simp [ratInner_apply, div_eq_mul_inv]
    rw [hmul]; exact (hN z).mul ((hD z).inv hz)
  have hquot := (hasDerivAt_update_entire hN k z).fun_div (hasDerivAt_update_entire hD k z)
    (by simpa [Function.update_eq_self] using hz)
  rw [TauCeti.partialDeriv_eq_deriv_update hrat_diff k, hrat_eq]
  simpa [ratInnerPartialNum, Function.update_eq_self] using hquot.deriv

private lemma measurable_ratInnerPartialExpr {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ)
    (c : ℂ) (k : Fin (m + 1)) :
    Measurable (fun θ : Fin (m + 1) → AddCircle (1 : ℝ) ↦
      ratInnerPartialNum p c k (polydiscChar θ) / (eval (polydiscChar θ) p) ^ 2) :=
  ((continuous_ratInnerPartialNum p c k).measurable.div
    ((continuous_eval p).measurable.pow_const 2)).comp (continuous_polydiscChar (m + 1)).measurable

private lemma aestronglyMeasurable_partialDeriv_last_ratInner {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : p ≠ 0) (c : ℂ) :
    AEStronglyMeasurable
      (fun θ : Fin (m + 1) → AddCircle (1 : ℝ) ↦
        TauCeti.partialDeriv (Fin.last m) (ratInner p c 0) (polydiscChar θ))
      (polydiscTorusMeasure (m + 1)) := by
  have hae_ne : ∀ᵐ θ ∂(polydiscTorusMeasure (m + 1)), eval (polydiscChar θ) p ≠ 0 :=
    ae_iff.mpr (by simpa [polydiscChar_def] using polydiscTorusMeasure_eval_eq_zero_eq_zero hp)
  have hae : (fun θ : Fin (m + 1) → AddCircle (1 : ℝ) ↦
      TauCeti.partialDeriv (Fin.last m) (ratInner p c 0) (polydiscChar θ)) =ᵐ[
        polydiscTorusMeasure (m + 1)]
      fun θ ↦ ratInnerPartialNum p c (Fin.last m) (polydiscChar θ) /
        (eval (polydiscChar θ) p) ^ 2 := by
    filter_upwards [hae_ne] with θ hθ
    exact partialDeriv_ratInner_eq_expr p c (Fin.last m) hθ
  exact (measurable_ratInnerPartialExpr p c (Fin.last m)).aestronglyMeasurable.congr hae.symm

private lemma lintegral_rpow_enorm_lt_top_iff_memLp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} {q : ℝ} (hq : 0 < q) (hf : AEStronglyMeasurable f μ) :
    MemLp f (ENNReal.ofReal q) μ ↔ ∫⁻ x, ‖f x‖ₑ ^ q ∂μ < ⊤ := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hq)
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hq.le]
  refine ⟨fun h ↦ ?_, fun h ↦ ENNReal.rpow_lt_top_of_nonneg (by positivity) h.ne⟩
  have hpow := ENNReal.rpow_lt_top_of_nonneg hq.le h.ne
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one] at hpow

/-- For a polydisc-stable denominator `p` and `1 ≤ q`, `IsLocalLpDerivAt (ratInner p c 0) ζ q`
holds if and only if the local $q$-th moment integral is finite on some open neighborhood
`U ∋ ζ`. -/
theorem isLocalLpDerivAt_iff_lintegral_lt_top {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : p.IsStableOnPolydisc) (c : ℂ) (ζ : Fin (m + 1) → ℂ) {q : ℝ} (hq : 1 ≤ q) :
    IsLocalLpDerivAt (ratInner p c 0) ζ q ↔
      ∃ U : Set (Fin (m + 1) → ℂ), IsOpen U ∧ ζ ∈ U ∧
        ∫⁻ θ in polydiscChar ⁻¹' U,
          ‖TauCeti.partialDeriv (Fin.last m) (ratInner p c 0) (polydiscChar θ)‖ₑ ^ q
          ∂(polydiscTorusMeasure (m + 1)) < ⊤ := by
  have hae := aestronglyMeasurable_partialDeriv_last_ratInner hp.ne_zero c
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact lintegral_rpow_enorm_lt_top_iff_memLp (lt_of_lt_of_le zero_lt_one hq)
    (hae.mono_measure Measure.restrict_le_self)

/-- Away from the zero locus of `p`, `IsLocalLpDerivAt (ratInner p c 0) ζ q` holds for every
`q : ℝ`. -/
theorem isLocalLpDerivAt_of_eval_ne_zero {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (c : ℂ) {ζ : Fin (m + 1) → ℂ} (hζp : eval ζ p ≠ 0) (q : ℝ) :
    IsLocalLpDerivAt (ratInner p c 0) ζ q := by
  let r : ℝ := ‖eval ζ p‖ / 2
  have hr_pos : 0 < r := half_pos (norm_pos_iff.mpr hζp)
  let U : Set (Fin (m + 1) → ℂ) := {z | r < ‖eval z p‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_eval p).norm
  have hζU : ζ ∈ U := by change ‖eval ζ p‖ / 2 < ‖eval ζ p‖; linarith [norm_pos_iff.mpr hζp]
  obtain ⟨θ_max, _, hθ_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    ((continuous_ratInnerPartialNum p c (Fin.last m)).comp
      (continuous_polydiscChar (m + 1))).norm.continuousOn
  let expr : (Fin (m + 1) → AddCircle (1 : ℝ)) → ℂ := fun θ ↦
    ratInnerPartialNum p c (Fin.last m) (polydiscChar θ) / (eval (polydiscChar θ) p) ^ 2
  have hU_meas : MeasurableSet (polydiscChar ⁻¹' U) :=
    (hU_open.preimage (continuous_polydiscChar (m + 1))).measurableSet
  have hae : (fun θ ↦ TauCeti.partialDeriv (Fin.last m) (ratInner p c 0) (polydiscChar θ)) =ᵐ[
      (polydiscTorusMeasure (m + 1)).restrict (polydiscChar ⁻¹' U)] expr := by
    filter_upwards [ae_restrict_mem hU_meas] with θ hθ
    exact partialDeriv_ratInner_eq_expr p c (Fin.last m)
      (norm_ne_zero_iff.mp (lt_trans hr_pos hθ).ne')
  refine ⟨U, hU_open, hζU, MemLp.of_bound
    ((measurable_ratInnerPartialExpr p c (Fin.last m)).aestronglyMeasurable.congr hae.symm)
    (‖ratInnerPartialNum p c (Fin.last m) (polydiscChar θ_max)‖ / r ^ 2) ?_⟩
  filter_upwards [ae_restrict_mem hU_meas, hae] with θ hθ heq
  rw [heq]; dsimp [expr]; rw [norm_div, norm_pow]
  exact div_le_div₀ (norm_nonneg _) (hθ_max (Set.mem_univ θ)) (sq_pos_of_pos hr_pos)
    (pow_le_pow_left₀ hr_pos.le (show r < ‖eval (polydiscChar θ) p‖ from hθ).le 2)

/-- Away from the zero locus of `p`, the local $z_d$-derivative integrability index of
`ratInner p c 0` equals `⊤`. -/
theorem localDerivIntegrabilityIndex_eq_top_of_eval_ne_zero {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (c : ℂ) {ζ : Fin (m + 1) → ℂ} (hζp : eval ζ p ≠ 0) :
    localDerivIntegrabilityIndex (ratInner p c 0) ζ = ⊤ := by
  rw [localDerivIntegrabilityIndex_def, eq_top_iff]
  refine le_of_forall_lt fun a ha ↦ ?_
  cases a using EReal.rec with
  | bot =>
    exact lt_of_lt_of_le (EReal.bot_lt_coe 1)
      (le_sSup ⟨1, ⟨le_rfl, isLocalLpDerivAt_of_eval_ne_zero c hζp 1⟩, rfl⟩)
  | top => exact (lt_irrefl (⊤ : EReal) ha).elim
  | coe x =>
    exact lt_of_lt_of_le
      (EReal.coe_lt_coe_iff.mpr (lt_of_lt_of_le (lt_add_one x) (le_max_right 1 (x + 1))))
      (le_sSup ⟨max 1 (x + 1), ⟨le_max_left _ _, isLocalLpDerivAt_of_eval_ne_zero c hζp _⟩, rfl⟩)

/-- **Compactness local-to-global principle**: global $L^q(\mathbb{T}^{m+1})$ derivative
integrability holds if and only if local $L^q$ derivative integrability holds at every point of
`polytorus (Fin (m + 1))`. -/
theorem isGlobalLpDeriv_iff_forall_isLocalLpDerivAt {m : ℕ}
    (f : (Fin (m + 1) → ℂ) → ℂ) (q : ℝ) :
    IsGlobalLpDeriv f q ↔ ∀ ζ ∈ polytorus (Fin (m + 1)), IsLocalLpDerivAt f ζ q := by
  constructor
  · intro hg ζ _
    exact ⟨Set.univ, isOpen_univ, Set.mem_univ ζ, by
      simpa only [isGlobalLpDeriv_def, Set.preimage_univ, Measure.restrict_univ] using hg⟩
  · intro hloc
    let g : (Fin (m + 1) → AddCircle (1 : ℝ)) → ℂ :=
      fun θ ↦ TauCeti.partialDeriv (Fin.last m) f (polydiscChar θ)
    have hcover : ∀ θ, ∃ U : Set (Fin (m + 1) → ℂ), IsOpen U ∧ polydiscChar θ ∈ U ∧
        MemLp g (ENNReal.ofReal q)
          ((polydiscTorusMeasure (m + 1)).restrict (polydiscChar ⁻¹' U)) :=
      fun θ ↦ hloc (polydiscChar θ) (polydiscChar_mem_polytorus θ)
    choose U hU_open hU_mem hU_lp using hcover
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun θ ↦ polydiscChar ⁻¹' U θ)
      (fun θ ↦ (hU_open θ).preimage (continuous_polydiscChar (m + 1)))
      fun θ _ ↦ Set.mem_iUnion.mpr ⟨θ, hU_mem θ⟩
    have hmem_biUnion : ∀ t : Finset (Fin (m + 1) → AddCircle (1 : ℝ)),
        MemLp g (ENNReal.ofReal q)
          ((polydiscTorusMeasure (m + 1)).restrict (⋃ θ ∈ t, polydiscChar ⁻¹' U θ)) := by
      classical
      intro t; induction t using Finset.induction_on with
      | empty => simp
      | @insert a t _ ih =>
        rw [Finset.set_biUnion_insert]
        exact (MemLp.add_measure (hU_lp a) ih).mono_measure (Measure.restrict_union_le _ _)
    have huniv : (⋃ θ ∈ s, polydiscChar ⁻¹' U θ) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun θ ↦ by simpa using hs (Set.mem_univ θ)
    have hres := hmem_biUnion s; rwa [huniv, Measure.restrict_univ] at hres

private lemma polydiscTorusMeasure_lintegral_snoc {m : ℕ}
    (f : (Fin (m + 1) → AddCircle (1 : ℝ)) → ℝ≥0∞)
    (hf : AEMeasurable f (polydiscTorusMeasure (m + 1))) :
    ∫⁻ θ, f θ ∂(polydiscTorusMeasure (m + 1)) =
      ∫⁻ θ' : Fin m → AddCircle (1 : ℝ),
        ∫⁻ φ : AddCircle (1 : ℝ), f (Fin.snoc θ' φ) ∂PolydiscHardyCore.unitCircleMeasure
      ∂(polydiscTorusMeasure m) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let e := (MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (m + 1) ↦ AddCircle (1 : ℝ)) (Fin.last m)).symm
  have he_eq : ∀ p : AddCircle (1 : ℝ) × (Fin m → AddCircle (1 : ℝ)),
      e p = Fin.snoc p.2 p.1 := fun ⟨φ, θ'⟩ ↦ by
    ext i; simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
    cases i using Fin.lastCases with
    | last => simp
    | cast j => rw [← congrFun Fin.succAbove_last j, Fin.insertNth_apply_succAbove]; simp
  have hmp : MeasurePreserving e
      (PolydiscHardyCore.unitCircleMeasure.prod (polydiscTorusMeasure m))
      (polydiscTorusMeasure (m + 1)) := by
    have hmp0 := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ AddCircle.haarAddCircle (T := 1)) (Fin.last m)).symm
    rwa [← polydiscTorusMeasure_def (m + 1), ← polydiscTorusMeasure_def m,
      ← PolydiscHardyCore.unitCircleMeasure_def] at hmp0
  rw [hmp.lintegral_map_equiv f e,
    lintegral_prod_symm _ ((hmp.map_eq.symm ▸ hf).comp_aemeasurable hmp.aemeasurable)]
  refine lintegral_congr fun θ' ↦ lintegral_congr fun φ ↦ ?_; rw [he_eq]

private lemma polydiscTorusMeasure_setLIntegral_box {m : ℕ}
    (U : Set (Fin m → AddCircle (1 : ℝ))) (hU : MeasurableSet U)
    (V : Set (AddCircle (1 : ℝ))) (hV : MeasurableSet V)
    (f : (Fin (m + 1) → AddCircle (1 : ℝ)) → ℝ≥0∞)
    (hf : AEMeasurable f (polydiscTorusMeasure (m + 1))) :
    ∫⁻ θ in {θ : Fin (m + 1) → AddCircle (1 : ℝ) | Fin.init θ ∈ U ∧ θ (Fin.last m) ∈ V},
        f θ ∂(polydiscTorusMeasure (m + 1)) =
      ∫⁻ θ' in U,
        (∫⁻ φ in V, f (Fin.snoc θ' φ) ∂PolydiscHardyCore.unitCircleMeasure)
        ∂(polydiscTorusMeasure m) := by
  let B : Set (Fin (m + 1) → AddCircle (1 : ℝ)) :=
    {θ | Fin.init θ ∈ U ∧ θ (Fin.last m) ∈ V}
  have hB : MeasurableSet B :=
    (hU.preimage (continuous_pi fun i ↦ continuous_apply i.castSucc).measurable).inter
      (hV.preimage (continuous_apply (Fin.last m)).measurable)
  rw [← lintegral_indicator hB, polydiscTorusMeasure_lintegral_snoc _ (hf.indicator hB)]
  have hcongr (θ' : Fin m → AddCircle (1 : ℝ)) :
      (∫⁻ φ, B.indicator f (Fin.snoc θ' φ) ∂PolydiscHardyCore.unitCircleMeasure) =
        U.indicator (fun θ'' ↦ ∫⁻ φ in V, f (Fin.snoc θ'' φ)
          ∂PolydiscHardyCore.unitCircleMeasure) θ' := by
    by_cases hθ' : θ' ∈ U
    · simp only [Set.indicator_of_mem hθ', ← lintegral_indicator hV]
      refine lintegral_congr fun φ ↦ ?_
      by_cases hφ : φ ∈ V <;> simp [B, hθ', hφ]
    · simp only [Set.indicator_of_notMem hθ']
      have h0 (φ : AddCircle (1 : ℝ)) : B.indicator f (Fin.snoc θ' φ) = 0 :=
        Set.indicator_of_notMem (fun h ↦ hθ' (by simpa [B] using h.1)) _
      simp_rw [h0]; simp
  simp_rw [hcongr]; exact lintegral_indicator hU _

private lemma ae_sliceDet_ne_zero {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} (hc : c ≠ 0) :
    ∀ᵐ θ' ∂(polydiscTorusMeasure m), sliceDet p c (polydiscChar θ') ≠ 0 :=
  ae_iff.mpr (by simpa [polydiscChar_def] using
    polydiscTorusMeasure_eval_eq_zero_eq_zero (sliceDetPoly_ne_zero hp hc))

private lemma partialDeriv_last_ratInner_enorm_rpow {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) {θ' : Fin m → AddCircle (1 : ℝ)}
    (hdet : sliceDet p c (polydiscChar θ') ≠ 0) (q : ℝ) (φ : AddCircle (1 : ℝ)) :
    ‖TauCeti.partialDeriv (Fin.last m) (ratInner p c 0)
        (polydiscChar (Fin.snoc θ' φ))‖ₑ ^ q =
      ENNReal.ofReal (poissonKernel 0 (sliceZeroPole p (polydiscChar θ'))
        (PolydiscHardyCore.circleChar φ)) ^ q := by
  rw [polydiscChar_snoc, ← ofReal_norm, norm_partialDeriv_last_ratInner_eq_poissonKernel hp hc
    (polydiscChar_mem_polytorus θ') hdet (PolydiscHardyCore.norm_circleChar φ)]

/-- **Exact $L^1$ norm identity**: for a finite-singularity polydegree `(n, 1)` polynomial `p`
and `‖c‖ = 1`, the $L^1(\mathbb{T}^{m+1})$ integral of
`‖TauCeti.partialDeriv (Fin.last m) (ratInner p c 0) (polydiscChar θ)‖ₑ` equals `1`. -/
theorem lintegral_enorm_partialDeriv_last_ratInner_one {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) :
    ∫⁻ θ : Fin (m + 1) → AddCircle (1 : ℝ),
      ‖TauCeti.partialDeriv (Fin.last m) (ratInner p c 0) (polydiscChar θ)‖ₑ
      ∂(polydiscTorusMeasure (m + 1)) = 1 := by
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  rw [polydiscTorusMeasure_lintegral_snoc _
    (aestronglyMeasurable_partialDeriv_last_ratInner hp.ne_zero c).eNorm]
  have houter_ae :
      (fun θ' : Fin m → AddCircle (1 : ℝ) ↦
        ∫⁻ φ : AddCircle (1 : ℝ),
          ‖TauCeti.partialDeriv (Fin.last m) (ratInner p c 0)
            (polydiscChar (Fin.snoc θ' φ))‖ₑ
          ∂PolydiscHardyCore.unitCircleMeasure) =ᵐ[polydiscTorusMeasure m]
        fun _ ↦ (1 : ℝ≥0∞) := by
    filter_upwards [ae_sliceDet_ne_zero hp hc_ne] with θ' hθ'
    have hpt (φ : AddCircle (1 : ℝ)) :
        ‖TauCeti.partialDeriv (Fin.last m) (ratInner p c 0)
            (polydiscChar (Fin.snoc θ' φ))‖ₑ =
          ENNReal.ofReal (poissonKernel 0 (sliceZeroPole p (polydiscChar θ'))
            (PolydiscHardyCore.circleChar φ)) ^ (1 : ℝ) := by
      simpa using partialDeriv_last_ratInner_enorm_rpow hp hc hθ' 1 φ
    simp_rw [hpt]
    exact lintegral_poissonKernel_rpow_one
      (norm_sliceZeroPole_lt_one hp (polydiscChar_mem_polytorus θ') hθ')
  rw [lintegral_congr_ae houter_ae, lintegral_one, measure_univ]

/-- For a finite-singularity polydegree `(n, 1)` polynomial `p` and `‖c‖ = 1`, the partial
derivative $\partial (\mathrm{ratInner}(p, c, 0)) / \partial z_d$ belongs globally to
$L^1(\mathbb{T}^{m+1})$. -/
theorem isGlobalLpDeriv_one_of_isFiniteSingularity {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) : IsGlobalLpDeriv (ratInner p c 0) 1 := by
  rw [isGlobalLpDeriv_iff, lintegral_rpow_enorm_lt_top_iff_memLp zero_lt_one
    (aestronglyMeasurable_partialDeriv_last_ratInner hp.ne_zero c)]
  simp_rw [ENNReal.rpow_one]
  rw [lintegral_enorm_partialDeriv_last_ratInner_one hp hc]
  exact ENNReal.one_lt_top

/-- For a finite-singularity polydegree `(n, 1)` polynomial `p` and `‖c‖ = 1`, local $L^1$
derivative integrability holds at every point `ζ`. -/
theorem isLocalLpDerivAt_one_of_isFiniteSingularity {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) (ζ : Fin (m + 1) → ℂ) :
    IsLocalLpDerivAt (ratInner p c 0) ζ 1 :=
  ⟨Set.univ, isOpen_univ, Set.mem_univ ζ, by
    simpa only [isGlobalLpDeriv_def, Set.preimage_univ, Measure.restrict_univ] using
      isGlobalLpDeriv_one_of_isFiniteSingularity hp hc⟩

/-- Whenever `IsLocalLpDerivAt f ζ 1` holds, the local integrability index is at least `1`. -/
theorem one_le_localDerivIntegrabilityIndex_of_isLocalLpDerivAt {m : ℕ}
    {f : (Fin (m + 1) → ℂ) → ℂ} {ζ : Fin (m + 1) → ℂ} (h1 : IsLocalLpDerivAt f ζ 1) :
    (1 : EReal) ≤ localDerivIntegrabilityIndex f ζ :=
  le_sSup ⟨1, ⟨le_rfl, h1⟩, rfl⟩

/-- For a finite-singularity polydegree `(n, 1)` polynomial `p` and `‖c‖ = 1`, the local
integrability index at every `ζ` is at least `1`. -/
theorem one_le_localDerivIntegrabilityIndex {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} (hc : ‖c‖ = 1) (ζ : Fin (m + 1) → ℂ) :
    (1 : EReal) ≤ localDerivIntegrabilityIndex (ratInner p c 0) ζ :=
  one_le_localDerivIntegrabilityIndex_of_isLocalLpDerivAt
    (isLocalLpDerivAt_one_of_isFiniteSingularity hp hc ζ)

private lemma lt_sSup_real_image_of_forall_lt {S : Set ℝ} {b : EReal} (h1 : (1 : ℝ) ∈ S)
    (hb : ∀ x : ℝ, 1 ≤ x → (x : EReal) < b → ∃ q ∈ S, x < q) {a : EReal} (ha : a < b) :
    a < sSup ((fun q : ℝ ↦ (q : EReal)) '' S) := by
  rcases lt_or_ge a (1 : EReal) with ha1 | ha1
  · exact lt_of_lt_of_le ha1 (le_sSup ⟨1, h1, rfl⟩)
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : EReal) = a :=
      ⟨a.toReal, EReal.coe_toReal (lt_of_lt_of_le ha le_top).ne
        (lt_of_lt_of_le (EReal.bot_lt_coe 1) ha1).ne'⟩
    obtain ⟨q, hqS, hxq⟩ := hb x (EReal.coe_le_coe_iff.mp ha1) ha
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hxq) (le_sSup ⟨q, hqS, rfl⟩)

/-- Exact characterization of a finite `EReal` local $z_d$-derivative integrability index
`localDerivIntegrabilityIndex f ζ = (qStar : EReal)` via subcritical integrability and
supercritical non-integrability. -/
theorem localDerivIntegrabilityIndex_eq_coe_iff {m : ℕ} {f : (Fin (m + 1) → ℂ) → ℂ}
    {ζ : Fin (m + 1) → ℂ} {qStar : ℝ} (h1 : IsLocalLpDerivAt f ζ 1) :
    localDerivIntegrabilityIndex f ζ = (qStar : EReal) ↔
      (∀ q : ℝ, 1 ≤ q → q < qStar → IsLocalLpDerivAt f ζ q) ∧
        (∀ q : ℝ, qStar < q → ¬ IsLocalLpDerivAt f ζ q) := by
  constructor
  · intro h_eq
    have hq1 : 1 ≤ qStar := EReal.coe_le_coe_iff.mp
      (h_eq ▸ one_le_localDerivIntegrabilityIndex_of_isLocalLpDerivAt h1)
    refine ⟨fun q _ hq_lt ↦ ?_, fun q hq_gt hloc ↦ ?_⟩
    · obtain ⟨y, ⟨q', hq'mem, rfl⟩, hy⟩ := lt_sSup_iff.mp (show (q : EReal) <
          sSup ((fun r : ℝ ↦ (r : EReal)) '' localDerivExponents f ζ) from by
        rw [← localDerivIntegrabilityIndex_def, h_eq]; exact EReal.coe_lt_coe_iff.mpr hq_lt)
      exact hq'mem.2.mono_exponent (EReal.coe_lt_coe_iff.mp hy).le
    · have hle : (q : EReal) ≤ localDerivIntegrabilityIndex f ζ :=
        le_sSup ⟨q, ⟨hq1.trans hq_gt.le, hloc⟩, rfl⟩
      rw [h_eq, EReal.coe_le_coe_iff] at hle; linarith
  · rintro ⟨hlt, hgt⟩
    refine le_antisymm (sSup_le ?_) (le_of_forall_lt fun a ha ↦ ?_)
    · rintro y ⟨q, ⟨_, hq_loc⟩, rfl⟩
      rw [EReal.coe_le_coe_iff]; by_contra hlt_q; push Not at hlt_q; exact hgt q hlt_q hq_loc
    · refine lt_sSup_real_image_of_forall_lt (S := localDerivExponents f ζ)
        ⟨le_rfl, h1⟩ (fun x hx1 hx ↦ ?_) ha
      have hxq := EReal.coe_lt_coe_iff.mp hx
      exact ⟨(x + qStar) / 2, ⟨by linarith, hlt _ (by linarith) (by linarith)⟩, by linarith⟩

/-- **Global-as-infimum theorem (set-infimum form)**: for a finite-singularity polydegree
`(n, 1)` polynomial `p` and `‖c‖ = 1`, the global $z_d$-derivative integrability index of
`ratInner p c 0` equals the infimum of the local indices over `polydiscSingularitySet`. -/
theorem globalDerivIntegrabilityIndex_eq_sInf {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} (hc : ‖c‖ = 1) :
    globalDerivIntegrabilityIndex (ratInner p c 0) =
      sInf (localDerivIntegrabilityIndex (ratInner p c 0) ''
        polydiscSingularitySet (ratInner p c 0)) := by
  let f := ratInner p c 0
  let S := polydiscSingularitySet f
  have h1_glob : IsGlobalLpDeriv f 1 := isGlobalLpDeriv_one_of_isFiniteSingularity hp hc
  have hglob_iff (q : ℝ) : IsGlobalLpDeriv f q ↔ ∀ ζ ∈ S, IsLocalLpDerivAt f ζ q := by
    rw [isGlobalLpDeriv_iff_forall_isLocalLpDerivAt]
    refine ⟨fun h ζ hζ ↦ h ζ (polydiscSingularitySet_subset_polytorus f hζ), fun h ζ hζt ↦ ?_⟩
    by_cases hζS : ζ ∈ S
    · exact h ζ hζS
    · exact isLocalLpDerivAt_of_eval_ne_zero c (fun h0 ↦ hζS <| by
        change ζ ∈ polydiscSingularitySet (ratInner p c 0)
        rw [hp.singularitySet_eq hc]; exact ⟨hζt, h0⟩) q
  refine le_antisymm (le_sInf ?_) (le_of_forall_lt fun a ha ↦ ?_)
  · rintro _ ⟨ζ, hζS, rfl⟩
    refine sSup_le ?_; rintro y ⟨q, ⟨hq1, hq_glob⟩, rfl⟩
    exact le_sSup ⟨q, ⟨hq1, (isGlobalLpDeriv_iff_forall_isLocalLpDerivAt f q).mp hq_glob ζ
      (polydiscSingularitySet_subset_polytorus f hζS)⟩, rfl⟩
  · refine lt_sSup_real_image_of_forall_lt (S := {q : ℝ | 1 ≤ q ∧ IsGlobalLpDeriv f q})
      ⟨le_rfl, h1_glob⟩ (fun x hx1 hx ↦ ?_) ha
    have hS_fin : S.Finite := by
      have heq : S = polydiscSingularitySet (ratInner p 1 0) := by
        dsimp [S, f]; rw [hp.singularitySet_eq hc, hp.singularitySet_eq norm_one]
      rw [heq]; exact hp.2.2.2.2.2
    rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
    · exact ⟨x + 1, ⟨by linarith, (hglob_iff (x + 1)).mpr fun ζ hζ ↦ by simp [hS_emp] at hζ⟩,
        lt_add_one x⟩
    · classical
      obtain ⟨ζ_min, hζ_mem, hζ_min⟩ := hS_fin.toFinset.exists_min_image
        (localDerivIntegrabilityIndex f) ((Set.Finite.toFinset_nonempty hS_fin).mpr hS_ne)
      have hmin_eq : localDerivIntegrabilityIndex f ζ_min =
          sInf (localDerivIntegrabilityIndex f '' S) := le_antisymm
        (le_sInf fun _ ⟨ζ, hζS, h⟩ ↦ h ▸ hζ_min ζ (hS_fin.mem_toFinset.mpr hζS))
        (sInf_le ⟨ζ_min, hS_fin.mem_toFinset.mp hζ_mem, rfl⟩)
      rw [← hmin_eq] at hx
      have h_ex : ∃ q : ℝ, x < q ∧ (q : EReal) < localDerivIntegrabilityIndex f ζ_min := by
        cases hval : localDerivIntegrabilityIndex f ζ_min using EReal.rec with
        | bot => rw [hval] at hx; exact (not_lt_bot hx).elim
        | top => exact ⟨x + 1, lt_add_one x, EReal.coe_lt_top _⟩
        | coe mR =>
          rw [hval] at hx; have hxm := EReal.coe_lt_coe_iff.mp hx
          exact ⟨(x + mR) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      obtain ⟨q, hxq, hqm⟩ := h_ex
      refine ⟨q, ⟨by linarith, (hglob_iff q).mpr fun ζ hζS ↦ ?_⟩, hxq⟩
      obtain ⟨y, ⟨q', hq'mem, rfl⟩, hy⟩ := lt_sSup_iff.mp
        (lt_of_lt_of_le hqm (hζ_min ζ (hS_fin.mem_toFinset.mpr hζS)))
      exact hq'mem.2.mono_exponent (EReal.coe_lt_coe_iff.mp hy).le

/-- **Global-as-infimum theorem (`iInf` form)**: for a finite-singularity polydegree `(n, 1)`
polynomial `p` and `‖c‖ = 1`, `globalDerivIntegrabilityIndex (ratInner p c 0)` equals the
indexed infimum of `localDerivIntegrabilityIndex (ratInner p c 0)` over
`polydiscSingularitySet (ratInner p c 0)`. -/
theorem globalDerivIntegrabilityIndex_eq_iInf {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} (hc : ‖c‖ = 1) :
    globalDerivIntegrabilityIndex (ratInner p c 0) =
      ⨅ ζ : polydiscSingularitySet (ratInner p c 0),
        localDerivIntegrabilityIndex (ratInner p c 0) ζ.1 := by
  rw [globalDerivIntegrabilityIndex_eq_sInf hp hc, iInf]; congr 1; ext y; simp

end LocalAndGlobalLp

/-! ### Reflection-difference and slice-determinant integrability criteria -/

section IntegrabilityCriteria

/-- At any boundary zero `Fin.snoc ξ' η` of a finite-singularity polydegree `(n, 1)` polynomial
`p` (`ξ' ∈ polytorus (Fin m)`, `‖η‖ = 1`), the Möbius zero parameter `sliceZeroPole p ξ'`
equals `η`. -/
theorem sliceZeroPole_eq_of_eval_snoc_eq_zero {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) {ξ' : Fin m → ℂ} (hξ : ξ' ∈ polytorus (Fin m))
    {η : ℂ} (hη : ‖η‖ = 1) (hz : eval (Fin.snoc ξ' η) p = 0) :
    sliceZeroPole p ξ' = η := by
  rw [eval_snoc_eq_of_degreeOf_last_le_one hp.2.2.2.1.le] at hz
  have hstar := congrArg (fun z : ℂ ↦ (∏ i : Fin m, ξ' i ^ p.degreeOf i.castSucc) * star z) hz
  simp only [star_add, star_mul', mul_add, mul_zero, star_zero] at hstar
  rw [← eval_sliceRefl₁_polytorus p hξ, show (∏ i : Fin m, ξ' i ^ p.degreeOf i.castSucc) *
      (star η * star (eval ξ' (slicePoly₂ p))) = star η * eval ξ' (sliceRefl₂ p) by
    rw [eval_sliceRefl₂_polytorus p hξ]; ring] at hstar
  have hη_conj : η * star η = 1 := by
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hη, one_pow,
      Complex.ofReal_one]
  have hlin : η * eval ξ' (sliceRefl₁ p) + eval ξ' (sliceRefl₂ p) = 0 := by
    calc η * eval ξ' (sliceRefl₁ p) + eval ξ' (sliceRefl₂ p)
        = η * (eval ξ' (sliceRefl₁ p) + star η * eval ξ' (sliceRefl₂ p)) := by
          linear_combination -eval ξ' (sliceRefl₂ p) * hη_conj
      _ = 0 := by rw [hstar, mul_zero]
  have hB₁ := eval_sliceRefl₁_ne_zero_of_mem_polytorus hp hξ
  rw [sliceZeroPole_def]; field_simp [hB₁]; linear_combination -hlin

private noncomputable def sliceReflDiff {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ)
    (θ' : Fin m → AddCircle (1 : ℝ)) : ℝ :=
  ‖eval (polydiscChar θ') (sliceRefl₁ p)‖ ^ 2 - ‖eval (polydiscChar θ') (sliceRefl₂ p)‖ ^ 2

private lemma continuous_sliceReflDiff {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) :
    Continuous (sliceReflDiff p) :=
  (((continuous_eval (sliceRefl₁ p)).comp (continuous_polydiscChar m)).norm.pow 2).sub
    (((continuous_eval (sliceRefl₂ p)).comp (continuous_polydiscChar m)).norm.pow 2)

private lemma sliceReflDiff_nonneg {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) (θ' : Fin m → AddCircle (1 : ℝ)) :
    0 ≤ sliceReflDiff p θ' :=
  sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (norm_eval_sliceRefl₂_le_of_mem_polytorus hp.2.1 hp.2.2.2.1.le
      (polydiscChar_mem_polytorus θ')))

private lemma sliceReflDiff_pos_of_sliceDet_ne_zero {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} (hc : ‖c‖ = 1)
    {θ' : Fin m → AddCircle (1 : ℝ)} (hdet : sliceDet p c (polydiscChar θ') ≠ 0) :
    0 < sliceReflDiff p θ' := by
  have hnorm := norm_sliceDet_eq_polytorus_of_isStable hp.2.1 hp.2.2.2.1.le c
    (polydiscChar_mem_polytorus θ')
  rw [hc, one_mul] at hnorm; rw [sliceReflDiff, ← hnorm]; exact norm_pos_iff.mpr hdet

private lemma exists_bounds_norm_sq_sliceRefl₁ {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ θ' : Fin m → AddCircle (1 : ℝ),
      c₁ ≤ ‖eval (polydiscChar θ') (sliceRefl₁ p)‖ ^ 2 ∧
        ‖eval (polydiscChar θ') (sliceRefl₁ p)‖ ^ 2 ≤ c₂ := by
  have hcont : Continuous (fun θ' : Fin m → AddCircle (1 : ℝ) ↦
      ‖eval (polydiscChar θ') (sliceRefl₁ p)‖ ^ 2) :=
    ((continuous_eval (sliceRefl₁ p)).comp (continuous_polydiscChar m)).norm.pow 2
  obtain ⟨θ_min, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  obtain ⟨θ_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  exact ⟨_, _, sq_pos_of_pos (norm_pos_iff.mpr
    (eval_sliceRefl₁_ne_zero_of_mem_polytorus hp (polydiscChar_mem_polytorus θ_min))),
    hmin (Set.mem_univ θ_max), fun θ' ↦ ⟨hmin (Set.mem_univ θ'), hmax (Set.mem_univ θ')⟩⟩

private lemma one_sub_norm_sq_sliceZeroPole_rpow_bounds {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hbd : ∀ θ' : Fin m → AddCircle (1 : ℝ),
      c₁ ≤ ‖eval (polydiscChar θ') (sliceRefl₁ p)‖ ^ 2 ∧
        ‖eval (polydiscChar θ') (sliceRefl₁ p)‖ ^ 2 ≤ c₂)
    {c : ℂ} (hc : ‖c‖ = 1) {q : ℝ} (hq : 1 ≤ q)
    {θ' : Fin m → AddCircle (1 : ℝ)} (hdet : sliceDet p c (polydiscChar θ') ≠ 0) :
    c₁ ^ (q - 1) * sliceReflDiff p θ' ^ (1 - q) ≤
        (1 - ‖sliceZeroPole p (polydiscChar θ')‖ ^ 2) ^ (1 - q) ∧
      (1 - ‖sliceZeroPole p (polydiscChar θ')‖ ^ 2) ^ (1 - q) ≤
        c₂ ^ (q - 1) * sliceReflDiff p θ' ^ (1 - q) := by
  have hB₁_ne := eval_sliceRefl₁_ne_zero_of_mem_polytorus hp (polydiscChar_mem_polytorus θ')
  have hdiff_pos := sliceReflDiff_pos_of_sliceDet_ne_zero hp hc hdet
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ ((hbd θ').1.trans (hbd θ').2)
  have hB₁_pos : 0 < ‖eval (polydiscChar θ') (sliceRefl₁ p)‖ ^ 2 := lt_of_lt_of_le hc₁ (hbd θ').1
  have h1sub : 1 - ‖sliceZeroPole p (polydiscChar θ')‖ ^ 2 =
      sliceReflDiff p θ' / ‖eval (polydiscChar θ') (sliceRefl₁ p)‖ ^ 2 :=
    one_sub_norm_sq_sliceZeroPole p hB₁_ne
  have hrpow_div (a : ℝ) (ha : 0 < a) :
      (sliceReflDiff p θ' / a) ^ (1 - q) = a ^ (q - 1) * sliceReflDiff p θ' ^ (1 - q) := by
    rw [Real.div_rpow hdiff_pos.le ha.le, div_eq_mul_inv, ← Real.rpow_neg ha.le, neg_sub, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [← hrpow_div c₁ hc₁]
    exact Real.rpow_le_rpow_of_nonpos (by rw [h1sub]; exact div_pos hdiff_pos hB₁_pos)
      (by rw [h1sub]; exact div_le_div_of_nonneg_left hdiff_pos.le hc₁ (hbd θ').1) (by linarith)
  · rw [← hrpow_div c₂ hc₂]
    exact Real.rpow_le_rpow_of_nonpos (div_pos hdiff_pos hc₂)
      (by rw [h1sub]; exact div_le_div_of_nonneg_left hdiff_pos.le hB₁_pos (hbd θ').2) (by linarith)

private lemma continuous_sliceZeroPole_polydiscChar {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p) :
    Continuous (fun θ' : Fin m → AddCircle (1 : ℝ) ↦ sliceZeroPole p (polydiscChar θ')) := by
  simp_rw [sliceZeroPole_def]
  exact (((continuous_eval (sliceRefl₂ p)).comp (continuous_polydiscChar m)).div
    ((continuous_eval (sliceRefl₁ p)).comp (continuous_polydiscChar m))
    fun θ' ↦ eval_sliceRefl₁_ne_zero_of_mem_polytorus hp (polydiscChar_mem_polytorus θ')).neg

private lemma isLocalLpDerivAt_sliceRefl_diff_mp {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) (θ₀ : Fin m → AddCircle (1 : ℝ)) {η : ℂ} (hη : ‖η‖ = 1)
    (hz : eval (Fin.snoc (polydiscChar θ₀) η) p = 0) {q : ℝ} (hq : 1 ≤ q)
    (hloc : IsLocalLpDerivAt (ratInner p c 0) (Fin.snoc (polydiscChar θ₀) η) q) :
    ∃ U₀ : Set (Fin m → AddCircle (1 : ℝ)), IsOpen U₀ ∧ θ₀ ∈ U₀ ∧
      ∀ U : Set (Fin m → AddCircle (1 : ℝ)), IsOpen U → θ₀ ∈ U → U ⊆ U₀ →
        ∫⁻ θ' in U, ENNReal.ofReal (sliceReflDiff p θ') ^ (1 - q)
          ∂(polydiscTorusMeasure m) < ⊤ := by
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  obtain ⟨c₁, _, hc₁, _, hbd⟩ := exists_bounds_norm_sq_sliceRefl₁ hp
  let F : (Fin (m + 1) → AddCircle (1 : ℝ)) → ℝ≥0∞ := fun θ ↦
    ‖TauCeti.partialDeriv (Fin.last m) (ratInner p c 0) (polydiscChar θ)‖ₑ ^ q
  have hF_meas : AEMeasurable F (polydiscTorusMeasure (m + 1)) :=
    (aestronglyMeasurable_partialDeriv_last_ratInner hp.ne_zero c).eNorm.pow_const q
  rw [isLocalLpDerivAt_iff_lintegral_lt_top hp.2.1 c _ hq] at hloc
  obtain ⟨W, hW_open, hζW, hW_lt⟩ := hloc
  obtain ⟨φ₀, hφ₀⟩ := exists_circleChar_eq hη
  let Φ : (Fin m → AddCircle (1 : ℝ)) × AddCircle (1 : ℝ) → Fin (m + 1) → AddCircle (1 : ℝ) :=
    fun x ↦ Fin.snoc x.1 x.2
  have hΦ_cont : Continuous Φ := continuous_pi fun i ↦ by
    cases i using Fin.lastCases with
    | last => simpa [Φ] using continuous_snd
    | cast j => simpa [Φ, Function.comp_def] using (continuous_apply j).comp continuous_fst
  have hmem_pre : (θ₀, φ₀) ∈ Φ ⁻¹' (polydiscChar ⁻¹' W) := by
    change polydiscChar (Fin.snoc θ₀ φ₀) ∈ W; simpa [polydiscChar_snoc, hφ₀] using hζW
  obtain ⟨U₁, V₁, hU₁_open, hV₁_open, hθ₀U₁, hφ₀V₁, hbox_sub⟩ := isOpen_prod_iff.mp
    ((hW_open.preimage (continuous_polydiscChar (m + 1))).preimage hΦ_cont) θ₀ φ₀ hmem_pre
  obtain ⟨δ, hδ_pos, hδ_low⟩ := exists_pos_nhds_lintegral_poissonKernel_rpow_ge φ₀
    (hV₁_open.mem_nhds hφ₀V₁) hq
  have hzp0 : sliceZeroPole p (polydiscChar θ₀) = PolydiscHardyCore.circleChar φ₀ :=
    hφ₀ ▸ sliceZeroPole_eq_of_eval_snoc_eq_zero hp (polydiscChar_mem_polytorus θ₀) hη hz
  let U₂ : Set (Fin m → AddCircle (1 : ℝ)) :=
    {θ' | sliceZeroPole p (polydiscChar θ') ∈ Metric.ball (PolydiscHardyCore.circleChar φ₀) δ}
  have hθ₀U₂ : θ₀ ∈ U₂ := by dsimp [U₂]; rw [hzp0]; exact mem_ball_self hδ_pos
  refine ⟨U₁ ∩ U₂, hU₁_open.inter (isOpen_ball.preimage (continuous_sliceZeroPole_polydiscChar hp)),
    ⟨hθ₀U₁, hθ₀U₂⟩, fun U hU_open _ hU_sub ↦ ?_⟩
  let C_low : ℝ := ((4 : ℝ) ^ (-q) / (2 * Real.pi)) * c₁ ^ (q - 1)
  have hC_low_pos : 0 < C_low := mul_pos
    (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by positivity)) (Real.rpow_pos_of_pos hc₁ _)
  have hpt_U : ∀ᵐ θ' ∂((polydiscTorusMeasure m).restrict U),
      ENNReal.ofReal C_low * ENNReal.ofReal (sliceReflDiff p θ') ^ (1 - q) ≤
        ∫⁻ φ in V₁, F (Fin.snoc θ' φ) ∂PolydiscHardyCore.unitCircleMeasure := by
    filter_upwards [ae_restrict_mem hU_open.measurableSet,
      ae_restrict_of_ae (ae_sliceDet_ne_zero hp hc_ne)] with θ' hθ'U hdet
    have h_inner := hδ_low (sliceZeroPole p (polydiscChar θ'))
      (norm_sliceZeroPole_lt_one hp (polydiscChar_mem_polytorus θ') hdet) (hU_sub hθ'U).2
    simp_rw [F, partialDeriv_last_ratInner_enorm_rpow hp hc hdet q]
    rw [ENNReal.ofReal_rpow_of_pos (sliceReflDiff_pos_of_sliceDet_ne_zero hp hc hdet),
      ← ENNReal.ofReal_mul hC_low_pos.le]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h_inner
    calc C_low * sliceReflDiff p θ' ^ (1 - q)
        = ((4 : ℝ) ^ (-q) / (2 * Real.pi)) * (c₁ ^ (q - 1) * sliceReflDiff p θ' ^ (1 - q)) := by
          dsimp [C_low]; ring
      _ ≤ ((4 : ℝ) ^ (-q) / (2 * Real.pi)) *
            (1 - ‖sliceZeroPole p (polydiscChar θ')‖ ^ 2) ^ (1 - q) :=
          mul_le_mul_of_nonneg_left
            (one_sub_norm_sq_sliceZeroPole_rpow_bounds hp hc₁ hbd hc hq hdet).1 (by positivity)
  have hchain : ENNReal.ofReal C_low *
      ∫⁻ θ' in U, ENNReal.ofReal (sliceReflDiff p θ') ^ (1 - q) ∂(polydiscTorusMeasure m) < ⊤ :=
    calc ENNReal.ofReal C_low *
          ∫⁻ θ' in U, ENNReal.ofReal (sliceReflDiff p θ') ^ (1 - q) ∂(polydiscTorusMeasure m)
        = ∫⁻ θ' in U, ENNReal.ofReal C_low * ENNReal.ofReal (sliceReflDiff p θ') ^ (1 - q)
            ∂(polydiscTorusMeasure m) := (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ θ' in U, (∫⁻ φ in V₁, F (Fin.snoc θ' φ) ∂PolydiscHardyCore.unitCircleMeasure)
            ∂(polydiscTorusMeasure m) := lintegral_mono_ae hpt_U
      _ = ∫⁻ θ in {θ : Fin (m + 1) → AddCircle (1 : ℝ) |
              Fin.init θ ∈ U ∧ θ (Fin.last m) ∈ V₁}, F θ ∂(polydiscTorusMeasure (m + 1)) :=
          (polydiscTorusMeasure_setLIntegral_box U hU_open.measurableSet V₁ hV₁_open.measurableSet
            F hF_meas).symm
      _ ≤ ∫⁻ θ in polydiscChar ⁻¹' W, F θ ∂(polydiscTorusMeasure (m + 1)) :=
          lintegral_mono_set fun θ ⟨hi, hl⟩ ↦ by
            have hmem := hbox_sub (a := (Fin.init θ, θ (Fin.last m))) ⟨(hU_sub hi).1, hl⟩
            dsimp [Φ] at hmem; rwa [Set.mem_preimage, Fin.snoc_init_self] at hmem
      _ < ⊤ := hW_lt
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_low_pos).ne'] at hchain
  exact lt_irrefl _ hchain

private lemma isLocalLpDerivAt_sliceRefl_diff_mpr {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) (θ₀ : Fin m → AddCircle (1 : ℝ)) (η : ℂ) {q : ℝ} (hq : 1 ≤ q)
    (hU : ∃ U₀ : Set (Fin m → AddCircle (1 : ℝ)), IsOpen U₀ ∧ θ₀ ∈ U₀ ∧
      ∀ U : Set (Fin m → AddCircle (1 : ℝ)), IsOpen U → θ₀ ∈ U → U ⊆ U₀ →
        ∫⁻ θ' in U, ENNReal.ofReal (sliceReflDiff p θ') ^ (1 - q)
          ∂(polydiscTorusMeasure m) < ⊤) :
    IsLocalLpDerivAt (ratInner p c 0) (Fin.snoc (polydiscChar θ₀) η) q := by
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hbd⟩ := exists_bounds_norm_sq_sliceRefl₁ hp
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  let F : (Fin (m + 1) → AddCircle (1 : ℝ)) → ℝ≥0∞ := fun θ ↦
    ‖TauCeti.partialDeriv (Fin.last m) (ratInner p c 0) (polydiscChar θ)‖ₑ ^ q
  obtain ⟨U₀, hU₀_open, hθ₀U₀, hU₀_int⟩ := hU
  obtain ⟨W₀, hW₀_open, hW₀_pre⟩ := exists_open_preimage_polydiscChar_eq hU₀_open
  let W : Set (Fin (m + 1) → ℂ) := Fin.init ⁻¹' W₀
  let ζ₀ : Fin (m + 1) → ℂ := Fin.snoc (polydiscChar θ₀) η
  have hζW : ζ₀ ∈ W := by
    change Fin.init ζ₀ ∈ W₀
    rw [show Fin.init ζ₀ = polydiscChar θ₀ from Fin.init_snoc _ _, ← Set.mem_preimage, hW₀_pre]
    exact hθ₀U₀
  have hW_pre : polydiscChar ⁻¹' W =
      {θ : Fin (m + 1) → AddCircle (1 : ℝ) | Fin.init θ ∈ U₀ ∧ θ (Fin.last m) ∈ Set.univ} := by
    ext θ; simp only [Set.mem_preimage, W, Set.mem_ofPred_eq, Set.mem_univ, and_true]
    have hinit : Fin.init (polydiscChar θ) = polydiscChar (Fin.init θ) := by
      ext i; simp [Fin.init_def]
    rw [hinit, ← Set.mem_preimage, hW₀_pre]
  rw [isLocalLpDerivAt_iff_lintegral_lt_top hp.2.1 c _ hq]
  refine ⟨W, hW₀_open.preimage (continuous_pi fun i ↦ continuous_apply i.castSucc), hζW, ?_⟩
  rw [hW_pre, polydiscTorusMeasure_setLIntegral_box U₀ hU₀_open.measurableSet Set.univ
    MeasurableSet.univ F
    ((aestronglyMeasurable_partialDeriv_last_ratInner hp.ne_zero c).eNorm.pow_const q)]
  let C_up : ℝ := (4 : ℝ) ^ (q - 1) * c₂ ^ (q - 1)
  have hpt_U₀ : ∀ᵐ θ' ∂((polydiscTorusMeasure m).restrict U₀),
      (∫⁻ φ in Set.univ, F (Fin.snoc θ' φ) ∂PolydiscHardyCore.unitCircleMeasure) ≤
        ENNReal.ofReal C_up * ENNReal.ofReal (sliceReflDiff p θ') ^ (1 - q) := by
    filter_upwards [ae_restrict_of_ae (ae_sliceDet_ne_zero hp hc_ne)] with θ' hdet
    rw [Measure.restrict_univ]
    simp_rw [F, partialDeriv_last_ratInner_enorm_rpow hp hc hdet q]
    rw [ENNReal.ofReal_rpow_of_pos (sliceReflDiff_pos_of_sliceDet_ne_zero hp hc hdet),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg hc₂.le _))]
    refine (lintegral_poissonKernel_rpow_le
      (norm_sliceZeroPole_lt_one hp (polydiscChar_mem_polytorus θ') hdet) hq).trans
      (ENNReal.ofReal_le_ofReal ?_)
    calc (4 : ℝ) ^ (q - 1) * (1 - ‖sliceZeroPole p (polydiscChar θ')‖ ^ 2) ^ (1 - q)
        ≤ (4 : ℝ) ^ (q - 1) * (c₂ ^ (q - 1) * sliceReflDiff p θ' ^ (1 - q)) :=
          mul_le_mul_of_nonneg_left
            (one_sub_norm_sq_sliceZeroPole_rpow_bounds hp hc₁ hbd hc hq hdet).2
            (Real.rpow_nonneg (by norm_num) _)
      _ = C_up * sliceReflDiff p θ' ^ (1 - q) := by dsimp [C_up]; ring
  calc ∫⁻ θ' in U₀, (∫⁻ φ in Set.univ, F (Fin.snoc θ' φ) ∂PolydiscHardyCore.unitCircleMeasure)
          ∂(polydiscTorusMeasure m)
      ≤ ∫⁻ θ' in U₀, ENNReal.ofReal C_up * ENNReal.ofReal (sliceReflDiff p θ') ^ (1 - q)
          ∂(polydiscTorusMeasure m) := lintegral_mono_ae hpt_U₀
    _ = ENNReal.ofReal C_up *
          ∫⁻ θ' in U₀, ENNReal.ofReal (sliceReflDiff p θ') ^ (1 - q) ∂(polydiscTorusMeasure m) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hU₀_int U₀ hU₀_open hθ₀U₀ subset_rfl)

/-- **Reflection-difference local integrability criterion**: for a finite-singularity polydegree
`(n, 1)` polynomial `p`, `‖c‖ = 1`, a boundary zero `Fin.snoc (polydiscChar θ₀) η` of `p`
(`‖η‖ = 1`), and `1 ≤ q`, `IsLocalLpDerivAt (ratInner p c 0) (Fin.snoc (polydiscChar θ₀) η) q`
holds if and only if `(‖eval (polydiscChar θ') (sliceRefl₁ p)‖ ^ 2 -`
`‖eval (polydiscChar θ') (sliceRefl₂ p)‖ ^ 2) ^ (1 - q)` is integrable on every sufficiently small
open neighborhood `U` of `θ₀`. -/
theorem isLocalLpDerivAt_iff_eventually_lintegral_sliceRefl_diff_lt_top {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) (θ₀ : Fin m → AddCircle (1 : ℝ)) {η : ℂ} (hη : ‖η‖ = 1)
    (hz : eval (Fin.snoc (polydiscChar θ₀) η) p = 0) {q : ℝ} (hq : 1 ≤ q) :
    IsLocalLpDerivAt (ratInner p c 0) (Fin.snoc (polydiscChar θ₀) η) q ↔
      ∃ U₀ : Set (Fin m → AddCircle (1 : ℝ)), IsOpen U₀ ∧ θ₀ ∈ U₀ ∧
        ∀ U : Set (Fin m → AddCircle (1 : ℝ)), IsOpen U → θ₀ ∈ U → U ⊆ U₀ →
          ∫⁻ θ' in U,
            ENNReal.ofReal (‖eval (polydiscChar θ') (sliceRefl₁ p)‖ ^ 2 -
              ‖eval (polydiscChar θ') (sliceRefl₂ p)‖ ^ 2) ^ (1 - q)
            ∂(polydiscTorusMeasure m) < ⊤ :=
  ⟨isLocalLpDerivAt_sliceRefl_diff_mp hp hc θ₀ hη hz hq,
    isLocalLpDerivAt_sliceRefl_diff_mpr hp hc θ₀ η hq⟩

/-- Specialization at `(1, ..., 1) ∈ polytorus (Fin (m + 1))` of the reflection-difference local
$L^q$ derivative integrability criterion. -/
theorem isLocalLpDerivAt_one_iff_eventually_lintegral_sliceRefl_diff_lt_top {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) (hz : eval (fun _ : Fin (m + 1) ↦ (1 : ℂ)) p = 0)
    {q : ℝ} (hq : 1 ≤ q) :
    IsLocalLpDerivAt (ratInner p c 0) (fun _ : Fin (m + 1) ↦ (1 : ℂ)) q ↔
      ∃ U₀ : Set (Fin m → AddCircle (1 : ℝ)), IsOpen U₀ ∧ 0 ∈ U₀ ∧
        ∀ U : Set (Fin m → AddCircle (1 : ℝ)), IsOpen U → 0 ∈ U → U ⊆ U₀ →
          ∫⁻ θ' in U,
            ENNReal.ofReal (‖eval (polydiscChar θ') (sliceRefl₁ p)‖ ^ 2 -
              ‖eval (polydiscChar θ') (sliceRefl₂ p)‖ ^ 2) ^ (1 - q)
            ∂(polydiscTorusMeasure m) < ⊤ := by
  have hsnoc1 : Fin.snoc (polydiscChar (0 : Fin m → AddCircle (1 : ℝ))) (1 : ℂ) =
      fun _ : Fin (m + 1) ↦ (1 : ℂ) := by ext i; cases i using Fin.lastCases <;> simp
  simpa only [hsnoc1] using isLocalLpDerivAt_iff_eventually_lintegral_sliceRefl_diff_lt_top
    hp hc 0 norm_one (hsnoc1.symm ▸ hz) hq

/-- Single-neighborhood reflection-difference criterion for local $L^q$ derivative integrability. -/
theorem isLocalLpDerivAt_iff_exists_open_lintegral_sliceRefl_diff_lt_top {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) (θ₀ : Fin m → AddCircle (1 : ℝ)) {η : ℂ} (hη : ‖η‖ = 1)
    (hz : eval (Fin.snoc (polydiscChar θ₀) η) p = 0) {q : ℝ} (hq : 1 ≤ q) :
    IsLocalLpDerivAt (ratInner p c 0) (Fin.snoc (polydiscChar θ₀) η) q ↔
      ∃ U : Set (Fin m → AddCircle (1 : ℝ)), IsOpen U ∧ θ₀ ∈ U ∧
        ∫⁻ θ' in U,
          ENNReal.ofReal (‖eval (polydiscChar θ') (sliceRefl₁ p)‖ ^ 2 -
            ‖eval (polydiscChar θ') (sliceRefl₂ p)‖ ^ 2) ^ (1 - q)
          ∂(polydiscTorusMeasure m) < ⊤ := by
  rw [isLocalLpDerivAt_iff_eventually_lintegral_sliceRefl_diff_lt_top hp hc θ₀ hη hz hq]
  exact ⟨fun ⟨U₀, hU₀, hθ₀, hall⟩ ↦ ⟨U₀, hU₀, hθ₀, hall U₀ hU₀ hθ₀ subset_rfl⟩,
    fun ⟨U₀, hU₀, hθ₀, hlt⟩ ↦ ⟨U₀, hU₀, hθ₀,
      fun U _ _ hs ↦ lt_of_le_of_lt (lintegral_mono_set hs) hlt⟩⟩

private lemma norm_sliceDet_polydiscChar_eq_sliceReflDiff {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) (θ' : Fin m → AddCircle (1 : ℝ)) :
    ‖sliceDet p c (polydiscChar θ')‖ = sliceReflDiff p θ' := by
  rw [norm_sliceDet_eq_polytorus_of_isStable hp.2.1 hp.2.2.2.1.le c
    (polydiscChar_mem_polytorus θ'), hc, one_mul]; rfl

/-- **Slice-determinant ball integrability criterion**: for a finite-singularity polydegree
`(n, 1)` polynomial `p`, `‖c‖ = 1`, a boundary zero `Fin.snoc (polydiscChar θ₀) η` of `p`
(`‖η‖ = 1`), and `1 ≤ q`, `IsLocalLpDerivAt (ratInner p c 0) (Fin.snoc (polydiscChar θ₀) η) q`
holds if and only if `‖sliceDet p c (polydiscChar θ')‖ ^ (1 - q)` is integrable on
`Metric.ball θ₀ ε` for all sufficiently small `ε > 0`. -/
theorem isLocalLpDerivAt_iff_eventually_lintegral_ball_sliceDet_lt_top {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) (θ₀ : Fin m → AddCircle (1 : ℝ)) {η : ℂ} (hη : ‖η‖ = 1)
    (hz : eval (Fin.snoc (polydiscChar θ₀) η) p = 0) {q : ℝ} (hq : 1 ≤ q) :
    IsLocalLpDerivAt (ratInner p c 0) (Fin.snoc (polydiscChar θ₀) η) q ↔
      ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        ∫⁻ θ' in Metric.ball θ₀ ε,
          ENNReal.ofReal ‖sliceDet p c (polydiscChar θ')‖ ^ (1 - q)
          ∂(polydiscTorusMeasure m) < ⊤ := by
  simp_rw [norm_sliceDet_polydiscChar_eq_sliceReflDiff hp hc]
  rw [isLocalLpDerivAt_iff_exists_open_lintegral_sliceRefl_diff_lt_top hp hc θ₀ hη hz hq]
  constructor
  · rintro ⟨U, hU_open, hθ₀, hU_lt⟩
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.mp hU_open θ₀ hθ₀
    exact ⟨ε₀, hε₀, fun ε ⟨_, hε⟩ ↦ lt_of_le_of_lt
      (lintegral_mono_set ((Metric.ball_subset_ball hε.le).trans hball)) hU_lt⟩
  · rintro ⟨ε₀, hε₀, hball⟩
    exact ⟨Metric.ball θ₀ (ε₀ / 2), isOpen_ball, mem_ball_self (half_pos hε₀),
      hball (ε₀ / 2) ⟨half_pos hε₀, half_lt_self hε₀⟩⟩

/-- Single-neighborhood slice-determinant criterion for local $L^q$ derivative integrability. -/
theorem isLocalLpDerivAt_iff_exists_open_lintegral_sliceDet_lt_top {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) (θ₀ : Fin m → AddCircle (1 : ℝ)) {η : ℂ} (hη : ‖η‖ = 1)
    (hz : eval (Fin.snoc (polydiscChar θ₀) η) p = 0) {q : ℝ} (hq : 1 ≤ q) :
    IsLocalLpDerivAt (ratInner p c 0) (Fin.snoc (polydiscChar θ₀) η) q ↔
      ∃ U : Set (Fin m → AddCircle (1 : ℝ)), IsOpen U ∧ θ₀ ∈ U ∧
        ∫⁻ θ' in U,
          ENNReal.ofReal ‖sliceDet p c (polydiscChar θ')‖ ^ (1 - q)
          ∂(polydiscTorusMeasure m) < ⊤ := by
  simp_rw [norm_sliceDet_polydiscChar_eq_sliceReflDiff hp hc]
  exact isLocalLpDerivAt_iff_exists_open_lintegral_sliceRefl_diff_lt_top hp hc θ₀ hη hz hq

end IntegrabilityCriteria

/-! ### General $1 + m / 2$ upper bound at singularities -/

section UpperBound

private lemma contDiff_sliceReflDiff_lift {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ)
    (θ₀ : Fin m → AddCircle (1 : ℝ)) :
    ContDiff ℝ 2 (fun h : Fin m → ℝ ↦
      sliceReflDiff p (θ₀ + fun i ↦ (h i : AddCircle (1 : ℝ)))) := by
  let γ : (Fin m → ℝ) → Fin m → ℂ := fun h i ↦
    polydiscChar θ₀ i * Complex.exp ((2 * Real.pi * Complex.I) * (h i : ℂ))
  have hγ_eq (h : Fin m → ℝ) :
      polydiscChar (θ₀ + fun i ↦ (h i : AddCircle (1 : ℝ))) = γ h := by
    ext i; simp only [polydiscChar_apply, Pi.add_apply, PolydiscHardyCore.circleChar_add,
      PolydiscHardyCore.circleChar_coe_real, γ]
  have hγ_diff : ContDiff ℝ ⊤ γ := contDiff_pi.mpr fun i ↦
    (contDiff_const (c := polydiscChar θ₀ i)).mul ((Complex.contDiff_exp (𝕜 := ℝ)).comp
      ((contDiff_const (c := (2 * Real.pi * Complex.I : ℂ))).mul
        (Complex.ofRealCLM.contDiff.comp (contDiff_pi.mp contDiff_id i))))
  have hsq_diff (Q : MvPolynomial (Fin m) ℂ) :
      ContDiff ℝ ⊤ (fun h : Fin m → ℝ ↦ ‖eval (γ h) Q‖ ^ 2) := by
    have hev := ((differentiable_eval Q).contDiff_of_finiteDimensional).restrict_scalars ℝ
      |>.comp hγ_diff
    have heq : (fun h : Fin m → ℝ ↦ ‖eval (γ h) Q‖ ^ 2) =
        fun h ↦ (Complex.reCLM (eval (γ h) Q)) ^ 2 + (Complex.imCLM (eval (γ h) Q)) ^ 2 := by
      ext h; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]; rfl
    rw [heq]; exact ((Complex.reCLM.contDiff.comp hev).pow 2).add
      ((Complex.imCLM.contDiff.comp hev).pow 2)
  have hfun : (fun h : Fin m → ℝ ↦ sliceReflDiff p (θ₀ + fun i ↦ (h i : AddCircle (1 : ℝ)))) =
      fun h ↦ ‖eval (γ h) (sliceRefl₁ p)‖ ^ 2 - ‖eval (γ h) (sliceRefl₂ p)‖ ^ 2 := by
    ext h; simp only [sliceReflDiff, hγ_eq]
  rw [hfun]; exact ((hsq_diff (sliceRefl₁ p)).sub (hsq_diff (sliceRefl₂ p))).of_le (by simp)

private lemma exists_pos_sq_bound_of_contDiff_two_min {m : ℕ} {G : (Fin m → ℝ) → ℝ}
    (hG_diff : ContDiff ℝ 2 G) (hG0 : G 0 = 0) (hG_nonneg : ∀ h, 0 ≤ G h) :
    ∃ M : ℝ, 0 < M ∧ ∀ h ∈ Metric.closedBall (0 : Fin m → ℝ) 1, G h ≤ M * ‖h‖ ^ 2 := by
  have hf0 : fderiv ℝ G 0 = 0 := IsLocalMin.fderiv_eq_zero
    (Filter.Eventually.of_forall fun h ↦ by change G 0 ≤ G h; rw [hG0]; exact hG_nonneg h)
  have hG_diff1 : Differentiable ℝ G := hG_diff.differentiable (by norm_num)
  have hf_diff1 : ContDiff ℝ 1 (fderiv ℝ G) := hG_diff.fderiv_right (by norm_num)
  have hf_diff : Differentiable ℝ (fderiv ℝ G) := hf_diff1.differentiable one_ne_zero
  have hf2_cont : Continuous (fderiv ℝ (fderiv ℝ G)) :=
    (hf_diff1.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : Fin m → ℝ) 1).exists_isMaxOn
    ⟨0, mem_closedBall_self zero_le_one⟩ hf2_cont.norm.continuousOn
  let M : ℝ := max ‖fderiv ℝ (fderiv ℝ G) x₀‖ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf_le (x : Fin m → ℝ) (hx : x ∈ Metric.closedBall 0 1) : ‖fderiv ℝ G x‖ ≤ M * ‖x‖ := by
    have hmvt := (convex_closedBall (0 : Fin m → ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
      (C := M) (fun y _ ↦ hf_diff y)
      (fun y hy ↦ (hx₀ hy).trans (le_max_left _ 1)) (mem_closedBall_self zero_le_one) hx
    simpa [hf0, sub_zero] using hmvt
  refine ⟨M, hM_pos, fun h hh ↦ ?_⟩
  have hmvt2 := (convex_closedBall (0 : Fin m → ℝ) ‖h‖).norm_image_sub_le_of_norm_fderiv_le
    (C := M * ‖h‖) (fun y _ ↦ hG_diff1 y)
    (fun y hy ↦ (hf_le y (Metric.closedBall_subset_closedBall (mem_closedBall_zero_iff.mp hh)
      hy)).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) hM_pos.le))
    (mem_closedBall_self (norm_nonneg h)) (mem_closedBall_zero_iff.mpr le_rfl)
  rw [hG0, sub_zero, sub_zero, Real.norm_of_nonneg (hG_nonneg h)] at hmvt2
  linarith [hmvt2, (by ring : (M * ‖h‖) * ‖h‖ = M * ‖h‖ ^ 2)]

private lemma polydiscTorusMeasure_ball_ge_box_real {m : ℕ}
    (θ₀ : Fin m → AddCircle (1 : ℝ)) {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (f : (Fin m → AddCircle (1 : ℝ)) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ h in Set.univ.pi (fun _ : Fin m ↦ Set.Ioo (-ε) ε),
        f (θ₀ + fun i ↦ (h i : AddCircle (1 : ℝ))) ∂(volume : Measure (Fin m → ℝ)) ≤
      ∫⁻ θ' in Metric.ball θ₀ ε, f θ' ∂(polydiscTorusMeasure m) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hvol_circle : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have htorus_eq : polydiscTorusMeasure m =
      Measure.pi (fun _ : Fin m ↦ (volume : Measure (AddCircle (1 : ℝ)))) := by
    rw [polydiscTorusMeasure_def]; congr 1; funext _; exact hvol_circle.symm
  have hmp_trans : MeasurePreserving (fun θ' : Fin m → AddCircle (1 : ℝ) ↦ θ₀ + θ')
      (polydiscTorusMeasure m) (polydiscTorusMeasure m) := by
    rw [htorus_eq]
    exact measurePreserving_pi _ _ fun i ↦ MeasureTheory.measurePreserving_add_left _ (θ₀ i)
  let I_box : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Set.Ioc (-1 / 2 : ℝ) (1 / 2)
  let T : (Fin m → ℝ) → (Fin m → AddCircle (1 : ℝ)) := fun h i ↦ (h i : AddCircle (1 : ℝ))
  have hmp_mk1 : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
      (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))) (volume : Measure (AddCircle (1 : ℝ))) := by
    have hm := AddCircle.measurePreserving_mk (1 : ℝ) (-1 / 2)
    rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hm
  have hmp_mk : MeasurePreserving T
      ((volume : Measure (Fin m → ℝ)).restrict I_box) (polydiscTorusMeasure m) := by
    rw [htorus_eq]
    have hpi_res : ((volume : Measure (Fin m → ℝ)).restrict I_box) =
        Measure.pi (fun _ : Fin m ↦
          (volume : Measure ℝ).restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))) := by
      change (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)).restrict I_box = _
      rw [Measure.restrict_pi_pi]
    rw [hpi_res]; exact measurePreserving_pi _ _ fun _ ↦ hmp_mk1
  have hpre_trans : (fun θ' : Fin m → AddCircle (1 : ℝ) ↦ θ₀ + θ') ⁻¹' Metric.ball θ₀ ε =
      Metric.ball (0 : Fin m → AddCircle (1 : ℝ)) ε := by
    ext θ'; simp [Metric.mem_ball, dist_eq_norm]
  have htrans_eq :
      ∫⁻ θ' in Metric.ball (0 : Fin m → AddCircle (1 : ℝ)) ε, f (θ₀ + θ')
          ∂(polydiscTorusMeasure m) =
        ∫⁻ θ' in Metric.ball θ₀ ε, f θ' ∂(polydiscTorusMeasure m) := by
    have hcomp := hmp_trans.setLIntegral_comp_preimage (s := Metric.ball θ₀ ε) measurableSet_ball hf
    rwa [hpre_trans] at hcomp
  have hf_shift : Measurable (fun θ' : Fin m → AddCircle (1 : ℝ) ↦ f (θ₀ + θ')) :=
    hf.comp (continuous_const.add continuous_id).measurable
  rw [← htrans_eq, ← hmp_mk.setLIntegral_comp_preimage (s := Metric.ball 0 ε)
    measurableSet_ball hf_shift]
  have hT_cont : Continuous T :=
    continuous_pi fun i ↦ (AddCircle.continuous_mk' 1).comp (continuous_apply i)
  rw [Measure.restrict_restrict (measurableSet_ball.preimage hT_cont.measurable), Set.inter_comm]
  refine lintegral_mono_set fun h hh ↦ ?_
  have hh_coord (i : Fin m) : -ε < h i ∧ h i < ε := hh i (Set.mem_univ i)
  refine ⟨fun i _ ↦ ⟨by linarith [(hh_coord i).1], by linarith [(hh_coord i).2]⟩, ?_⟩
  rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε0]
  intro i
  change ‖(h i : AddCircle (1 : ℝ))‖ < ε
  rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
    (by rw [abs_one]; linarith [abs_lt.mpr (hh_coord i)])]
  exact abs_lt.mpr (hh_coord i)

private lemma lintegral_box_sq_rpow_eq_top {m : ℕ} (hm : 0 < m)
    {M ε q : ℝ} (hM : 0 < M) (hε : 0 < ε) (hq : 1 + (m : ℝ) / 2 ≤ q)
    {G : (Fin m → ℝ) → ℝ}
    (hG_bound : ∀ h ∈ Set.univ.pi (fun _ : Fin m ↦ Set.Ioo (-ε) ε), G h ≤ M * ‖h‖ ^ 2) :
    ∫⁻ h in Set.univ.pi (fun _ : Fin m ↦ Set.Ioo (-ε) ε),
        ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin m → ℝ)) = ⊤ := by
  let r : ℕ → ℝ := fun k ↦ ε * (1 / 2 : ℝ) ^ k
  let B : ℕ → Set (Fin m → ℝ) := fun k ↦ Set.univ.pi fun _ : Fin m ↦ Set.Ioo (r (k + 1)) (r k)
  have hr_pos (k : ℕ) : 0 < r k := mul_pos hε (pow_pos (by norm_num) k)
  have hB_meas (k : ℕ) : MeasurableSet (B k) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hB_sub : (⋃ k : ℕ, B k) ⊆ Set.univ.pi (fun _ : Fin m ↦ Set.Ioo (-ε) ε) :=
    Set.iUnion_subset fun k _ hk i _ ↦ by
      have hi := hk i (Set.mem_univ i)
      exact ⟨by linarith [hr_pos (k + 1), hi.1], lt_of_lt_of_le hi.2
        (mul_le_of_le_one_right hε.le (pow_le_one₀ (by norm_num) (by norm_num)))⟩
  have hB_disj_lt {k₁ k₂ : ℕ} (hlt : k₁ < k₂) : Disjoint (B k₁) (B k₂) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      have hi1 := h1 ⟨0, hm⟩ (Set.mem_univ _); have hi2 := h2 ⟨0, hm⟩ (Set.mem_univ _)
      have hr_le : r k₂ ≤ r (k₁ + 1) := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hlt)) hε.le
      linarith [hi1.1, hi2.2, hr_le]
  have hB_disj : Pairwise fun k₁ k₂ ↦ Disjoint (B k₁) (B k₂) := fun k₁ k₂ hne ↦
    (lt_or_gt_of_ne hne).elim hB_disj_lt fun hgt ↦ (hB_disj_lt hgt).symm
  let c₀ : ℝ := M ^ (1 - q) * ε ^ (2 * (1 - q)) * (ε / 2) ^ m
  have hc₀_pos : 0 < c₀ := mul_pos
    (mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hε _)) (pow_pos (half_pos hε) m)
  have hterm (k : ℕ) : ENNReal.ofReal c₀ ≤
      ∫⁻ h in B k, ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin m → ℝ)) := by
    have hpt (h : Fin m → ℝ) (hhB : h ∈ B k) :
        ENNReal.ofReal (M * r k ^ 2) ^ (1 - q) ≤ ENNReal.ofReal (G h) ^ (1 - q) := by
      have hnorm_le : ‖h‖ ≤ r k := (pi_norm_le_iff_of_nonneg (hr_pos k).le).mpr fun i ↦ by
        have hi := hhB i (Set.mem_univ i)
        rw [Real.norm_of_nonneg (lt_trans (hr_pos (k + 1)) hi.1).le]; exact hi.2.le
      have hG_le : G h ≤ M * r k ^ 2 :=
        (hG_bound h (hB_sub (Set.mem_iUnion.mpr ⟨k, hhB⟩))).trans <|
          mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (hr_pos k).le).mpr hnorm_le) hM.le
      have hm2 : (0 : ℝ) ≤ (m : ℝ) / 2 := by positivity
      rw [show (1 - q : ℝ) = -(q - 1) by ring, ENNReal.rpow_neg, ENNReal.rpow_neg,
        ENNReal.inv_le_inv]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hG_le) (by linarith)
    have hvol_B : (volume : Measure (Fin m → ℝ)) (B k) =
        ENNReal.ofReal ((ε / 2) * (1 / 2 : ℝ) ^ k) ^ m := by
      change Measure.pi (fun _ : Fin m ↦ (volume : Measure ℝ)) (B k) = _
      rw [Measure.pi_pi, Finset.prod_congr rfl (g := fun _ ↦
          ENNReal.ofReal ((ε / 2) * (1 / 2 : ℝ) ^ k)) fun _ _ ↦ by
        rw [Real.volume_Ioo]; congr 1; dsimp [r]; ring, Finset.prod_const, Finset.card_fin]
    have hset_ge : ENNReal.ofReal (M * r k ^ 2) ^ (1 - q) *
        (volume : Measure (Fin m → ℝ)) (B k) ≤
        ∫⁻ h in B k, ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin m → ℝ)) := by
      rw [← setLIntegral_const (B k)]
      exact setLIntegral_mono_ae' (hB_meas k) (Eventually.of_forall hpt)
    refine le_trans ?_ hset_ge
    rw [hvol_B, ENNReal.ofReal_rpow_of_pos (mul_pos hM (sq_pos_of_pos (hr_pos k))),
      ← ENNReal.ofReal_pow (mul_pos (half_pos hε) (pow_pos (by norm_num) k)).le m,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_pos hM (sq_pos_of_pos (hr_pos k))).le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk_pow_pos : 0 < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
    have hfactor_ge : 1 ≤ ((1 / 2 : ℝ) ^ k) ^ (2 * (1 - q) + (m : ℝ)) := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hk_pow_pos
        (pow_le_one₀ (by norm_num) (by norm_num)) (show 2 * (1 - q) + (m : ℝ) ≤ 0 by linarith)
    have hprod_eq : (M * r k ^ 2) ^ (1 - q) * ((ε / 2) * (1 / 2 : ℝ) ^ k) ^ m =
        c₀ * ((1 / 2 : ℝ) ^ k) ^ (2 * (1 - q) + (m : ℝ)) := by
      have hr2 : (r k ^ 2) ^ (1 - q) = ε ^ (2 * (1 - q)) * ((1 / 2 : ℝ) ^ k) ^ (2 * (1 - q)) := by
        rw [← Real.rpow_natCast (r k) 2, ← Real.rpow_mul (hr_pos k).le]
        dsimp [r]; rw [Real.mul_rpow hε.le (pow_nonneg (by norm_num) k)]
      rw [Real.mul_rpow hM.le (sq_nonneg _), hr2, mul_pow,
        ← Real.rpow_natCast ((1 / 2 : ℝ) ^ k) m, Real.rpow_add hk_pow_pos]
      dsimp [c₀]; ring
    rw [hprod_eq]; exact le_mul_of_one_le_right hc₀_pos.le hfactor_ge
  refine eq_top_iff.mpr ?_
  calc ⊤ = ∑' _ : ℕ, ENNReal.ofReal c₀ :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr hc₀_pos).ne').symm
    _ ≤ ∑' k : ℕ, ∫⁻ h in B k, ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin m → ℝ)) :=
        tsum_le_tsum hterm
    _ = ∫⁻ h in ⋃ k : ℕ, B k, ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin m → ℝ)) :=
        (lintegral_iUnion hB_meas hB_disj _).symm
    _ ≤ ∫⁻ h in Set.univ.pi (fun _ : Fin m ↦ Set.Ioo (-ε) ε),
          ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin m → ℝ)) :=
        lintegral_mono_set hB_sub

/-- **Critical exponent upper bound at any singularity**: for a finite-singularity polydegree
`(n, 1)` polynomial `p`, `‖c‖ = 1`, and any boundary zero `Fin.snoc (polydiscChar θ₀) η` of `p`
(`‖η‖ = 1`), local $L^q$ derivative integrability fails for every `q ≥ 1 + (m : ℝ) / 2`. -/
theorem not_isLocalLpDerivAt_of_singularity {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} (hc : ‖c‖ = 1)
    (θ₀ : Fin m → AddCircle (1 : ℝ)) {η : ℂ} (hη : ‖η‖ = 1)
    (hz : eval (Fin.snoc (polydiscChar θ₀) η) p = 0)
    {q : ℝ} (hq : 1 + (m : ℝ) / 2 ≤ q) :
    ¬ IsLocalLpDerivAt (ratInner p c 0) (Fin.snoc (polydiscChar θ₀) η) q := by
  intro hloc
  have hm2 : (0 : ℝ) ≤ (m : ℝ) / 2 := by positivity
  have hq1 : 1 ≤ q := by linarith
  rw [isLocalLpDerivAt_iff_eventually_lintegral_ball_sliceDet_lt_top hp hc θ₀ hη hz hq1] at hloc
  obtain ⟨ε₀, hε₀, hball⟩ := hloc
  let ε : ℝ := min (ε₀ / 2) (1 / 4)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (by norm_num)
  have hball_lt := hball ε ⟨hε_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀)⟩
  simp_rw [norm_sliceDet_polydiscChar_eq_sliceReflDiff hp hc] at hball_lt
  let G : (Fin m → ℝ) → ℝ := fun h ↦ sliceReflDiff p (θ₀ + fun i ↦ (h i : AddCircle (1 : ℝ)))
  have hG0 : G 0 = 0 := by
    simp only [G, Pi.zero_apply, AddCircle.coe_zero]
    rw [show (θ₀ + fun _ : Fin m ↦ (0 : AddCircle (1 : ℝ))) = θ₀ from by ext i; simp,
      ← norm_sliceDet_polydiscChar_eq_sliceReflDiff hp hc]
    have hsing : IsPolydiscBoundarySingularity (ratInner p c 0)
        (Fin.snoc (polydiscChar θ₀) η) := by
      rw [← mem_polydiscSingularitySet_iff, hp.singularitySet_eq hc]
      exact ⟨mem_polytorus_iff.mpr fun i ↦ by cases i using Fin.lastCases <;> simp [hη], hz⟩
    rw [(sliceDet_eq_zero_iff_exists_singularity hp hc (polydiscChar_mem_polytorus θ₀)).mpr
      ⟨η, hη, hsing⟩, norm_zero]
  obtain ⟨M, hM_pos, hM_bd⟩ := exists_pos_sq_bound_of_contDiff_two_min
    (contDiff_sliceReflDiff_lift p θ₀) hG0 (fun _ ↦ sliceReflDiff_nonneg hp _)
  have hG_bd_box : ∀ h ∈ Set.univ.pi (fun _ : Fin m ↦ Set.Ioo (-ε) ε), G h ≤ M * ‖h‖ ^ 2 :=
    fun h hh ↦ hM_bd h (mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr
      fun i ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_lt.mpr (hh i (Set.mem_univ i))).le.trans
          (by linarith [min_le_right (ε₀ / 2) (1 / 4)])))
  have htop := lintegral_box_sq_rpow_eq_top hp.pos_dim hM_pos hε_pos hq hG_bd_box
  have hle := polydiscTorusMeasure_ball_ge_box_real θ₀ hε_pos
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num)) _
    ((ENNReal.continuous_ofReal.comp (continuous_sliceReflDiff p)).measurable.pow_const (1 - q))
  change ∫⁻ h in Set.univ.pi (fun _ : Fin m ↦ Set.Ioo (-ε) ε),
      ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin m → ℝ)) ≤ _ at hle
  rw [htop] at hle; exact not_lt_of_ge hle hball_lt

/-- **Upper bound on the local integrability index at any singularity**: at any boundary zero
`Fin.snoc (polydiscChar θ₀) η` of `p` (`‖η‖ = 1`), the local $z_d$-derivative integrability
index is at most `((1 + (m : ℝ) / 2 : ℝ) : EReal)`. -/
theorem localDerivIntegrabilityIndex_le_of_singularity {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) (θ₀ : Fin m → AddCircle (1 : ℝ)) {η : ℂ} (hη : ‖η‖ = 1)
    (hz : eval (Fin.snoc (polydiscChar θ₀) η) p = 0) :
    localDerivIntegrabilityIndex (ratInner p c 0) (Fin.snoc (polydiscChar θ₀) η) ≤
      ((1 + (m : ℝ) / 2 : ℝ) : EReal) := by
  refine sSup_le ?_; rintro y ⟨q, ⟨_, hq_loc⟩, rfl⟩; rw [EReal.coe_le_coe_iff]
  by_contra hlt; push Not at hlt
  exact not_isLocalLpDerivAt_of_singularity hp hc θ₀ hη hz hlt.le hq_loc

/-- Coordinate-free upper bound: at every boundary singularity `ζ ∈ polydiscSingularitySet`,
the local $z_d$-derivative integrability index is at most `((1 + (m : ℝ) / 2 : ℝ) : EReal)`. -/
theorem localDerivIntegrabilityIndex_le_of_mem_singularitySet {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) {ζ : Fin (m + 1) → ℂ}
    (hζ : ζ ∈ polydiscSingularitySet (ratInner p c 0)) :
    localDerivIntegrabilityIndex (ratInner p c 0) ζ ≤
      ((1 + (m : ℝ) / 2 : ℝ) : EReal) := by
  rw [hp.singularitySet_eq hc] at hζ
  obtain ⟨θ₀, hθ₀⟩ := exists_polydiscChar_eq (mem_polytorus_iff.mpr fun i ↦
    mem_polytorus_iff.mp hζ.1 i.castSucc)
  have hζ_eq : Fin.snoc (polydiscChar θ₀) (ζ (Fin.last m)) = ζ := by
    rw [hθ₀]; ext i; cases i using Fin.lastCases <;> simp
  rw [← hζ_eq]
  exact localDerivIntegrabilityIndex_le_of_singularity hp hc θ₀
    (mem_polytorus_iff.mp hζ.1 (Fin.last m)) (by simpa [hζ_eq] using hζ.2)

/-- **Upper bound on the global integrability index**: for a finite-singularity polydegree
`(n, 1)` polynomial `p` and `‖c‖ = 1`, `globalDerivIntegrabilityIndex (ratInner p c 0)` is
at most `((1 + (m : ℝ) / 2 : ℝ) : EReal)` (and in particular finite). -/
theorem globalDerivIntegrabilityIndex_le {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} (hc : ‖c‖ = 1) :
    globalDerivIntegrabilityIndex (ratInner p c 0) ≤
      ((1 + (m : ℝ) / 2 : ℝ) : EReal) := by
  rw [globalDerivIntegrabilityIndex_eq_sInf hp hc]
  obtain ⟨ζ, hζ⟩ := hp.2.2.2.2.1
  have hζc : ζ ∈ polydiscSingularitySet (ratInner p c 0) := by
    rw [hp.singularitySet_eq hc]; rwa [hp.singularitySet_eq norm_one] at hζ
  exact (sInf_le (⟨ζ, hζc, rfl⟩ : localDerivIntegrabilityIndex (ratInner p c 0) ζ ∈
    localDerivIntegrabilityIndex (ratInner p c 0) ''
      polydiscSingularitySet (ratInner p c 0))).trans
    (localDerivIntegrabilityIndex_le_of_mem_singularitySet hp hc hζc)

/-- Intended-domain witness: at `(1, 1) ∈ polytorus (Fin 2)`, the canonical bidisc rational inner
function `ratInner bidiscExampleDenom 1 0` has local $z_1$-derivative integrability index in
`[1, 3 / 2]`. -/
theorem localDerivIntegrabilityIndex_bidiscExample_mem_Icc :
    (1 : EReal) ≤ localDerivIntegrabilityIndex (ratInner bidiscExampleDenom 1 0)
        (fun _ : Fin 2 ↦ (1 : ℂ)) ∧
      localDerivIntegrabilityIndex (ratInner bidiscExampleDenom 1 0)
        (fun _ : Fin 2 ↦ (1 : ℂ)) ≤ ((3 / 2 : ℝ) : EReal) := by
  have hp := isFiniteSingularityPoly_bidiscExampleDenom
  have hsing : (fun _ : Fin 2 ↦ (1 : ℂ)) ∈
      polydiscSingularitySet (ratInner bidiscExampleDenom 1 0) := by
    rw [hp.singularitySet_eq norm_one]
    exact ⟨mem_polytorus_iff.mpr fun _ ↦ norm_one, by simp [bidiscExampleDenom_def]; norm_num⟩
  have h32 : ((1 + ((1 : ℕ) : ℝ) / 2 : ℝ) : EReal) = ((3 / 2 : ℝ) : EReal) := by norm_num
  refine ⟨one_le_localDerivIntegrabilityIndex hp norm_one _, ?_⟩
  exact (localDerivIntegrabilityIndex_le_of_mem_singularitySet hp norm_one hsing).trans_eq h32

end UpperBound

end Papers.arxiv_2207_08961
