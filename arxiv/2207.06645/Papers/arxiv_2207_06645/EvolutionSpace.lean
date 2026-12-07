module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Kumar Bhardwaj, Vishvesh Kumar, Shyam
   Swarup Mondal, "Estimates for the nonlinear viscoelastic damped wave equation on compact Lie
   groups", arXiv:2207.06645v3, https://arxiv.org/abs/2207.06645v3, DOI:
   https://doi.org/10.1017/prm.2023.38. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2207_06645.GagliardoNirenberg
public import Papers.arxiv_2207_06645.HomogeneousDecay
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Energy Evolution Space $X(T) = C^1([0, T], H_{\mathcal{L}}^1(G))$ and Power Nonlinearity

This module formalizes the Banach evolution space $X(T) := C^1([0, T], H_{\mathcal{L}}^1(G))$
equipped with the energy norm `\eqref{eq33333}` and the $L^2(G)$ mapping and Lipschitz bounds
for the power nonlinearity $f(u) = |u|^p$ (`\eqref{f}`, `\eqref{f5}`) from Section 5
(`\label{sec6}`) of `arXiv:2207.06645`.

## Main declarations

* `EvolutionC1Space`: the Banach space $X(T) = C^1([0, T], H_{\mathcal{L}}^1(G))$ equipped with
  norm `\eqref{eq33333}` (`NormedAddCommGroup`, `NormedSpace ℝ`, `CompleteSpace`).
* `EvolutionC1Space.mkOfContinuous`: construction of $C^1([0, T], H_{\mathcal{L}}^1(G))$ curves
  from initial data $u_0 \in H_{\mathcal{L}}^1(G)$ and continuous time derivatives via Bochner
  interval integration.
* `exists_wavePropOne_memSpectralSobolev`: bounded smoothing action $E_1(\tau) : L^2(G) \to
  H_{\mathcal{L}}^1(G)$ for $\tau \ge 0$.
* `powerNonlinearity`, `exists_norm_powerNonlinearity_le`,
  `exists_norm_powerNonlinearity_sub_le`: $L^2(G)$-boundedness and local Lipschitz continuity
  (`\eqref{f5}`) of $u \mapsto |u|^p$ on $H_{\mathcal{L}}^1(G)$ for $n \ge 3$ and
  $1 < p \le \frac{n}{n-2}$.

## Source correspondence

* Section 5 (`\label{sec6}`, `\eqref{eq33333}`, `\eqref{f}`, `\eqref{f5}`).
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Interval Manifold

namespace Papers.arxiv_2207_06645

/-! ### 1. Energy Evolution Space $X(T) = C^1([0, T], H_{\mathcal{L}}^1(G))$ (`\eqref{eq33333}`) -/

section EvolutionC1Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
  [LieGroup I ∞ G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x)]

/-- The energy evolution space $X(T) := C^1([0, T], H_{\mathcal{L}}^1(G))$ (`\eqref{eq33333}`),
represented canonically on $\mathbb{R}$ by extension by zero outside $[0, T]$. -/
@[ext]
structure EvolutionC1Space (hbi : IsBiInvariantMetric I G)
    {ι : Type*} (models : ι → TauCeti.IrrepModel ℂ G) (T : ℝ) where
  /-- Time-dependent trajectory $t \mapsto u(t) \in H_{\mathcal{L}}^1(G)$. -/
  val : ℝ → SpectralSobolevH hbi models 1
  /-- Time derivative $t \mapsto \partial_t u(t) \in H_{\mathcal{L}}^1(G)$ on $[0, T]$. -/
  deriv : ℝ → SpectralSobolevH hbi models 1
  /-- Continuity of $t \mapsto u(t)$ on $[0, T]$. -/
  continuous_val : ContinuousOn val (Set.Icc 0 T)
  /-- Continuity of $t \mapsto \partial_t u(t)$ on $[0, T]$. -/
  continuous_deriv : ContinuousOn deriv (Set.Icc 0 T)
  /-- Differentiability of $u$ on $[0, T]$ with derivative `deriv`. -/
  hasDerivWithinAt_val : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt val (deriv t) (Set.Icc 0 T) t
  /-- Canonical zero-extension of `val` outside $[0, T]$. -/
  val_eq_zero_of_notMem : ∀ t ∉ Set.Icc 0 T, val t = 0
  /-- Canonical zero-extension of `deriv` outside $[0, T]$. -/
  deriv_eq_zero_of_notMem : ∀ t ∉ Set.Icc 0 T, deriv t = 0

namespace EvolutionC1Space

variable {hbi : IsBiInvariantMetric I G} {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
  {T : ℝ}

/-- Pointwise energy norm density at time $t$ matching `\eqref{eq33333}`:
$\|u(t)\|_{L^2(G)} + \|(-\mathcal{L})^{1/2} u(t)\|_{L^2(G)} +
\|\partial_t u(t)\|_{L^2(G)} + \|\partial_t (-\mathcal{L})^{1/2} u(t)\|_{L^2(G)}$. -/
noncomputable def energyDensity (h : TauCeti.IsIrrepSkeleton models)
    (u : EvolutionC1Space hbi models T) (t : ℝ) : ℝ :=
  ‖(u.val t).val‖ + ‖SpectralSobolevH.fractionalLaplacianSqrt h (u.val t)‖ +
    ‖(u.deriv t).val‖ + ‖SpectralSobolevH.fractionalLaplacianSqrt h (u.deriv t)‖

lemma energyDensity_eq_norm_add_norm (h : TauCeti.IsIrrepSkeleton models)
    (u : EvolutionC1Space hbi models T) (t : ℝ) :
    energyDensity h u t = ‖u.val t‖ + ‖u.deriv t‖ := by
  dsimp only [energyDensity]
  rw [SpectralSobolevH.norm_fractionalLaplacianSqrt,
    SpectralSobolevH.norm_fractionalLaplacianSqrt,
    SpectralSobolevH.norm_def, SpectralSobolevH.norm_def,
    spectralSobolevNorm_def, spectralSobolevNorm_def]
  ring

lemma continuousOn_energyDensity (h : TauCeti.IsIrrepSkeleton models)
    (u : EvolutionC1Space hbi models T) :
    ContinuousOn (energyDensity h u) (Set.Icc 0 T) := by
  have heq : energyDensity h u = fun t ↦ ‖u.val t‖ + ‖u.deriv t‖ :=
    funext (energyDensity_eq_norm_add_norm h u)
  rw [heq]
  exact u.continuous_val.norm.add u.continuous_deriv.norm

lemma bddAbove_energyDensity_image (h : TauCeti.IsIrrepSkeleton models)
    (u : EvolutionC1Space hbi models T) :
    BddAbove (energyDensity h u '' Set.Icc 0 T) :=
  isCompact_Icc.bddAbove_image (continuousOn_energyDensity h u)

noncomputable instance instZero : Zero (EvolutionC1Space hbi models T) where
  zero :=
    { val := 0
      deriv := 0
      continuous_val := continuousOn_const
      continuous_deriv := continuousOn_const
      hasDerivWithinAt_val := fun t _ ↦ hasDerivWithinAt_const t (Set.Icc 0 T) 0
      val_eq_zero_of_notMem := fun _ _ ↦ rfl
      deriv_eq_zero_of_notMem := fun _ _ ↦ rfl }

noncomputable instance instAdd : Add (EvolutionC1Space hbi models T) where
  add u v :=
    { val := u.val + v.val
      deriv := u.deriv + v.deriv
      continuous_val := u.continuous_val.add v.continuous_val
      continuous_deriv := u.continuous_deriv.add v.continuous_deriv
      hasDerivWithinAt_val := fun t ht ↦
        (u.hasDerivWithinAt_val t ht).add (v.hasDerivWithinAt_val t ht)
      val_eq_zero_of_notMem := fun t ht ↦ by
        simp [u.val_eq_zero_of_notMem t ht, v.val_eq_zero_of_notMem t ht]
      deriv_eq_zero_of_notMem := fun t ht ↦ by
        simp [u.deriv_eq_zero_of_notMem t ht, v.deriv_eq_zero_of_notMem t ht] }

noncomputable instance instNeg : Neg (EvolutionC1Space hbi models T) where
  neg u :=
    { val := -u.val
      deriv := -u.deriv
      continuous_val := u.continuous_val.neg
      continuous_deriv := u.continuous_deriv.neg
      hasDerivWithinAt_val := fun t ht ↦ (u.hasDerivWithinAt_val t ht).neg
      val_eq_zero_of_notMem := fun t ht ↦ by simp [u.val_eq_zero_of_notMem t ht]
      deriv_eq_zero_of_notMem := fun t ht ↦ by simp [u.deriv_eq_zero_of_notMem t ht] }

noncomputable instance instSub : Sub (EvolutionC1Space hbi models T) where
  sub u v :=
    { val := u.val - v.val
      deriv := u.deriv - v.deriv
      continuous_val := u.continuous_val.sub v.continuous_val
      continuous_deriv := u.continuous_deriv.sub v.continuous_deriv
      hasDerivWithinAt_val := fun t ht ↦
        (u.hasDerivWithinAt_val t ht).sub (v.hasDerivWithinAt_val t ht)
      val_eq_zero_of_notMem := fun t ht ↦ by
        simp [u.val_eq_zero_of_notMem t ht, v.val_eq_zero_of_notMem t ht]
      deriv_eq_zero_of_notMem := fun t ht ↦ by
        simp [u.deriv_eq_zero_of_notMem t ht, v.deriv_eq_zero_of_notMem t ht] }

noncomputable instance instSMul : SMul ℝ (EvolutionC1Space hbi models T) where
  smul c u :=
    { val := fun t ↦ c • u.val t
      deriv := fun t ↦ c • u.deriv t
      continuous_val := (continuousOn_const (c := c)).smul u.continuous_val
      continuous_deriv := (continuousOn_const (c := c)).smul u.continuous_deriv
      hasDerivWithinAt_val := fun t ht ↦ (u.hasDerivWithinAt_val t ht).const_smul c
      val_eq_zero_of_notMem := fun t ht ↦ by simp [u.val_eq_zero_of_notMem t ht]
      deriv_eq_zero_of_notMem := fun t ht ↦ by simp [u.deriv_eq_zero_of_notMem t ht] }

@[simp] lemma zero_val (t : ℝ) : (0 : EvolutionC1Space hbi models T).val t = 0 := rfl
@[simp] lemma zero_deriv (t : ℝ) : (0 : EvolutionC1Space hbi models T).deriv t = 0 := rfl
@[simp] lemma add_val (u v : EvolutionC1Space hbi models T) (t : ℝ) :
    (u + v).val t = u.val t + v.val t := rfl
@[simp] lemma add_deriv (u v : EvolutionC1Space hbi models T) (t : ℝ) :
    (u + v).deriv t = u.deriv t + v.deriv t := rfl
@[simp] lemma neg_val (u : EvolutionC1Space hbi models T) (t : ℝ) :
    (-u).val t = -u.val t := rfl
@[simp] lemma neg_deriv (u : EvolutionC1Space hbi models T) (t : ℝ) :
    (-u).deriv t = -u.deriv t := rfl
@[simp] lemma sub_val (u v : EvolutionC1Space hbi models T) (t : ℝ) :
    (u - v).val t = u.val t - v.val t := rfl
@[simp] lemma sub_deriv (u v : EvolutionC1Space hbi models T) (t : ℝ) :
    (u - v).deriv t = u.deriv t - v.deriv t := rfl
@[simp] lemma smul_val (c : ℝ) (u : EvolutionC1Space hbi models T) (t : ℝ) :
    (c • u).val t = c • u.val t := rfl
@[simp] lemma smul_deriv (c : ℝ) (u : EvolutionC1Space hbi models T) (t : ℝ) :
    (c • u).deriv t = c • u.deriv t := rfl

noncomputable instance instAddCommGroup : AddCommGroup (EvolutionC1Space hbi models T) where
  add_assoc u v w := by
    refine EvolutionC1Space.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_) <;> simp [add_assoc]
  zero_add u := by refine EvolutionC1Space.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_) <;> simp
  add_zero u := by refine EvolutionC1Space.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_) <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by
    refine EvolutionC1Space.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_) <;> simp
  add_comm u v := by
    refine EvolutionC1Space.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_) <;> simp [add_comm]
  sub_eq_add_neg u v := by
    refine EvolutionC1Space.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_) <;> simp [sub_eq_add_neg]

noncomputable instance instModule : Module ℝ (EvolutionC1Space hbi models T) where
  one_smul u := by refine EvolutionC1Space.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_) <;> simp
  mul_smul a b u := by
    refine EvolutionC1Space.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_) <;> simp [mul_smul]
  smul_zero a := by refine EvolutionC1Space.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_) <;> simp
  smul_add a u v := by
    refine EvolutionC1Space.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_) <;> simp [smul_add]
  add_smul a b u := by
    refine EvolutionC1Space.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_) <;> simp [add_smul]
  zero_smul u := by refine EvolutionC1Space.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_) <;> simp

/-- Norm `\eqref{eq33333}` on $X(T) = C^1([0, T], H_{\mathcal{L}}^1(G))$:
$$\|u\|_{X(T)} := \sup_{t \in [0, T]} \Bigl(\|u(t)\|_{L^2(G)} +
\|(-\mathcal{L})^{1/2} u(t)\|_{L^2(G)} + \|\partial_t u(t)\|_{L^2(G)} +
\|\partial_t (-\mathcal{L})^{1/2} u(t)\|_{L^2(G)}\Bigr).$$ -/
noncomputable def normOfSkeleton (h : TauCeti.IsIrrepSkeleton models)
    (u : EvolutionC1Space hbi models T) : ℝ :=
  sSup (energyDensity h u '' Set.Icc 0 T)

lemma energyDensity_le_normOfSkeleton (h : TauCeti.IsIrrepSkeleton models)
    (u : EvolutionC1Space hbi models T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    energyDensity h u t ≤ normOfSkeleton h u :=
  le_csSup (bddAbove_energyDensity_image h u) ⟨t, ht, rfl⟩

lemma norm_val_le_normOfSkeleton (h : TauCeti.IsIrrepSkeleton models)
    (u : EvolutionC1Space hbi models T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖u.val t‖ ≤ normOfSkeleton h u := by
  have h1 := energyDensity_le_normOfSkeleton h u ht
  rw [energyDensity_eq_norm_add_norm] at h1
  linarith [norm_nonneg (u.deriv t)]

lemma norm_deriv_le_normOfSkeleton (h : TauCeti.IsIrrepSkeleton models)
    (u : EvolutionC1Space hbi models T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖u.deriv t‖ ≤ normOfSkeleton h u := by
  have h1 := energyDensity_le_normOfSkeleton h u ht
  rw [energyDensity_eq_norm_add_norm] at h1
  linarith [norm_nonneg (u.val t)]

lemma normOfSkeleton_nonneg (h : TauCeti.IsIrrepSkeleton models) (hT : 0 ≤ T)
    (u : EvolutionC1Space hbi models T) :
    0 ≤ normOfSkeleton h u := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  exact le_trans (add_nonneg (norm_nonneg _) (norm_nonneg _))
    ((energyDensity_eq_norm_add_norm h u 0).symm.trans_le
      (energyDensity_le_normOfSkeleton h u h0))

lemma normOfSkeleton_le_of_forall (h : TauCeti.IsIrrepSkeleton models) (hT : 0 ≤ T)
    {u : EvolutionC1Space hbi models T} {B : ℝ}
    (hB : ∀ t ∈ Set.Icc 0 T, ‖u.val t‖ + ‖u.deriv t‖ ≤ B) :
    normOfSkeleton h u ≤ B := by
  refine csSup_le ⟨energyDensity h u 0, ⟨0, ⟨le_rfl, hT⟩, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  rw [energyDensity_eq_norm_add_norm]
  exact hB t ht

/-- `NormedAddCommGroup` structure on `EvolutionC1Space` for `0 ≤ T` from a skeleton witness
`h : TauCeti.IsIrrepSkeleton models`. -/
@[instance_reducible]
noncomputable def normedAddCommGroup (h : TauCeti.IsIrrepSkeleton models) (hT : 0 ≤ T) :
    NormedAddCommGroup (EvolutionC1Space hbi models T) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := normOfSkeleton h
      map_zero' := by
        refine le_antisymm (normOfSkeleton_le_of_forall h hT fun _ _ ↦ by simp)
          (normOfSkeleton_nonneg h hT 0)
      add_le' := fun u v ↦ by
        refine normOfSkeleton_le_of_forall h hT fun t ht ↦ ?_
        calc ‖(u + v).val t‖ + ‖(u + v).deriv t‖
            ≤ (‖u.val t‖ + ‖v.val t‖) + (‖u.deriv t‖ + ‖v.deriv t‖) :=
              add_le_add (norm_add_le _ _) (norm_add_le _ _)
          _ = (‖u.val t‖ + ‖u.deriv t‖) + (‖v.val t‖ + ‖v.deriv t‖) := by ring
          _ ≤ normOfSkeleton h u + normOfSkeleton h v :=
              add_le_add ((energyDensity_eq_norm_add_norm h u t).symm.trans_le
                (energyDensity_le_normOfSkeleton h u ht))
                ((energyDensity_eq_norm_add_norm h v t).symm.trans_le
                  (energyDensity_le_normOfSkeleton h v ht))
      neg' := fun u ↦ by
        dsimp only [normOfSkeleton]
        congr 1 with y
        simp [energyDensity_eq_norm_add_norm]
      eq_zero_of_map_eq_zero' := fun u hu ↦ by
        refine EvolutionC1Space.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_)
        · by_cases ht : t ∈ Set.Icc 0 T
          · have hle := norm_val_le_normOfSkeleton h u ht
            rw [hu] at hle
            exact norm_le_zero_iff.mp hle
          · exact u.val_eq_zero_of_notMem t ht
        · by_cases ht : t ∈ Set.Icc 0 T
          · have hle := norm_deriv_le_normOfSkeleton h u ht
            rw [hu] at hle
            exact norm_le_zero_iff.mp hle
          · exact u.deriv_eq_zero_of_notMem t ht }

lemma norm_def_of_normedAddCommGroup (h : TauCeti.IsIrrepSkeleton models) (hT : 0 ≤ T)
    (u : EvolutionC1Space hbi models T) :
    @norm _ (normedAddCommGroup h hT).toNorm u = normOfSkeleton h u := rfl

/-- `NormedSpace ℝ` structure on `EvolutionC1Space` for `0 ≤ T`. -/
@[instance_reducible]
noncomputable def normedSpace (h : TauCeti.IsIrrepSkeleton models) (hT : 0 ≤ T) :
    let _ := normedAddCommGroup (hbi := hbi) h hT
    NormedSpace ℝ (EvolutionC1Space hbi models T) :=
  let _ := normedAddCommGroup (hbi := hbi) h hT
  { norm_smul_le := fun c u ↦ by
      change normOfSkeleton h (c • u) ≤ ‖c‖ * normOfSkeleton h u
      refine normOfSkeleton_le_of_forall h hT fun t ht ↦ ?_
      calc ‖(c • u).val t‖ + ‖(c • u).deriv t‖
          = ‖c‖ * (‖u.val t‖ + ‖u.deriv t‖) := by
            simp only [smul_val, smul_deriv, norm_smul]; ring
        _ ≤ ‖c‖ * normOfSkeleton h u :=
            mul_le_mul_of_nonneg_left ((energyDensity_eq_norm_add_norm h u t).symm.trans_le
              (energyDensity_le_normOfSkeleton h u ht)) (norm_nonneg c) }

/-- Fundamental theorem of calculus relation $u(t) - u(0) = \int_0^t \partial_s u(s)\,ds$ for
$u \in X(T)$ and $t \in [0, T]$. -/
theorem integral_deriv_eq_sub (u : EvolutionC1Space hbi models T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∫ s in (0 : ℝ)..t, u.deriv s = u.val t - u.val 0 := by
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
    (u.continuous_val.mono (Set.Icc_subset_Icc_right ht.2)) (fun x hx ↦ ?_)
    ((u.continuous_deriv.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
  have hx_mem : x ∈ Set.Icc 0 T := ⟨hx.1.le, hx.2.le.trans ht.2⟩
  have hioo : HasDerivWithinAt u.val (u.deriv x) (Set.Ioo 0 t) x :=
    (u.hasDerivWithinAt_val x hx_mem).mono
      (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2))
  exact (hioo.mono (Set.Ioo_subset_Ioo_left hx.1.le)).mono_of_mem_nhdsWithin (Ioo_mem_nhdsGT hx.2)

/-- Construct a $C^1([0, T], H_{\mathcal{L}}^1(G))$ trajectory from an initial value
$u_0 \in H_{\mathcal{L}}^1(G)$ and a continuous time derivative $w : \mathbb{R} \to
H_{\mathcal{L}}^1(G)$ on $[0, T]$ via $u(t) = u_0 + \int_0^t w(s)\,ds$. -/
noncomputable def mkOfContinuous (hT : 0 ≤ T)
    (u₀ : SpectralSobolevH hbi models 1) (w : ℝ → SpectralSobolevH hbi models 1)
    (hw : ContinuousOn w (Set.Icc 0 T)) :
    EvolutionC1Space hbi models T :=
  let w_ext : ℝ → SpectralSobolevH hbi models 1 := fun s ↦ w (Set.projIcc 0 T hT s)
  have hw_ext : Continuous w_ext :=
    hw.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (Set.projIcc 0 T hT s).2
  { val := fun t ↦ if t ∈ Set.Icc 0 T then u₀ + ∫ s in (0 : ℝ)..t, w s else 0
    deriv := fun t ↦ if t ∈ Set.Icc 0 T then w t else 0
    continuous_val := by
      have hprim : ContinuousOn (fun t ↦ u₀ + ∫ s in (0 : ℝ)..t, w s) (Set.Icc 0 T) := by
        have hint_uicc : IntegrableOn w (Set.uIcc 0 T) := by
          rw [Set.uIcc_of_le hT]
          exact hw.integrableOn_Icc
        have hcont_int : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, w s) (Set.uIcc 0 T) :=
          intervalIntegral.continuousOn_primitive_interval hint_uicc
        rw [Set.uIcc_of_le hT] at hcont_int
        exact continuousOn_const.add hcont_int
      exact hprim.congr fun t ht ↦ ite_eq_left_iff.mpr fun hnt ↦ absurd ht hnt
    continuous_deriv := hw.congr fun t ht ↦ ite_eq_left_iff.mpr fun hnt ↦ absurd ht hnt
    hasDerivWithinAt_val := fun t ht ↦ by
      have hd_ext : HasDerivAt (fun τ ↦ u₀ + ∫ s in (0 : ℝ)..τ, w_ext s) (w_ext t) t :=
        (intervalIntegral.integral_hasDerivAt_right (hw_ext.intervalIntegrable 0 t)
          hw_ext.aestronglyMeasurable.stronglyMeasurableAtFilter hw_ext.continuousAt).const_add u₀
      have hwt : w_ext t = w t := by
        dsimp only [w_ext]
        rw [projIcc_of_mem hT ht]
      rw [hwt] at hd_ext
      have hd_within : HasDerivWithinAt (fun τ ↦ u₀ + ∫ s in (0 : ℝ)..τ, w s)
          (w t) (Set.Icc 0 T) t := by
        refine hd_ext.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ ht
        filter_upwards [self_mem_nhdsWithin] with τ hτ
        congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hτ.1] at hs
        have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans hτ.2⟩
        dsimp only [w_ext]
        rw [projIcc_of_mem hT hs_mem]
      rw [ite_eq_left_iff.mpr fun hnt ↦ absurd ht hnt]
      exact hd_within.congr_of_eventuallyEq_of_mem
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun τ hτ ↦
          ite_eq_left_iff.mpr fun hnτ ↦ absurd hτ hnτ) ht
    val_eq_zero_of_notMem := fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ht
    deriv_eq_zero_of_notMem := fun t ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ht }

@[simp]
lemma mkOfContinuous_val_of_mem (hT : 0 ≤ T)
    (u₀ : SpectralSobolevH hbi models 1) (w : ℝ → SpectralSobolevH hbi models 1)
    (hw : ContinuousOn w (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (mkOfContinuous hT u₀ w hw).val t = u₀ + ∫ s in (0 : ℝ)..t, w s := by
  dsimp only [mkOfContinuous]
  exact ite_eq_left_iff.mpr fun hnt ↦ absurd ht hnt

@[simp]
lemma mkOfContinuous_deriv_of_mem (hT : 0 ≤ T)
    (u₀ : SpectralSobolevH hbi models 1) (w : ℝ → SpectralSobolevH hbi models 1)
    (hw : ContinuousOn w (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (mkOfContinuous hT u₀ w hw).deriv t = w t := by
  dsimp only [mkOfContinuous]
  exact ite_eq_left_iff.mpr fun hnt ↦ absurd ht hnt

/-- Completeness of the energy evolution space $X(T) = C^1([0, T], H_{\mathcal{L}}^1(G))$
for $0 \le T$. -/
theorem completeSpace (h : TauCeti.IsIrrepSkeleton models) (hT : 0 ≤ T) :
    @CompleteSpace (EvolutionC1Space hbi models T)
      (normedAddCommGroup (hbi := hbi) h hT).toUniformSpace := by
  let ncg := normedAddCommGroup (hbi := hbi) h hT
  have hdist_eq : ∀ a b : EvolutionC1Space hbi models T,
      @dist _ ncg.toDist a b = normOfSkeleton h (a - b) := by
    intro a b
    rw [@dist_eq_norm _ ncg.toSeminormedAddCommGroup]
    exact norm_def_of_normedAddCommGroup h hT (a - b)
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy := (@Metric.cauchySeq_iff _ ℕ ncg.toPseudoMetricSpace).mp hu
  have hcauchy_val : ∀ t ∈ Set.Icc 0 T, CauchySeq fun k : ℕ ↦ (u k).val t := by
    intro t ht
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    exact (norm_val_le_normOfSkeleton h (u m - u n) ht).trans_lt
      ((hdist_eq (u m) (u n)).symm.trans_lt (hN m hm n hn))
  have hcauchy_deriv : ∀ t ∈ Set.Icc 0 T, CauchySeq fun k : ℕ ↦ (u k).deriv t := by
    intro t ht
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    exact (norm_deriv_le_normOfSkeleton h (u m - u n) ht).trans_lt
      ((hdist_eq (u m) (u n)).symm.trans_lt (hN m hm n hn))
  choose v_raw hv_raw using fun t (ht : t ∈ Set.Icc 0 T) ↦
    cauchySeq_tendsto_of_complete (hcauchy_val t ht)
  choose w_raw hw_raw using fun t (ht : t ∈ Set.Icc 0 T) ↦
    cauchySeq_tendsto_of_complete (hcauchy_deriv t ht)
  let v : ℝ → SpectralSobolevH hbi models 1 :=
    fun t ↦ if ht : t ∈ Set.Icc 0 T then v_raw t ht else 0
  let w : ℝ → SpectralSobolevH hbi models 1 :=
    fun t ↦ if ht : t ∈ Set.Icc 0 T then w_raw t ht else 0
  have hunif_val : TendstoUniformlyOn (fun k t ↦ (u k).val t) v atTop (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ε / 2) (half_pos hε)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn t ht ↦ ?_⟩
    have hlim : Tendsto (fun m ↦ dist (v t) ((u m).val t)) atTop (𝓝 0) := by
      have hvt : v t = v_raw t ht := by
        dsimp only [v]
        split_ifs
        rfl
      rw [hvt]
      exact (tendsto_iff_dist_tendsto_zero.mp (hv_raw t ht)).congr fun m ↦ dist_comm _ _
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (half_pos hε)
    let k := max N M
    have hdk : dist ((u k).val t) ((u n).val t) < ε / 2 := by
      rw [dist_eq_norm]
      exact (norm_val_le_normOfSkeleton h (u k - u n) ht).trans_lt
        ((hdist_eq (u k) (u n)).symm.trans_lt (hN k (le_max_left N M) n hn))
    calc dist (v t) ((u n).val t)
        ≤ dist (v t) ((u k).val t) + dist ((u k).val t) ((u n).val t) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add
          (by simpa [Real.dist_eq] using hM k (le_max_right N M)) hdk
      _ = ε := add_halves ε
  have hunif_deriv : TendstoUniformlyOn (fun k t ↦ (u k).deriv t) w atTop (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ε / 2) (half_pos hε)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn t ht ↦ ?_⟩
    have hlim : Tendsto (fun m ↦ dist (w t) ((u m).deriv t)) atTop (𝓝 0) := by
      have hwt : w t = w_raw t ht := by
        dsimp only [w]
        split_ifs
        rfl
      rw [hwt]
      exact (tendsto_iff_dist_tendsto_zero.mp (hw_raw t ht)).congr fun m ↦ dist_comm _ _
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (half_pos hε)
    let k := max N M
    calc dist (w t) ((u n).deriv t)
        ≤ dist (w t) ((u k).deriv t) + dist ((u k).deriv t) ((u n).deriv t) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add
          (by simpa [Real.dist_eq] using hM k (le_max_right N M))
          (by
            rw [dist_eq_norm]
            exact (norm_deriv_le_normOfSkeleton h (u k - u n) ht).trans_lt
              ((hdist_eq (u k) (u n)).symm.trans_lt (hN k (le_max_left N M) n hn)))
      _ = ε := add_halves ε
  have hv_cont : ContinuousOn v (Set.Icc 0 T) :=
    hunif_val.continuousOn (Filter.Eventually.of_forall fun k ↦ (u k).continuous_val).frequently
  have hw_cont : ContinuousOn w (Set.Icc 0 T) :=
    hunif_deriv.continuousOn (Filter.Eventually.of_forall fun k ↦ (u k).continuous_deriv).frequently
  have hv_int : ∀ t ∈ Set.Icc 0 T, v t = v 0 + ∫ s in (0 : ℝ)..t, w s := by
    intro t ht
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
    have h_lhs : Tendsto (fun k ↦ (u k).val t - (u k).val 0) atTop (𝓝 (v t - v 0)) :=
      (hunif_val.tendsto_at ht).sub (hunif_val.tendsto_at h0_mem)
    have h_rhs : Tendsto (fun k ↦ ∫ s in (0 : ℝ)..t, (u k).deriv s) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, w s)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rw [Metric.tendstoUniformlyOn_iff] at hunif_deriv
      have hεt : 0 < ε / (t + 1) := div_pos hε (by linarith [ht.1])
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hunif_deriv (ε / (t + 1)) hεt)
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [dist_eq_norm, ← intervalIntegral.integral_sub
        (((u k).continuous_deriv.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
          ht.1)
        ((hw_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)]
      calc ‖∫ s in (0 : ℝ)..t, ((u k).deriv s - w s)‖
          ≤ (ε / (t + 1)) * |t - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
              rw [Set.uIoc_of_le ht.1] at hs
              have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
              rw [← dist_eq_norm, dist_comm]
              exact (hN k hk s hs_mem).le
        _ = (ε / (t + 1)) * t := by rw [sub_zero, abs_of_nonneg ht.1]
        _ < ε := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [ht.1])]
            nlinarith [ht.1]
    have h_eq : ∀ k : ℕ, ∫ s in (0 : ℝ)..t, (u k).deriv s = (u k).val t - (u k).val 0 :=
      fun k ↦ integral_deriv_eq_sub (u k) ht
    have h_lim_eq : ∫ s in (0 : ℝ)..t, w s = v t - v 0 :=
      tendsto_nhds_unique (h_rhs.congr h_eq) h_lhs
    exact (eq_add_of_sub_eq h_lim_eq.symm).trans (add_comm _ _)
  let u_lim := mkOfContinuous hT (v 0) w hw_cont
  refine ⟨u_lim, ?_⟩
  rw [@Metric.tendsto_atTop _ ℕ ncg.toPseudoMetricSpace]
  intro ε hε
  rw [Metric.tendstoUniformlyOn_iff] at hunif_val hunif_deriv
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hunif_val (ε / 4) (by positivity))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hunif_deriv (ε / 4) (by positivity))
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  rw [hdist_eq]
  refine (normOfSkeleton_le_of_forall h hT fun t ht ↦ ?_).trans_lt (by linarith : ε / 2 < ε)
  have hval_eq : u_lim.val t = v t := (mkOfContinuous_val_of_mem hT (v 0) w hw_cont ht).trans
    (hv_int t ht).symm
  have hderiv_eq : u_lim.deriv t = w t := mkOfContinuous_deriv_of_mem hT (v 0) w hw_cont ht
  rw [sub_val, sub_deriv, hval_eq, hderiv_eq, ← dist_eq_norm, ← dist_eq_norm]
  have d1 := hN₁ k ((le_max_left N₁ N₂).trans hk) t ht
  have d2 := hN₂ k ((le_max_right N₁ N₂).trans hk) t ht
  rw [dist_comm] at d1 d2
  linarith

end EvolutionC1Space

end EvolutionC1Space

/-! ### 2. Smoothing Propagator $E_1(\tau) : L^2(G) \to H_{\mathcal{L}}^1(G)$ and
Power Nonlinearity -/

section NonlinearEstimates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
  [LieGroup I ∞ G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : G ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : G ↦ TangentSpace I x)]

/-- Smoothing estimate for $E_1(\tau)$: there exists $C_E > 0$ depending only on $(G, g)$ such
that for every $\tau \ge 0$ and every $g \in L^2(G)$, $E_1(\tau) g \in H_{\mathcal{L}}^1(G)$ and
$\|E_1(\tau) g\|_{H_{\mathcal{L}}^1(G)} \le C_E \|g\|_{L^2(G)}$. -/
theorem exists_wavePropOne_memSpectralSobolev (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models) :
    ∃ CE : ℝ, 0 < CE ∧
      ∀ (τ : ℝ) (hτ : 0 ≤ τ) (g : Lp ℂ 2 (TauCeti.haarProb G)),
        MemSpectralSobolev hbi models 1 (wavePropOne hbi h τ hτ g) ∧
        spectralSobolevNorm hbi models 1 (wavePropOne hbi h τ hτ g) ≤ CE * ‖g‖ := by
  classical
  obtain ⟨C, hC_pos, h_est_all⟩ := homogeneous_wave_L2_estimates hbi h
  refine ⟨4 + C, by linarith, fun τ hτ g ↦ ?_⟩
  have hk_bound : ∀ i : ι,
      |kernelOne τ (laplaceEigenvalue (I := I) (models i))| ≤ 4 := fun i ↦ by
    set lam := laplaceEigenvalue (I := I) (models i)
    have hlam : 0 ≤ lam := laplaceEigenvalue_nonneg hbi (models i)
    by_cases hle : lam ≤ 1 / 2
    · have h2 := abs_kernelOne_regionTwo_le hτ (le_rfl : lam ≤ lam) hle
        (by norm_num : (1 / 2 : ℝ) < 1)
      have hexp : Real.exp (-lam * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc |kernelOne τ lam|
          ≤ 2 / (1 - 1 / 2) * Real.exp (-lam * τ) := h2
        _ ≤ 2 / (1 - 1 / 2) * 1 := by gcongr
        _ = 4 := by norm_num
    · push Not at hle
      have hk := kernelOne_nonneg_and_le (lamSq := lam) hτ
      have hmin : 1 / 2 ≤ min 1 lam := le_min (by norm_num) hle.le
      have hexp1 : Real.exp (-min 1 lam * τ) ≤ Real.exp (-(τ / 2)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hexp2 : (τ / 2) * Real.exp (-(τ / 2)) ≤ 1 := by
        have hadd : τ / 2 + 1 ≤ Real.exp (τ / 2) := by
          linarith [Real.add_one_le_exp (τ / 2)]
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        linarith
      rw [abs_of_nonneg hk.1]
      calc kernelOne τ lam
          ≤ τ * Real.exp (-min 1 lam * τ) := hk.2
        _ ≤ τ * Real.exp (-(τ / 2)) := mul_le_mul_of_nonneg_left hexp1 hτ
        _ = 2 * ((τ / 2) * Real.exp (-(τ / 2))) := by ring
        _ ≤ 2 * 1 := by gcongr
        _ ≤ 4 := by norm_num
  have h_l2 : ‖wavePropOne hbi h τ hτ g‖ ≤ 4 * ‖g‖ := by
    have hsq : ‖wavePropOne hbi h τ hτ g‖ ^ 2 ≤ (4 * ‖g‖) ^ 2 := by
      rw [← TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp h (wavePropOne hbi h τ hτ g), mul_pow,
        ← TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp h g, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun i ↦ ?_)
        (TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h _)
        ((TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h _).mul_left _)
      rw [fourierOp_wavePropOne, ContinuousLinearMap.hilbertSchmidtNorm_smul,
        Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hk_sq : |kernelOne τ (laplaceEigenvalue (I := I) (models i))| ^ 2 ≤ 4 ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hk_bound i) 2
      calc (models i).dim *
            (|kernelOne τ (laplaceEigenvalue (I := I) (models i))| ^ 2 *
              ((models i).fourierOp g).hilbertSchmidtNorm ^ 2)
          ≤ (models i).dim * (4 ^ 2 * ((models i).fourierOp g).hilbertSchmidtNorm ^ 2) := by
            gcongr
        _ = 4 ^ 2 * ((models i).dim * ((models i).fourierOp g).hilbertSchmidtNorm ^ 2) := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have h_hom : Summable fun i : ι ↦
      ((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ (1 : ℝ) *
        ((models i).fourierOp (wavePropOne hbi h τ hτ g)).hilbertSchmidtNorm ^ 2 := by
    have hdom : ∀ i : ι,
        ((models i).dim : ℝ) * (laplaceEigenvalue (I := I) (models i)) ^ (1 : ℝ) *
          ((models i).fourierOp (wavePropOne hbi h τ hτ g)).hilbertSchmidtNorm ^ 2 ≤
        C ^ 2 * (((models i).dim : ℝ) * ((models i).fourierOp g).hilbertSchmidtNorm ^ 2) := by
      intro i
      rw [Real.rpow_one, fourierOp_wavePropOne, ContinuousLinearMap.hilbertSchmidtNorm_smul,
        Complex.norm_real, Real.norm_eq_abs, mul_pow]
      rcases eq_or_lt_of_le (laplaceEigenvalue_nonneg hbi (models i)) with h0 | hpos
      · rw [← h0, mul_zero, zero_mul]
        positivity
      · let F : (j : ι) → EuclideanSpace ℂ (Fin (models j).dim) →L[ℂ]
            EuclideanSpace ℂ (Fin (models j).dim) :=
          fun j ↦ if hj : j = i then hj ▸ (models i).fourierOp g else 0
        let u₁_mode := SpectralSobolevH.ofFourierSynthesis (hbi := hbi) (s := 1) h {i} F
        have hfour_u₁ : ∀ k : ι, (models k).fourierOp u₁_mode.val = F k := fun k ↦ by
          dsimp only [u₁_mode]
          rw [SpectralSobolevH.val_ofFourierSynthesis,
            (models k).fourierOp_congr_ae
              (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb G) _),
            TauCeti.fourierOp_fourierSynthesis h]
          by_cases hk : k = i
          · subst hk; simp
          · simp [F, hk]
        have hFi : F i = (models i).fourierOp g := by simp [F]
        have hFj : ∀ j ≠ i, F j = 0 := fun j hj ↦ by simp [F, hj]
        have h_u₁_l2 : ‖u₁_mode.val‖ ^ 2 =
            ((models i).dim : ℝ) * ((models i).fourierOp g).hilbertSchmidtNorm ^ 2 := by
          rw [← TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp h u₁_mode.val, tsum_eq_single i]
          · rw [hfour_u₁ i, hFi]
          · intro j hj
            rw [hfour_u₁ j, hFj j hj, ContinuousLinearMap.hilbertSchmidtNorm_zero, sq,
              mul_zero, mul_zero]
        have h_grad_mode :
            ((models i).dim : ℝ) * laplaceEigenvalue (I := I) (models i) *
              (|kernelOne τ (laplaceEigenvalue (I := I) (models i))| ^ 2 *
                ((models i).fourierOp g).hilbertSchmidtNorm ^ 2) =
            ‖SpectralSobolevH.fractionalLaplacianSqrt h
              (homogeneousWaveSol hbi h 0 u₁_mode τ hτ)‖ ^ 2 := by
          have h0_fourier : ∀ k : ι,
              (models k).fourierOp (0 : SpectralSobolevH hbi models 1).val = 0 := fun k ↦ by
            have h0v : (0 : SpectralSobolevH hbi models 1).val = 0 := rfl
            rw [h0v, (models k).fourierOp_congr_ae (Lp.coeFn_zero ℂ 2 (TauCeti.haarProb G)),
              (models k).fourierOp_zero]
          rw [SpectralSobolevH.norm_fractionalLaplacianSqrt, spectralHomogeneousNorm_sq,
            tsum_eq_single i]
          · rw [Real.rpow_one, fourierOp_homogeneousWaveSol, h0_fourier i,
              smul_zero, zero_add, hfour_u₁ i, hFi,
              ContinuousLinearMap.hilbertSchmidtNorm_smul, Complex.norm_real,
              Real.norm_eq_abs, mul_pow]
          · intro j hj
            rw [Real.rpow_one, fourierOp_homogeneousWaveSol, h0_fourier j, hfour_u₁ j,
              hFj j hj, smul_zero, smul_zero, add_zero,
              ContinuousLinearMap.hilbertSchmidtNorm_zero, sq, mul_zero, mul_zero]
        have h_est := (h_est_all 0 u₁_mode τ hτ).2.1
        rw [norm_zero, zero_add] at h_est
        have h_est_sq := pow_le_pow_left₀ (norm_nonneg _) h_est 2
        have h_rpow_le : (1 + τ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        have h_decay_le : (C * (1 + τ) ^ (-(1 / 2 : ℝ)) * ‖u₁_mode.val‖) ^ 2 ≤
            C ^ 2 * ‖u₁_mode.val‖ ^ 2 := by
          rw [mul_pow, mul_pow]
          have hsq_rpow : ((1 + τ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ 1 := by
            nlinarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 + τ) (-(1 / 2 : ℝ)), h_rpow_le]
          calc C ^ 2 * ((1 + τ) ^ (-(1 / 2 : ℝ))) ^ 2 * ‖u₁_mode.val‖ ^ 2
              ≤ C ^ 2 * 1 * ‖u₁_mode.val‖ ^ 2 := by gcongr
            _ = C ^ 2 * ‖u₁_mode.val‖ ^ 2 := by ring
        calc ((models i).dim : ℝ) * laplaceEigenvalue (I := I) (models i) *
              (|kernelOne τ (laplaceEigenvalue (I := I) (models i))| ^ 2 *
                ((models i).fourierOp g).hilbertSchmidtNorm ^ 2)
            = ‖SpectralSobolevH.fractionalLaplacianSqrt h
                (homogeneousWaveSol hbi h 0 u₁_mode τ hτ)‖ ^ 2 := h_grad_mode
          _ ≤ (C * (1 + τ) ^ (-(1 / 2 : ℝ)) * ‖u₁_mode.val‖) ^ 2 := h_est_sq
          _ ≤ C ^ 2 * ‖u₁_mode.val‖ ^ 2 := h_decay_le
          _ = C ^ 2 * (((models i).dim : ℝ) *
                ((models i).fourierOp g).hilbertSchmidtNorm ^ 2) := by rw [h_u₁_l2]
    exact Summable.of_nonneg_of_le (fun i ↦ by
      have := laplaceEigenvalue_nonneg hbi (models i)
      positivity) hdom
      ((TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h g).mul_left _)
  refine ⟨h_hom, ?_⟩
  rw [spectralSobolevNorm_def]
  have h_hom_norm : spectralHomogeneousNorm hbi models 1 (wavePropOne hbi h τ hτ g) ≤ C * ‖g‖ := by
    have hsq : spectralHomogeneousNorm hbi models 1 (wavePropOne hbi h τ hτ g) ^ 2 ≤
        (C * ‖g‖) ^ 2 := by
      rw [spectralHomogeneousNorm_sq, mul_pow,
        ← TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp h g, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun i ↦ ?_) h_hom
        ((TauCeti.summable_hilbertSchmidtNorm_sq_fourierOp h g).mul_left _)
      rw [Real.rpow_one, fourierOp_wavePropOne, ContinuousLinearMap.hilbertSchmidtNorm_smul,
        Complex.norm_real, Real.norm_eq_abs, mul_pow]
      rcases eq_or_lt_of_le (laplaceEigenvalue_nonneg hbi (models i)) with h0 | hpos
      · rw [← h0, mul_zero, zero_mul]
        positivity
      · let F : (j : ι) → EuclideanSpace ℂ (Fin (models j).dim) →L[ℂ]
            EuclideanSpace ℂ (Fin (models j).dim) :=
          fun j ↦ if hj : j = i then hj ▸ (models i).fourierOp g else 0
        let u₁_mode := SpectralSobolevH.ofFourierSynthesis (hbi := hbi) (s := 1) h {i} F
        have hfour_u₁ : ∀ k : ι, (models k).fourierOp u₁_mode.val = F k := fun k ↦ by
          dsimp only [u₁_mode]
          rw [SpectralSobolevH.val_ofFourierSynthesis,
            (models k).fourierOp_congr_ae
              (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (TauCeti.haarProb G) _),
            TauCeti.fourierOp_fourierSynthesis h]
          by_cases hk : k = i
          · subst hk; simp
          · simp [F, hk]
        have hFi : F i = (models i).fourierOp g := by simp [F]
        have hFj : ∀ j ≠ i, F j = 0 := fun j hj ↦ by simp [F, hj]
        have h_u₁_l2 : ‖u₁_mode.val‖ ^ 2 =
            ((models i).dim : ℝ) * ((models i).fourierOp g).hilbertSchmidtNorm ^ 2 := by
          rw [← TauCeti.tsum_hilbertSchmidtNorm_sq_fourierOp h u₁_mode.val, tsum_eq_single i]
          · rw [hfour_u₁ i, hFi]
          · intro j hj
            rw [hfour_u₁ j, hFj j hj, ContinuousLinearMap.hilbertSchmidtNorm_zero, sq,
              mul_zero, mul_zero]
        have h_grad_mode :
            ((models i).dim : ℝ) * laplaceEigenvalue (I := I) (models i) *
              (|kernelOne τ (laplaceEigenvalue (I := I) (models i))| ^ 2 *
                ((models i).fourierOp g).hilbertSchmidtNorm ^ 2) =
            ‖SpectralSobolevH.fractionalLaplacianSqrt h
              (homogeneousWaveSol hbi h 0 u₁_mode τ hτ)‖ ^ 2 := by
          have h0_fourier : ∀ k : ι,
              (models k).fourierOp (0 : SpectralSobolevH hbi models 1).val = 0 := fun k ↦ by
            have h0v : (0 : SpectralSobolevH hbi models 1).val = 0 := rfl
            rw [h0v, (models k).fourierOp_congr_ae (Lp.coeFn_zero ℂ 2 (TauCeti.haarProb G)),
              (models k).fourierOp_zero]
          rw [SpectralSobolevH.norm_fractionalLaplacianSqrt, spectralHomogeneousNorm_sq,
            tsum_eq_single i]
          · rw [Real.rpow_one, fourierOp_homogeneousWaveSol, h0_fourier i,
              smul_zero, zero_add, hfour_u₁ i, hFi,
              ContinuousLinearMap.hilbertSchmidtNorm_smul, Complex.norm_real,
              Real.norm_eq_abs, mul_pow]
          · intro j hj
            rw [Real.rpow_one, fourierOp_homogeneousWaveSol, h0_fourier j, hfour_u₁ j,
              hFj j hj, smul_zero, smul_zero, add_zero,
              ContinuousLinearMap.hilbertSchmidtNorm_zero, sq, mul_zero, mul_zero]
        have h_est := (h_est_all 0 u₁_mode τ hτ).2.1
        rw [norm_zero, zero_add] at h_est
        have h_rpow_le : (1 + τ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        calc ((models i).dim : ℝ) * laplaceEigenvalue (I := I) (models i) *
              (|kernelOne τ (laplaceEigenvalue (I := I) (models i))| ^ 2 *
                ((models i).fourierOp g).hilbertSchmidtNorm ^ 2)
            = ‖SpectralSobolevH.fractionalLaplacianSqrt h
                (homogeneousWaveSol hbi h 0 u₁_mode τ hτ)‖ ^ 2 := h_grad_mode
          _ ≤ (C * (1 + τ) ^ (-(1 / 2 : ℝ)) * ‖u₁_mode.val‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h_est 2
          _ ≤ (C * ‖u₁_mode.val‖) ^ 2 := by
              refine pow_le_pow_left₀ (by positivity) ?_ 2
              calc C * (1 + τ) ^ (-(1 / 2 : ℝ)) * ‖u₁_mode.val‖
                  ≤ C * 1 * ‖u₁_mode.val‖ := by gcongr
                _ = C * ‖u₁_mode.val‖ := by ring
          _ = C ^ 2 * (((models i).dim : ℝ) *
                ((models i).fourierOp g).hilbertSchmidtNorm ^ 2) := by
              rw [mul_pow, h_u₁_l2]
    exact (sq_le_sq₀ (spectralHomogeneousNorm_nonneg hbi models 1 _) (by positivity)).mp hsq
  calc ‖wavePropOne hbi h τ hτ g‖ +
        spectralHomogeneousNorm hbi models 1 (wavePropOne hbi h τ hτ g)
      ≤ 4 * ‖g‖ + C * ‖g‖ := add_le_add h_l2 h_hom_norm
    _ = (4 + C) * ‖g‖ := by ring

/-- Pointwise scalar inequality $|a^p - b^p| \le p |a - b| (a^{p - 1} + b^{p - 1})$ for $p \ge 1$
and $a, b \ge 0$ (`\eqref{f5}`). -/
lemma abs_rpow_sub_rpow_le {p : ℝ} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ p - b ^ p| ≤ p * |a - b| * (a ^ (p - 1) + b ^ (p - 1)) := by
  have hp_pos : 0 < p := by linarith
  have hsymm : ∀ {x y : ℝ}, 0 ≤ y → y ≤ x →
      |x ^ p - y ^ p| ≤ p * |x - y| * (x ^ (p - 1) + y ^ (p - 1)) := by
    intro x y hy hyx
    rcases eq_or_lt_of_le hyx with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Icc y x) :=
        (Real.continuous_rpow_const hp_pos.le).continuousOn
      have hderiv : ∀ t ∈ Set.Ioo y x, HasDerivAt (fun t : ℝ ↦ t ^ p) (p * t ^ (p - 1)) t :=
        fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt hy ht.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
        (fun t : ℝ ↦ p * t ^ (p - 1)) hlt hcont hderiv
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
      have hc_nonneg : 0 ≤ c := le_trans hy hc.1.le
      have hc_rpow : c ^ (p - 1) ≤ x ^ (p - 1) :=
        Real.rpow_le_rpow hc_nonneg hc.2.le (sub_nonneg.mpr hp)
      have hsub_nn : 0 ≤ x - y := sub_nonneg.mpr hyx
      have hpows_nn : 0 ≤ x ^ p - y ^ p :=
        sub_nonneg.mpr (Real.rpow_le_rpow hy hyx hp_pos.le)
      rw [abs_of_nonneg hpows_nn, abs_of_nonneg hsub_nn, ← hslope]
      calc p * c ^ (p - 1) * (x - y)
          ≤ p * x ^ (p - 1) * (x - y) := by gcongr
        _ = p * (x - y) * x ^ (p - 1) := by ring
        _ ≤ p * (x - y) * (x ^ (p - 1) + y ^ (p - 1)) := by
            gcongr
            linarith [Real.rpow_nonneg hy (p - 1)]
  rcases le_total b a with hba | hab
  · exact hsymm hb hba
  · rw [abs_sub_comm (a ^ p) (b ^ p), abs_sub_comm a b, add_comm (a ^ (p - 1)) (b ^ (p - 1))]
    exact hsymm ha hab

private lemma two_mul_exponent_bounds {n p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ n / (n - 2)) :
    2 ≤ 2 * p ∧ 2 * p ≤ 2 * n / (n - 2) :=
  ⟨by linarith, by
    calc 2 * p ≤ 2 * (n / (n - 2)) := mul_le_mul_of_nonneg_left hp_top zero_le_two
      _ = 2 * n / (n - 2) := by ring⟩

lemma memLp_powerNonlinearity_aux {hbi : IsBiInvariantMetric I G}
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    (f : SpectralSobolevH hbi models 1) :
    MemLp (fun x : G ↦ ((‖(f.val : G → ℂ) x‖ ^ p : ℝ) : ℂ))
      2 (TauCeti.haarProb G) := by
  obtain ⟨h2p_ge, h2p_top⟩ := two_mul_exponent_bounds hp1 hp_top
  have hgn := (gagliardo_nirenberg_spectralSobolevH1 hbi h hn h2p_ge h2p_top).choose_spec.2 f
  have hp_pos : 0 < p := by linarith
  have h2p_pos : 0 < 2 * p := by linarith
  have hmeas : AEStronglyMeasurable
      (fun x : G ↦ ((‖(f.val : G → ℂ) x‖ ^ p : ℝ) : ℂ)) (TauCeti.haarProb G) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((Real.continuous_rpow_const hp_pos.le).comp_aestronglyMeasurable
        hgn.1.aestronglyMeasurable.norm)
  have hint := hgn.1.integrable_norm_rpow (ENNReal.ofReal_pos.2 h2p_pos).ne'
    ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal h2p_pos.le] at hint
  refine (integrable_norm_rpow_iff hmeas (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp (hint.congr (Filter.Eventually.of_forall fun x ↦ ?_))
  dsimp only
  rw [ENNReal.toReal_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg _), mul_comm p 2]

/-- Power nonlinearity $u \mapsto |u|^p \in L^2(G)$ for $u \in H_{\mathcal{L}}^1(G)$ when
$n = \dim G \ge 3$ and $1 < p \le \frac{n}{n - 2}$ (`\eqref{f2}`, `\eqref{f}`). -/
noncomputable def powerNonlinearity {hbi : IsBiInvariantMetric I G}
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    (f : SpectralSobolevH hbi models 1) :
    Lp ℂ 2 (TauCeti.haarProb G) :=
  (memLp_powerNonlinearity_aux h hn hp1 hp_top f).toLp _

lemma powerNonlinearity_coeFn {hbi : IsBiInvariantMetric I G}
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    (f : SpectralSobolevH hbi models 1) :
    (powerNonlinearity h hn hp1 hp_top f : G → ℂ) =ᵐ[TauCeti.haarProb G]
      fun x : G ↦ ((‖(f.val : G → ℂ) x‖ ^ p : ℝ) : ℂ) :=
  (memLp_powerNonlinearity_aux h hn hp1 hp_top f).coeFn_toLp

private lemma eLpNorm_toReal_rpow_eq_integral_rpow {p : ℝ} (hp_pos : 0 < p)
    {u : G → ℂ} (hu : MemLp u (ENNReal.ofReal (2 * p)) (TauCeti.haarProb G)) :
    (eLpNorm u (ENNReal.ofReal (2 * p)) (TauCeti.haarProb G)).toReal =
      (∫ x, ‖u x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 * p)) := by
  have h2p_pos : 0 < 2 * p := by positivity
  rw [hu.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 h2p_pos).ne'
      ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) _),
    ENNReal.toReal_ofReal h2p_pos.le, ← one_div]

/-- Sobolev–Gagliardo–Nirenberg bound for $|u|^p$ in $L^2(G)$ (`\eqref{f}`): there exists
$C_{\mathrm{nl}} > 0$ depending only on $(G, g, p)$ such that for all $f \in H_{\mathcal{L}}^1(G)$,
$$\||f|^p\|_{L^2(G)} \le C_{\mathrm{nl}} \|f\|_{H_{\mathcal{L}}^1(G)}^p.$$ -/
theorem exists_norm_powerNonlinearity_le (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) :
    ∃ Cnl : ℝ, 0 < Cnl ∧
      ∀ f : SpectralSobolevH hbi models 1,
        ‖powerNonlinearity h hn hp1 hp_top f‖ ≤ Cnl * ‖f‖ ^ p := by
  have hp_pos : 0 < p := by linarith
  obtain ⟨h2p_ge, h2p_top⟩ := two_mul_exponent_bounds hp1 hp_top
  obtain ⟨CGN, hCGN_pos, hGN⟩ := gagliardo_nirenberg_spectralSobolevH1 hbi h hn h2p_ge h2p_top
  obtain ⟨hθ0, hθ1⟩ := gagliardoExponent_mem_Icc hn h2p_ge h2p_top
  refine ⟨CGN ^ p, Real.rpow_pos_of_pos hCGN_pos p, fun f ↦ ?_⟩
  obtain ⟨hmem_2p, h_lq⟩ := hGN f
  rw [eLpNorm_toReal_rpow_eq_integral_rpow hp_pos hmem_2p] at h_lq
  have h_l2_le : ‖f.val‖ ≤ ‖f‖ := by
    rw [SpectralSobolevH.norm_def, spectralSobolevNorm_def]
    exact le_add_of_nonneg_right (spectralHomogeneousNorm_nonneg hbi models 1 _)
  have h_2p_bound : (∫ x, ‖(f.val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 * p)) ≤
      CGN * ‖f‖ := by
    calc (∫ x, ‖(f.val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 * p))
        ≤ CGN * ‖f‖ ^ gagliardoExponent (Module.finrank ℝ E) (2 * p) *
            ‖f.val‖ ^ (1 - gagliardoExponent (Module.finrank ℝ E) (2 * p)) := h_lq
      _ ≤ CGN * ‖f‖ ^ gagliardoExponent (Module.finrank ℝ E) (2 * p) *
            ‖f‖ ^ (1 - gagliardoExponent (Module.finrank ℝ E) (2 * p)) := by gcongr
      _ = CGN * ‖f‖ := by
          rw [mul_assoc, ← Real.rpow_add_of_nonneg (norm_nonneg f) hθ0 (by linarith),
            add_sub_cancel, Real.rpow_one]
  have h_l2_eq : ‖powerNonlinearity h hn hp1 hp_top f‖ =
      ((∫ x, ‖(f.val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 * p))) ^ p := by
    have hmem2 := memLp_powerNonlinearity_aux h hn hp1 hp_top f
    rw [Lp.norm_def, eLpNorm_congr_ae (powerNonlinearity_coeFn h hn hp1 hp_top f),
      hmem2.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    have h_integrand : (fun x : G ↦ ‖((‖(f.val : G → ℂ) x‖ ^ p : ℝ) : ℂ)‖ ^ (2 : ℝ≥0∞).toReal) =
        fun x : G ↦ ‖(f.val : G → ℂ) x‖ ^ (2 * p) := by
      ext x
      rw [ENNReal.toReal_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _), mul_comm p 2]
    rw [h_integrand, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) _),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    congr 1
    field_simp [hp_pos.ne']
  rw [h_l2_eq, ← Real.mul_rpow hCGN_pos.le (norm_nonneg f)]
  exact Real.rpow_le_rpow
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
    h_2p_bound hp_pos.le

private lemma memLp_norm_sq_of_memLp_two_mul {p : ℝ} (hp1 : 1 < p) {w : G → ℂ}
    (hw : MemLp w (ENNReal.ofReal (2 * p)) (TauCeti.haarProb G)) :
    MemLp (fun x : G ↦ ‖w x‖ ^ (2 : ℝ)) (ENNReal.ofReal p) (TauCeti.haarProb G) := by
  have hp_pos : 0 < p := by linarith
  have hmeas : AEStronglyMeasurable (fun x : G ↦ ‖w x‖ ^ (2 : ℝ)) (TauCeti.haarProb G) :=
    (Real.continuous_rpow_const zero_le_two).comp_aestronglyMeasurable
      hw.aestronglyMeasurable.norm
  have hint := hw.integrable_norm_rpow (ENNReal.ofReal_pos.2 (by positivity)).ne'
    ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by positivity)] at hint
  refine (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.2 hp_pos).ne'
    ENNReal.ofReal_ne_top).mp (hint.congr (Filter.Eventually.of_forall fun x ↦ ?_))
  dsimp only
  rw [ENNReal.toReal_ofReal hp_pos.le,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _)]

private lemma memLp_norm_rpow_sub_of_memLp_two_mul {p : ℝ} (hp1 : 1 < p) {w : G → ℂ}
    (hw : MemLp w (ENNReal.ofReal (2 * p)) (TauCeti.haarProb G)) :
    MemLp (fun x : G ↦ ‖w x‖ ^ (2 * (p - 1)))
      (ENNReal.ofReal (p / (p - 1))) (TauCeti.haarProb G) := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < p / (p - 1) := div_pos hp_pos (sub_pos.mpr hp1)
  have hmeas : AEStronglyMeasurable (fun x : G ↦ ‖w x‖ ^ (2 * (p - 1))) (TauCeti.haarProb G) :=
    (Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable
      hw.aestronglyMeasurable.norm
  have hint := hw.integrable_norm_rpow (ENNReal.ofReal_pos.2 (by positivity)).ne'
    ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by positivity)] at hint
  refine (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.2 hq_pos).ne'
    ENNReal.ofReal_ne_top).mp (hint.congr (Filter.Eventually.of_forall fun x ↦ ?_))
  dsimp only
  rw [ENNReal.toReal_ofReal hq_pos.le,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _)]
  congr 1; field_simp [sub_ne_zero.mpr hp1.ne']

private lemma holder_sq_rpow_sum_le {p : ℝ} (hp1 : 1 < p)
    {u f g : G → ℂ}
    (hu : MemLp u (ENNReal.ofReal (2 * p)) (TauCeti.haarProb G))
    (hf : MemLp f (ENNReal.ofReal (2 * p)) (TauCeti.haarProb G))
    (hg : MemLp g (ENNReal.ofReal (2 * p)) (TauCeti.haarProb G)) :
    ∫ x, ‖u x‖ ^ (2 : ℝ) * (‖f x‖ ^ (2 * (p - 1)) + ‖g x‖ ^ (2 * (p - 1)))
      ∂TauCeti.haarProb G ≤
      2 * ((∫ x, ‖u x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 * p))) ^ 2 *
        (((∫ x, ‖f x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 * p))) ^ (2 * (p - 1)) +
         ((∫ x, ‖g x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 * p))) ^ (2 * (p - 1))) := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < p / (p - 1) := div_pos hp_pos (sub_pos.mpr hp1)
  have h_conj : p.HolderConjugate (p / (p - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    field_simp [sub_ne_zero.mpr hp1.ne']; ring
  have h_mem_u := memLp_norm_sq_of_memLp_two_mul hp1 hu
  have h_mem_v := (memLp_norm_rpow_sub_of_memLp_two_mul hp1 hf).add
    (memLp_norm_rpow_sub_of_memLp_two_mul hp1 hg)
  have h_holder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg h_conj
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (Filter.Eventually.of_forall fun _ ↦ add_nonneg
      (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
    h_mem_u h_mem_v
  have h_int_u : (∫ x, (‖u x‖ ^ (2 : ℝ)) ^ p ∂TauCeti.haarProb G) ^ (1 / p) =
      ((∫ x, ‖u x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 * p))) ^ 2 := by
    have h_eq : (fun x : G ↦ (‖u x‖ ^ (2 : ℝ)) ^ p) = fun x : G ↦ ‖u x‖ ^ (2 * p) := by
      ext x; rw [← Real.rpow_mul (norm_nonneg _)]
    rw [h_eq, ← Real.rpow_natCast ((∫ x, ‖u x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 * p))) 2,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    congr 1; push_cast; field_simp [hp_pos.ne']
  have h_int_w : ∀ {w : G → ℂ},
      (∫ x, (‖w x‖ ^ (2 * (p - 1))) ^ (p / (p - 1)) ∂TauCeti.haarProb G) ^ (1 / (p / (p - 1))) =
      ((∫ x, ‖w x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 * p))) ^ (2 * (p - 1)) := by
    intro w
    have h_eq : (fun x : G ↦ (‖w x‖ ^ (2 * (p - 1))) ^ (p / (p - 1))) =
        fun x : G ↦ ‖w x‖ ^ (2 * p) := by
      ext x; rw [← Real.rpow_mul (norm_nonneg _)]; congr 1; field_simp [sub_ne_zero.mpr hp1.ne']
    rw [h_eq, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    congr 1; field_simp [hp_pos.ne']
  have h_v_sum : (∫ x, (‖f x‖ ^ (2 * (p - 1)) + ‖g x‖ ^ (2 * (p - 1))) ^ (p / (p - 1))
      ∂TauCeti.haarProb G) ^ (1 / (p / (p - 1))) ≤
      2 * (((∫ x, ‖f x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 * p))) ^ (2 * (p - 1)) +
           ((∫ x, ‖g x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 * p))) ^ (2 * (p - 1))) := by
    have h_pt_sum : ∀ x : G,
        (‖f x‖ ^ (2 * (p - 1)) + ‖g x‖ ^ (2 * (p - 1))) ^ (p / (p - 1)) ≤
        2 ^ (p / (p - 1)) *
          ((‖f x‖ ^ (2 * (p - 1))) ^ (p / (p - 1)) +
           (‖g x‖ ^ (2 * (p - 1))) ^ (p / (p - 1))) := by
      intro x
      set a := ‖f x‖ ^ (2 * (p - 1))
      set b := ‖g x‖ ^ (2 * (p - 1))
      have ha : 0 ≤ a := Real.rpow_nonneg (norm_nonneg _) _
      have hb : 0 ≤ b := Real.rpow_nonneg (norm_nonneg _) _
      have hab : a + b ≤ 2 * max a b := by
        linarith [le_max_left a b, le_max_right a b]
      calc (a + b) ^ (p / (p - 1)) ≤ (2 * max a b) ^ (p / (p - 1)) :=
            Real.rpow_le_rpow (add_nonneg ha hb) hab hq_pos.le
        _ = 2 ^ (p / (p - 1)) * (max a b) ^ (p / (p - 1)) :=
            Real.mul_rpow two_pos.le (le_max_of_le_left ha)
        _ ≤ 2 ^ (p / (p - 1)) * (a ^ (p / (p - 1)) + b ^ (p / (p - 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg two_pos.le _)
            rcases le_total a b with hle | hle
            · rw [max_eq_right hle]
              exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
            · rw [max_eq_left hle]
              exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)
    have hint1 : Integrable (fun x : G ↦ (‖f x‖ ^ (2 * (p - 1))) ^ (p / (p - 1)))
        (TauCeti.haarProb G) := by
      have := (memLp_norm_rpow_sub_of_memLp_two_mul hp1 hf).integrable_norm_rpow
        (ENNReal.ofReal_pos.2 hq_pos).ne' ENNReal.ofReal_ne_top
      simpa [ENNReal.toReal_ofReal hq_pos.le,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using this
    have hint2 : Integrable (fun x : G ↦ (‖g x‖ ^ (2 * (p - 1))) ^ (p / (p - 1)))
        (TauCeti.haarProb G) := by
      have := (memLp_norm_rpow_sub_of_memLp_two_mul hp1 hg).integrable_norm_rpow
        (ENNReal.ofReal_pos.2 hq_pos).ne' ENNReal.ofReal_ne_top
      simpa [ENNReal.toReal_ofReal hq_pos.le,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using this
    have hint_lhs : Integrable (fun x : G ↦
        (‖f x‖ ^ (2 * (p - 1)) + ‖g x‖ ^ (2 * (p - 1))) ^ (p / (p - 1)))
        (TauCeti.haarProb G) := by
      have := h_mem_v.integrable_norm_rpow (ENNReal.ofReal_pos.2 hq_pos).ne'
        ENNReal.ofReal_ne_top
      simpa [ENNReal.toReal_ofReal hq_pos.le,
        Real.norm_of_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg (norm_nonneg _) _))] using this
    have h_int_le : ∫ x, (‖f x‖ ^ (2 * (p - 1)) + ‖g x‖ ^ (2 * (p - 1))) ^ (p / (p - 1))
        ∂TauCeti.haarProb G ≤
        2 ^ (p / (p - 1)) *
          (∫ x, (‖f x‖ ^ (2 * (p - 1))) ^ (p / (p - 1)) ∂TauCeti.haarProb G +
           ∫ x, (‖g x‖ ^ (2 * (p - 1))) ^ (p / (p - 1)) ∂TauCeti.haarProb G) := by
      rw [← integral_add hint1 hint2, ← integral_const_mul]
      exact integral_mono hint_lhs ((hint1.add hint2).const_mul _) h_pt_sum
    have h_rpow := Real.rpow_le_rpow
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (add_nonneg
        (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)) _)
      h_int_le (one_div_nonneg.mpr hq_pos.le)
    rw [Real.mul_rpow (Real.rpow_nonneg two_pos.le _)
        (add_nonneg
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg _) _) _)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg _) _) _)),
      ← Real.rpow_mul two_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one] at h_rpow
    have h_sub_add := Real.rpow_add_le_add_rpow
      (integral_nonneg (μ := TauCeti.haarProb G) fun x ↦
        Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg (f x)) (2 * (p - 1))) (p / (p - 1)))
      (integral_nonneg (μ := TauCeti.haarProb G) fun x ↦
        Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg (g x)) (2 * (p - 1))) (p / (p - 1)))
      (one_div_nonneg.mpr hq_pos.le)
      (by rw [one_div_div]; exact div_le_one_of_le₀ (by linarith) hp_pos.le)
    rw [h_int_w, h_int_w] at h_sub_add
    exact h_rpow.trans (mul_le_mul_of_nonneg_left h_sub_add zero_le_two)
  rw [h_int_u] at h_holder
  calc ∫ x, ‖u x‖ ^ (2 : ℝ) * (‖f x‖ ^ (2 * (p - 1)) + ‖g x‖ ^ (2 * (p - 1)))
          ∂TauCeti.haarProb G
      ≤ ((∫ x, ‖u x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 * p))) ^ 2 *
          (∫ x, (‖f x‖ ^ (2 * (p - 1)) + ‖g x‖ ^ (2 * (p - 1))) ^ (p / (p - 1))
            ∂TauCeti.haarProb G) ^ (1 / (p / (p - 1))) := h_holder
    _ ≤ ((∫ x, ‖u x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 * p))) ^ 2 *
          (2 * (((∫ x, ‖f x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 * p))) ^ (2 * (p - 1)) +
               ((∫ x, ‖g x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 * p))) ^ (2 * (p - 1)))) :=
        mul_le_mul_of_nonneg_left h_v_sum (sq_nonneg _)
    _ = 2 * ((∫ x, ‖u x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 * p))) ^ 2 *
          (((∫ x, ‖f x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 * p))) ^ (2 * (p - 1)) +
           ((∫ x, ‖g x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 * p))) ^ (2 * (p - 1))) := by
        ring

/-- Local Lipschitz estimate (`\eqref{f5}`) for $|u|^p - |v|^p$ in $L^2(G)$: there exists
$C_{\mathrm{Lip}} > 0$ depending only on $(G, g, p)$ such that for all
$f, g \in H_{\mathcal{L}}^1(G)$,
$$\||f|^p - |g|^p\|_{L^2(G)} \le C_{\mathrm{Lip}} \|f - g\|_{H_{\mathcal{L}}^1(G)}
\bigl(\|f\|_{H_{\mathcal{L}}^1(G)}^{p - 1} + \|g\|_{H_{\mathcal{L}}^1(G)}^{p - 1}\bigr).$$ -/
theorem exists_norm_powerNonlinearity_sub_le (hbi : IsBiInvariantMetric I G)
    {ι : Type*} {models : ι → TauCeti.IrrepModel ℂ G}
    (h : TauCeti.IsIrrepSkeleton models)
    (hn : 3 ≤ Module.finrank ℝ E) {p : ℝ} (hp1 : 1 < p)
    (hp_top : p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2)) :
    ∃ CLip : ℝ, 0 < CLip ∧
      ∀ f g : SpectralSobolevH hbi models 1,
        ‖powerNonlinearity h hn hp1 hp_top f - powerNonlinearity h hn hp1 hp_top g‖ ≤
          CLip * ‖f - g‖ * (‖f‖ ^ (p - 1) + ‖g‖ ^ (p - 1)) := by
  have hp_pos : 0 < p := by linarith
  obtain ⟨h2p_ge, h2p_top⟩ := two_mul_exponent_bounds hp1 hp_top
  obtain ⟨CGN, hCGN_pos, hGN⟩ := gagliardo_nirenberg_spectralSobolevH1 hbi h hn h2p_ge h2p_top
  obtain ⟨hθ0, hθ1⟩ := gagliardoExponent_mem_Icc hn h2p_ge h2p_top
  have h_2p_le : ∀ w : SpectralSobolevH hbi models 1,
      MemLp (w.val : G → ℂ) (ENNReal.ofReal (2 * p)) (TauCeti.haarProb G) ∧
      (∫ x, ‖(w.val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 * p)) ≤
        CGN * ‖w‖ := by
    intro w
    obtain ⟨hmem, h_lq⟩ := hGN w
    rw [eLpNorm_toReal_rpow_eq_integral_rpow hp_pos hmem] at h_lq
    have h_l2_le : ‖w.val‖ ≤ ‖w‖ := by
      rw [SpectralSobolevH.norm_def, spectralSobolevNorm_def]
      exact le_add_of_nonneg_right (spectralHomogeneousNorm_nonneg hbi models 1 _)
    refine ⟨hmem, ?_⟩
    calc (∫ x, ‖(w.val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 * p))
        ≤ CGN * ‖w‖ ^ gagliardoExponent (Module.finrank ℝ E) (2 * p) *
            ‖w.val‖ ^ (1 - gagliardoExponent (Module.finrank ℝ E) (2 * p)) := h_lq
      _ ≤ CGN * ‖w‖ ^ gagliardoExponent (Module.finrank ℝ E) (2 * p) *
            ‖w‖ ^ (1 - gagliardoExponent (Module.finrank ℝ E) (2 * p)) := by gcongr
      _ = CGN * ‖w‖ := by
          rw [mul_assoc, ← Real.rpow_add_of_nonneg (norm_nonneg w) hθ0 (by linarith),
            add_sub_cancel, Real.rpow_one]
  refine ⟨2 * p * CGN ^ p, by positivity, fun f g ↦ ?_⟩
  obtain ⟨hf_2p, hf_bound⟩ := h_2p_le f
  obtain ⟨hg_2p, hg_bound⟩ := h_2p_le g
  obtain ⟨hfg_2p, hfg_bound⟩ := h_2p_le (f - g)
  have h_pt : ∀ᵐ x ∂TauCeti.haarProb G,
      ‖(powerNonlinearity h hn hp1 hp_top f - powerNonlinearity h hn hp1 hp_top g : G → ℂ) x‖ ^
        (2 : ℝ) ≤
      (2 * p ^ 2) * (‖((f - g).val : G → ℂ) x‖ ^ (2 : ℝ) *
        (‖(f.val : G → ℂ) x‖ ^ (2 * (p - 1)) + ‖(g.val : G → ℂ) x‖ ^ (2 * (p - 1)))) := by
    filter_upwards [powerNonlinearity_coeFn h hn hp1 hp_top f,
      powerNonlinearity_coeFn h hn hp1 hp_top g,
      Lp.coeFn_sub f.val g.val] with x hf_x hg_x hfg_x
    dsimp only [Pi.sub_apply]
    rw [hf_x, hg_x, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, Real.rpow_two, Real.rpow_two]
    have h_abs := abs_rpow_sub_rpow_le hp1.le (norm_nonneg ((f.val : G → ℂ) x))
      (norm_nonneg ((g.val : G → ℂ) x))
    have h_norm_sub : |‖(f.val : G → ℂ) x‖ - ‖(g.val : G → ℂ) x‖| ≤
        ‖((f - g).val : G → ℂ) x‖ := by
      have hv : (f - g).val = f.val - g.val := rfl
      rw [hv, hfg_x]
      exact abs_norm_sub_norm_le _ _
    have h_lin : |‖(f.val : G → ℂ) x‖ ^ p - ‖(g.val : G → ℂ) x‖ ^ p| ≤
        p * ‖((f - g).val : G → ℂ) x‖ *
          (‖(f.val : G → ℂ) x‖ ^ (p - 1) + ‖(g.val : G → ℂ) x‖ ^ (p - 1)) := by
      calc |‖(f.val : G → ℂ) x‖ ^ p - ‖(g.val : G → ℂ) x‖ ^ p|
          ≤ p * |‖(f.val : G → ℂ) x‖ - ‖(g.val : G → ℂ) x‖| *
              (‖(f.val : G → ℂ) x‖ ^ (p - 1) + ‖(g.val : G → ℂ) x‖ ^ (p - 1)) := h_abs
        _ ≤ p * ‖((f - g).val : G → ℂ) x‖ *
              (‖(f.val : G → ℂ) x‖ ^ (p - 1) + ‖(g.val : G → ℂ) x‖ ^ (p - 1)) := by gcongr
    have h_sq1 := pow_le_pow_left₀ (abs_nonneg _) h_lin 2
    have h_sq2 : (‖(f.val : G → ℂ) x‖ ^ (p - 1) + ‖(g.val : G → ℂ) x‖ ^ (p - 1)) ^ 2 ≤
        2 * (‖(f.val : G → ℂ) x‖ ^ (2 * (p - 1)) + ‖(g.val : G → ℂ) x‖ ^ (2 * (p - 1))) := by
      have ha2 : (‖(f.val : G → ℂ) x‖ ^ (p - 1)) ^ 2 = ‖(f.val : G → ℂ) x‖ ^ (2 * (p - 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        push_cast; rw [mul_comm (p - 1) 2]
      have hb2 : (‖(g.val : G → ℂ) x‖ ^ (p - 1)) ^ 2 = ‖(g.val : G → ℂ) x‖ ^ (2 * (p - 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        push_cast; rw [mul_comm (p - 1) 2]
      nlinarith [sq_nonneg (‖(f.val : G → ℂ) x‖ ^ (p - 1) - ‖(g.val : G → ℂ) x‖ ^ (p - 1)),
        ha2, hb2]
    calc |‖(f.val : G → ℂ) x‖ ^ p - ‖(g.val : G → ℂ) x‖ ^ p| ^ 2
        ≤ (p * ‖((f - g).val : G → ℂ) x‖ *
            (‖(f.val : G → ℂ) x‖ ^ (p - 1) + ‖(g.val : G → ℂ) x‖ ^ (p - 1))) ^ 2 := h_sq1
      _ = p ^ 2 * ‖((f - g).val : G → ℂ) x‖ ^ 2 *
            (‖(f.val : G → ℂ) x‖ ^ (p - 1) + ‖(g.val : G → ℂ) x‖ ^ (p - 1)) ^ 2 := by ring
      _ ≤ p ^ 2 * ‖((f - g).val : G → ℂ) x‖ ^ 2 *
            (2 * (‖(f.val : G → ℂ) x‖ ^ (2 * (p - 1)) + ‖(g.val : G → ℂ) x‖ ^ (2 * (p - 1)))) :=
          mul_le_mul_of_nonneg_left h_sq2 (by positivity)
      _ = (2 * p ^ 2) * (‖((f - g).val : G → ℂ) x‖ ^ 2 *
            (‖(f.val : G → ℂ) x‖ ^ (2 * (p - 1)) + ‖(g.val : G → ℂ) x‖ ^ (2 * (p - 1)))) := by
          ring
  have h_l2_sq : ‖powerNonlinearity h hn hp1 hp_top f - powerNonlinearity h hn hp1 hp_top g‖ ^ 2 ≤
      (2 * p * CGN ^ p * ‖f - g‖ * (‖f‖ ^ (p - 1) + ‖g‖ ^ (p - 1))) ^ 2 := by
    have hmem_fn_sub : MemLp
        ((powerNonlinearity h hn hp1 hp_top f : G → ℂ) -
         (powerNonlinearity h hn hp1 hp_top g : G → ℂ))
        2 (TauCeti.haarProb G) :=
      (Lp.memLp (powerNonlinearity h hn hp1 hp_top f)).sub
        (Lp.memLp (powerNonlinearity h hn hp1 hp_top g))
    have hnorm_eq :
        ‖powerNonlinearity h hn hp1 hp_top f - powerNonlinearity h hn hp1 hp_top g‖ ^ 2 =
        ∫ x, ‖(powerNonlinearity h hn hp1 hp_top f - powerNonlinearity h hn hp1 hp_top g : G → ℂ)
          x‖ ^ (2 : ℝ) ∂TauCeti.haarProb G := by
      rw [Lp.norm_def,
        eLpNorm_congr_ae (Lp.coeFn_sub (powerNonlinearity h hn hp1 hp_top f)
          (powerNonlinearity h hn hp1 hp_top g)),
        hmem_fn_sub.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
        ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
          Real.rpow_nonneg (norm_nonneg _) _) _), ← Real.rpow_natCast,
        ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      norm_num
    rw [hnorm_eq]
    have h_rhs_int : Integrable (fun x : G ↦
        (2 * p ^ 2) * (‖((f - g).val : G → ℂ) x‖ ^ (2 : ℝ) *
          (‖(f.val : G → ℂ) x‖ ^ (2 * (p - 1)) + ‖(g.val : G → ℂ) x‖ ^ (2 * (p - 1)))))
        (TauCeti.haarProb G) := by
      have h_conj : p.HolderConjugate (p / (p - 1)) := by
        rw [Real.holderConjugate_iff]; refine ⟨hp1, ?_⟩; field_simp [sub_ne_zero.mpr hp1.ne']; ring
      have hq_pos : 0 < p / (p - 1) := div_pos hp_pos (sub_pos.mpr hp1)
      have : (ENNReal.ofReal p).HolderTriple (ENNReal.ofReal (p / (p - 1))) 1 := by
        refine ⟨?_⟩
        rw [inv_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_inv_of_pos hp_pos,
          ← ENNReal.ofReal_inv_of_pos hq_pos,
          ← ENNReal.ofReal_add (inv_nonneg.mpr hp_pos.le) (inv_nonneg.mpr hq_pos.le),
          h_conj.inv_add_inv_eq_one]
      have hu2 := memLp_norm_sq_of_memLp_two_mul hp1 hfg_2p
      exact (hu2.integrable_mul
        ((memLp_norm_rpow_sub_of_memLp_two_mul hp1 hf_2p).add
          (memLp_norm_rpow_sub_of_memLp_two_mul hp1 hg_2p))).const_mul _
    have h_int_mono : ∫ x, ‖(powerNonlinearity h hn hp1 hp_top f -
        powerNonlinearity h hn hp1 hp_top g : G → ℂ) x‖ ^ (2 : ℝ) ∂TauCeti.haarProb G ≤
        (2 * p ^ 2) * ∫ x, ‖((f - g).val : G → ℂ) x‖ ^ (2 : ℝ) *
          (‖(f.val : G → ℂ) x‖ ^ (2 * (p - 1)) + ‖(g.val : G → ℂ) x‖ ^ (2 * (p - 1)))
          ∂TauCeti.haarProb G := by
      rw [← integral_const_mul]
      have h_lhs_int : Integrable (fun x : G ↦
          ‖(powerNonlinearity h hn hp1 hp_top f - powerNonlinearity h hn hp1 hp_top g : G → ℂ)
            x‖ ^ (2 : ℝ)) (TauCeti.haarProb G) := by
        simpa [ENNReal.toReal_ofNat] using
          hmem_fn_sub.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0)
            (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      exact integral_mono_ae h_lhs_int h_rhs_int h_pt
    have h_holder := holder_sq_rpow_sum_le hp1 hfg_2p hf_2p hg_2p
    have h_pow_sum : (‖f‖ ^ (p - 1)) ^ 2 + (‖g‖ ^ (p - 1)) ^ 2 ≤
        (‖f‖ ^ (p - 1) + ‖g‖ ^ (p - 1)) ^ 2 := by
      nlinarith [Real.rpow_nonneg (norm_nonneg f) (p - 1),
        Real.rpow_nonneg (norm_nonneg g) (p - 1)]
    have h_f_2p1 : (CGN * ‖f‖) ^ (2 * (p - 1)) = (CGN ^ (p - 1)) ^ 2 * (‖f‖ ^ (p - 1)) ^ 2 := by
      rw [Real.mul_rpow hCGN_pos.le (norm_nonneg f), ← Real.rpow_natCast (CGN ^ (p - 1)),
        ← Real.rpow_natCast (‖f‖ ^ (p - 1)), ← Real.rpow_mul hCGN_pos.le,
        ← Real.rpow_mul (norm_nonneg f)]
      push_cast; rw [mul_comm (p - 1) 2]
    have h_g_2p1 : (CGN * ‖g‖) ^ (2 * (p - 1)) = (CGN ^ (p - 1)) ^ 2 * (‖g‖ ^ (p - 1)) ^ 2 := by
      rw [Real.mul_rpow hCGN_pos.le (norm_nonneg g), ← Real.rpow_natCast (CGN ^ (p - 1)),
        ← Real.rpow_natCast (‖g‖ ^ (p - 1)), ← Real.rpow_mul hCGN_pos.le,
        ← Real.rpow_mul (norm_nonneg g)]
      push_cast; rw [mul_comm (p - 1) 2]
    have h_cgn_p : CGN * CGN ^ (p - 1) = CGN ^ p := by
      conv_lhs => lhs; rw [← Real.rpow_one CGN]
      rw [← Real.rpow_add hCGN_pos]; ring_nf
    calc ∫ x, ‖(powerNonlinearity h hn hp1 hp_top f -
            powerNonlinearity h hn hp1 hp_top g : G → ℂ) x‖ ^ (2 : ℝ) ∂TauCeti.haarProb G
        ≤ (2 * p ^ 2) * ∫ x, ‖((f - g).val : G → ℂ) x‖ ^ (2 : ℝ) *
            (‖(f.val : G → ℂ) x‖ ^ (2 * (p - 1)) + ‖(g.val : G → ℂ) x‖ ^ (2 * (p - 1)))
            ∂TauCeti.haarProb G := h_int_mono
      _ ≤ (2 * p ^ 2) * (2 * ((∫ x, ‖((f - g).val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^
            (1 / (2 * p))) ^ 2 *
          (((∫ x, ‖(f.val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 * p))) ^
            (2 * (p - 1)) +
           ((∫ x, ‖(g.val : G → ℂ) x‖ ^ (2 * p) ∂TauCeti.haarProb G) ^ (1 / (2 * p))) ^
            (2 * (p - 1)))) :=
          mul_le_mul_of_nonneg_left h_holder (by positivity)
      _ ≤ (2 * p ^ 2) * (2 * (CGN * ‖f - g‖) ^ 2 *
            ((CGN * ‖f‖) ^ (2 * (p - 1)) + (CGN * ‖g‖) ^ (2 * (p - 1)))) := by
          gcongr
      _ = 4 * p ^ 2 * (CGN * CGN ^ (p - 1)) ^ 2 * ‖f - g‖ ^ 2 *
            ((‖f‖ ^ (p - 1)) ^ 2 + (‖g‖ ^ (p - 1)) ^ 2) := by
          rw [h_f_2p1, h_g_2p1]; ring
      _ ≤ 4 * p ^ 2 * (CGN ^ p) ^ 2 * ‖f - g‖ ^ 2 *
            (‖f‖ ^ (p - 1) + ‖g‖ ^ (p - 1)) ^ 2 := by
          rw [h_cgn_p]
          exact mul_le_mul_of_nonneg_left h_pow_sum (by positivity)
      _ = (2 * p * CGN ^ p * ‖f - g‖ * (‖f‖ ^ (p - 1) + ‖g‖ ^ (p - 1))) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h_l2_sq

end NonlinearEstimates

end Papers.arxiv_2207_06645
