module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shtoff, "Efficient algorithms for
   implementing incremental proximal-point methods", arXiv:2205.01457 (v1),
   https://arxiv.org/abs/2205.01457. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Data.EReal.Lattice
import PaperLib.Optimization.Convex.FenchelRockafellar
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Convex Duality and Convex-onto-Linear Proximal Reduction

Formalization of convex duality for linearly constrained extended-real programs and the
one-dimensional dual reduction for the proximal operator of a convex function composed with an
affine functional, under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01457

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

/-! ### Linearly constrained primal and dual programs -/

section LinearlyConstrained

variable {m n : ℕ}

/-- The Lagrangian `f x + ⟪s, A x - b⟫` associated with minimizing `f` subject to `A x = b`. -/
def linConstrLagrangian (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin m)) : EReal :=
  f x + ((⟪s, A.toEuclideanLin x - b⟫ : ℝ) : EReal)

/-- Unapplied defining formula for `linConstrLagrangian`. -/
theorem linConstrLagrangian_def (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    linConstrLagrangian f A b = fun x s ↦ f x + ((⟪s, A.toEuclideanLin x - b⟫ : ℝ) : EReal) :=
  (rfl)

/-- Evaluation formula for `linConstrLagrangian`. -/
@[simp] theorem linConstrLagrangian_apply (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin m)) :
    linConstrLagrangian f A b x s = f x + ((⟪s, A.toEuclideanLin x - b⟫ : ℝ) : EReal) :=
  (rfl)

/-- The Lagrangian dual objective `s ↦ ⨅ x, linConstrLagrangian f A b x s`. -/
def linConstrDualObj (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (s : EuclideanSpace ℝ (Fin m)) : EReal :=
  ⨅ x, linConstrLagrangian f A b x s

/-- Unapplied defining formula for `linConstrDualObj`. -/
theorem linConstrDualObj_def (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    linConstrDualObj f A b = fun s ↦ ⨅ x, linConstrLagrangian f A b x s :=
  (rfl)

/-- Infimum representation of `linConstrDualObj` in terms of `linConstrLagrangian`. -/
theorem linConstrDualObj_eq_iInf (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (s : EuclideanSpace ℝ (Fin m)) :
    linConstrDualObj f A b s = ⨅ x, linConstrLagrangian f A b x s :=
  (rfl)

/-- Expanded infimum formula for `linConstrDualObj`. -/
@[simp] theorem linConstrDualObj_apply (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (s : EuclideanSpace ℝ (Fin m)) :
    linConstrDualObj f A b s = ⨅ x, (f x + ((⟪s, A.toEuclideanLin x - b⟫ : ℝ) : EReal)) :=
  (rfl)

/-- Upper bound on `linConstrDualObj` from evaluating the Lagrangian at any primal point. -/
theorem linConstrDualObj_le (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin m)) :
    linConstrDualObj f A b s ≤ linConstrLagrangian f A b x s :=
  iInf_le (fun z ↦ linConstrLagrangian f A b z s) x

/-- Lower-bound characterization of `linConstrDualObj`. -/
theorem le_linConstrDualObj_iff {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {s : EuclideanSpace ℝ (Fin m)} {c : EReal} :
    c ≤ linConstrDualObj f A b s ↔ ∀ x, c ≤ linConstrLagrangian f A b x s :=
  le_iInf_iff

/-- The primal optimal value `⨅ x (_ : A x = b), f x` in `EReal`. -/
def linConstrPrimalVal (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : EReal :=
  ⨅ (x : EuclideanSpace ℝ (Fin n)) (_ : A.toEuclideanLin x = b), f x

/-- Defining formula for `linConstrPrimalVal`. -/
theorem linConstrPrimalVal_def (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    linConstrPrimalVal f A b =
      ⨅ (x : EuclideanSpace ℝ (Fin n)) (_ : A.toEuclideanLin x = b), f x :=
  (rfl)

/-- Any feasible point bounds `linConstrPrimalVal` from above. -/
theorem linConstrPrimalVal_le {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = b) :
    linConstrPrimalVal f A b ≤ f x :=
  iInf₂_le x hx

/-- Lower-bound characterization of `linConstrPrimalVal`. -/
@[simp] theorem le_linConstrPrimalVal_iff {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {c : EReal} :
    c ≤ linConstrPrimalVal f A b ↔ ∀ x, A.toEuclideanLin x = b → c ≤ f x :=
  le_iInf₂_iff

/-- The extended-real hypograph of `linConstrDualObj f A b` is convex. -/
theorem convex_hypograph_linConstrDualObj (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin m) × ℝ |
      (p.2 : EReal) ≤ linConstrDualObj f A b p.1} := by
  intro p hp q hq a₁ a₂ ha₁ ha₂ hsum
  simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
    le_linConstrDualObj_iff] at hp hq ⊢
  intro x; rcases eq_or_ne (f x) ⊤ with hx_top | hx_top
  · simp [linConstrLagrangian_apply, hx_top]
  have hx_bot : f x ≠ ⊥ := fun hb ↦ by have h0 := hp x; simp [linConstrLagrangian_apply, hb] at h0
  have h1 := hp x; have h2 := hq x
  rw [linConstrLagrangian_apply, ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h1 h2
  rw [linConstrLagrangian_apply, ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_add,
    EReal.coe_le_coe_iff, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith [show a₁ * (f x).toReal + a₂ * (f x).toReal = (f x).toReal by
    rw [← add_mul, hsum, one_mul]]

/-- The real-valued dual objective `s ↦ (linConstrDualObj f A b s).toReal` is concave on its
effective domain `{s | linConstrDualObj f A b s ≠ ⊥}`. -/
theorem concaveOn_linConstrDualObj (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    ConcaveOn ℝ {s | linConstrDualObj f A b s ≠ ⊥}
      (fun s ↦ (linConstrDualObj f A b s).toReal) := by
  by_cases hbot : ∃ x, f x = ⊥
  · obtain ⟨x, hx⟩ := hbot
    have hdom : {s | linConstrDualObj f A b s ≠ ⊥} = ∅ := by
      ext s; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
      exact le_bot_iff.1 ((linConstrDualObj_le f A b x s).trans (by simp [hx]))
    rw [hdom]; exact ⟨convex_empty, by simp⟩
  push Not at hbot
  by_cases htop : ∀ x, f x = ⊤
  · have hq : ∀ s, linConstrDualObj f A b s = ⊤ := fun s ↦ by simp [linConstrDualObj_apply, htop]
    have hdom : {s | linConstrDualObj f A b s ≠ ⊥} = Set.univ :=
      Set.eq_univ_iff_forall.2 fun s ↦ by rw [mem_ofPred_eq, hq s]; simp
    have h0 (s : EuclideanSpace ℝ (Fin m)) : (linConstrDualObj f A b s).toReal = 0 := by
      rw [hq s]; rfl
    rw [hdom]; refine ⟨convex_univ, fun x _ y _ a₁ a₂ _ _ _ ↦ ?_⟩
    dsimp only; rw [h0 x, h0 y, h0 (a₁ • x + a₂ • y)]; norm_num
  push Not at htop; obtain ⟨x₀, hx₀⟩ := htop
  have hne_top : ∀ s, linConstrDualObj f A b s ≠ ⊤ := fun s ↦
    ne_top_of_le_ne_top (EReal.add_ne_top hx₀ (EReal.coe_ne_top _)) (linConstrDualObj_le f A b x₀ s)
  have hhypo := convex_hypograph_linConstrDualObj f A b
  refine ⟨fun s₁ hs₁ s₂ hs₂ a₁ a₂ ha₁ ha₂ hsum ↦ ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
    (hhypo (x := (s₁, _)) (y := (s₂, _)) (EReal.coe_toReal (hne_top s₁) hs₁).le
      (EReal.coe_toReal (hne_top s₂) hs₂).le ha₁ ha₂ hsum),
    fun s₁ hs₁ s₂ hs₂ a₁ a₂ ha₁ ha₂ hsum ↦ ?_⟩
  have hc := hhypo (x := (s₁, _)) (y := (s₂, _)) (EReal.coe_toReal (hne_top s₁) hs₁).le
    (EReal.coe_toReal (hne_top s₂) hs₂).le ha₁ ha₂ hsum
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
    mem_ofPred_eq] at hc
  rwa [← EReal.coe_toReal (hne_top _) (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hc),
    EReal.coe_le_coe_iff] at hc

/-- Weak duality: `linConstrDualObj f A b s ≤ linConstrPrimalVal f A b` for every `s`. -/
theorem linConstrDualObj_le_linConstrPrimalVal (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (s : EuclideanSpace ℝ (Fin m)) :
    linConstrDualObj f A b s ≤ linConstrPrimalVal f A b :=
  le_linConstrPrimalVal_iff.2 fun x hx ↦
    (linConstrDualObj_le f A b x s).trans (by simp [linConstrLagrangian_apply, hx])

/-- Weak duality in supremum form. -/
theorem iSup_linConstrDualObj_le_linConstrPrimalVal (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    (⨆ s, linConstrDualObj f A b s) ≤ linConstrPrimalVal f A b :=
  iSup_le fun s ↦ linConstrDualObj_le_linConstrPrimalVal f A b s

end LinearlyConstrained

/-! ### Strong duality under relative-interior qualification -/

section StrongDuality

variable {m n : ℕ}

private lemma eq_coe_of_ne_top_ne_bot {z : EReal} (htop : z ≠ ⊤) (hbot : z ≠ ⊥) : ∃ r : ℝ, z = r :=
  ⟨z.toReal, (EReal.coe_toReal htop hbot).symm⟩

private lemma lsc_le_of_tendsto {X : Type*} [TopologicalSpace X] {g : X → EReal}
    (hg_lsc : LowerSemicontinuous g) {x : ℕ → X} {y : X} {r : ℕ → ℝ} {r₀ : ℝ}
    (hx : Tendsto x atTop (𝓝 y)) (hr : Tendsto r atTop (𝓝 r₀))
    (hle : ∀ k, g (x k) ≤ (r k : EReal)) : g y ≤ (r₀ : EReal) := by
  by_contra! hgt
  obtain ⟨t, ht0, htg⟩ := EReal.lt_iff_exists_real_btwn.1 hgt
  obtain ⟨k, hk1, hk2⟩ := ((hx.eventually ((hg_lsc.isOpen_preimage (t : EReal)).mem_nhds htg)).and
    (hr.eventually (Iio_mem_nhds (EReal.coe_lt_coe_iff.1 ht0)))).exists
  linarith [EReal.coe_lt_coe_iff.1 (hk1.trans_le (hle k))]

private lemma lsc_add_continuous_coe {X : Type*} [TopologicalSpace X] {f : X → EReal}
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ x, f x ≠ ⊥) {q : X → ℝ} (hq : Continuous q) :
    LowerSemicontinuous fun x ↦ f x + (q x : EReal) := by
  intro x t hxt
  rcases eq_or_ne t ⊥ with rfl | ht_bot
  · exact Filter.Eventually.of_forall fun y ↦
      bot_lt_iff_ne_bot.2 (EReal.add_ne_bot_iff.2 ⟨hf_bot y, EReal.coe_ne_bot _⟩)
  have ht_top : t ≠ ⊤ := ne_top_of_lt hxt
  rw [← EReal.coe_toReal ht_top ht_bot] at hxt ⊢
  have hlt : ((t.toReal - q x : ℝ) : EReal) < f x := by
    by_contra! hle
    have h1 := add_le_add hle (le_rfl (a := (q x : EReal)))
    rw [← EReal.coe_add, sub_add_cancel] at h1; exact hxt.not_ge h1
  obtain ⟨r', hr', hrf⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  rw [EReal.coe_lt_coe_iff] at hr'
  have hlt' : t.toReal - r' < q x := by linarith
  filter_upwards [hf_lsc x r' hrf, hq.continuousAt.eventually (Ioi_mem_nhds hlt')] with y hy1 hy2
  have hsum_lt : (t.toReal : EReal) < ((r' + q y : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.2 (by linarith [mem_Ioi.1 hy2])
  exact hsum_lt.trans_le ((EReal.coe_add r' (q y)).le.trans (add_le_add hy1.le le_rfl))

private lemma convex_epigraph_add_real {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → EReal} {q : E → ℝ} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hq : ConvexOn ℝ Set.univ q) :
    Convex ℝ {p : E × ℝ | f p.1 + (q p.1 : EReal) ≤ (p.2 : EReal)} := by
  intro p hp q' hq' a₁ a₂ ha₁ ha₂ hsum
  have hshift (x : E) (r : ℝ) (hx : f x + (q x : EReal) ≤ (r : EReal)) :
      (x, r - q x) ∈ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    have h1 := add_le_add hx (le_rfl (a := ((-q x : ℝ) : EReal)))
    rwa [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero,
      ← EReal.coe_add, ← sub_eq_add_neg] at h1
  have h2 := add_le_add (hf (hshift p.1 p.2 hp) (hshift q'.1 q'.2 hq') ha₁ ha₂ hsum)
    (le_rfl (a := ((q (a₁ • p.1 + a₂ • q'.1) : ℝ) : EReal)))
  refine h2.trans ?_; rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hq_le := hq.2 (mem_univ p.1) (mem_univ q'.1) ha₁ ha₂ hsum
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hq_le ⊢; linarith

private lemma nhds_zero_upper_bound_of_mem_intrinsicInterior
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → EReal} (hg_bot : ∀ v, g v ≠ ⊥)
    (hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)})
    (h0_int : (0 : E) ∈ intrinsicInterior ℝ {v | g v ≠ ⊤}) :
    let V : Submodule ℝ E := (affineSpan ℝ {v | g v ≠ ⊤}).direction
    ∃ (U : Set V) (M : ℝ), U ∈ 𝓝 (0 : V) ∧ ∀ v ∈ U, g (v : E) ≤ (M : EReal) := by
  intro V
  have h0_span := subset_affineSpan ℝ _ (intrinsicInterior_subset h0_int)
  obtain ⟨y, hy_int, hy_eq⟩ := mem_intrinsicInterior.1 h0_int
  have hU_aff : ((↑) ⁻¹' {v | g v ≠ ⊤} : Set (affineSpan ℝ {v | g v ≠ ⊤})) ∈ 𝓝 y :=
    mem_interior_iff_mem_nhds.1 hy_int
  rw [nhds_induced] at hU_aff
  obtain ⟨W, hW_nhds, hW_sub⟩ := Filter.mem_comap.1 hU_aff
  have hU₀_dom : ((↑) : V → E) ⁻¹' W ⊆ {v : V | g (v : E) ≠ ⊤} := fun v hv ↦
    hW_sub (a := ⟨v.1, by simpa using AffineSubspace.vadd_mem_of_mem_direction v.2 h0_span⟩) hv
  have hgV_conv : Convex ℝ {p : V × ℝ | g (p.1 : E) ≤ (p.2 : EReal)} :=
    fun p hp q hq a₁ a₂ ha₁ ha₂ hsum ↦ by
      simpa using hg_conv (x := ((p.1 : E), p.2)) (y := ((q.1 : E), q.2)) hp hq ha₁ ha₂ hsum
  have hS_int : (0 : V) ∈ interior {v : V | g (v : E) ≠ ⊤} := mem_interior_iff_mem_nhds.2
    (mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (show W ∈ 𝓝 (0 : E) from hy_eq ▸ hW_nhds)) hU₀_dom)
  have hcont0 : ContinuousAt (fun v : V ↦ (g (v : E)).toReal) (0 : V) :=
    (TauCeti.convexOn_toReal (f := fun v : V ↦ g (v : E)) hgV_conv (fun v : V ↦ hg_bot v))
      |>.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hS_int)
  refine ⟨interior {v : V | g (v : E) ≠ ⊤} ∩
      (fun v : V ↦ (g (v : E)).toReal) ⁻¹' Set.Iio ((g (0 : E)).toReal + 1),
    (g (0 : E)).toReal + 1,
    Filter.inter_mem (isOpen_interior.mem_nhds hS_int)
      (hcont0.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _))),
    fun v hv ↦ ?_⟩
  rw [← EReal.coe_toReal (interior_subset hv.1) (hg_bot v), EReal.coe_le_coe_iff]
  exact (mem_Iio.1 hv.2).le

private lemma exists_dualVec_of_ker_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (φ : V →ₗ[ℝ] ℝ)
    (hker : ∀ k : V, (k : EuclideanSpace ℝ (Fin n)) ∈ LinearMap.ker A.toEuclideanLin → φ k = 0) :
    ∃ sStar : EuclideanSpace ℝ (Fin m),
      ∀ v : V, φ v = ⟪sStar, A.toEuclideanLin (v : EuclideanSpace ℝ (Fin n))⟫ := by
  let B : V →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := A.toEuclideanLin.domRestrict V
  have hkerB : LinearMap.ker B ≤ LinearMap.ker φ := fun v hv ↦ hker v (by simpa [B] using hv)
  let ψ₀ : LinearMap.range B →ₗ[ℝ] ℝ :=
    ((LinearMap.ker B).liftQ φ hkerB).comp B.quotKerEquivRange.symm.toLinearMap
  let ψ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ :=
    ψ₀.comp (LinearMap.range B).orthogonalProjectionOnto.toLinearMap
  refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ψ.toContinuousLinearMap,
    fun v ↦ ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]; symm
  change ψ₀ ((LinearMap.range B).orthogonalProjectionOnto (B v)) = φ v
  let wB : LinearMap.range B := ⟨B v, LinearMap.mem_range_self B v⟩
  rw [show B v = (wB : EuclideanSpace ℝ (Fin m)) from rfl,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self wB]
  change (LinearMap.ker B).liftQ φ hkerB
    (B.quotKerEquivRange.symm ⟨B v, LinearMap.mem_range_self B v⟩) = φ v
  rw [LinearMap.quotKerEquivRange_symm_apply_image]; rfl

/-- Strong duality attainment for linearly constrained convex programs under relative-interior
qualification: there exists a dual maximizer `sStar` achieving zero duality gap. -/
theorem strongDuality_attainment {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hf_bot : ∀ x, f x ≠ ⊥)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hopt_bot : linConstrPrimalVal f A b ≠ ⊥)
    (hqual : ∃ xHat ∈ intrinsicInterior ℝ {x | f x ≠ ⊤}, A.toEuclideanLin xHat = b) :
    ∃ sStar : EuclideanSpace ℝ (Fin m),
      linConstrDualObj f A b sStar = linConstrPrimalVal f A b ∧
        IsMaxOn (linConstrDualObj f A b) Set.univ sStar := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨xHat, hxHat_int, hxHat_eq⟩ := hqual
  let g : E → EReal := fun v ↦ f (xHat + v)
  have hg_bot : ∀ v, g v ≠ ⊥ := fun v ↦ hf_bot (xHat + v)
  have hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} := by
    intro p hp q hq a₁ a₂ ha₁ ha₂ hsum
    have hid : a₁ • (xHat + p.1) + a₂ • (xHat + q.1) = xHat + (a₁ • p.1 + a₂ • q.1) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hsum, one_smul]
    change f (xHat + (a₁ • p.1 + a₂ • q.1)) ≤ ((a₁ * p.2 + a₂ * q.2 : ℝ) : EReal)
    rw [← hid]; exact hf_conv (x := (xHat + p.1, p.2)) (y := (xHat + q.1, q.2)) hp hq ha₁ ha₂ hsum
  have hdom_eq : {v : E | g v ≠ ⊤} =
      (ContinuousAffineEquiv.vaddConst ℝ (-xHat)) '' {x : E | f x ≠ ⊤} := by
    ext v
    simp only [mem_ofPred_eq, mem_image, ContinuousAffineEquiv.vaddConst_apply, vadd_eq_add, g]
    exact ⟨fun hv ↦ ⟨xHat + v, hv, by abel⟩, fun ⟨x, hx, h⟩ ↦ by
      rw [mem_ofPred_eq] at hx; subst h; simpa [add_comm, add_left_comm, add_assoc] using hx⟩
  have h0_int : (0 : E) ∈ intrinsicInterior ℝ {v : E | g v ≠ ⊤} := by
    rw [hdom_eq, ContinuousAffineEquiv.intrinsicInterior_image]
    exact ⟨xHat, hxHat_int, by simp [ContinuousAffineEquiv.vaddConst_apply]⟩
  have h0_span := subset_affineSpan ℝ _ (intrinsicInterior_subset h0_int)
  let V : Submodule ℝ E := (affineSpan ℝ {v : E | g v ≠ ⊤}).direction
  obtain ⟨U, M, hU_nhds, hgU⟩ :=
    nhds_zero_upper_bound_of_mem_intrinsicInterior hg_bot hg_conv h0_int
  let K : Submodule ℝ E := V ⊓ LinearMap.ker A.toEuclideanLin
  let ι : K →L[ℝ] V := (Submodule.inclusion inf_le_left).toContinuousLinearMap
  let gV : V → EReal := fun v ↦ g (v : E)
  have hgV_conv : Convex ℝ {p : V × ℝ | gV p.1 ≤ (p.2 : EReal)} :=
    fun p hp q hq a₁ a₂ ha₁ ha₂ hsum ↦ by
      change g (a₁ • (p.1 : E) + a₂ • (q.1 : E)) ≤ ((a₁ * p.2 + a₂ * q.2 : ℝ) : EReal)
      exact hg_conv (x := ((p.1 : E), p.2)) (y := ((q.1 : E), q.2)) hp hq ha₁ ha₂ hsum
  have h0_conv : Convex ℝ {p : K × ℝ | (0 : EReal) ≤ (p.2 : EReal)} :=
    fun p hp q hq a₁ a₂ ha₁ ha₂ _ ↦ by
      simp only [mem_ofPred_eq, EReal.coe_nonneg] at hp hq ⊢
      exact add_nonneg (mul_nonneg ha₁ hp) (mul_nonneg ha₂ hq)
  have h0_dom : gV 0 ≠ ⊤ := intrinsicInterior_subset h0_int
  have hqual_FR : TauCeti.HasFenchelQualification (0 : K → EReal) gV ι := by
    rw [TauCeti.hasFenchelQualification_iff]
    exact ⟨fun _ ↦ EReal.zero_ne_bot, fun v ↦ hg_bot (v : E), 0, U, M,
      by simpa [ι] using hU_nhds, by simp, hgU⟩
  have hprimal_eq : TauCeti.fenchelPrimalVal (0 : K → EReal) gV ι = linConstrPrimalVal f A b := by
    rw [TauCeti.fenchelPrimalVal_zero_left]
    refine le_antisymm (le_linConstrPrimalVal_iff.2 fun x hx ↦ ?_) (le_iInf_iff.2 fun k ↦ ?_)
    · rcases eq_or_ne (f x) ⊤ with hx_top | hx_top
      · rw [hx_top]; exact le_top
      have hx_dom : x - xHat ∈ {v : E | g v ≠ ⊤} := by
        rw [mem_ofPred_eq]; simpa [g, sub_eq_add_neg, add_assoc] using hx_top
      have hx_K : x - xHat ∈ K :=
        ⟨by simpa using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hx_dom) h0_span,
          by change A.toEuclideanLin (x - xHat) = 0; rw [map_sub, hx, hxHat_eq, sub_self]⟩
      simpa [gV, g, ι] using iInf_le (fun k : K ↦ gV (ι k)) ⟨x - xHat, hx_K⟩
    · refine linConstrPrimalVal_le ?_
      change A.toEuclideanLin (xHat + (k : E)) = b
      rw [map_add, hxHat_eq, show A.toEuclideanLin (k : E) = 0 from k.2.2, add_zero]
  have hFR_bot : TauCeti.fenchelPrimalVal (0 : K → EReal) gV ι ≠ ⊥ := hprimal_eq ▸ hopt_bot
  obtain ⟨yStar, _, hyStar_eq⟩ :=
    TauCeti.exists_fenchelDual_attainment h0_conv hgV_conv hqual_FR hFR_bot
  have h0_conj_bot := TauCeti.fenchelConjugate_ne_bot (B := TauCeti.strongDualPairing)
    (f := (0 : K → EReal)) (x := (0 : K)) (by simp) (-yStar.comp ι)
  have hgV_conj_bot := TauCeti.fenchelConjugate_ne_bot (B := TauCeti.strongDualPairing)
    (f := gV) (x := (0 : V)) h0_dom yStar
  have h0_conj_ne_top : TauCeti.fenchelConjugate TauCeti.strongDualPairing (0 : K → EReal)
      (-yStar.comp ι) ≠ ⊤ := fun htop ↦ hFR_bot <| by
    rw [hyStar_eq, htop, EReal.top_add_of_ne_bot hgV_conj_bot, EReal.neg_top]
  have hyStar_ker : ∀ k : K, yStar (ι k) = 0 := fun k ↦ by
    by_contra hk_ne
    obtain ⟨k', hk'⟩ : ∃ k' : K, 0 < -yStar (ι k') :=
      lt_or_gt_of_ne hk_ne |>.elim (fun h ↦ ⟨k, neg_pos.2 h⟩) (fun h ↦ ⟨-k, by simpa using h⟩)
    set C := (TauCeti.fenchelConjugate TauCeti.strongDualPairing (0 : K → EReal)
      (-yStar.comp ι)).toReal
    have hsub := TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing (0 : K → EReal)
      (((C + 1) / (-yStar (ι k'))) • k') (-yStar.comp ι)
    rw [TauCeti.strongDualPairing_apply, neg_apply, ContinuousLinearMap.comp_apply, map_smul,
      map_smul, smul_eq_mul, Pi.zero_apply, sub_zero,
      ← EReal.coe_toReal h0_conj_ne_top h0_conj_bot, EReal.coe_le_coe_iff] at hsub
    have hne' : yStar (ι k') ≠ 0 := by linarith
    have hmul : -((C + 1) / -yStar (ι k') * yStar (ι k')) = C + 1 := by field_simp [hne']
    rw [hmul] at hsub; linarith
  have h0_conj_zero : TauCeti.fenchelConjugate TauCeti.strongDualPairing (0 : K → EReal)
      (-yStar.comp ι) = 0 :=
    le_antisymm (TauCeti.fenchelConjugate_le (B := TauCeti.strongDualPairing)
        (f := (0 : K → EReal)) (fun k ↦ by simp [hyStar_ker k]))
      (by simpa using (TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing
        (0 : K → EReal) (0 : K) (-yStar.comp ι)))
  rw [h0_conj_zero, zero_add, hprimal_eq] at hyStar_eq
  obtain ⟨sStar, hsStar⟩ := exists_dualVec_of_ker_le A V (-yStar.toLinearMap) fun k hk ↦ by
    change -yStar k = 0; rw [show k = ι ⟨(k : E), ⟨k.2, hk⟩⟩ from rfl, hyStar_ker, neg_zero]
  have heq : linConstrDualObj f A b sStar = linConstrPrimalVal f A b := by
    refine le_antisymm (linConstrDualObj_le_linConstrPrimalVal f A b sStar)
      (le_linConstrDualObj_iff.2 fun x ↦ ?_)
    rcases eq_or_ne (f x) ⊤ with hx_top | hx_top
    · simp [linConstrLagrangian_apply, hx_top]
    have hx_dom : x - xHat ∈ {v : E | g v ≠ ⊤} := by
      rw [mem_ofPred_eq]; simpa [g, sub_eq_add_neg, add_assoc] using hx_top
    let v : V := ⟨x - xHat, by
      simpa using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hx_dom) h0_span⟩
    have hinner : ⟪sStar, A.toEuclideanLin x - b⟫ = -yStar v := by
      rw [show A.toEuclideanLin x - b = A.toEuclideanLin (v : E) by
        rw [← show x - xHat = (v : E) from rfl, map_sub, hxHat_eq], ← hsStar v]; rfl
    have hneg := EReal.neg_le_neg_iff.2 (by
      simpa [TauCeti.strongDualPairing_apply] using
        TauCeti.sub_le_fenchelConjugate TauCeti.strongDualPairing gV v yStar)
    rw [EReal.neg_coe_sub, ← hyStar_eq, sub_eq_add_neg, ← EReal.coe_neg] at hneg
    simpa [linConstrLagrangian_apply, hinner, gV, g, v] using hneg
  exact ⟨sStar, heq, fun s _ ↦ heq ▸ linConstrDualObj_le_linConstrPrimalVal f A b s⟩

/-- Primal optimality characterization via feasibility and Lagrangian minimization. -/
theorem primal_optimal_iff_feasible_isMinOn_lagrangian
    {f : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hsStar : linConstrDualObj f A b sStar = linConstrPrimalVal f A b)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    (A.toEuclideanLin xStar = b ∧ ∀ x, A.toEuclideanLin x = b → f xStar ≤ f x) ↔
      A.toEuclideanLin xStar = b ∧
        IsMinOn (fun x ↦ linConstrLagrangian f A b x sStar) Set.univ xStar := by
  refine ⟨fun ⟨hf, hm⟩ ↦ ⟨hf, isMinOn_univ_iff.2 fun x ↦ ?_⟩, fun ⟨hf, hm⟩ ↦ ⟨hf, fun x hx ↦ ?_⟩⟩
  · calc linConstrLagrangian f A b xStar sStar = f xStar := by simp [linConstrLagrangian_apply, hf]
      _ ≤ linConstrPrimalVal f A b := le_linConstrPrimalVal_iff.2 hm
      _ = linConstrDualObj f A b sStar := hsStar.symm
      _ ≤ linConstrLagrangian f A b x sStar := linConstrDualObj_le f A b x sStar
  · simpa [linConstrLagrangian_apply, hf, hx] using isMinOn_univ_iff.1 hm x

private lemma isBounded_sublevel_of_unique_minimizer
    {g : EuclideanSpace ℝ (Fin n) → EReal} (hg_bot : ∀ x, g x ≠ ⊥)
    (hg_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | g p.1 ≤ (p.2 : EReal)})
    (hg_lsc : LowerSemicontinuous g) {xStar : EuclideanSpace ℝ (Fin n)} {r₀ : ℝ}
    (hx_val : g xStar = (r₀ : EReal)) (hx_uniq : ∀ x, g x ≤ (r₀ : EReal) → x = xStar) :
    Bornology.IsBounded {x : EuclideanSpace ℝ (Fin n) | g x ≤ ((r₀ + 1 : ℝ) : EReal)} := by
  by_contra hunb
  have hseq : ∀ k : ℕ, ∃ z : EuclideanSpace ℝ (Fin n),
      g z ≤ ((r₀ + 1 : ℝ) : EReal) ∧ ((k : ℝ) + 1) ≤ ‖z - xStar‖ := fun k ↦ by
    by_contra! hle
    refine hunb (Metric.isBounded_iff.2 ⟨2 * ((k : ℝ) + 1), fun x hx y hy ↦ ?_⟩)
    calc dist x y ≤ dist x xStar + dist xStar y := dist_triangle x xStar y
      _ = ‖x - xStar‖ + ‖y - xStar‖ := by rw [dist_eq_norm, dist_comm, dist_eq_norm]
      _ ≤ 2 * ((k : ℝ) + 1) := by linarith [hle x hx, hle y hy]
  choose z hz_val hz_norm using hseq
  let u : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (‖z k - xStar‖)⁻¹ • (z k - xStar)
  have hu_mem : ∀ k, u k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun k ↦ by
    have hpos : 0 < ‖z k - xStar‖ := lt_of_lt_of_le (by positivity) (hz_norm k)
    simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
  obtain ⟨d, hd_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).tendsto_subseq hu_mem
  have hd_ne : xStar + d ≠ xStar := fun h ↦ by
    have hd0 : d = 0 := by simpa using h
    have hd_norm : ‖d‖ = 1 := by simpa using hd_mem
    rw [hd0, norm_zero] at hd_norm; norm_num at hd_norm
  have htheta_lim : Tendsto (fun k ↦ r₀ + (‖z (φ k) - xStar‖)⁻¹) atTop (𝓝 r₀) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_mono (fun k ↦ hz_norm (φ k))
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)))
  have hupper : ∀ k : ℕ, g (xStar + u (φ k)) ≤ ((r₀ + (‖z (φ k) - xStar‖)⁻¹ : ℝ) : EReal) :=
    fun k ↦ by
      have hge1 : (1 : ℝ) ≤ ‖z (φ k) - xStar‖ := by
        have := hz_norm (φ k); have : (0 : ℝ) ≤ (φ k : ℝ) := Nat.cast_nonneg _; linarith
      let θ : ℝ := (‖z (φ k) - xStar‖)⁻¹
      have hpt : (1 - θ) • xStar + θ • z (φ k) = xStar + u (φ k) := by
        simp only [u, θ]; rw [sub_smul, one_smul, smul_sub, ← add_sub_assoc]; abel
      have hle := TauCeti.le_coe_of_convex_epigraph hg_conv (x := xStar) (y := z (φ k))
        (a := 1 - θ) (b := θ) (by simp [hx_val])
        (ne_top_of_le_ne_top (EReal.coe_ne_top _) (hz_val (φ k)))
        (sub_nonneg.2 (inv_le_one_of_one_le₀ hge1)) (by positivity) (by ring)
      rw [hpt, hx_val, EReal.toReal_coe] at hle
      have hz_toReal : (g (z (φ k))).toReal ≤ r₀ + 1 := by
        have hz' := hz_val (φ k)
        rwa [← EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hz') (hg_bot _),
          EReal.coe_le_coe_iff] at hz'
      have hθ : 0 ≤ θ := by positivity
      have hle' : (1 - θ) * r₀ + θ * (g (z (φ k))).toReal ≤ (1 - θ) * r₀ + θ * (r₀ + 1) := by
        nlinarith
      exact hle.trans (EReal.coe_le_coe_iff.2 (hle'.trans_eq (by dsimp [θ]; ring)))
  exact hd_ne (hx_uniq (xStar + d)
    (lsc_le_of_tendsto hg_lsc (tendsto_const_nhds.add hφ_lim) htheta_lim hupper))

/-- Primal optimality of any unique minimizer of `linConstrLagrangian f A b · sStar` under strong
duality and lower semicontinuity. -/
theorem primal_optimal_of_unique_lagrangian_minimizer
    {f : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {sStar : EuclideanSpace ℝ (Fin m)}
    (hf_bot : ∀ x, f x ≠ ⊥)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f)
    (hsStar : linConstrDualObj f A b sStar = linConstrPrimalVal f A b)
    (hopt_bot : linConstrPrimalVal f A b ≠ ⊥) (hopt_top : linConstrPrimalVal f A b ≠ ⊤)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hx_min : IsMinOn (fun x ↦ linConstrLagrangian f A b x sStar) Set.univ xStar)
    (hx_uniq : ∀ x, IsMinOn (fun y ↦ linConstrLagrangian f A b y sStar) Set.univ x → x = xStar) :
    A.toEuclideanLin xStar = b ∧ ∀ x, A.toEuclideanLin x = b → f xStar ≤ f x := by
  let g : EuclideanSpace ℝ (Fin n) → EReal := fun x ↦ linConstrLagrangian f A b x sStar
  have hg_bot : ∀ x, g x ≠ ⊥ := fun x ↦ EReal.add_ne_bot_iff.2 ⟨hf_bot x, EReal.coe_ne_bot _⟩
  have hlin_conv : ConvexOn ℝ Set.univ (fun x ↦ ⟪sStar, A.toEuclideanLin x - b⟫) :=
    ((innerₗ (EuclideanSpace ℝ (Fin m)) sStar).comp A.toEuclideanLin).convexOn convex_univ
      |>.sub (concaveOn_const (⟪sStar, b⟫) convex_univ) |>.congr fun x _ ↦ by
        simp [inner_sub_right]
  have hg_lsc : LowerSemicontinuous g := lsc_add_continuous_coe hf_lsc hf_bot
    (continuous_const.inner
      (A.toEuclideanLin.toContinuousLinearMap.continuous.sub continuous_const))
  obtain ⟨r₀, hr₀⟩ := eq_coe_of_ne_top_ne_bot hopt_top hopt_bot
  have hg_val : g xStar = (r₀ : EReal) := by
    have h1 : linConstrLagrangian f A b xStar sStar = linConstrDualObj f A b sStar :=
      le_antisymm (le_linConstrDualObj_iff.2 (isMinOn_univ_iff.1 hx_min))
        (linConstrDualObj_le f A b xStar sStar)
    change linConstrLagrangian f A b xStar sStar = (r₀ : EReal); rw [h1, hsStar, hr₀]
  have hg_uniq : ∀ x, g x ≤ (r₀ : EReal) → x = xStar := fun x hx ↦
    hx_uniq x (isMinOn_univ_iff.2 fun y ↦ hx.trans (hg_val.symm ▸ isMinOn_univ_iff.1 hx_min y))
  have hsub_bdd := isBounded_sublevel_of_unique_minimizer hg_bot
    (convex_epigraph_add_real hf_conv hlin_conv) hg_lsc hg_val hg_uniq
  have hseq : ∀ k : ℕ, ∃ x : EuclideanSpace ℝ (Fin n),
      A.toEuclideanLin x = b ∧ f x < ((r₀ + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := fun k ↦ by
    have hlt : linConstrPrimalVal f A b < ((r₀ + 1 / ((k : ℝ) + 1) : ℝ) : EReal) := by
      rw [hr₀, EReal.coe_lt_coe_iff]; linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := k)]
    rw [linConstrPrimalVal_def, iInf_lt_iff] at hlt
    obtain ⟨x, hlt'⟩ := hlt; rw [iInf_lt_iff] at hlt'
    obtain ⟨hx_f, hlt''⟩ := hlt'; exact ⟨x, hx_f, hlt''⟩
  choose x hx_feas hx_lt using hseq
  have hx_mem : ∀ k : ℕ, x k ∈ {z : EuclideanSpace ℝ (Fin n) | g z ≤ ((r₀ + 1 : ℝ) : EReal)} :=
    fun k ↦ by
      have hk1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
        (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      rw [mem_ofPred_eq, show g (x k) = f (x k) by simp [g, linConstrLagrangian_apply, hx_feas k]]
      exact (hx_lt k).le.trans (EReal.coe_le_coe_iff.2 (by linarith))
  obtain ⟨y, _, ψ, hψ_mono, hψ_lim⟩ := tendsto_subseq_of_bounded hsub_bdd hx_mem
  have hy_feas : A.toEuclideanLin y = b := by
    have hA_lim :=
      A.toEuclideanLin.toContinuousLinearMap.continuous.continuousAt.tendsto.comp hψ_lim
    rw [show (A.toEuclideanLin.toContinuousLinearMap ∘ x ∘ ψ) = fun _ ↦ b from
      funext fun k ↦ hx_feas (ψ k)] at hA_lim
    exact tendsto_nhds_unique hA_lim tendsto_const_nhds
  have hy_val : g y ≤ (r₀ : EReal) := lsc_le_of_tendsto hg_lsc hψ_lim (by
    simpa [Function.comp_def] using tendsto_const_nhds.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ_mono.tendsto_atTop)) fun k ↦ by
    simpa [g, linConstrLagrangian_apply, hx_feas (ψ k)] using (hx_lt (ψ k)).le
  rw [hg_uniq y hy_val] at hy_feas
  exact (primal_optimal_iff_feasible_isMinOn_lagrangian hsStar xStar).2 ⟨hy_feas, hx_min⟩

/-- **Strong duality** for linearly constrained closed proper convex programs under
relative-interior qualification: dual attainment, primal-optimal characterization, and primal
optimality of any unique Lagrangian minimizer. -/
theorem strongDuality {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hf_bot : ∀ x, f x ≠ ⊥)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hopt_bot : linConstrPrimalVal f A b ≠ ⊥)
    (hqual : ∃ xHat ∈ intrinsicInterior ℝ {x | f x ≠ ⊤}, A.toEuclideanLin xHat = b) :
    ∃ sStar : EuclideanSpace ℝ (Fin m),
      linConstrDualObj f A b sStar = linConstrPrimalVal f A b ∧
        IsMaxOn (linConstrDualObj f A b) Set.univ sStar ∧
        (∀ xStar, (A.toEuclideanLin xStar = b ∧ ∀ x, A.toEuclideanLin x = b → f xStar ≤ f x) ↔
          A.toEuclideanLin xStar = b ∧
            IsMinOn (fun x ↦ linConstrLagrangian f A b x sStar) Set.univ xStar) ∧
        (∀ xStar, IsMinOn (fun x ↦ linConstrLagrangian f A b x sStar) Set.univ xStar →
          (∀ x, IsMinOn (fun y ↦ linConstrLagrangian f A b y sStar) Set.univ x → x = xStar) →
          A.toEuclideanLin xStar = b ∧ ∀ x, A.toEuclideanLin x = b → f xStar ≤ f x) := by
  obtain ⟨sStar, hsStar_eq, hsStar_max⟩ := strongDuality_attainment hf_bot hf_conv hopt_bot hqual
  obtain ⟨xHat, hxHat_int, hxHat_feas⟩ := hqual
  have hopt_top : linConstrPrimalVal f A b ≠ ⊤ :=
    ne_top_of_le_ne_top (intrinsicInterior_subset hxHat_int) (linConstrPrimalVal_le hxHat_feas)
  exact ⟨sStar, hsStar_eq, hsStar_max,
    fun xStar ↦ primal_optimal_iff_feasible_isMinOn_lagrangian hsStar_eq xStar,
    fun xStar hx_min hx_uniq ↦ primal_optimal_of_unique_lagrangian_minimizer hf_bot hf_conv hf_lsc
      hsStar_eq hopt_bot hopt_top hx_min hx_uniq⟩

/-- Specialization of `strongDuality` when `f` has full effective domain `Set.univ`. -/
theorem strongDuality_of_dom_univ {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hf_bot : ∀ x, f x ≠ ⊥) (hf_top : ∀ x, f x ≠ ⊤)
    (hf_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hopt_bot : linConstrPrimalVal f A b ≠ ⊥)
    (hfeas : ∃ xHat, A.toEuclideanLin xHat = b) :
    ∃ sStar : EuclideanSpace ℝ (Fin m),
      linConstrDualObj f A b sStar = linConstrPrimalVal f A b ∧
        IsMaxOn (linConstrDualObj f A b) Set.univ sStar ∧
        (∀ xStar, (A.toEuclideanLin xStar = b ∧ ∀ x, A.toEuclideanLin x = b → f xStar ≤ f x) ↔
          A.toEuclideanLin xStar = b ∧
            IsMinOn (fun x ↦ linConstrLagrangian f A b x sStar) Set.univ xStar) ∧
        (∀ xStar, IsMinOn (fun x ↦ linConstrLagrangian f A b x sStar) Set.univ xStar →
          (∀ x, IsMinOn (fun y ↦ linConstrLagrangian f A b y sStar) Set.univ x → x = xStar) →
          A.toEuclideanLin xStar = b ∧ ∀ x, A.toEuclideanLin x = b → f xStar ≤ f x) := by
  obtain ⟨xHat, hxHat⟩ := hfeas
  have hdom : {x | f x ≠ ⊤} = Set.univ := by ext x; simp [hf_top x]
  exact strongDuality hf_bot hf_conv hf_lsc hopt_bot
    ⟨xHat, by rw [hdom]; exact interior_subset_intrinsicInterior (by simp), hxHat⟩

end StrongDuality

/-! ### Convex-onto-linear proximal operator and one-dimensional dual reduction -/

section ConvexOnLinear

variable {d : ℕ}

private lemma convex_epigraph_fenchelConjugate_real (h : ℝ → EReal) :
    Convex ℝ {p : ℝ × ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h p.1 ≤ (p.2 : EReal)} :=
  TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) h

private lemma biconjugate_eq_self_real {h : ℝ → EReal}
    (hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hh_lsc : LowerSemicontinuous h) (hh_bot : ∀ z, h z ≠ ⊥) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) h) = h :=
  TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hh_conv hh_lsc hh_bot

/-- The proximal subproblem objective `x ↦ h (⟪a, x⟫ + b) + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2`. -/
def cvxLinObj (h : ℝ → EReal) (a xₜ : EuclideanSpace ℝ (Fin d)) (b η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EReal :=
  h (⟪a, x⟫ + b) + (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal)

/-- Unapplied defining formula for `cvxLinObj`. -/
theorem cvxLinObj_def (h : ℝ → EReal) (a xₜ : EuclideanSpace ℝ (Fin d)) (b η : ℝ) :
    cvxLinObj h a xₜ b η = fun x ↦ h (⟪a, x⟫ + b) + (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal) :=
  (rfl)

/-- Evaluation formula for `cvxLinObj`. -/
@[simp] theorem cvxLinObj_apply (h : ℝ → EReal) (a xₜ : EuclideanSpace ℝ (Fin d)) (b η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    cvxLinObj h a xₜ b η x = h (⟪a, x⟫ + b) + (((1 / (2 * η)) * ‖x - xₜ‖ ^ 2 : ℝ) : EReal) :=
  (rfl)

/-- The one-dimensional dual objective for the convex-onto-linear proximal operator. -/
def cvxLinDual (h : ℝ → EReal) (a xₜ : EuclideanSpace ℝ (Fin d)) (b η s : ℝ) : EReal :=
  ((-(η * ‖a‖ ^ 2 / 2) * s ^ 2 + (⟪a, xₜ⟫ + b) * s : ℝ) : EReal) -
    TauCeti.fenchelConjugate (innerₗ ℝ) h s

/-- Unapplied defining formula for `cvxLinDual`. -/
theorem cvxLinDual_def (h : ℝ → EReal) (a xₜ : EuclideanSpace ℝ (Fin d)) (b η : ℝ) :
    cvxLinDual h a xₜ b η = fun s ↦
      ((-(η * ‖a‖ ^ 2 / 2) * s ^ 2 + (⟪a, xₜ⟫ + b) * s : ℝ) : EReal) -
        TauCeti.fenchelConjugate (innerₗ ℝ) h s :=
  (rfl)

/-- Evaluation formula for `cvxLinDual`. -/
@[simp] theorem cvxLinDual_apply (h : ℝ → EReal) (a xₜ : EuclideanSpace ℝ (Fin d)) (b η s : ℝ) :
    cvxLinDual h a xₜ b η s =
      ((-(η * ‖a‖ ^ 2 / 2) * s ^ 2 + (⟪a, xₜ⟫ + b) * s : ℝ) : EReal) -
        TauCeti.fenchelConjugate (innerₗ ℝ) h s :=
  (rfl)

/-- Auxiliary `(x, z)` objective `h z + (1 / (2 * η)) * ‖x - xₜ‖ ^ 2` on `Fin (d + 1)`. -/
def cvxLinAuxObj (h : ℝ → EReal) (xₜ : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin (d + 1))) : EReal :=
  let p := EuclideanSpace.finAddEquivProd w
  h (p.2 0) + (((1 / (2 * η)) * ‖p.1 - xₜ‖ ^ 2 : ℝ) : EReal)

/-- Unapplied defining formula for `cvxLinAuxObj`. -/
theorem cvxLinAuxObj_def (h : ℝ → EReal) (xₜ : EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    cvxLinAuxObj h xₜ η = fun w ↦
      h ((EuclideanSpace.finAddEquivProd w).2 0) +
        (((1 / (2 * η)) * ‖(EuclideanSpace.finAddEquivProd w).1 - xₜ‖ ^ 2 : ℝ) : EReal) :=
  (rfl)

/-- Evaluation formula for `cvxLinAuxObj`. -/
@[simp] theorem cvxLinAuxObj_apply (h : ℝ → EReal) (xₜ : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (w : EuclideanSpace ℝ (Fin (d + 1))) :
    cvxLinAuxObj h xₜ η w =
      h ((EuclideanSpace.finAddEquivProd w).2 0) +
        (((1 / (2 * η)) * ‖(EuclideanSpace.finAddEquivProd w).1 - xₜ‖ ^ 2 : ℝ) : EReal) :=
  (rfl)

/-- Auxiliary constraint matrix encoding `(x, z) ↦ ⟪a, x⟫ - z`. -/
def cvxLinAuxMat (a : EuclideanSpace ℝ (Fin d)) : Matrix (Fin 1) (Fin (d + 1)) ℝ :=
  Matrix.of fun _ j ↦ Fin.addCases (fun i ↦ a i) (fun _ ↦ -1) j

/-- Defining formula for `cvxLinAuxMat`. -/
theorem cvxLinAuxMat_def (a : EuclideanSpace ℝ (Fin d)) :
    cvxLinAuxMat a = Matrix.of fun _ j ↦ Fin.addCases (fun i ↦ a i) (fun _ ↦ -1) j :=
  (rfl)

/-- Evaluation of `cvxLinAuxMat` on the spatial columns. -/
@[simp] theorem cvxLinAuxMat_apply_castAdd (a : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    cvxLinAuxMat a 0 (Fin.castAdd 1 i) = a i := by simp [cvxLinAuxMat]

/-- Evaluation of `cvxLinAuxMat` on the auxiliary scalar column. -/
@[simp] theorem cvxLinAuxMat_apply_natAdd (a : EuclideanSpace ℝ (Fin d)) :
    cvxLinAuxMat a 0 (Fin.natAdd d 0) = -1 := by simp [cvxLinAuxMat]

/-- Auxiliary right-hand side vector encoding `-b` in `EuclideanSpace ℝ (Fin 1)`. -/
def cvxLinAuxRhs (b : ℝ) : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-b)

/-- Defining formula for `cvxLinAuxRhs`. -/
theorem cvxLinAuxRhs_def (b : ℝ) : cvxLinAuxRhs b = EuclideanSpace.single 0 (-b) := (rfl)

/-- Coordinate evaluation formula for `cvxLinAuxRhs`. -/
@[simp] theorem cvxLinAuxRhs_apply (b : ℝ) (i : Fin 1) : cvxLinAuxRhs b i = -b := by
  fin_cases i; simp [cvxLinAuxRhs]

/-- Action of `(cvxLinAuxMat a).toEuclideanLin` on `w : EuclideanSpace ℝ (Fin (d + 1))`. -/
@[simp] theorem cvxLinAuxMat_toEuclideanLin_apply (a : EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin 1) :
    (cvxLinAuxMat a).toEuclideanLin w i =
      ⟪a, (EuclideanSpace.finAddEquivProd w).1⟫ - (EuclideanSpace.finAddEquivProd w).2 0 := by
  fin_cases i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add, PiLp.inner_apply,
    mul_comm, sub_eq_add_neg]

/-- The auxiliary constrained primal value coincides with `⨅ x, cvxLinObj h a xₜ b η x`. -/
theorem cvxLinAux_primalVal_eq_iInf_cvxLinObj (h : ℝ → EReal)
    (a xₜ : EuclideanSpace ℝ (Fin d)) (b η : ℝ) :
    linConstrPrimalVal (cvxLinAuxObj h xₜ η) (cvxLinAuxMat a) (cvxLinAuxRhs b) =
      ⨅ x, cvxLinObj h a xₜ b η x := by
  refine le_antisymm (le_iInf_iff.2 fun x ↦ ?_) (le_linConstrPrimalVal_iff.2 fun w hw ↦ ?_)
  · let w := EuclideanSpace.finAddEquivProd.symm (x, EuclideanSpace.single (0 : Fin 1) (⟪a, x⟫ + b))
    have hfeas : (cvxLinAuxMat a).toEuclideanLin w = cvxLinAuxRhs b := by
      ext i; fin_cases i; simp [w, PiLp.single_apply]
    exact (linConstrPrimalVal_le hfeas).trans (by simp [w, PiLp.single_apply])
  · have hw0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hw
    simp only [cvxLinAuxMat_toEuclideanLin_apply, cvxLinAuxRhs_apply] at hw0
    calc ⨅ x, cvxLinObj h a xₜ b η x
        ≤ cvxLinObj h a xₜ b η (EuclideanSpace.finAddEquivProd w).1 := iInf_le _ _
      _ = cvxLinAuxObj h xₜ η w := by
          rw [cvxLinObj_apply, cvxLinAuxObj_apply, show (EuclideanSpace.finAddEquivProd w).2 0 =
            ⟪a, (EuclideanSpace.finAddEquivProd w).1⟫ + b by linarith]

/-- Completing the square on the `x`-Lagrangian quadratic functional. -/
theorem quadratic_lagrangian_complete_square (a xₜ x : EuclideanSpace ℝ (Fin d))
    {η : ℝ} (hη : η ≠ 0) (s : ℝ) :
    (1 / (2 * η)) * ‖x - xₜ‖ ^ 2 + s * ⟪a, x⟫ =
      (1 / (2 * η)) * ‖x - (xₜ - (η * s) • a)‖ ^ 2 +
        (-(η * ‖a‖ ^ 2 / 2) * s ^ 2 + ⟪a, xₜ⟫ * s) := by
  have hdiff : x - (xₜ - (η * s) • a) = (x - xₜ) + (η * s) • a := by abel
  rw [hdiff, norm_add_sq_real, real_inner_smul_right, inner_sub_left, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, real_inner_comm x a, real_inner_comm xₜ a]
  field_simp [hη]; ring

/-- Unique minimizer characterization for the `x`-Lagrangian quadratic functional. -/
theorem isMinOn_quadratic_lagrangian_iff (a xₜ x : EuclideanSpace ℝ (Fin d))
    {η : ℝ} (hη : 0 < η) (s : ℝ) :
    IsMinOn (fun z ↦ (1 / (2 * η)) * ‖z - xₜ‖ ^ 2 + s * ⟪a, z⟫) Set.univ x ↔
      x = xₜ - (η * s) • a := by
  constructor
  · intro hx
    have hle := isMinOn_univ_iff.1 hx (xₜ - (η * s) • a)
    rw [quadratic_lagrangian_complete_square a xₜ x hη.ne' s,
      quadratic_lagrangian_complete_square a xₜ (xₜ - (η * s) • a) hη.ne' s] at hle
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add] at hle
    have hzero_mul : (1 / (2 * η)) * ‖x - (xₜ - (η * s) • a)‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (by positivity)
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1
      ((mul_eq_zero.1 hzero_mul).resolve_left (by positivity))))
  · rintro rfl
    refine isMinOn_univ_iff.2 fun z ↦ ?_
    rw [quadratic_lagrangian_complete_square a xₜ z hη.ne' s,
      quadratic_lagrangian_complete_square a xₜ (xₜ - (η * s) • a) hη.ne' s]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add]
    have hnonneg : 0 ≤ (1 / (2 * η)) * ‖z - (xₜ - (η * s) • a)‖ ^ 2 := by positivity
    linarith

/-- The Lagrangian dual objective of the auxiliary problem equals `cvxLinDual h a xₜ b η s`. -/
theorem linConstrDualObj_cvxLinAux_eq_cvxLinDual (h : ℝ → EReal)
    (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ) {η : ℝ} (hη : 0 < η) (s : ℝ) :
    linConstrDualObj (cvxLinAuxObj h xₜ η) (cvxLinAuxMat a) (cvxLinAuxRhs b)
        (EuclideanSpace.single 0 s) = cvxLinDual h a xₜ b η s := by
  have hlag (w : EuclideanSpace ℝ (Fin (d + 1))) :
      linConstrLagrangian (cvxLinAuxObj h xₜ η) (cvxLinAuxMat a) (cvxLinAuxRhs b) w
          (EuclideanSpace.single 0 s) =
        (((1 / (2 * η)) * ‖(EuclideanSpace.finAddEquivProd w).1 - xₜ‖ ^ 2 +
            s * ⟪a, (EuclideanSpace.finAddEquivProd w).1⟫ + s * b : ℝ) : EReal) +
          (h ((EuclideanSpace.finAddEquivProd w).2 0) -
            ((s * (EuclideanSpace.finAddEquivProd w).2 0 : ℝ) : EReal)) := by
    rw [linConstrLagrangian_apply, cvxLinAuxObj_apply, EuclideanSpace.inner_single_left,
      starRingEnd_apply, star_trivial, PiLp.sub_apply, cvxLinAuxMat_toEuclideanLin_apply,
      cvxLinAuxRhs_apply, sub_neg_eq_add]
    set z := (EuclideanSpace.finAddEquivProd w).2 0
    rcases eq_or_ne (h z) ⊤ with hz | hz
    · rw [hz, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.top_sub (EReal.coe_ne_top _),
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    rcases eq_or_ne (h z) ⊥ with hzb | hzb
    · simp [hzb, EReal.bot_add, EReal.add_bot, EReal.bot_sub]
    rw [← EReal.coe_toReal hz hzb, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub,
      ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
  let r₀ : ℝ := -(η * ‖a‖ ^ 2 / 2) * s ^ 2 + (⟪a, xₜ⟫ + b) * s
  have hr₀ (x : EuclideanSpace ℝ (Fin d)) :
      r₀ ≤ (1 / (2 * η)) * ‖x - xₜ‖ ^ 2 + s * ⟪a, x⟫ + s * b := by
    rw [quadratic_lagrangian_complete_square a xₜ x hη.ne' s]
    have : 0 ≤ (1 / (2 * η)) * ‖x - (xₜ - (η * s) • a)‖ ^ 2 := by positivity
    simp only [r₀]; linarith
  have hr₀_eq : (1 / (2 * η)) * ‖(xₜ - (η * s) • a) - xₜ‖ ^ 2 +
      s * ⟪a, xₜ - (η * s) • a⟫ + s * b = r₀ := by
    rw [quadratic_lagrangian_complete_square a xₜ (xₜ - (η * s) • a) hη.ne' s]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add, r₀]; ring
  rw [linConstrDualObj_eq_iInf, cvxLinDual_apply]
  change _ = ((r₀ : ℝ) : EReal) - TauCeti.fenchelConjugate (innerₗ ℝ) h s
  rw [TauCeti.fenchelConjugate_apply, EReal.coe_sub_iSup]
  refine le_antisymm (le_iInf_iff.2 fun z ↦ ?_) (le_iInf_iff.2 fun w ↦ ?_)
  · let w := EuclideanSpace.finAddEquivProd.symm
      (xₜ - (η * s) • a, EuclideanSpace.single (0 : Fin 1) z)
    have hw := (linConstrDualObj_le (cvxLinAuxObj h xₜ η) (cvxLinAuxMat a) (cvxLinAuxRhs b) w
      (EuclideanSpace.single 0 s)).trans_eq (hlag w)
    rw [linConstrDualObj_eq_iInf] at hw
    have hw_pair : EuclideanSpace.finAddEquivProd w =
        (xₜ - (η * s) • a, EuclideanSpace.single (0 : Fin 1) z) :=
      EuclideanSpace.finAddEquivProd.apply_symm_apply _
    have hw_fst : (EuclideanSpace.finAddEquivProd w).1 = xₜ - (η * s) • a :=
      congrArg Prod.fst hw_pair
    have hw1 : (((1 / (2 * η)) * ‖(EuclideanSpace.finAddEquivProd w).1 - xₜ‖ ^ 2 +
        s * ⟪a, (EuclideanSpace.finAddEquivProd w).1⟫ + s * b : ℝ) : EReal) = (r₀ : EReal) := by
      rw [hw_fst, hr₀_eq]
    rw [hw1, show (EuclideanSpace.finAddEquivProd w).2 0 = z by
      rw [congrArg Prod.snd hw_pair]; simp] at hw
    rw [sub_eq_add_neg, EReal.neg_coe_sub, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    exact hw
  · rw [hlag w]
    refine (iInf_le (fun z ↦ ((r₀ : ℝ) : EReal) - (((innerₗ ℝ z s : ℝ) : EReal) - h z))
      ((EuclideanSpace.finAddEquivProd w).2 0)).trans ?_
    rw [sub_eq_add_neg, EReal.neg_coe_sub, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    exact add_le_add (EReal.coe_le_coe_iff.2 (hr₀ _)) le_rfl

/-- Strong concavity of `s ↦ (cvxLinDual h a xₜ b η s).toReal` on its effective domain with
modulus `η * ‖a‖ ^ 2`. -/
theorem strongConcaveOn_cvxLinDual {h : ℝ → EReal} (hh_prop : TauCeti.IsProper h)
    (a xₜ : EuclideanSpace ℝ (Fin d)) (b η : ℝ) :
    StrongConcaveOn {s : ℝ | cvxLinDual h a xₜ b η s ≠ ⊥} (η * ‖a‖ ^ 2)
      (fun s ↦ (cvxLinDual h a xₜ b η s).toReal) := by
  obtain ⟨z₀, hz₀⟩ := hh_prop.exists_ne_top
  have hconj_bot : ∀ s : ℝ, TauCeti.fenchelConjugate (innerₗ ℝ) h s ≠ ⊥ := fun s ↦
    TauCeti.fenchelConjugate_ne_bot (B := innerₗ ℝ) hz₀ s
  have hdom_eq : {s : ℝ | cvxLinDual h a xₜ b η s ≠ ⊥} =
      {s : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h s ≠ ⊤} := by
    ext s; rw [mem_ofPred_eq, mem_ofPred_eq, cvxLinDual_apply, sub_eq_add_neg]
    refine ⟨fun hbot htop ↦ hbot (by rw [htop, EReal.neg_top, EReal.add_bot]), fun htop hbot ↦ ?_⟩
    obtain ⟨r, hr⟩ := eq_coe_of_ne_top_ne_bot htop (hconj_bot s)
    rw [hr, ← EReal.coe_neg, ← EReal.coe_add] at hbot; exact EReal.coe_ne_bot _ hbot
  rw [hdom_eq, strongConcaveOn_iff_convex]
  let D : Set ℝ := {s : ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) h s ≠ ⊤}
  have hconv_conj : ConvexOn ℝ D (fun s ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) h s).toReal) :=
    TauCeti.convexOn_toReal (convex_epigraph_fenchelConjugate_real h) hconj_bot
  have hlin : ConcaveOn ℝ D (fun s ↦ (⟪a, xₜ⟫ + b) * s) :=
    ((⟪a, xₜ⟫ + b) • LinearMap.id (R := ℝ) (M := ℝ)).concaveOn hconv_conj.1
  refine (hlin.add hconv_conj.neg).congr fun s hs ↦ ?_
  obtain ⟨r, hr⟩ := eq_coe_of_ne_top_ne_bot hs (hconj_bot s)
  simp only [Pi.add_apply, Pi.neg_apply, cvxLinDual_apply, hr, ← EReal.coe_sub, EReal.toReal_coe,
    Real.norm_eq_abs, sq_abs]
  ring

private lemma convex_epigraph_comp_affine {h : ℝ → EReal}
    (hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | h (⟪a, p.1⟫ + b) ≤ (p.2 : EReal)} := by
  intro p hp q hq a₁ a₂ ha₁ ha₂ hsum
  have hlin : a₁ * (⟪a, p.1⟫ + b) + a₂ * (⟪a, q.1⟫ + b) = ⟪a, a₁ • p.1 + a₂ • q.1⟫ + b := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc a₁ * (⟪a, p.1⟫ + b) + a₂ * (⟪a, q.1⟫ + b)
        = a₁ * ⟪a, p.1⟫ + a₂ * ⟪a, q.1⟫ + (a₁ + a₂) * b := by ring
      _ = a₁ * ⟪a, p.1⟫ + a₂ * ⟪a, q.1⟫ + b := by rw [hsum, one_mul]
  simpa [smul_eq_mul, hlin] using
    hh_conv (x := (⟪a, p.1⟫ + b, p.2)) (y := (⟪a, q.1⟫ + b, q.2)) hp hq ha₁ ha₂ hsum

private lemma subdifferential_of_isMaxOn_cvxLinDual {h : ℝ → EReal}
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hh_lsc : LowerSemicontinuous h) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) {sStar : ℝ}
    (hsStar : IsMaxOn (cvxLinDual h a xₜ b η) Set.univ sStar) :
    sStar ∈ TauCeti.subdifferential (innerₗ ℝ) h (⟪a, xₜ⟫ + b - η * ‖a‖ ^ 2 * sStar) := by
  let hStar := TauCeti.fenchelConjugate (innerₗ ℝ) h
  have hStar_prop := TauCeti.isProper_fenchelConjugate_innerₗ hh_prop hh_conv hh_lsc
  obtain ⟨s₀, hs₀⟩ := hStar_prop.exists_ne_top
  have hs₀_bot : cvxLinDual h a xₜ b η s₀ ≠ ⊥ := by
    obtain ⟨r₀, hr₀⟩ := eq_coe_of_ne_top_ne_bot hs₀ (hStar_prop.ne_bot s₀)
    rw [cvxLinDual_apply, show TauCeti.fenchelConjugate (innerₗ ℝ) h s₀ = r₀ from hr₀,
      ← EReal.coe_sub]
    exact EReal.coe_ne_bot _
  have hsStar_bot : cvxLinDual h a xₜ b η sStar ≠ ⊥ :=
    ne_bot_of_le_ne_bot hs₀_bot (hsStar (mem_univ s₀))
  have hsStar_top : hStar sStar ≠ ⊤ := fun htop ↦ hsStar_bot <| by
    simp [cvxLinDual_apply, show TauCeti.fenchelConjugate (innerₗ ℝ) h sStar = ⊤ from htop,
      sub_eq_add_neg]
  let zStar : ℝ := ⟪a, xₜ⟫ + b - η * ‖a‖ ^ 2 * sStar
  have hzStar_sub : zStar ∈ TauCeti.subdifferential (innerₗ ℝ) hStar sStar := by
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ ℝ) hStar_prop.ne_bot
      hsStar_top).2 fun s hs_top ↦ ?_
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    by_contra! hgt
    set δ : ℝ := (hStar sStar).toReal + zStar * (s - sStar) - (hStar s).toReal
    set C : ℝ := η * ‖a‖ ^ 2 / 2 * (s - sStar) ^ 2
    set t : ℝ := min (2⁻¹ : ℝ) (δ / (2 * (C + 1)))
    have hδ : 0 < δ := sub_pos.2 hgt; have hC : 0 ≤ C := by positivity
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    let s_t : ℝ := (1 - t) * sStar + t * s
    have hconv_st := TauCeti.le_coe_of_convex_epigraph (convex_epigraph_fenchelConjugate_real h)
      (x := sStar) (y := s) (a := 1 - t) (b := t) hsStar_top hs_top
      (sub_nonneg.2 ((min_le_left _ _).trans (by norm_num))) ht_pos.le (by ring)
    have hst_top : TauCeti.fenchelConjugate (innerₗ ℝ) h s_t ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) hconv_st
    have hsStar_top' : TauCeti.fenchelConjugate (innerₗ ℝ) h sStar ≠ ⊤ := hsStar_top
    have hst_max : cvxLinDual h a xₜ b η s_t ≤ cvxLinDual h a xₜ b η sStar :=
      isMaxOn_univ_iff.1 hsStar s_t
    rw [cvxLinDual_apply, cvxLinDual_apply, ← EReal.coe_toReal hst_top (hStar_prop.ne_bot s_t),
      ← EReal.coe_toReal hsStar_top' (hStar_prop.ne_bot sStar), ← EReal.coe_sub, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at hst_max
    change TauCeti.fenchelConjugate (innerₗ ℝ) h s_t ≤ _ at hconv_st
    rw [← EReal.coe_toReal hst_top (hStar_prop.ne_bot s_t), EReal.coe_le_coe_iff] at hconv_st
    have hquad_id : -(η * ‖a‖ ^ 2 / 2) * s_t ^ 2 + (⟪a, xₜ⟫ + b) * s_t -
        (-(η * ‖a‖ ^ 2 / 2) * sStar ^ 2 + (⟪a, xₜ⟫ + b) * sStar) =
        t * (zStar * (s - sStar)) - t ^ 2 * C := by simp only [s_t, zStar, C]; ring
    have ht_bound : t * (2 * (C + 1)) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h1 : δ ≤ t * C := le_of_mul_le_mul_left (by nlinarith) ht_pos
    nlinarith
  have hflip : (innerₗ ℝ).flip = innerₗ ℝ := by ext; simp
  have hbi :
      TauCeti.fenchelConjugate (innerₗ ℝ).flip (TauCeti.fenchelConjugate (innerₗ ℝ) h) zStar =
        h zStar := by
    rw [hflip]; exact congrFun (biconjugate_eq_self_real hh_conv hh_lsc hh_prop.ne_bot) zStar
  have hzStar_sub' :
      zStar ∈ TauCeti.subdifferential (innerₗ ℝ).flip
        (TauCeti.fenchelConjugate (innerₗ ℝ) h) sStar := by
    rw [hflip]; exact hzStar_sub
  exact (TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ ℝ) hbi).1 hzStar_sub'

/-- Dual-to-primal recovery: any maximizer `sStar` of `cvxLinDual` yields the proximal point
`xₜ - (η * sStar) • a` of `x ↦ h (⟪a, x⟫ + b)`. -/
theorem proximalMap_eq_of_isMaxOn_cvxLinDual {h : ℝ → EReal}
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hh_lsc : LowerSemicontinuous h) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) {sStar : ℝ}
    (hsStar : IsMaxOn (cvxLinDual h a xₜ b η) Set.univ sStar) :
    xₜ - (η * sStar) • a =
      TauCeti.proximalMap (fun x ↦ h (⟪a, x⟫ + b)) ⟨η, hη.le⟩ xₜ := by
  have hzStar_h := subdifferential_of_isMaxOn_cvxLinDual hh_prop hh_conv hh_lsc a xₜ b hη hsStar
  let zStar : ℝ := ⟪a, xₜ⟫ + b - η * ‖a‖ ^ 2 * sStar
  let f : EuclideanSpace ℝ (Fin d) → EReal := fun x ↦ h (⟪a, x⟫ + b)
  let xStar : EuclideanSpace ℝ (Fin d) := xₜ - (η * sStar) • a
  have hax : ⟪a, xStar⟫ + b = zStar := by
    simp only [xStar, zStar, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  let τ : ℝ≥0 := ⟨η, hη.le⟩
  have hτ : 0 < τ := hη
  have hf_sub : τ⁻¹ • (xₜ - xStar) ∈ TauCeti.subdifferential (innerₗ _) f xStar := by
    have hsmul : τ⁻¹ • (xₜ - xStar) = sStar • a := by
      simp only [xStar, sub_sub_cancel]
      change η⁻¹ • ((η * sStar) • a) = sStar • a
      rw [smul_smul, inv_mul_cancel_left₀ hη.ne']
    rw [hsmul, TauCeti.mem_subdifferential_iff]
    refine ⟨hh_prop.ne_bot _, by rw [show f xStar = h zStar by simp [f, hax]]; exact
      TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hzStar_h, fun x' ↦ ?_⟩
    have hid : innerₗ (EuclideanSpace ℝ (Fin d)) (x' - xStar) (sStar • a) =
        innerₗ ℝ ((⟪a, x'⟫ + b) - zStar) sStar := by
      rw [innerₗ_apply_apply, innerₗ_apply_apply, real_inner_smul_right, RCLike.inner_apply,
        conj_trivial, ← hax, real_inner_comm, inner_sub_right]; ring
    calc f xStar + ((innerₗ _ (x' - xStar) (sStar • a) : ℝ) : EReal)
        = h zStar + ((innerₗ ℝ ((⟪a, x'⟫ + b) - zStar) sStar : ℝ) : EReal) := by
          rw [show f xStar = h zStar by simp [f, hax], hid]
      _ ≤ f x' := TauCeti.add_le_of_mem_subdifferential (innerₗ ℝ) hzStar_h (⟪a, x'⟫ + b)
  have hf_prop : TauCeti.IsProper f := TauCeti.isProper_iff.2
    ⟨fun x ↦ hh_prop.ne_bot _, xStar, TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hf_sub⟩
  change xStar = TauCeti.proximalMap f τ xₜ
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hf_prop
      (convex_epigraph_comp_affine hh_conv a b)
      (hh_lsc.comp ((continuous_const.inner continuous_id).add continuous_const)) hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hf_prop
      (convex_epigraph_comp_affine hh_conv a b) hτ]
  exact hf_sub

/-- Existence and uniqueness of the maximizer of `cvxLinDual` when `0 < η` and `a ≠ 0`. -/
theorem existsUnique_isMaxOn_cvxLinDual {h : ℝ → EReal}
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hh_lsc : LowerSemicontinuous h) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) (ha : a ≠ 0) :
    ∃! sStar : ℝ, IsMaxOn (cvxLinDual h a xₜ b η) Set.univ sStar := by
  obtain ⟨z₀, hz₀⟩ := (intrinsicInterior_nonempty (TauCeti.convex_setOf_ne_top hh_conv)).2
    hh_prop.exists_ne_top
  have hnorm_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 ha)
  let x₀ : EuclideanSpace ℝ (Fin d) := ((z₀ - b) / ‖a‖ ^ 2) • a
  have hx₀_eq : ⟪a, x₀⟫ + b = z₀ := by
    simp only [x₀, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [div_mul_cancel₀ _ hnorm_pos.ne']; ring
  let e : (EuclideanSpace ℝ (Fin d) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    ((ContinuousLinearEquiv.refl ℝ _).prodCongr
      ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm)).trans
      EuclideanSpace.finAddEquivProd.symm
  have haux_bot : ∀ w, cvxLinAuxObj h xₜ η w ≠ ⊥ := fun w ↦
    EReal.add_ne_bot_iff.2 ⟨hh_prop.ne_bot _, EReal.coe_ne_bot _⟩
  have he1 (p : EuclideanSpace ℝ (Fin d) × ℝ) :
      (EuclideanSpace.finAddEquivProd (e p)).1 = p.1 := by simp [e]
  have he2 (p : EuclideanSpace ℝ (Fin d) × ℝ) :
      (EuclideanSpace.finAddEquivProd (e p)).2 0 = p.2 := by simp [e]
  have haux_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin (d + 1)) × ℝ |
      cvxLinAuxObj h xₜ η p.1 ≤ (p.2 : EReal)} := by
    simp only [cvxLinAuxObj_apply]
    refine convex_epigraph_add_real (E := EuclideanSpace ℝ (Fin (d + 1)))
      (f := fun w ↦ h ((EuclideanSpace.finAddEquivProd w).2 0))
      (q := fun w ↦ (1 / (2 * η)) * ‖(EuclideanSpace.finAddEquivProd w).1 - xₜ‖ ^ 2)
      (fun p hp q hq a₁ a₂ ha₁ ha₂ hsum ↦ ?_) ?_
    · have hlin : (EuclideanSpace.finAddEquivProd (a₁ • p.1 + a₂ • q.1)).2 0 =
          a₁ * (EuclideanSpace.finAddEquivProd p.1).2 0 +
            a₂ * (EuclideanSpace.finAddEquivProd q.1).2 0 := by
        rw [map_add, map_smul, map_smul]; simp
      change h ((EuclideanSpace.finAddEquivProd (a₁ • p.1 + a₂ • q.1)).2 0) ≤
        ((a₁ * p.2 + a₂ * q.2 : ℝ) : EReal)
      rw [hlin]
      exact hh_conv (x := ((EuclideanSpace.finAddEquivProd p.1).2 0, p.2))
        (y := ((EuclideanSpace.finAddEquivProd q.1).2 0, q.2)) hp hq ha₁ ha₂ hsum
    · refine ⟨convex_univ, fun w₁ _ w₂ _ a₁ a₂ ha₁ ha₂ hsum ↦ ?_⟩
      dsimp only [smul_eq_mul]
      set u₁ := ‖(EuclideanSpace.finAddEquivProd w₁).1 - xₜ‖
      set u₂ := ‖(EuclideanSpace.finAddEquivProd w₂).1 - xₜ‖
      have hvec : a₁ • (EuclideanSpace.finAddEquivProd w₁).1 +
            a₂ • (EuclideanSpace.finAddEquivProd w₂).1 - xₜ =
          a₁ • ((EuclideanSpace.finAddEquivProd w₁).1 - xₜ) +
            a₂ • ((EuclideanSpace.finAddEquivProd w₂).1 - xₜ) := by
        calc a₁ • (EuclideanSpace.finAddEquivProd w₁).1 +
              a₂ • (EuclideanSpace.finAddEquivProd w₂).1 - xₜ
            = a₁ • (EuclideanSpace.finAddEquivProd w₁).1 +
                a₂ • (EuclideanSpace.finAddEquivProd w₂).1 - (a₁ + a₂) • xₜ := by
              rw [hsum, one_smul]
          _ = a₁ • ((EuclideanSpace.finAddEquivProd w₁).1 - xₜ) +
                a₂ • ((EuclideanSpace.finAddEquivProd w₂).1 - xₜ) := by
              rw [add_smul, smul_sub, smul_sub]; abel
      have htri : ‖(EuclideanSpace.finAddEquivProd (a₁ • w₁ + a₂ • w₂)).1 - xₜ‖ ≤
          a₁ * u₁ + a₂ * u₂ := by
        rw [map_add, map_smul, map_smul, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, hvec]
        exact (norm_add_le _ _).trans_eq (by rw [norm_smul_of_nonneg ha₁, norm_smul_of_nonneg ha₂])
      have htri2 : ‖(EuclideanSpace.finAddEquivProd (a₁ • w₁ + a₂ • w₂)).1 - xₜ‖ ^ 2 ≤
          (a₁ * u₁ + a₂ * u₂) ^ 2 := by
        rw [sq, sq]; exact mul_self_le_mul_self (norm_nonneg _) htri
      have hid : (a₁ + a₂) * (a₁ * u₁ ^ 2 + a₂ * u₂ ^ 2) - (a₁ * u₁ + a₂ * u₂) ^ 2 =
          a₁ * a₂ * (u₁ - u₂) ^ 2 := by ring
      rw [hsum, one_mul] at hid
      have hsq : (a₁ * u₁ + a₂ * u₂) ^ 2 ≤ a₁ * u₁ ^ 2 + a₂ * u₂ ^ 2 := by
        linarith [mul_nonneg (mul_nonneg ha₁ ha₂) (sq_nonneg (u₁ - u₂))]
      have hcoef : 0 ≤ 1 / (2 * η) := by positivity
      linarith [mul_le_mul_of_nonneg_left (htri2.trans hsq) hcoef]
  have hw₀_int : e (x₀, z₀) ∈ intrinsicInterior ℝ {w | cvxLinAuxObj h xₜ η w ≠ ⊤} := by
    have hdom_eq : {w | cvxLinAuxObj h xₜ η w ≠ ⊤} =
        e.toContinuousAffineEquiv '' (Set.univ ×ˢ {z : ℝ | h z ≠ ⊤}) := by
      ext w
      refine ⟨fun hw ↦ ⟨e.symm w, ⟨trivial, fun htop ↦ hw ?_⟩, e.apply_symm_apply w⟩,
        fun ⟨p, ⟨_, hp⟩, hw⟩ ↦ ?_⟩
      · rw [← e.apply_symm_apply w, cvxLinAuxObj_apply, he2, htop,
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      · change e p = w at hw; subst hw
        rw [mem_ofPred_eq, cvxLinAuxObj_apply, he2]
        exact EReal.add_ne_top hp (EReal.coe_ne_top _)
    rw [hdom_eq, ContinuousAffineEquiv.intrinsicInterior_image, intrinsicInterior_prod_eq]
    exact ⟨(x₀, z₀), ⟨interior_subset_intrinsicInterior (by simp), hz₀⟩, rfl⟩
  have hw₀_feas : (cvxLinAuxMat a).toEuclideanLin (e (x₀, z₀)) = cvxLinAuxRhs b := by
    ext i; fin_cases i
    rw [cvxLinAuxMat_toEuclideanLin_apply, he1, he2, cvxLinAuxRhs_apply]
    linarith
  have hprimal_bot :
      linConstrPrimalVal (cvxLinAuxObj h xₜ η) (cvxLinAuxMat a) (cvxLinAuxRhs b) ≠ ⊥ := by
    let f : EuclideanSpace ℝ (Fin d) → EReal := fun x ↦ h (⟪a, x⟫ + b)
    have hf_prop : TauCeti.IsProper f := TauCeti.isProper_iff.2 ⟨fun x ↦ hh_prop.ne_bot _, x₀, by
      simpa [f, hx₀_eq] using (intrinsicInterior_subset hz₀ : h z₀ ≠ ⊤)⟩
    let τ : ℝ≥0 := ⟨η, hη.le⟩
    have hτ : 0 < τ := hη
    have hle : ((TauCeti.moreauEnvelope f τ xₜ : ℝ) : EReal) ≤ ⨅ x, cvxLinObj h a xₜ b η x := by
      refine le_iInf_iff.2 fun x ↦ ?_
      rcases eq_or_ne (f x) ⊤ with htop | htop
      · rw [cvxLinObj_apply, show h (⟪a, x⟫ + b) = f x from rfl, htop,
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
      · have hm := TauCeti.moreauEnvelope_le_toReal_add_div hf_prop
          (convex_epigraph_comp_affine hh_conv a b)
          (hh_lsc.comp ((continuous_const.inner continuous_id).add continuous_const)) hτ xₜ htop
        have hτ_coe : (τ : ℝ) = η := rfl
        rw [hτ_coe, norm_sub_rev, div_eq_inv_mul, ← one_div] at hm
        rw [cvxLinObj_apply, show h (⟪a, x⟫ + b) = f x from rfl,
          ← EReal.coe_toReal htop (hh_prop.ne_bot _), ← EReal.coe_add, EReal.coe_le_coe_iff]
        exact hm
    rw [cvxLinAux_primalVal_eq_iInf_cvxLinObj]
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hle
  obtain ⟨sVec, _, hsVec_max⟩ :=
    strongDuality_attainment haux_bot haux_conv hprimal_bot ⟨e (x₀, z₀), hw₀_int, hw₀_feas⟩
  have hsVec_eq : sVec = EuclideanSpace.single 0 (sVec 0) := by
    ext i; fin_cases i; simp
  have hsStar_max : IsMaxOn (cvxLinDual h a xₜ b η) Set.univ (sVec 0) := by
    refine isMaxOn_univ_iff.2 fun s ↦ ?_
    rw [← linConstrDualObj_cvxLinAux_eq_cvxLinDual h a xₜ b hη s,
      ← linConstrDualObj_cvxLinAux_eq_cvxLinDual h a xₜ b hη (sVec 0), ← hsVec_eq]
    exact isMaxOn_univ_iff.1 hsVec_max _
  refine ⟨sVec 0, hsStar_max, fun s hs_max ↦ ?_⟩
  by_contra hs_ne
  have hstrong := strongConcaveOn_cvxLinDual hh_prop a xₜ b η
  have hstrict := hstrong.strictConcaveOn (mul_pos hη hnorm_pos)
  have hStar_prop := TauCeti.isProper_fenchelConjugate_innerₗ hh_prop hh_conv hh_lsc
  obtain ⟨s₁, hs₁⟩ := hStar_prop.exists_ne_top
  have hs₁_bot : cvxLinDual h a xₜ b η s₁ ≠ ⊥ := by
    obtain ⟨r₁, hr₁⟩ := eq_coe_of_ne_top_ne_bot hs₁ (hStar_prop.ne_bot s₁)
    rw [cvxLinDual_apply, show TauCeti.fenchelConjugate (innerₗ ℝ) h s₁ = r₁ from hr₁,
      ← EReal.coe_sub]
    exact EReal.coe_ne_bot _
  have hs_mem := ne_bot_of_le_ne_bot hs₁_bot (isMaxOn_univ_iff.1 hs_max s₁)
  have hs0_mem := ne_bot_of_le_ne_bot hs₁_bot (isMaxOn_univ_iff.1 hsStar_max s₁)
  have hne_top (r : ℝ) : cvxLinDual h a xₜ b η r ≠ ⊤ := by
    rw [cvxLinDual_apply, sub_eq_add_neg]
    exact EReal.add_ne_top (EReal.coe_ne_top _)
      (fun hneg ↦ hStar_prop.ne_bot r (by rwa [← EReal.neg_eq_top_iff]))
  have heq_val : (cvxLinDual h a xₜ b η s).toReal = (cvxLinDual h a xₜ b η (sVec 0)).toReal :=
    congrArg EReal.toReal (le_antisymm (isMaxOn_univ_iff.1 hsStar_max s)
      (isMaxOn_univ_iff.1 hs_max (sVec 0)))
  have hmid := @hstrict.2 s hs_mem (sVec 0) hs0_mem hs_ne (2⁻¹ : ℝ) (2⁻¹ : ℝ)
    (by positivity) (by positivity) (by norm_num)
  have hmid_le : (cvxLinDual h a xₜ b η ((2⁻¹ : ℝ) • s + (2⁻¹ : ℝ) • sVec 0)).toReal ≤
      (cvxLinDual h a xₜ b η (sVec 0)).toReal := by
    have h1 := isMaxOn_univ_iff.1 hsStar_max ((2⁻¹ : ℝ) • s + (2⁻¹ : ℝ) • sVec 0)
    have hmid_bot := @hstrict.concaveOn.1 s hs_mem (sVec 0) hs0_mem
      (2⁻¹ : ℝ) (2⁻¹ : ℝ) (by positivity) (by positivity) (by norm_num)
    rwa [← EReal.coe_toReal (hne_top _) hmid_bot, ← EReal.coe_toReal (hne_top _) hs0_mem,
      EReal.coe_le_coe_iff] at h1
  simp only [smul_eq_mul] at hmid hmid_le
  linarith

/-- Equivalence between dual maximizers of `cvxLinDual` and proximal recovery
`xₜ - (η * s) • a = proximalMap (fun x ↦ h (⟪a, x⟫ + b)) η xₜ` when `0 < η` and `a ≠ 0`. -/
theorem isMaxOn_cvxLinDual_iff_eq_proximalMap {h : ℝ → EReal}
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hh_lsc : LowerSemicontinuous h) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) (ha : a ≠ 0) (s : ℝ) :
    IsMaxOn (cvxLinDual h a xₜ b η) Set.univ s ↔
      xₜ - (η * s) • a = TauCeti.proximalMap (fun x ↦ h (⟪a, x⟫ + b)) ⟨η, hη.le⟩ xₜ := by
  refine ⟨fun hs ↦ proximalMap_eq_of_isMaxOn_cvxLinDual hh_prop hh_conv hh_lsc a xₜ b hη hs,
    fun hprox ↦ ?_⟩
  obtain ⟨sStar, hsStar_max, _⟩ :=
    existsUnique_isMaxOn_cvxLinDual hh_prop hh_conv hh_lsc a xₜ b hη ha
  have hsmul : (η * s) • a = (η * sStar) • a := by
    simpa only [sub_sub_cancel] using congrArg (xₜ - ·)
      (hprox.trans (proximalMap_eq_of_isMaxOn_cvxLinDual hh_prop hh_conv hh_lsc a xₜ b hη
        hsStar_max).symm)
  rwa [mul_left_cancel₀ hη.ne' (smul_left_injective ℝ ha hsmul)]

/-- Value coincidence between the Moreau envelope of `x ↦ h (⟪a, x⟫ + b)` and the optimal dual
value `cvxLinDual h a xₜ b η sStar`. -/
theorem moreauEnvelope_cvxLin_eq_cvxLinDual {h : ℝ → EReal}
    (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)})
    (hh_lsc : LowerSemicontinuous h) (a xₜ : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {η : ℝ} (hη : 0 < η) {sStar : ℝ}
    (hsStar : IsMaxOn (cvxLinDual h a xₜ b η) Set.univ sStar) :
    (TauCeti.moreauEnvelope (fun x ↦ h (⟪a, x⟫ + b)) ⟨η, hη.le⟩ xₜ : EReal) =
      cvxLinDual h a xₜ b η sStar := by
  have hzStar_h := subdifferential_of_isMaxOn_cvxLinDual hh_prop hh_conv hh_lsc a xₜ b hη hsStar
  let zStar : ℝ := ⟪a, xₜ⟫ + b - η * ‖a‖ ^ 2 * sStar
  let f : EuclideanSpace ℝ (Fin d) → EReal := fun x ↦ h (⟪a, x⟫ + b)
  let xStar : EuclideanSpace ℝ (Fin d) := xₜ - (η * sStar) • a
  have hax : ⟪a, xStar⟫ + b = zStar := by
    simp only [xStar, zStar, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hf_prop : TauCeti.IsProper f := TauCeti.isProper_iff.2 ⟨fun x ↦ hh_prop.ne_bot _, xStar, by
    simpa [f, hax] using TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hzStar_h⟩
  let τ : ℝ≥0 := ⟨η, hη.le⟩
  have hτ : 0 < τ := hη
  change ((TauCeti.moreauEnvelope f τ xₜ : ℝ) : EReal) = cvxLinDual h a xₜ b η sStar
  have hprox : TauCeti.proximalMap f τ xₜ = xStar :=
    (proximalMap_eq_of_isMaxOn_cvxLinDual hh_prop hh_conv hh_lsc a xₜ b hη hsStar).symm
  have hmy := TauCeti.moreauEnvelope_eq_toReal_add_div hf_prop
    (convex_epigraph_comp_affine hh_conv a b)
    (hh_lsc.comp ((continuous_const.inner continuous_id).add continuous_const)) hτ xₜ
  rw [hprox] at hmy
  have hconj := TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ ℝ) hzStar_h
  have hz_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hzStar_h
  have hnorm : ‖xₜ - xStar‖ ^ 2 / (2 * η) = (η * ‖a‖ ^ 2 / 2) * sStar ^ 2 := by
    rw [show xₜ - xStar = (η * sStar) • a by simp [xStar], norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    field_simp [hη.ne']
  rw [hmy, show f xStar = h zStar by simp [f, hax], cvxLinDual_apply, hconj,
    innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
  have hτ_coe : (τ : ℝ) = η := rfl
  rw [hτ_coe]
  conv_rhs => rw [← EReal.coe_toReal hz_top (hh_prop.ne_bot zStar), ← EReal.coe_sub,
    ← EReal.coe_sub]
  rw [EReal.coe_eq_coe_iff, hnorm]; simp only [zStar]; ring

end ConvexOnLinear

end Papers.arxiv_2205_01457
