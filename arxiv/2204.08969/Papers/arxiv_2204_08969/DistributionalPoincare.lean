

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Voigt, "Couplings and primitives on
   topological spaces", arXiv:2204.08969 (v3), https://arxiv.org/abs/2204.08969. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Papers.arxiv_2204_08969.DistributionalGradient
public import Papers.arxiv_2204_08969.RectanglePoincare

import Mathlib.Analysis.Convex.Contractible
import Papers.arxiv_2204_08969.DistributionalGluing
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft

/-!
# Global Distributional Poincaré Lemma on Simply Connected Domains

This module assembles the local distributional Poincaré lemma on open coordinate rectangles,
coordinate-basis constancy of gradient-zero distributions on connected overlaps, and primitive
gluing of distributions with constant overlap differences on simply connected spaces to establish
the global distributional Poincaré lemma on simply connected open subsets of
`EuclideanSpace ℝ (Fin n)`, formalizing Section 4 of Jürgen Voigt, *Couplings and primitives on
topological spaces* (`arXiv:2204.08969v3`), under standard Lean axioms.

The proof decomposes cleanly into two stages:
1. **Open-rectangle covering and local potentials**: every open set
   `Ω : Opens (EuclideanSpace ℝ (Fin n))` is covered by the family
   `Papers.arxiv_2204_08969.openRectCover Ω` of nonempty open coordinate rectangles contained in
   `Ω`, each of which is path-connected and whose nonempty pairwise intersections are connected;
   under the mixed-partial symmetry condition `∂_{e_j} (G k) = ∂_{e_k} (G j)`,
   `Papers.arxiv_2204_08969.exists_lineDerivOp_single_eq_on_openRect` produces a local potential
   on each open rectangle in the cover.
2. **Compatibility-free local-to-global potential gluing**: given any path-connected open cover `𝒰`
   of a simply connected open domain `Ω` with connected nonempty pairwise intersections and local
   potentials `F_loc U` satisfying
   `Papers.arxiv_2204_08969.grad (F_loc U) = fun j ↦ Distribution.restrictCLM (G j)`,
   `Papers.arxiv_2204_08969.exists_grad_eq_of_local_potentials` glues the local potentials up to
   additive constants `C : 𝒰 → F` into a global distribution `T : 𝓓'(Ω, F)` satisfying
   `Papers.arxiv_2204_08969.grad T = G` without re-invoking mixed-partial symmetry on `G`.

We also characterize distributional gradients on simply connected open domains via mixed-partial
symmetry (`Papers.arxiv_2204_08969.exists_grad_eq_iff_of_simplyConnected`), record uniqueness of
potentials up to a unique additive constant
(`Papers.arxiv_2204_08969.existsUnique_sub_eq_ofFun_const_of_grad_eq_of_simplyConnected`), and
construct a non-convex simply connected L-shaped domain in `EuclideanSpace ℝ (Fin 2)` carrying the
genuinely singular curl-free tuple `Papers.arxiv_2204_08969.grad (Distribution.delta 0)`
(`Papers.arxiv_2204_08969.exists_nonconvex_simplyConnected_singular_poincare_fin_two`).

## Main declarations

* `Papers.arxiv_2204_08969.openRectCover`: the family of all nonempty bundled open coordinate
  rectangles contained in `Ω`, together with `Papers.arxiv_2204_08969.openRectCover_def`,
  `Papers.arxiv_2204_08969.mem_openRectCover_iff`,
  `Papers.arxiv_2204_08969.le_of_mem_openRectCover`,
  `Papers.arxiv_2204_08969.isPathConnected_mem_openRectCover`,
  `Papers.arxiv_2204_08969.sSup_openRectCover`, and
  `Papers.arxiv_2204_08969.isConnected_inf_mem_openRectCover`.
* `Papers.arxiv_2204_08969.exists_grad_eq_of_local_potentials`: compatibility-free gluing of local
  distributional potentials `F_loc U`
  (`Papers.arxiv_2204_08969.grad (F_loc U) = fun j ↦ Distribution.restrictCLM (G j)`) across a
  path-connected open cover with connected nonempty pairwise overlaps on a simply connected domain
  `Ω`, yielding `C : 𝒰 → F` and `T : 𝓓'(Ω, F)` with
  `F_loc U = Distribution.restrictCLM T + Distribution.ofFun U.1 (fun _ ↦ C U) volume ⊤` and
  `Papers.arxiv_2204_08969.grad T = G`.
* `Papers.arxiv_2204_08969.exists_grad_eq_of_simplyConnected` and
  `Papers.arxiv_2204_08969.exists_lineDerivOp_single_eq_of_simplyConnected`: existence of a global
  Banach-valued distributional potential `T : 𝓓'(Ω, F)` solving
  `Papers.arxiv_2204_08969.grad T = G` on any simply connected open set
  `Ω ⊆ EuclideanSpace ℝ (Fin n)` under `∂_{e_j} (G k) = ∂_{e_k} (G j)`.
* `Papers.arxiv_2204_08969.exists_grad_eq_iff_of_simplyConnected`: exact equivalence between
  `∃ T, Papers.arxiv_2204_08969.grad T = G` and mixed-partial symmetry
  `∀ j k, ∂_{e_j} (G k) = ∂_{e_k} (G j)` on simply connected open domains.
* `Papers.arxiv_2204_08969.existsUnique_sub_eq_ofFun_const_of_grad_eq_of_simplyConnected`:
  uniqueness of Banach-valued distributional potentials up to integration against a unique constant
  on simply connected open subsets of `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2204_08969.exists_nonconvex_simplyConnected_singular_poincare_fin_two`: concrete
  non-convex simply connected L-shaped open domain in `EuclideanSpace ℝ (Fin 2)` with the genuinely
  singular curl-free tuple `G = Papers.arxiv_2204_08969.grad (Distribution.delta 0)` admitting a
  global distributional potential.

## Source correspondence

* Jürgen Voigt, *Couplings and primitives on topological spaces* (`arXiv:2204.08969v3`), Section 4:
  *  (open-rectangle covering, compatibility-free local-to-global potential
    gluing, and global distributional Poincaré lemma):
    `Papers.arxiv_2204_08969.openRectCover`,
    `Papers.arxiv_2204_08969.isPathConnected_mem_openRectCover`,
    `Papers.arxiv_2204_08969.sSup_openRectCover`,
    `Papers.arxiv_2204_08969.isConnected_inf_mem_openRectCover`,
    `Papers.arxiv_2204_08969.exists_grad_eq_of_local_potentials`,
    `Papers.arxiv_2204_08969.exists_grad_eq_of_simplyConnected`,
    `Papers.arxiv_2204_08969.exists_lineDerivOp_single_eq_of_simplyConnected`,
    `Papers.arxiv_2204_08969.existsUnique_sub_eq_ofFun_const_of_grad_eq_of_simplyConnected`,
    `Papers.arxiv_2204_08969.exists_nonconvex_simplyConnected_singular_poincare_fin_two`.
  *  (mixed-partial compatibility characterization on simply connected open
    sets): `Papers.arxiv_2204_08969.exists_grad_eq_iff_of_simplyConnected`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_08969

noncomputable section

open MeasureTheory Set TopologicalSpace LineDeriv
open scoped ContDiff Distributions

section OpenRectCover

variable {n : ℕ}

/-- The family of all nonempty bundled open coordinate rectangles
`Papers.arxiv_2204_08969.openRect a b` (`∀ i, a i < b i`) contained in an open subset `Ω` of
`EuclideanSpace ℝ (Fin n)`. -/
def openRectCover (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    Set (Opens (EuclideanSpace ℝ (Fin n))) :=
  {U | ∃ a b : Fin n → ℝ, (∀ i, a i < b i) ∧ U = openRect a b ∧ U ≤ Ω}

/-- Explicit set-builder characterization of `Papers.arxiv_2204_08969.openRectCover`. -/
theorem openRectCover_def (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    openRectCover Ω =
      {U | ∃ a b : Fin n → ℝ, (∀ i, a i < b i) ∧ U = openRect a b ∧ U ≤ Ω} :=
  (rfl)

@[simp, grind =]
theorem mem_openRectCover_iff {Ω U : Opens (EuclideanSpace ℝ (Fin n))} :
    U ∈ openRectCover Ω ↔
      ∃ a b : Fin n → ℝ, (∀ i, a i < b i) ∧ U = openRect a b ∧ U ≤ Ω :=
  (Iff.rfl)

/-- Every open rectangle in `Papers.arxiv_2204_08969.openRectCover Ω` is contained in `Ω`. -/
theorem le_of_mem_openRectCover {Ω U : Opens (EuclideanSpace ℝ (Fin n))}
    (hU : U ∈ openRectCover Ω) : U ≤ Ω := by
  rcases mem_openRectCover_iff.mp hU with ⟨_, _, -, -, hUΩ⟩
  exact hUΩ

/-- Every member of `Papers.arxiv_2204_08969.openRectCover Ω` is path-connected. -/
theorem isPathConnected_mem_openRectCover {Ω U : Opens (EuclideanSpace ℝ (Fin n))}
    (hU : U ∈ openRectCover Ω) :
    IsPathConnected (U : Set (EuclideanSpace ℝ (Fin n))) := by
  rcases mem_openRectCover_iff.mp hU with ⟨a, b, hab, rfl, -⟩
  exact isPathConnected_openRect hab

/-- The nonempty open coordinate rectangles contained in `Ω` cover `Ω`. -/
@[simp]
theorem sSup_openRectCover (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    sSup (openRectCover Ω) = Ω := by
  refine le_antisymm (sSup_le fun _ hU ↦ le_of_mem_openRectCover hU) fun x hx ↦ ?_
  obtain ⟨a, b, hab, hxab, habΩ⟩ := exists_openRect_mem_le hx
  exact Opens.mem_sSup.mpr ⟨openRect a b, mem_openRectCover_iff.mpr ⟨a, b, hab, rfl, habΩ⟩, hxab⟩

/-- Any nonempty intersection of two members of `Papers.arxiv_2204_08969.openRectCover Ω` is
connected. -/
theorem isConnected_inf_mem_openRectCover {Ω U V : Opens (EuclideanSpace ℝ (Fin n))}
    (hU : U ∈ openRectCover Ω) (hV : V ∈ openRectCover Ω)
    (hne : ((U : Set (EuclideanSpace ℝ (Fin n))) ∩
      (V : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    IsConnected ((U ⊓ V : Opens (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) := by
  rcases mem_openRectCover_iff.mp hU with ⟨a₁, b₁, -, rfl, -⟩
  rcases mem_openRectCover_iff.mp hV with ⟨a₂, b₂, -, rfl, -⟩
  exact isConnected_openRect_inf hne

end OpenRectCover

/-! ### Compatibility-free gluing of local potentials and global Poincaré lemma -/

section GlobalPoincare

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {Ω : Opens (EuclideanSpace ℝ (Fin n))} [SimplyConnectedSpace Ω]

/-- **Compatibility-free local-to-global potential gluing.** Let `Ω` be a simply connected open
subset of `EuclideanSpace ℝ (Fin n)` and let `𝒰` be a covering of `Ω` (`sSup 𝒰 = Ω`) by
path-connected bundled open sets whose nonempty pairwise intersections are connected. Given a tuple
`G : Fin n → 𝓓'(Ω, F)` of Banach-valued distributions and local potentials `F_loc U : 𝓓'(U.1, F)`
satisfying `Papers.arxiv_2204_08969.grad (F_loc U) = fun j ↦ Distribution.restrictCLM (G j)` on
each `U ∈ 𝒰` (without assuming symmetry of mixed partial derivatives directly on `G`), there exist
constants `C : 𝒰 → F` and a global distribution `T : 𝓓'(Ω, F)` such that
`F_loc U = Distribution.restrictCLM T + Distribution.ofFun U.1 (fun _ ↦ C U) volume ⊤` for every
`U ∈ 𝒰` and `Papers.arxiv_2204_08969.grad T = G`. -/
theorem exists_grad_eq_of_local_potentials
    {𝒰 : Set (Opens (EuclideanSpace ℝ (Fin n)))}
    (h𝒰_pc : ∀ U ∈ 𝒰, IsPathConnected (U : Set (EuclideanSpace ℝ (Fin n))))
    (h𝒰_cov : sSup 𝒰 = Ω)
    (h𝒰_inter : ∀ ⦃U V : Opens (EuclideanSpace ℝ (Fin n))⦄, U ∈ 𝒰 → V ∈ 𝒰 →
      ((U : Set (EuclideanSpace ℝ (Fin n))) ∩
        (V : Set (EuclideanSpace ℝ (Fin n)))).Nonempty →
      IsConnected ((U ⊓ V : Opens (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))))
    (G : Fin n → 𝓓'(Ω, F)) (F_loc : ∀ U : 𝒰, 𝓓'(U.1, F))
    (hF_loc : ∀ U : 𝒰, grad (F_loc U) = fun j ↦ Distribution.restrictCLM (G j)) :
    ∃ (C : 𝒰 → F) (T : 𝓓'(Ω, F)),
      (∀ U : 𝒰,
        F_loc U = Distribution.restrictCLM T + Distribution.ofFun U.1 (fun _ ↦ C U) volume ⊤) ∧
      grad T = G := by
  have h𝒰_le : ∀ U ∈ 𝒰, U ≤ Ω := fun U hU ↦ h𝒰_cov ▸ le_sSup hU
  have hconst : ∀ U V : 𝒰,
      ((U.1 : Set (EuclideanSpace ℝ (Fin n))) ∩
        (V.1 : Set (EuclideanSpace ℝ (Fin n)))).Nonempty →
      ∃ c : F, (Distribution.restrictCLM (F_loc V) : 𝓓'(U.1 ⊓ V.1, F)) -
          Distribution.restrictCLM (F_loc U) =
        Distribution.ofFun (U.1 ⊓ V.1) (fun _ ↦ c) volume ⊤ := by
    intro U V hne
    have hgrad_zero :
        grad ((Distribution.restrictCLM (F_loc V) : 𝓓'(U.1 ⊓ V.1, F)) -
          Distribution.restrictCLM (F_loc U)) = 0 := by
      funext j
      rw [Pi.zero_apply, grad_sub, Pi.sub_apply, grad_restrictCLM, grad_restrictCLM,
        hF_loc V, hF_loc U]
      dsimp only
      rw [Distribution.restrictCLM_restrictCLM inf_le_right (h𝒰_le V.1 V.2),
        Distribution.restrictCLM_restrictCLM inf_le_left (h𝒰_le U.1 U.2), sub_self]
    obtain ⟨c, hc, -⟩ := existsUnique_eq_ofFun_const_of_grad_eq_zero _
      (h𝒰_inter U.2 V.2 hne) hgrad_zero
    exact ⟨c, hc⟩
  obtain ⟨C, T, hT⟩ := exists_primitive_and_gluing_of_simplyConnected h𝒰_pc h𝒰_cov F_loc hconst
  refine ⟨C, T, hT, funext fun j ↦ ?_⟩
  refine eq_of_forall_mem_restrictCLM_eq h𝒰_cov fun U hU ↦ ?_
  have hgradU := congrFun (congrArg grad (hT ⟨U, hU⟩)) j
  rw [hF_loc ⟨U, hU⟩, grad_add, Pi.add_apply, grad_ofFun_const, Pi.zero_apply, add_zero,
    grad_restrictCLM] at hgradU
  exact hgradU.symm

/-- **Global distributional Poincaré lemma.** Let `Ω` be a simply connected open subset of
`EuclideanSpace ℝ (Fin n)`, and let `G : Fin n → 𝓓'(Ω, F)` be a tuple of Banach-valued
distributions satisfying the mixed-partial compatibility condition
`∂_{e_j} (G k) = ∂_{e_k} (G j)` for all `j, k : Fin n`. Then there exists a distribution
`T : 𝓓'(Ω, F)` such that `Papers.arxiv_2204_08969.grad T = G`. -/
theorem exists_grad_eq_of_simplyConnected
    (G : Fin n → 𝓓'(Ω, F))
    (hG : ∀ j k : Fin n,
      ∂_{EuclideanSpace.single j (1 : ℝ)} (G k) =
        ∂_{EuclideanSpace.single k (1 : ℝ)} (G j)) :
    ∃ T : 𝓓'(Ω, F), grad T = G := by
  let 𝒰 := openRectCover Ω
  have hex : ∀ U : 𝒰,
      ∃ S : 𝓓'(U.1, F), grad S = fun j ↦ Distribution.restrictCLM (G j) := by
    rintro ⟨U, hU⟩
    rcases mem_openRectCover_iff.mp hU with ⟨a, b, -, rfl, -⟩
    obtain ⟨S, hS⟩ := exists_lineDerivOp_single_eq_on_openRect a b
      (fun j ↦ Distribution.restrictCLM (G j)) fun j k ↦ by
        rw [lineDerivOp_restrictCLM, lineDerivOp_restrictCLM, hG j k]
    exact ⟨S, grad_eq_iff.mpr hS⟩
  choose F_loc hF_loc using hex
  obtain ⟨_, T, -, hT⟩ := exists_grad_eq_of_local_potentials
    (fun _ hU ↦ isPathConnected_mem_openRectCover hU)
    (sSup_openRectCover Ω)
    (fun _ _ hU hV hne ↦ isConnected_inf_mem_openRectCover hU hV hne)
    G F_loc hF_loc
  exact ⟨T, hT⟩

/-- Coordinate directional-derivative formulation of the global distributional Poincaré lemma on a
simply connected open subset `Ω` of `EuclideanSpace ℝ (Fin n)`. -/
theorem exists_lineDerivOp_single_eq_of_simplyConnected
    (G : Fin n → 𝓓'(Ω, F))
    (hG : ∀ j k : Fin n,
      ∂_{EuclideanSpace.single j (1 : ℝ)} (G k) =
        ∂_{EuclideanSpace.single k (1 : ℝ)} (G j)) :
    ∃ T : 𝓓'(Ω, F), ∀ j : Fin n, ∂_{EuclideanSpace.single j (1 : ℝ)} T = G j := by
  obtain ⟨T, hT⟩ := exists_grad_eq_of_simplyConnected G hG
  exact ⟨T, grad_eq_iff.mp hT⟩

/-- On a simply connected open subset `Ω` of `EuclideanSpace ℝ (Fin n)`, a tuple
`G : Fin n → 𝓓'(Ω, F)` of Banach-valued distributions is the distributional gradient of some
`T : 𝓓'(Ω, F)` (`Papers.arxiv_2204_08969.grad T = G`) if and only if it satisfies
`∂_{e_j} (G k) = ∂_{e_k} (G j)` for all `j, k : Fin n`. -/
theorem exists_grad_eq_iff_of_simplyConnected (G : Fin n → 𝓓'(Ω, F)) :
    (∃ T : 𝓓'(Ω, F), grad T = G) ↔
      ∀ j k : Fin n,
        ∂_{EuclideanSpace.single j (1 : ℝ)} (G k) =
          ∂_{EuclideanSpace.single k (1 : ℝ)} (G j) :=
  ⟨fun ⟨T, hT⟩ j k ↦ hT ▸ lineDerivOp_single_grad_comm T j k,
    exists_grad_eq_of_simplyConnected G⟩

/-- Two Banach-valued distributions with the same distributional gradient on a simply connected open
subset `Ω` of `EuclideanSpace ℝ (Fin n)` differ by integration against a unique constant with
respect to `volume`. -/
theorem existsUnique_sub_eq_ofFun_const_of_grad_eq_of_simplyConnected
    (T S : 𝓓'(Ω, F)) (hTS : grad T = grad S) :
    ∃! c : F, T - S = Distribution.ofFun Ω (fun _ ↦ c) volume ⊤ := by
  have hsc : IsSimplyConnected (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    inferInstanceAs (SimplyConnectedSpace Ω)
  exact existsUnique_sub_eq_ofFun_const_of_grad_eq T S hsc.isPathConnected.isConnected hTS

end GlobalPoincare

/-! ### Non-convex, genuinely singular two-dimensional benchmark -/

section NonconvexSingularBenchmark

/-- The L-shaped open subset `((-1, 2) × (-1, 1/2)) ∪ ((-1, 1/2) × (-1, 2))` of
`EuclideanSpace ℝ (Fin 2)`. -/
private def lShapeDomain : Opens (EuclideanSpace ℝ (Fin 2)) :=
  openRect (fun _ ↦ -1) ![2, 1 / 2] ⊔
    openRect (fun _ ↦ -1) ![1 / 2, 2]

private theorem zero_mem_lShapeRectLeft :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      openRect (fun _ ↦ -1) ![2, 1 / 2] := by
  rw [mem_openRect]
  intro i
  fin_cases i <;> simp

private theorem zero_mem_lShapeRectRight :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      openRect (fun _ ↦ -1) ![1 / 2, 2] := by
  rw [mem_openRect]
  intro i
  fin_cases i <;> simp

private theorem zero_mem_lShapeDomain :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ lShapeDomain :=
  Opens.mem_sup.mpr (Or.inl zero_mem_lShapeRectLeft)

private theorem not_convex_lShapeDomain :
    ¬ Convex ℝ (lShapeDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hconv
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 0]
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 3 / 2]
  have hp : p ∈ (lShapeDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine Opens.mem_sup.mpr (Or.inl (mem_openRect.mpr fun i ↦ ?_))
    fin_cases i
    · simp [p]
      norm_num
    · simp [p]
  have hq : q ∈ (lShapeDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine Opens.mem_sup.mpr (Or.inr (mem_openRect.mpr fun i ↦ ?_))
    fin_cases i
    · simp [q]
    · simp [q]
      norm_num
  have hm : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈
      (lShapeDomain : Set (EuclideanSpace ℝ (Fin 2))) :=
    hconv hp hq (by norm_num) (by norm_num) (by norm_num)
  rcases Opens.mem_sup.mp hm with hm₁ | hm₂
  · have hlt := (mem_openRect.mp hm₁ 1).2
    simp [p, q] at hlt
    linarith
  · have hlt := (mem_openRect.mp hm₂ 0).2
    simp [p, q] at hlt
    linarith

private theorem simplyConnectedSpace_lShapeDomain :
    SimplyConnectedSpace lShapeDomain := by
  have hstar₁ : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin 2))
      (openRect (fun _ ↦ -1) ![2, 1 / 2] : Set (EuclideanSpace ℝ (Fin 2))) :=
    (convex_openRect _ _).starConvex zero_mem_lShapeRectLeft
  have hstar₂ : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin 2))
      (openRect (fun _ ↦ -1) ![1 / 2, 2] : Set (EuclideanSpace ℝ (Fin 2))) :=
    (convex_openRect _ _).starConvex zero_mem_lShapeRectRight
  have hstar : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin 2))
      (lShapeDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [lShapeDomain, Opens.coe_sup]
    exact hstar₁.union hstar₂
  have hcontr : ContractibleSpace lShapeDomain :=
    hstar.contractibleSpace ⟨0, zero_mem_lShapeDomain⟩
  exact SimplyConnectedSpace.ofContractible lShapeDomain

private theorem grad_delta_zero_ne_zero {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω) (j : Fin 2) :
    grad (Distribution.delta (0 : EuclideanSpace ℝ (Fin 2)) : 𝓓'(Ω, ℝ)) j ≠ 0 := by
  intro hj
  obtain ⟨f, hfs, hfc, hfd, -, hf0⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Ω.isOpen.mem_nhds h0)
  let ψ : 𝓓(Ω, ℝ) := ⟨f, hfd, hfc, hfs⟩
  let L := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j
  let v := EuclideanSpace.single j (1 : ℝ)
  let φ : 𝓓(Ω, ℝ) := TestFunction.smulLeftCLM L.contDiff ψ
  have hval := DFunLike.congr_fun hj φ
  have hderiv : (∂_{v} φ : 𝓓(Ω, ℝ)) 0 = 1 := by
    rw [TestFunction.lineDerivOp_apply]
    have hcoe : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) = fun y ↦ L y • ψ y := by
      ext y
      simp [φ]
    have hsmul := TestFunction.lineDeriv_fun_smul_of_differentiableOn
      (L.contDiff.differentiable (WithTop.top_ne_zero)).differentiableOn ψ 0 v
    have hL0 : L 0 = 0 := by simp [L]
    have hLv : fderiv ℝ L 0 v = 1 := by rw [L.fderiv]; simp [L, v]
    have hψ0 : ψ 0 = 1 := hf0
    calc lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) 0 v
        = lineDeriv ℝ (fun y ↦ L y • ψ y) 0 v := by rw [hcoe]
      _ = L 0 • lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) 0 v + fderiv ℝ L 0 v • ψ 0 := hsmul
      _ = 1 := by rw [hL0, hLv, hψ0]; simp
  rw [grad_apply, Distribution.lineDerivOp_apply_apply, Distribution.delta_apply] at hval
  simp [v, hderiv] at hval

private theorem grad_delta_zero_ne_ofFun_const {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω)
    {p : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) (hp : (0 : EuclideanSpace ℝ (Fin 2)) ∉
      Metric.ball p r) (hball : Metric.ball p r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (j : Fin 2) (c : ℝ) :
    grad (Distribution.delta (0 : EuclideanSpace ℝ (Fin 2)) : 𝓓'(Ω, ℝ)) j ≠
      Distribution.ofFun Ω (fun _ ↦ c) volume ⊤ := by
  intro hc
  obtain ⟨χ, hχ_supp, -, hχ_int⟩ := TestFunction.exists_nonneg_integral_eq_one
    (Ω := Ω) (μ := volume) (n := ⊤) Metric.isOpen_ball (Metric.nonempty_ball.mpr hr) hball
  have hχ0 : (∂_{EuclideanSpace.single j (1 : ℝ)} χ : 𝓓(Ω, ℝ)) 0 = 0 :=
    image_eq_zero_of_notMem_tsupport fun hmem ↦
      hp (hχ_supp (TestFunction.tsupport_lineDerivOp_subset χ _ hmem))
  have hc0 : c = 0 := by
    have hval := DFunLike.congr_fun hc χ
    rw [grad_apply, Distribution.lineDerivOp_apply_apply, Distribution.delta_apply,
      Distribution.ofFun_apply (locallyIntegrableOn_const _), integral_smul_const, hχ_int,
      one_smul] at hval
    have hneg : (-∂_{EuclideanSpace.single j (1 : ℝ)} χ : 𝓓(Ω, ℝ)) 0 = 0 := by simp [hχ0]
    exact (hneg.symm.trans hval).symm
  have h0fun : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) = 0 := rfl
  rw [hc0, h0fun, Distribution.ofFun_zero] at hc
  exact grad_delta_zero_ne_zero h0 j hc

/-- **Non-convex, genuinely singular two-dimensional intended-domain witness.** On the L-shaped
union `Ω = ((-1, 2) × (-1, 1/2)) ∪ ((-1, 1/2) × (-1, 2))` of two open rectangles in
`EuclideanSpace ℝ (Fin 2)`, `Ω` is not convex, `Ω` is simply connected, and the singular tuple
`G = Papers.arxiv_2204_08969.grad (Distribution.delta 0) : Fin 2 → 𝓓'(Ω, ℝ)` has both components
nonzero, has neither component generated by a constant function, satisfies the mixed-partial
compatibility condition `∂_{e_j} (G k) = ∂_{e_k} (G j)`, and admits a global distributional
potential `T : 𝓓'(Ω, ℝ)` with `Papers.arxiv_2204_08969.grad T = G` via
`Papers.arxiv_2204_08969.exists_grad_eq_of_simplyConnected`. -/
theorem exists_nonconvex_simplyConnected_singular_poincare_fin_two :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (G : Fin 2 → 𝓓'(Ω, ℝ)),
      ¬ Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      SimplyConnectedSpace Ω ∧
      G 0 ≠ 0 ∧
      G 1 ≠ 0 ∧
      (∀ (j : Fin 2) (c : ℝ), G j ≠ Distribution.ofFun Ω (fun _ ↦ c) volume ⊤) ∧
      (∀ j k : Fin 2,
        ∂_{EuclideanSpace.single j (1 : ℝ)} (G k) =
          ∂_{EuclideanSpace.single k (1 : ℝ)} (G j)) ∧
      ∃ T : 𝓓'(Ω, ℝ), grad T = G := by
  let hsc : SimplyConnectedSpace lShapeDomain := simplyConnectedSpace_lShapeDomain
  let G : Fin 2 → 𝓓'(lShapeDomain, ℝ) :=
    grad (Distribution.delta (0 : EuclideanSpace ℝ (Fin 2)) : 𝓓'(lShapeDomain, ℝ))
  have hG_comm : ∀ j k : Fin 2,
      ∂_{EuclideanSpace.single j (1 : ℝ)} (G k) =
        ∂_{EuclideanSpace.single k (1 : ℝ)} (G j) :=
    fun j k ↦ lineDerivOp_single_grad_comm _ j k
  let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hp0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ Metric.ball p (1 / 2) := by
    rw [Metric.mem_ball, dist_zero_left, PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hball : Metric.ball p (1 / 2) ⊆
      (lShapeDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h0' : |x 0 - 1| < 1 / 2 := by
      have hcoord : ‖(x - p) 0‖ ≤ ‖x - p‖ := PiLp.norm_apply_le (x - p) 0
      simpa [p, Real.norm_eq_abs] using hcoord.trans_lt hx
    have h1' : |x 1| < 1 / 2 := by
      have hcoord : ‖(x - p) 1‖ ≤ ‖x - p‖ := PiLp.norm_apply_le (x - p) 1
      simpa [p, Real.norm_eq_abs] using hcoord.trans_lt hx
    rw [abs_lt] at h0' h1'
    refine Opens.mem_sup.mpr (Or.inl (mem_openRect.mpr fun i ↦ ?_))
    fin_cases i
    · simp; constructor <;> linarith
    · simp; constructor <;> linarith
  refine ⟨lShapeDomain, G, not_convex_lShapeDomain, hsc,
    grad_delta_zero_ne_zero zero_mem_lShapeDomain 0,
    grad_delta_zero_ne_zero zero_mem_lShapeDomain 1,
    grad_delta_zero_ne_ofFun_const zero_mem_lShapeDomain (by norm_num) hp0 hball,
    hG_comm,
    exists_grad_eq_of_simplyConnected G hG_comm⟩

end NonconvexSingularBenchmark

end

end Papers.arxiv_2204_08969
