module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yalchin Efendiev, Wing Tat Leung, Wenyuan
   Li, Zecheng Zhang, "Hybrid explicit-implicit learning for multiscale problems with time
   dependent source", arXiv:2208.06790 (v1), https://arxiv.org/abs/2208.06790, DOI:
   https://doi.org/10.1016/j.cnsns.2022.107081. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Papers.arxiv_2208_06790.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Constrained Energy Minimizing Multiscale Spaces

This module formalizes the Constrained Energy Minimizing (CEM) construction of `V_{H, 1} = V_{cem}`
and the spectral/constrained-energy construction of `V_{H, 2}` from Yalchin Efendiev, Wing Tat
Leung, Wenyuan Li, and Zecheng Zhang, *Hybrid explicit-implicit learning for multiscale problems
with time dependent source* (`arXiv:2208.06790v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_06790.IsLocalCemEigenpair`, `Papers.arxiv_2208_06790.localAuxSpace`,
  `Papers.arxiv_2208_06790.globalAuxSpace`, `Papers.arxiv_2208_06790.globalAuxBilin`,
  `Papers.arxiv_2208_06790.sAuxProj`, `Papers.arxiv_2208_06790.auxKernel`:
  local generalized spectral eigenpairs, auxiliary spaces, `s`-projection `Π`, and kernel `Ṽ`.
* `Papers.arxiv_2208_06790.IsCemSaddleSolution`,
  `Papers.arxiv_2208_06790.existsUnique_cemSaddleSolution`,
  `Papers.arxiv_2208_06790.cemBasisFun`, `Papers.arxiv_2208_06790.cemMultiplier`,
  `Papers.arxiv_2208_06790.a_cemBasisFun_le`, `Papers.arxiv_2208_06790.a_cemBasisFun_eq_iff`,
  `Papers.arxiv_2208_06790.cemSpace`:
  oversampled CEM saddle-point well-posedness, energy optimality, and first multiscale space.
* `Papers.arxiv_2208_06790.IsSecondAuxEigenpair`, `Papers.arxiv_2208_06790.secondAuxSpace`,
  `Papers.arxiv_2208_06790.IsSecondSubspaceSaddleSolution`,
  `Papers.arxiv_2208_06790.existsUnique_secondSubspaceSaddleSolution`,
  `Papers.arxiv_2208_06790.secondBasisFun`, `Papers.arxiv_2208_06790.secondMultiplier₁`,
  `Papers.arxiv_2208_06790.secondMultiplier₁_def`, `Papers.arxiv_2208_06790.secondMultiplier₂`,
  `Papers.arxiv_2208_06790.secondMultiplier₂_def`,
  `Papers.arxiv_2208_06790.a_secondBasisFun_le`,
  `Papers.arxiv_2208_06790.a_secondBasisFun_eq_iff`,
  `Papers.arxiv_2208_06790.secondMultiscaleSpace`:
  second spectral problem on `V(K_i) ∩ Ṽ`, two-constraint saddle problem, and `V_{H, 2}`.
* `Papers.arxiv_2208_06790.cemSpace_inf_auxKernel_eq_bot`,
  `Papers.arxiv_2208_06790.cemSpace_inf_secondMultiscaleSpace_eq_bot`,
  `Papers.arxiv_2208_06790.cemSpace_strengthenedCauchySchwarzConst_lt_one`,
  `Papers.arxiv_2208_06790.exists_nonorthogonal_cem_multiscale_spaces_fin3`:
  global disjointness, strict strengthened Cauchy–Schwarz `γ < 1`, and 3D witness (`0 < γ < 1`).

## Source correspondence

* `paper17.tex` (`arXiv:2208.06790v1`), Section 2.1.1
  (`\label{SpaceConstructSection}`, lines 243–311): local spectral problem (lines 263–267),
  `V_{aux}^{(i)}` and `V_{aux}` (lines 269, 272), `Π` (lines 270–274), CEM saddle equations and
  `V_{cem}` (lines 276–285), `Ṽ` (line 292), second spectral problem (`\label{eq:spectralCEM2}`,
  line 299), `V_{aux, 2}` (line 302), two-constraint system (`\label{eq:v2a}`–`\label{eq:v2c}`,
  lines 306–308), and `V_{H, 2}` (line 310).

## Formalization Notes

In lines 276 and 304 of `paper17.tex`, multipliers are written in `V_{aux}` and `V_{aux, 2}`
while constraints in lines 279 and 306–308 act on an oversampled patch `K_i^+`. Parameterizing by
general subspaces `V_aux_ov ≤ V_ov` and `V_aux2_ov ≤ V_ov` encompasses both localized
`V_{aux}(K_i^+)` and the global regime `K_i^+ = Ω`.
-/

public section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2208_06790

/-! ### 1. Local Spectral Problem, Auxiliary Spaces, and `s`-Orthogonal Projection -/

section AuxiliarySpacesAndProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Generalized local eigenpair `(ψ, lam)` on `V_loc` satisfying `a_loc ψ v = lam * s_loc ψ v` for
all `v ∈ V_loc`. -/
def IsLocalCemEigenpair (V_loc : Submodule ℝ H) (a_loc s_loc : LinearMap.BilinForm ℝ H)
    (ψ : H) (lam : ℝ) : Prop :=
  ψ ∈ V_loc ∧ ∀ v ∈ V_loc, a_loc ψ v = lam * s_loc ψ v

@[simp, grind =]
theorem isLocalCemEigenpair_iff (V_loc : Submodule ℝ H) (a_loc s_loc : LinearMap.BilinForm ℝ H)
    (ψ : H) (lam : ℝ) :
    IsLocalCemEigenpair V_loc a_loc s_loc ψ lam ↔
      ψ ∈ V_loc ∧ ∀ v ∈ V_loc, a_loc ψ v = lam * s_loc ψ v := by rfl

/-- Rayleigh quotient identity `lam = a_loc ψ ψ / s_loc ψ ψ` when `s_loc ψ ψ ≠ 0`. -/
theorem IsLocalCemEigenpair.eigenvalue_eq {V_loc : Submodule ℝ H}
    {a_loc s_loc : LinearMap.BilinForm ℝ H} {ψ : H} {lam : ℝ}
    (heig : IsLocalCemEigenpair V_loc a_loc s_loc ψ lam) (hs : s_loc ψ ψ ≠ 0) :
    lam = a_loc ψ ψ / s_loc ψ ψ :=
  eq_div_of_mul_eq hs (heig.2 ψ heig.1).symm

/-- Local auxiliary subspace spanned by `L_i` selected local spectral eigenfunctions. -/
def localAuxSpace {L_i : ℕ} (ψ : Fin L_i → H) : Submodule ℝ H := Submodule.span ℝ (Set.range ψ)

theorem localAuxSpace_def {L_i : ℕ} (ψ : Fin L_i → H) :
    localAuxSpace ψ = Submodule.span ℝ (Set.range ψ) := by rfl

/-- Every selected basis vector `ψ j` belongs to `localAuxSpace ψ`. -/
theorem mem_localAuxSpace {L_i : ℕ} (ψ : Fin L_i → H) (j : Fin L_i) : ψ j ∈ localAuxSpace ψ :=
  Submodule.subset_span ⟨j, rfl⟩

instance instFiniteDimensionalLocalAuxSpace {L_i : ℕ} (ψ : Fin L_i → H) :
    FiniteDimensional ℝ (localAuxSpace ψ) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range ψ)

/-- Global auxiliary subspace formed as the supremum of `N_e` local auxiliary subspaces. -/
def globalAuxSpace {N_e : ℕ} (V_aux_loc : Fin N_e → Submodule ℝ H) : Submodule ℝ H :=
  ⨆ i, V_aux_loc i

theorem globalAuxSpace_def {N_e : ℕ} (V_aux_loc : Fin N_e → Submodule ℝ H) :
    globalAuxSpace V_aux_loc = ⨆ i, V_aux_loc i := by rfl

/-- Each local auxiliary subspace embeds into `globalAuxSpace V_aux_loc`. -/
theorem le_globalAuxSpace {N_e : ℕ} (V_aux_loc : Fin N_e → Submodule ℝ H) (i : Fin N_e) :
    V_aux_loc i ≤ globalAuxSpace V_aux_loc := le_iSup V_aux_loc i

instance instFiniteDimensionalGlobalAuxSpace {N_e : ℕ} (V_aux_loc : Fin N_e → Submodule ℝ H)
    [∀ i, FiniteDimensional ℝ (V_aux_loc i)] :
    FiniteDimensional ℝ (globalAuxSpace V_aux_loc) := by rw [globalAuxSpace_def]; infer_instance

/-- Global auxiliary bilinear form assembled by summing `N_e` local bilinear forms. -/
def globalAuxBilin {N_e : ℕ} (s_loc : Fin N_e → LinearMap.BilinForm ℝ H) :
    LinearMap.BilinForm ℝ H := ∑ i, s_loc i

theorem globalAuxBilin_def {N_e : ℕ} (s_loc : Fin N_e → LinearMap.BilinForm ℝ H) :
    globalAuxBilin s_loc = ∑ i, s_loc i := by rfl

@[simp, grind =]
theorem globalAuxBilin_apply {N_e : ℕ} (s_loc : Fin N_e → LinearMap.BilinForm ℝ H) (u v : H) :
    globalAuxBilin s_loc u v = ∑ i, s_loc i u v := by simp [globalAuxBilin_def]

private lemma nondegenerate_restrict_of_pos {W : Submodule ℝ H} {b : LinearMap.BilinForm ℝ H}
    (hb_pos : ∀ v ∈ W, v ≠ 0 → 0 < b v v) : (b.restrict W).Nondegenerate :=
  ⟨fun x hx ↦ by by_contra h0; exact (hb_pos x x.2 (Subtype.coe_ne_coe.mpr h0)).ne' (hx x),
    fun y hy ↦ by by_contra h0; exact (hb_pos y y.2 (Subtype.coe_ne_coe.mpr h0)).ne' (hy y)⟩

private noncomputable def bilinSolveEquiv {W : Submodule ℝ H} [FiniteDimensional ℝ W]
    {b : LinearMap.BilinForm ℝ H} (hb_pos : ∀ v ∈ W, v ≠ 0 → 0 < b v v) :
    Module.Dual ℝ W ≃ₗ[ℝ] W :=
  ((b.restrict W).toDual (nondegenerate_restrict_of_pos hb_pos)).symm

private lemma eq_bilinSolveEquiv {W : Submodule ℝ H} [FiniteDimensional ℝ W]
    {b : LinearMap.BilinForm ℝ H} (hb_pos : ∀ v ∈ W, v ≠ 0 → 0 < b v v)
    {ℓ : Module.Dual ℝ W} {w : H} (hw : w ∈ W) (heq : ∀ v : W, b w (v : H) = ℓ v) :
    w = (bilinSolveEquiv hb_pos ℓ : H) := by
  let hnd := nondegenerate_restrict_of_pos hb_pos
  have hdual : (b.restrict W).toDual hnd ⟨w, hw⟩ = ℓ := by ext v; exact heq v
  exact congrArg Subtype.val (((b.restrict W).toDual hnd).eq_symm_apply.mpr hdual)

/-- Unique existence of the `s`-projection of `u : H` onto a finite-dimensional subspace `V_aux`
on which `s` is strictly positive-definite. -/
theorem existsUnique_sAuxProj {V_aux : Submodule ℝ H} [FiniteDimensional ℝ V_aux]
    {s : LinearMap.BilinForm ℝ H} (hs_pos : ∀ v ∈ V_aux, v ≠ 0 → 0 < s v v) (u : H) :
    ∃! w : H, w ∈ V_aux ∧ ∀ v ∈ V_aux, s w v = s u v := by
  let ℓ : Module.Dual ℝ V_aux := (s u).domRestrict V_aux
  let w₀ : V_aux := bilinSolveEquiv hs_pos ℓ
  refine ⟨(w₀ : H), ⟨w₀.2, fun v hv ↦ (s.restrict V_aux).apply_toDual_symm_apply ℓ ⟨v, hv⟩⟩, ?_⟩
  rintro w ⟨hw, heq⟩; exact eq_bilinSolveEquiv hs_pos hw fun v ↦ heq (v : H) v.2

/-- Linear `s`-projection operator `Π : H →ₗ[ℝ] H` onto a finite-dimensional subspace `V_aux`
characterized by `s (Π u) v = s u v` for all `v ∈ V_aux`. -/
noncomputable def sAuxProj {V_aux : Submodule ℝ H} [FiniteDimensional ℝ V_aux]
    {s : LinearMap.BilinForm ℝ H} (hs_pos : ∀ v ∈ V_aux, v ≠ 0 → 0 < s v v) : H →ₗ[ℝ] H where
  toFun u := (bilinSolveEquiv hs_pos ((s u).domRestrict V_aux) : H)
  map_add' u₁ u₂ := by
    have h : (s (u₁ + u₂)).domRestrict V_aux =
        (s u₁).domRestrict V_aux + (s u₂).domRestrict V_aux := by ext v; simp
    rw [h, map_add]; rfl
  map_smul' c u := by
    have h : (s (c • u)).domRestrict V_aux = c • (s u).domRestrict V_aux := by ext v; simp
    rw [h, map_smul]; rfl

/-- For every `u : H`, `sAuxProj hs_pos u` lies in `V_aux`. -/
theorem sAuxProj_mem {V_aux : Submodule ℝ H} [FiniteDimensional ℝ V_aux]
    {s : LinearMap.BilinForm ℝ H} (hs_pos : ∀ v ∈ V_aux, v ≠ 0 → 0 < s v v) (u : H) :
    sAuxProj hs_pos u ∈ V_aux :=
  (bilinSolveEquiv hs_pos ((s u).domRestrict V_aux)).2

/-- Defining variational identity `s (sAuxProj hs_pos u) v = s u v` for `v ∈ V_aux`. -/
@[simp, grind =]
theorem s_sAuxProj_eq {V_aux : Submodule ℝ H} [FiniteDimensional ℝ V_aux]
    {s : LinearMap.BilinForm ℝ H} (hs_pos : ∀ v ∈ V_aux, v ≠ 0 → 0 < s v v)
    (u : H) {v : H} (hv : v ∈ V_aux) : s (sAuxProj hs_pos u) v = s u v :=
  (s.restrict V_aux).apply_toDual_symm_apply ((s u).domRestrict V_aux) ⟨v, hv⟩

/-- Uniqueness characterization of `sAuxProj hs_pos u` in `V_aux`. -/
theorem eq_sAuxProj_of_forall_s_eq {V_aux : Submodule ℝ H} [FiniteDimensional ℝ V_aux]
    {s : LinearMap.BilinForm ℝ H} (hs_pos : ∀ v ∈ V_aux, v ≠ 0 → 0 < s v v)
    {u w : H} (hw : w ∈ V_aux) (heq : ∀ v ∈ V_aux, s w v = s u v) :
    w = sAuxProj hs_pos u :=
  eq_bilinSolveEquiv hs_pos hw fun v ↦ heq (v : H) v.2

/-- `sAuxProj` acts as the identity on elements of `V_aux`. -/
@[simp, grind =]
theorem sAuxProj_eq_self {V_aux : Submodule ℝ H} [FiniteDimensional ℝ V_aux]
    {s : LinearMap.BilinForm ℝ H} (hs_pos : ∀ v ∈ V_aux, v ≠ 0 → 0 < s v v)
    {u : H} (hu : u ∈ V_aux) : sAuxProj hs_pos u = u :=
  (eq_sAuxProj_of_forall_s_eq hs_pos hu fun _ _ ↦ rfl).symm

/-- `sAuxProj` is idempotent on `H`. -/
@[simp, grind =]
theorem sAuxProj_idem {V_aux : Submodule ℝ H} [FiniteDimensional ℝ V_aux]
    {s : LinearMap.BilinForm ℝ H} (hs_pos : ∀ v ∈ V_aux, v ≠ 0 → 0 < s v v) (u : H) :
    sAuxProj hs_pos (sAuxProj hs_pos u) = sAuxProj hs_pos u :=
  sAuxProj_eq_self hs_pos (sAuxProj_mem hs_pos u)

/-- Kernel subspace `{v ∈ V : sAuxProj hs_pos v = 0}` inside an ambient subspace `V`. -/
noncomputable def auxKernel (V : Submodule ℝ H) {V_aux : Submodule ℝ H}
    [FiniteDimensional ℝ V_aux] {s : LinearMap.BilinForm ℝ H}
    (hs_pos : ∀ v ∈ V_aux, v ≠ 0 → 0 < s v v) : Submodule ℝ H :=
  V ⊓ LinearMap.ker (sAuxProj hs_pos)

theorem auxKernel_def (V : Submodule ℝ H) {V_aux : Submodule ℝ H} [FiniteDimensional ℝ V_aux]
    {s : LinearMap.BilinForm ℝ H} (hs_pos : ∀ v ∈ V_aux, v ≠ 0 → 0 < s v v) :
    auxKernel V hs_pos = V ⊓ LinearMap.ker (sAuxProj hs_pos) := by rfl

@[simp, grind =]
theorem mem_auxKernel_iff (V : Submodule ℝ H) {V_aux : Submodule ℝ H} [FiniteDimensional ℝ V_aux]
    {s : LinearMap.BilinForm ℝ H} (hs_pos : ∀ v ∈ V_aux, v ≠ 0 → 0 < s v v) {v : H} :
    v ∈ auxKernel V hs_pos ↔ v ∈ V ∧ sAuxProj hs_pos v = 0 := by rfl

/-- Variational characterization of `auxKernel` via vanishing `s`-moments against `V_aux`. -/
theorem mem_auxKernel_iff_forall_s_eq_zero (V : Submodule ℝ H) {V_aux : Submodule ℝ H}
    [FiniteDimensional ℝ V_aux] {s : LinearMap.BilinForm ℝ H}
    (hs_pos : ∀ v ∈ V_aux, v ≠ 0 → 0 < s v v) {v : H} :
    v ∈ auxKernel V hs_pos ↔ v ∈ V ∧ ∀ ν ∈ V_aux, s v ν = 0 := by
  rw [mem_auxKernel_iff]
  refine and_congr_right fun _ ↦ ⟨fun h0 ν hν ↦ ?_, fun h0 ↦ ?_⟩
  · have heq := s_sAuxProj_eq hs_pos v hν
    rw [h0, map_zero, LinearMap.zero_apply] at heq; exact heq.symm
  · refine (eq_sAuxProj_of_forall_s_eq hs_pos V_aux.zero_mem fun ν hν ↦ ?_).symm
    rw [map_zero, LinearMap.zero_apply, h0 ν hν]

/-- `auxKernel V hs_pos` is a submodule of `V`. -/
theorem auxKernel_le (V : Submodule ℝ H) {V_aux : Submodule ℝ H} [FiniteDimensional ℝ V_aux]
    {s : LinearMap.BilinForm ℝ H} (hs_pos : ∀ v ∈ V_aux, v ≠ 0 → 0 < s v v) :
    auxKernel V hs_pos ≤ V := inf_le_left

end AuxiliarySpacesAndProjection

/-! ### 2. Oversampled CEM Saddle-Point Problem and First Multiscale Space -/

section CemSubspace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Saddle-point optimality conditions for an oversampled CEM basis function `φ ∈ V_ov` and
multiplier `μ ∈ V_aux_ov` associated with `ψ : H`. -/
def IsCemSaddleSolution (V_ov V_aux_ov : Submodule ℝ H) (a s : LinearMap.BilinForm ℝ H)
    (ψ φ μ : H) : Prop :=
  φ ∈ V_ov ∧ μ ∈ V_aux_ov ∧ (∀ v ∈ V_ov, a φ v + s μ v = 0) ∧ (∀ ν ∈ V_aux_ov, s φ ν = s ψ ν)

@[simp, grind =]
theorem isCemSaddleSolution_iff (V_ov V_aux_ov : Submodule ℝ H) (a s : LinearMap.BilinForm ℝ H)
    (ψ φ μ : H) :
    IsCemSaddleSolution V_ov V_aux_ov a s ψ φ μ ↔
      φ ∈ V_ov ∧ μ ∈ V_aux_ov ∧ (∀ v ∈ V_ov, a φ v + s μ v = 0) ∧
        (∀ ν ∈ V_aux_ov, s φ ν = s ψ ν) := by rfl

private lemma finiteDimensional_of_le {U W : Submodule ℝ H} [FiniteDimensional ℝ W] (h : U ≤ W) :
    FiniteDimensional ℝ U :=
  Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

/-- Unique solvability of the oversampled CEM saddle-point problem for every target `ψ : H` when
`V_ov` is finite-dimensional, `V_aux_ov ≤ V_ov`, `a` is strictly positive-definite on `V_ov`, and
`s` is symmetric and strictly positive-definite on `V_aux_ov`. -/
theorem existsUnique_cemSaddleSolution {V_ov V_aux_ov : Submodule ℝ H} [FiniteDimensional ℝ V_ov]
    (hsub : V_aux_ov ≤ V_ov) {a s : LinearMap.BilinForm ℝ H}
    (ha_pos : ∀ v ∈ V_ov, v ≠ 0 → 0 < a v v) (hs_sym : s.IsSymm)
    (hs_pos : ∀ ν ∈ V_aux_ov, ν ≠ 0 → 0 < s ν ν) (ψ : H) :
    ∃! p : H × H, IsCemSaddleSolution V_ov V_aux_ov a s ψ p.1 p.2 := by
  have : FiniteDimensional ℝ V_aux_ov := finiteDimensional_of_le hsub
  let K_ov : Submodule ℝ H := auxKernel V_ov hs_pos
  have : FiniteDimensional ℝ K_ov := finiteDimensional_of_le (auxKernel_le V_ov hs_pos)
  have ha_K : ∀ z ∈ K_ov, z ≠ 0 → 0 < a z z := fun z hz ↦ ha_pos z (auxKernel_le V_ov hs_pos hz)
  let ψ_s : H := sAuxProj hs_pos ψ
  let w₀ : K_ov := bilinSolveEquiv ha_K ((-a ψ_s).domRestrict K_ov)
  let φ : H := ψ_s + (w₀ : H)
  have hφ_mem : φ ∈ V_ov :=
    V_ov.add_mem (hsub (sAuxProj_mem hs_pos ψ)) (auxKernel_le V_ov hs_pos w₀.2)
  have hw₀_s : ∀ ν ∈ V_aux_ov, s (w₀ : H) ν = 0 :=
    ((mem_auxKernel_iff_forall_s_eq_zero V_ov hs_pos).mp w₀.2).2
  have hφ_s : ∀ ν ∈ V_aux_ov, s φ ν = s ψ ν := fun ν hν ↦ by
    change s (ψ_s + (w₀ : H)) ν = s ψ ν
    rw [map_add, LinearMap.add_apply, s_sAuxProj_eq hs_pos ψ hν, hw₀_s ν hν, add_zero]
  have hφ_K : ∀ z ∈ K_ov, a φ z = 0 := fun z hz ↦ by
    have hw₀_eq : a (w₀ : H) z = -a ψ_s z :=
      (a.restrict K_ov).apply_toDual_symm_apply ((-a ψ_s).domRestrict K_ov) ⟨z, hz⟩
    change a (ψ_s + (w₀ : H)) z = 0; rw [map_add, LinearMap.add_apply, hw₀_eq, add_neg_cancel]
  let μ₀ : V_aux_ov := bilinSolveEquiv hs_pos ((-a φ).domRestrict V_aux_ov)
  have hφ_μ₀ : ∀ v ∈ V_ov, a φ v + s (μ₀ : H) v = 0 := fun v hv ↦ by
    let ν_v : H := sAuxProj hs_pos v
    have hν_mem : ν_v ∈ V_aux_ov := sAuxProj_mem hs_pos v
    let z_v : H := v - ν_v
    have hz_mem : z_v ∈ K_ov := (mem_auxKernel_iff_forall_s_eq_zero V_ov hs_pos).mpr
      ⟨V_ov.sub_mem hv (hsub hν_mem), fun ν hν ↦ by
        change s (v - ν_v) ν = 0
        rw [map_sub, LinearMap.sub_apply, s_sAuxProj_eq hs_pos v hν, sub_self]⟩
    have hμ_ν : s (μ₀ : H) ν_v = -a φ ν_v :=
      (s.restrict V_aux_ov).apply_toDual_symm_apply ((-a φ).domRestrict V_aux_ov) ⟨ν_v, hν_mem⟩
    have hμ_z : s (μ₀ : H) z_v = 0 := (hs_sym.eq (μ₀ : H) z_v).trans <|
      ((mem_auxKernel_iff_forall_s_eq_zero V_ov hs_pos).mp hz_mem).2 (μ₀ : H) μ₀.2
    rw [(add_sub_cancel ν_v v).symm, map_add (a φ), map_add (s (μ₀ : H)), hμ_ν, hφ_K z_v hz_mem,
      hμ_z]; ring
  refine ⟨(φ, (μ₀ : H)), ⟨hφ_mem, μ₀.2, hφ_μ₀, hφ_s⟩, ?_⟩
  rintro ⟨φ', μ'⟩ ⟨hφ'_mem, hμ'_mem, hvar', hs'⟩
  have hδφ : φ' - φ ∈ V_ov := V_ov.sub_mem hφ'_mem hφ_mem
  have hδμ : μ' - (μ₀ : H) ∈ V_aux_ov := V_aux_ov.sub_mem hμ'_mem μ₀.2
  have hdiff : ∀ v ∈ V_ov, a (φ' - φ) v + s (μ' - (μ₀ : H)) v = 0 := fun v hv ↦ by
    have h1 := hvar' v hv; have h2 := hφ_μ₀ v hv
    rw [map_sub, LinearMap.sub_apply, map_sub, LinearMap.sub_apply]; linarith
  have hφ_eq : φ' = φ := by
    have hv := hdiff (φ' - φ) hδφ
    have hs_δ : s (φ' - φ) (μ' - (μ₀ : H)) = 0 := by
      rw [s.map_sub, LinearMap.sub_apply, hs' _ hδμ, hφ_s _ hδμ, sub_self]
    have ha0 : a (φ' - φ) (φ' - φ) = 0 := by have := (hs_sym.eq _ _).trans hs_δ; linarith
    by_contra hne; exact (ha_pos (φ' - φ) hδφ (sub_ne_zero.mpr hne)).ne' ha0
  have hμ_eq : μ' = (μ₀ : H) := by
    have hv := hdiff (μ' - (μ₀ : H)) (hsub hδμ)
    rw [hφ_eq, sub_self, map_zero, LinearMap.zero_apply, zero_add] at hv
    by_contra hne; exact (hs_pos (μ' - (μ₀ : H)) hδμ (sub_ne_zero.mpr hne)).ne' hv
  exact Prod.ext hφ_eq hμ_eq

section CemBasisAPI

variable {V_ov V_aux_ov : Submodule ℝ H} [FiniteDimensional ℝ V_ov] (hsub : V_aux_ov ≤ V_ov)
  {a s : LinearMap.BilinForm ℝ H} (ha_pos : ∀ v ∈ V_ov, v ≠ 0 → 0 < a v v) (hs_sym : s.IsSymm)
  (hs_pos : ∀ ν ∈ V_aux_ov, ν ≠ 0 → 0 < s ν ν)

/-- Oversampled CEM basis function `φ ∈ V_ov` solving the CEM saddle-point problem for `ψ : H`. -/
noncomputable def cemBasisFun (ψ : H) : H :=
  (existsUnique_cemSaddleSolution hsub ha_pos hs_sym hs_pos ψ).choose.1

theorem cemBasisFun_def (ψ : H) :
    cemBasisFun hsub ha_pos hs_sym hs_pos ψ =
      (existsUnique_cemSaddleSolution hsub ha_pos hs_sym hs_pos ψ).choose.1 := by rfl

/-- Lagrange multiplier `μ ∈ V_aux_ov` associated with `cemBasisFun`. -/
noncomputable def cemMultiplier (ψ : H) : H :=
  (existsUnique_cemSaddleSolution hsub ha_pos hs_sym hs_pos ψ).choose.2

theorem cemMultiplier_def (ψ : H) :
    cemMultiplier hsub ha_pos hs_sym hs_pos ψ =
      (existsUnique_cemSaddleSolution hsub ha_pos hs_sym hs_pos ψ).choose.2 := by rfl

/-- `(cemBasisFun, cemMultiplier)` satisfies `IsCemSaddleSolution`. -/
theorem isCemSaddleSolution_cemBasisFun (ψ : H) :
    IsCemSaddleSolution V_ov V_aux_ov a s ψ (cemBasisFun hsub ha_pos hs_sym hs_pos ψ)
      (cemMultiplier hsub ha_pos hs_sym hs_pos ψ) :=
  (existsUnique_cemSaddleSolution hsub ha_pos hs_sym hs_pos ψ).choose_spec.1

/-- `cemBasisFun` belongs to `V_ov`. -/
theorem cemBasisFun_mem (ψ : H) : cemBasisFun hsub ha_pos hs_sym hs_pos ψ ∈ V_ov :=
  (isCemSaddleSolution_cemBasisFun hsub ha_pos hs_sym hs_pos ψ).1

/-- `cemMultiplier` belongs to `V_aux_ov`. -/
theorem cemMultiplier_mem (ψ : H) : cemMultiplier hsub ha_pos hs_sym hs_pos ψ ∈ V_aux_ov :=
  (isCemSaddleSolution_cemBasisFun hsub ha_pos hs_sym hs_pos ψ).2.1

/-- First saddle equation `a (cemBasisFun ... ψ) v + s (cemMultiplier ... ψ) v = 0` on `V_ov`. -/
theorem cemBasisFun_variational_eq (ψ : H) {v : H} (hv : v ∈ V_ov) :
    a (cemBasisFun hsub ha_pos hs_sym hs_pos ψ) v +
      s (cemMultiplier hsub ha_pos hs_sym hs_pos ψ) v = 0 :=
  (isCemSaddleSolution_cemBasisFun hsub ha_pos hs_sym hs_pos ψ).2.2.1 v hv

/-- Auxiliary moment constraint `s (cemBasisFun ... ψ) ν = s ψ ν` for `ν ∈ V_aux_ov`. -/
@[simp, grind =]
theorem s_cemBasisFun_eq (ψ : H) {ν : H} (hν : ν ∈ V_aux_ov) :
    s (cemBasisFun hsub ha_pos hs_sym hs_pos ψ) ν = s ψ ν :=
  (isCemSaddleSolution_cemBasisFun hsub ha_pos hs_sym hs_pos ψ).2.2.2 ν hν

/-- Any solution `(φ, μ)` of `IsCemSaddleSolution` equals `(cemBasisFun, cemMultiplier)`. -/
theorem eq_cemBasisFun_of_isCemSaddleSolution {ψ φ μ : H}
    (hsol : IsCemSaddleSolution V_ov V_aux_ov a s ψ φ μ) :
    φ = cemBasisFun hsub ha_pos hs_sym hs_pos ψ ∧
      μ = cemMultiplier hsub ha_pos hs_sym hs_pos ψ := by
  have heq := (existsUnique_cemSaddleSolution hsub ha_pos hs_sym hs_pos ψ).choose_spec.2
    (φ, μ) hsol
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

private lemma a_cemBasisFun_pythagoras (ha_sym : a.IsSymm) (ψ : H)
    {w : H} (hw : w ∈ V_ov) (hcon : ∀ ν ∈ V_aux_ov, s w ν = s ψ ν) :
    let φ := cemBasisFun hsub ha_pos hs_sym hs_pos ψ
    a w w = a φ φ + a (w - φ) (w - φ) := by
  intro φ
  let μ := cemMultiplier hsub ha_pos hs_sym hs_pos ψ
  have hz : w - φ ∈ V_ov := V_ov.sub_mem hw (cemBasisFun_mem hsub ha_pos hs_sym hs_pos ψ)
  have hμ : μ ∈ V_aux_ov := cemMultiplier_mem hsub ha_pos hs_sym hs_pos ψ
  have hs_zμ : s μ (w - φ) = 0 := by
    rw [hs_sym.eq, map_sub, LinearMap.sub_apply, hcon μ hμ,
      s_cemBasisFun_eq hsub ha_pos hs_sym hs_pos ψ hμ, sub_self]
  have ha_φz : a φ (w - φ) = 0 := by
    have := cemBasisFun_variational_eq hsub ha_pos hs_sym hs_pos ψ hz; linarith
  have ha_zφ : a (w - φ) φ = 0 := (ha_sym.eq (w - φ) φ).trans ha_φz
  have hexp : a w w = a φ φ + a φ (w - φ) + a (w - φ) φ + a (w - φ) (w - φ) := by
    conv_lhs => rw [(add_sub_cancel φ w).symm]
    simp only [map_add, LinearMap.add_apply]; ring
  linarith

/-- Constrained energy minimization optimality: `cemBasisFun` minimizes `a w w` over `w ∈ V_ov`
satisfying `∀ ν ∈ V_aux_ov, s w ν = s ψ ν`. -/
theorem a_cemBasisFun_le (ha_sym : a.IsSymm) (ψ : H)
    {w : H} (hw : w ∈ V_ov) (hcon : ∀ ν ∈ V_aux_ov, s w ν = s ψ ν) :
    a (cemBasisFun hsub ha_pos hs_sym hs_pos ψ) (cemBasisFun hsub ha_pos hs_sym hs_pos ψ) ≤
      a w w := by
  let φ := cemBasisFun hsub ha_pos hs_sym hs_pos ψ
  have hpyth := a_cemBasisFun_pythagoras hsub ha_pos hs_sym hs_pos ha_sym ψ hw hcon
  have hzz : 0 ≤ a (w - φ) (w - φ) := by
    by_cases h0 : w - φ = 0
    · simp [h0]
    · exact (ha_pos (w - φ)
        (V_ov.sub_mem hw (cemBasisFun_mem hsub ha_pos hs_sym hs_pos ψ)) h0).le
  change a φ φ ≤ a w w; linarith

/-- Equality in constrained energy minimization holds if and only if `w = cemBasisFun`. -/
theorem a_cemBasisFun_eq_iff (ha_sym : a.IsSymm) (ψ : H)
    {w : H} (hw : w ∈ V_ov) (hcon : ∀ ν ∈ V_aux_ov, s w ν = s ψ ν) :
    a w w = a (cemBasisFun hsub ha_pos hs_sym hs_pos ψ)
        (cemBasisFun hsub ha_pos hs_sym hs_pos ψ) ↔
      w = cemBasisFun hsub ha_pos hs_sym hs_pos ψ := by
  let φ := cemBasisFun hsub ha_pos hs_sym hs_pos ψ
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hpyth := a_cemBasisFun_pythagoras hsub ha_pos hs_sym hs_pos ha_sym ψ hw hcon
  have hzz : a (w - φ) (w - φ) = 0 := by change a w w = a φ φ at heq; linarith
  by_contra hne
  exact (ha_pos (w - φ) (V_ov.sub_mem hw (cemBasisFun_mem hsub ha_pos hs_sym hs_pos ψ))
    (sub_ne_zero.mpr hne)).ne' hzz

end CemBasisAPI

section CemSpaceAPI

variable {ι : Type*} {V_ov V_aux_ov : ι → Submodule ℝ H} [∀ k, FiniteDimensional ℝ (V_ov k)]
  (hsub : ∀ k, V_aux_ov k ≤ V_ov k) {a s : LinearMap.BilinForm ℝ H}
  (ha_pos : ∀ k, ∀ v ∈ V_ov k, v ≠ 0 → 0 < a v v) (hs_sym : s.IsSymm)
  (hs_pos : ∀ k, ∀ ν ∈ V_aux_ov k, ν ≠ 0 → 0 < s ν ν) (ψ : ι → H)

/-- Constrained Energy Minimizing (CEM) multiscale finite-element space spanned by an indexed
family of oversampled CEM basis functions. -/
noncomputable def cemSpace : Submodule ℝ H :=
  Submodule.span ℝ (Set.range fun k ↦ cemBasisFun (hsub k) (ha_pos k) hs_sym (hs_pos k) (ψ k))

theorem cemSpace_def :
    cemSpace hsub ha_pos hs_sym hs_pos ψ =
      Submodule.span ℝ
        (Set.range fun k ↦ cemBasisFun (hsub k) (ha_pos k) hs_sym (hs_pos k) (ψ k)) := by rfl

/-- Each `k`-th CEM basis function belongs to `cemSpace`. -/
theorem cemBasisFun_mem_cemSpace (k : ι) :
    cemBasisFun (hsub k) (ha_pos k) hs_sym (hs_pos k) (ψ k) ∈
      cemSpace hsub ha_pos hs_sym hs_pos ψ :=
  Submodule.subset_span ⟨k, rfl⟩

instance instFiniteDimensionalCemSpace [Finite ι] :
    FiniteDimensional ℝ (cemSpace hsub ha_pos hs_sym hs_pos ψ) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

end CemSpaceAPI

end CemSubspace

/-! ### 3. Second Local Spectral Problem, Two-Constraint Saddle Problem, and Second Subspace -/

section SecondMultiscaleSubspace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Eigenpair `(ξ, γ_eig)` of the second local spectral problem on `V_loc ⊓ V_tilde` with respect
to `a_loc` and the ambient inner product. -/
def IsSecondAuxEigenpair (V_loc V_tilde : Submodule ℝ H) (a_loc : LinearMap.BilinForm ℝ H)
    (ξ : H) (γ_eig : ℝ) : Prop :=
  ξ ∈ V_loc ⊓ V_tilde ∧ ∀ v ∈ V_loc ⊓ V_tilde, a_loc ξ v = γ_eig * ⟪ξ, v⟫_ℝ

@[simp, grind =]
theorem isSecondAuxEigenpair_iff (V_loc V_tilde : Submodule ℝ H) (a_loc : LinearMap.BilinForm ℝ H)
    (ξ : H) (γ_eig : ℝ) :
    IsSecondAuxEigenpair V_loc V_tilde a_loc ξ γ_eig ↔
      ξ ∈ V_loc ⊓ V_tilde ∧ ∀ v ∈ V_loc ⊓ V_tilde, a_loc ξ v = γ_eig * ⟪ξ, v⟫_ℝ := by rfl

/-- Rayleigh quotient identity `γ_eig = a_loc ξ ξ / ⟪ξ, ξ⟫_ℝ` for nonzero `ξ`. -/
theorem IsSecondAuxEigenpair.eigenvalue_eq {V_loc V_tilde : Submodule ℝ H}
    {a_loc : LinearMap.BilinForm ℝ H} {ξ : H} {γ_eig : ℝ}
    (heig : IsSecondAuxEigenpair V_loc V_tilde a_loc ξ γ_eig) (hξ : ξ ≠ 0) :
    γ_eig = a_loc ξ ξ / ⟪ξ, ξ⟫_ℝ :=
  eq_div_of_mul_eq (real_inner_self_pos.mpr hξ).ne' (heig.2 ξ heig.1).symm

/-- Second auxiliary space spanned by an indexed family of second-stage eigenfunctions. -/
def secondAuxSpace {κ : Type*} (ξ : κ → H) : Submodule ℝ H := Submodule.span ℝ (Set.range ξ)

theorem secondAuxSpace_def {κ : Type*} (ξ : κ → H) :
    secondAuxSpace ξ = Submodule.span ℝ (Set.range ξ) := by rfl

/-- Every basis function `ξ k` belongs to `secondAuxSpace ξ`. -/
theorem mem_secondAuxSpace {κ : Type*} (ξ : κ → H) (k : κ) : ξ k ∈ secondAuxSpace ξ :=
  Submodule.subset_span ⟨k, rfl⟩

/-- When every `ξ k` solves a second local spectral problem on `V_loc k ⊓ V_tilde`, the span
`secondAuxSpace ξ` is contained in `V_tilde`. -/
theorem secondAuxSpace_le_of_eigenpairs {κ : Type*} {V_loc : κ → Submodule ℝ H}
    {V_tilde : Submodule ℝ H} {a_loc : κ → LinearMap.BilinForm ℝ H}
    {ξ : κ → H} {γ_eig : κ → ℝ}
    (heig : ∀ k, IsSecondAuxEigenpair (V_loc k) V_tilde (a_loc k) (ξ k) (γ_eig k)) :
    secondAuxSpace ξ ≤ V_tilde := by
  rw [secondAuxSpace_def, Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact (heig k).1.2

instance instFiniteDimensionalSecondAuxSpace {κ : Type*} [Finite κ] (ξ : κ → H) :
    FiniteDimensional ℝ (secondAuxSpace ξ) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range ξ)

private def innerBilin : LinearMap.BilinForm ℝ H where
  toFun u :=
    { toFun := fun v ↦ ⟪u, v⟫_ℝ
      map_add' := fun _ _ ↦ inner_add_right _ _ _
      map_smul' := fun _ _ ↦ by simp [inner_smul_right] }
  map_add' _ _ := by ext v; simp [inner_add_left]
  map_smul' _ _ := by ext v; simp [inner_smul_left]

private lemma innerBilin_pos (W : Submodule ℝ H) : ∀ v ∈ W, v ≠ 0 → 0 < innerBilin v v :=
  fun _ _ hv ↦ real_inner_self_pos.mpr hv

/-- Two-constraint saddle-point conditions for a second-subspace basis function `ζ ∈ V_ov` and
multipliers `μ₁ ∈ V_aux_ov`, `μ₂ ∈ V_aux2_ov` associated with `ξ : H`. -/
def IsSecondSubspaceSaddleSolution (V_ov V_aux_ov V_aux2_ov : Submodule ℝ H)
    (a s : LinearMap.BilinForm ℝ H) (ξ ζ μ₁ μ₂ : H) : Prop :=
  ζ ∈ V_ov ∧ μ₁ ∈ V_aux_ov ∧ μ₂ ∈ V_aux2_ov ∧
    (∀ v ∈ V_ov, a ζ v + s μ₁ v + ⟪μ₂, v⟫_ℝ = 0) ∧
    (∀ ν ∈ V_aux_ov, s ζ ν = 0) ∧ (∀ ν ∈ V_aux2_ov, ⟪ζ, ν⟫_ℝ = ⟪ξ, ν⟫_ℝ)

@[simp, grind =]
theorem isSecondSubspaceSaddleSolution_iff (V_ov V_aux_ov V_aux2_ov : Submodule ℝ H)
    (a s : LinearMap.BilinForm ℝ H) (ξ ζ μ₁ μ₂ : H) :
    IsSecondSubspaceSaddleSolution V_ov V_aux_ov V_aux2_ov a s ξ ζ μ₁ μ₂ ↔
      ζ ∈ V_ov ∧ μ₁ ∈ V_aux_ov ∧ μ₂ ∈ V_aux2_ov ∧
        (∀ v ∈ V_ov, a ζ v + s μ₁ v + ⟪μ₂, v⟫_ℝ = 0) ∧
        (∀ ν ∈ V_aux_ov, s ζ ν = 0) ∧ (∀ ν ∈ V_aux2_ov, ⟪ζ, ν⟫_ℝ = ⟪ξ, ν⟫_ℝ) := by rfl

/-- Unique solvability of the two-constraint saddle-point problem for `(ζ, μ₁, μ₂)` when `V_ov` is
finite-dimensional, `V_aux_ov ≤ V_ov`, `V_aux2_ov ≤ V_ov`, `V_aux2_ov` is `s`-orthogonal to
`V_aux_ov`, `a` is strictly positive-definite on `V_ov`, and `s` is symmetric and strictly
positive-definite on `V_aux_ov`. -/
theorem existsUnique_secondSubspaceSaddleSolution {V_ov V_aux_ov V_aux2_ov : Submodule ℝ H}
    [FiniteDimensional ℝ V_ov] (hsub₁ : V_aux_ov ≤ V_ov) (hsub₂ : V_aux2_ov ≤ V_ov)
    {a s : LinearMap.BilinForm ℝ H} (hcompat : ∀ w ∈ V_aux2_ov, ∀ ν ∈ V_aux_ov, s w ν = 0)
    (ha_pos : ∀ v ∈ V_ov, v ≠ 0 → 0 < a v v) (hs_sym : s.IsSymm)
    (hs_pos : ∀ ν ∈ V_aux_ov, ν ≠ 0 → 0 < s ν ν) (ξ : H) :
    ∃! p : H × H × H,
      IsSecondSubspaceSaddleSolution V_ov V_aux_ov V_aux2_ov a s ξ p.1 p.2.1 p.2.2 := by
  have : FiniteDimensional ℝ V_aux_ov := finiteDimensional_of_le hsub₁
  let W₁ : Submodule ℝ H := auxKernel V_ov hs_pos
  have hW₁_le : W₁ ≤ V_ov := auxKernel_le V_ov hs_pos
  have : FiniteDimensional ℝ W₁ := finiteDimensional_of_le hW₁_le
  have haux2_W₁ : V_aux2_ov ≤ W₁ := fun w hw ↦
    (mem_auxKernel_iff_forall_s_eq_zero V_ov hs_pos).mpr ⟨hsub₂ hw, hcompat w hw⟩
  obtain ⟨⟨ζ, μ₂⟩, ⟨hζ_W₁, hμ₂_mem, hζ_W₁_eq, hζ_inner⟩, huniq_W₁⟩ :=
    existsUnique_cemSaddleSolution haux2_W₁ (fun w hw ↦ ha_pos w (hW₁_le hw))
      ⟨fun u v ↦ real_inner_comm v u⟩ (innerBilin_pos V_aux2_ov) ξ
  obtain ⟨hζ_ov, hζ_s⟩ := (mem_auxKernel_iff_forall_s_eq_zero V_ov hs_pos).mp hζ_W₁
  let ℓ₁ : Module.Dual ℝ V_aux_ov :=
    { toFun := fun ν ↦ -a ζ (ν : H) - ⟪μ₂, (ν : H)⟫_ℝ
      map_add' := fun _ _ ↦ by simp [map_add, inner_add_right]; ring
      map_smul' := fun _ _ ↦ by simp [map_smul, inner_smul_right]; ring }
  let μ₁ : V_aux_ov := bilinSolveEquiv hs_pos ℓ₁
  have hvar : ∀ v ∈ V_ov, a ζ v + s (μ₁ : H) v + ⟪μ₂, v⟫_ℝ = 0 := fun v hv ↦ by
    let ν_v : H := sAuxProj hs_pos v
    have hν_v : ν_v ∈ V_aux_ov := sAuxProj_mem hs_pos v
    let w_v : H := v - ν_v
    have hw_v : w_v ∈ W₁ := (mem_auxKernel_iff_forall_s_eq_zero V_ov hs_pos).mpr
      ⟨V_ov.sub_mem hv (hsub₁ hν_v), fun ν hν ↦ by
        change s (v - ν_v) ν = 0
        rw [map_sub, LinearMap.sub_apply, s_sAuxProj_eq hs_pos v hν, sub_self]⟩
    have hμ₁_ν : s (μ₁ : H) ν_v = -a ζ ν_v - ⟪μ₂, ν_v⟫_ℝ :=
      (s.restrict V_aux_ov).apply_toDual_symm_apply ℓ₁ ⟨ν_v, hν_v⟩
    have hμ₁_w : s (μ₁ : H) w_v = 0 := (hs_sym.eq (μ₁ : H) w_v).trans <|
      ((mem_auxKernel_iff_forall_s_eq_zero V_ov hs_pos).mp hw_v).2 (μ₁ : H) μ₁.2
    have hw_eq : a ζ w_v + ⟪μ₂, w_v⟫_ℝ = 0 := hζ_W₁_eq w_v hw_v
    rw [(add_sub_cancel ν_v v).symm, map_add (a ζ), map_add (s (μ₁ : H)), inner_add_right,
      hμ₁_ν, hμ₁_w]; linarith
  refine ⟨(ζ, (μ₁ : H), μ₂), ⟨hζ_ov, μ₁.2, hμ₂_mem, hvar, hζ_s, hζ_inner⟩, ?_⟩
  rintro ⟨ζ', μ₁', μ₂'⟩ ⟨hζ'_ov, hμ₁'_mem, hμ₂'_mem, hvar', hζ'_s, hζ'_inner⟩
  have hpair := huniq_W₁ (ζ', μ₂')
    ⟨(mem_auxKernel_iff_forall_s_eq_zero V_ov hs_pos).mpr ⟨hζ'_ov, hζ'_s⟩, hμ₂'_mem,
      fun w hw ↦ by
        have hw_eq := hvar' w (hW₁_le hw)
        have hs0 : s μ₁' w = 0 := (hs_sym.eq μ₁' w).trans
          (((mem_auxKernel_iff_forall_s_eq_zero V_ov hs_pos).mp hw).2 μ₁' hμ₁'_mem)
        change a ζ' w + ⟪μ₂', w⟫_ℝ = 0; linarith, hζ'_inner⟩
  have hζ_eq : ζ' = ζ := congrArg Prod.fst hpair
  have hμ₂_eq : μ₂' = μ₂ := congrArg Prod.snd hpair
  have hδμ₁ : μ₁' - (μ₁ : H) ∈ V_aux_ov := V_aux_ov.sub_mem hμ₁'_mem μ₁.2
  have hμ₁_eq : μ₁' = (μ₁ : H) := by
    have h1 : a ζ (μ₁' - (μ₁ : H)) + s μ₁' (μ₁' - (μ₁ : H)) + ⟪μ₂, μ₁' - (μ₁ : H)⟫_ℝ = 0 := by
      simpa only [hζ_eq, hμ₂_eq] using hvar' (μ₁' - (μ₁ : H)) (hsub₁ hδμ₁)
    have h2 := hvar (μ₁' - (μ₁ : H)) (hsub₁ hδμ₁)
    have hs0 : s (μ₁' - (μ₁ : H)) (μ₁' - (μ₁ : H)) = 0 := by
      rw [s.map_sub, LinearMap.sub_apply]; linarith
    by_contra hne; exact (hs_pos (μ₁' - (μ₁ : H)) hδμ₁ (sub_ne_zero.mpr hne)).ne' hs0
  exact Prod.ext hζ_eq (Prod.ext hμ₁_eq hμ₂_eq)

section SecondBasisAPI

variable {V_ov V_aux_ov V_aux2_ov : Submodule ℝ H} [FiniteDimensional ℝ V_ov]
  (hsub₁ : V_aux_ov ≤ V_ov) (hsub₂ : V_aux2_ov ≤ V_ov) {a s : LinearMap.BilinForm ℝ H}
  (hcompat : ∀ w ∈ V_aux2_ov, ∀ ν ∈ V_aux_ov, s w ν = 0)
  (ha_pos : ∀ v ∈ V_ov, v ≠ 0 → 0 < a v v) (hs_sym : s.IsSymm)
  (hs_pos : ∀ ν ∈ V_aux_ov, ν ≠ 0 → 0 < s ν ν)

/-- Second-subspace basis function `ζ ∈ V_ov` solving the two-constraint saddle-point problem for
`ξ : H`. -/
noncomputable def secondBasisFun (ξ : H) : H :=
  (existsUnique_secondSubspaceSaddleSolution hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ).choose.1

theorem secondBasisFun_def (ξ : H) :
    secondBasisFun hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ =
      (existsUnique_secondSubspaceSaddleSolution hsub₁ hsub₂ hcompat ha_pos hs_sym
        hs_pos ξ).choose.1 := by rfl

/-- First Lagrange multiplier `μ₁ ∈ V_aux_ov` associated with `secondBasisFun`. -/
noncomputable def secondMultiplier₁ (ξ : H) : H :=
  (existsUnique_secondSubspaceSaddleSolution hsub₁ hsub₂ hcompat ha_pos hs_sym
    hs_pos ξ).choose.2.1

theorem secondMultiplier₁_def (ξ : H) :
    secondMultiplier₁ hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ =
      (existsUnique_secondSubspaceSaddleSolution hsub₁ hsub₂ hcompat ha_pos hs_sym
        hs_pos ξ).choose.2.1 := by rfl

/-- Second Lagrange multiplier `μ₂ ∈ V_aux2_ov` associated with `secondBasisFun`. -/
noncomputable def secondMultiplier₂ (ξ : H) : H :=
  (existsUnique_secondSubspaceSaddleSolution hsub₁ hsub₂ hcompat ha_pos hs_sym
    hs_pos ξ).choose.2.2

theorem secondMultiplier₂_def (ξ : H) :
    secondMultiplier₂ hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ =
      (existsUnique_secondSubspaceSaddleSolution hsub₁ hsub₂ hcompat ha_pos hs_sym
        hs_pos ξ).choose.2.2 := by rfl

/-- `(secondBasisFun, secondMultiplier₁, secondMultiplier₂)` solves
`IsSecondSubspaceSaddleSolution`. -/
theorem isSecondSubspaceSaddleSolution_secondBasisFun (ξ : H) :
    IsSecondSubspaceSaddleSolution V_ov V_aux_ov V_aux2_ov a s ξ
      (secondBasisFun hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ)
      (secondMultiplier₁ hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ)
      (secondMultiplier₂ hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ) :=
  (existsUnique_secondSubspaceSaddleSolution hsub₁ hsub₂ hcompat ha_pos hs_sym
    hs_pos ξ).choose_spec.1

/-- `secondBasisFun` belongs to `V_ov`. -/
theorem secondBasisFun_mem (ξ : H) :
    secondBasisFun hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ ∈ V_ov :=
  (isSecondSubspaceSaddleSolution_secondBasisFun hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ).1

/-- `secondMultiplier₁` belongs to `V_aux_ov`. -/
theorem secondMultiplier₁_mem (ξ : H) :
    secondMultiplier₁ hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ ∈ V_aux_ov :=
  (isSecondSubspaceSaddleSolution_secondBasisFun hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ).2.1

/-- `secondMultiplier₂` belongs to `V_aux2_ov`. -/
theorem secondMultiplier₂_mem (ξ : H) :
    secondMultiplier₂ hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ ∈ V_aux2_ov :=
  (isSecondSubspaceSaddleSolution_secondBasisFun hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ).2.2.1

/-- Variational saddle identity on `V_ov` for `secondBasisFun` and its two multipliers. -/
theorem secondBasisFun_variational_eq (ξ : H) {v : H} (hv : v ∈ V_ov) :
    a (secondBasisFun hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ) v +
      s (secondMultiplier₁ hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ) v +
      ⟪secondMultiplier₂ hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ, v⟫_ℝ = 0 :=
  (isSecondSubspaceSaddleSolution_secondBasisFun hsub₁ hsub₂ hcompat ha_pos hs_sym
    hs_pos ξ).2.2.2.1 v hv

/-- Homogeneous `s`-orthogonality `s (secondBasisFun ... ξ) ν = 0` for `ν ∈ V_aux_ov`. -/
@[simp, grind =]
theorem s_secondBasisFun_eq_zero (ξ : H) {ν : H} (hν : ν ∈ V_aux_ov) :
    s (secondBasisFun hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ) ν = 0 :=
  (isSecondSubspaceSaddleSolution_secondBasisFun hsub₁ hsub₂ hcompat ha_pos hs_sym
    hs_pos ξ).2.2.2.2.1 ν hν

/-- Inner-product moment constraint `⟪secondBasisFun ... ξ, ν⟫_ℝ = ⟪ξ, ν⟫_ℝ` on `V_aux2_ov`. -/
@[simp, grind =]
theorem inner_secondBasisFun_eq (ξ : H) {ν : H} (hν : ν ∈ V_aux2_ov) :
    ⟪secondBasisFun hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ, ν⟫_ℝ = ⟪ξ, ν⟫_ℝ :=
  (isSecondSubspaceSaddleSolution_secondBasisFun hsub₁ hsub₂ hcompat ha_pos hs_sym
    hs_pos ξ).2.2.2.2.2 ν hν

/-- Any solution `(ζ, μ₁, μ₂)` of `IsSecondSubspaceSaddleSolution` has `ζ = secondBasisFun`. -/
theorem eq_secondBasisFun_of_isSecondSubspaceSaddleSolution {ξ ζ μ₁ μ₂ : H}
    (hsol : IsSecondSubspaceSaddleSolution V_ov V_aux_ov V_aux2_ov a s ξ ζ μ₁ μ₂) :
    ζ = secondBasisFun hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ :=
  congrArg Prod.fst <| (existsUnique_secondSubspaceSaddleSolution hsub₁ hsub₂ hcompat ha_pos
    hs_sym hs_pos ξ).choose_spec.2 (ζ, μ₁, μ₂) hsol

private lemma secondBasisFun_eq_cemOnKernel (ξ : H) :
    let _ : FiniteDimensional ℝ V_aux_ov := finiteDimensional_of_le hsub₁
    let W₁ := auxKernel V_ov hs_pos
    let _ : FiniteDimensional ℝ W₁ := finiteDimensional_of_le (auxKernel_le V_ov hs_pos)
    secondBasisFun hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ =
      cemBasisFun (V_ov := W₁)
        (fun w hw ↦ (mem_auxKernel_iff_forall_s_eq_zero V_ov hs_pos).mpr
          ⟨hsub₂ hw, hcompat w hw⟩)
        (fun w hw ↦ ha_pos w (auxKernel_le V_ov hs_pos hw))
        ⟨fun u v ↦ real_inner_comm v u⟩ (innerBilin_pos V_aux2_ov) ξ := by
  have : FiniteDimensional ℝ V_aux_ov := finiteDimensional_of_le hsub₁
  let W₁ := auxKernel V_ov hs_pos
  have : FiniteDimensional ℝ W₁ := finiteDimensional_of_le (auxKernel_le V_ov hs_pos)
  have hsol := isSecondSubspaceSaddleSolution_secondBasisFun hsub₁ hsub₂ hcompat ha_pos hs_sym
    hs_pos ξ
  refine (eq_cemBasisFun_of_isCemSaddleSolution _ _ _ _
    ⟨(mem_auxKernel_iff_forall_s_eq_zero V_ov hs_pos).mpr ⟨hsol.1, hsol.2.2.2.2.1⟩,
      hsol.2.2.1, fun w hw ↦ ?_, hsol.2.2.2.2.2⟩).1
  have hw_eq := hsol.2.2.2.1 w (auxKernel_le V_ov hs_pos hw)
  have hs0 : s _ w = 0 := (hs_sym.eq _ w).trans
    (((mem_auxKernel_iff_forall_s_eq_zero V_ov hs_pos).mp hw).2 _ hsol.2.1)
  change a _ w + ⟪_, w⟫_ℝ = 0; linarith

/-- Constrained energy minimization optimality of `secondBasisFun` over all `w ∈ V_ov` satisfying
`∀ ν ∈ V_aux_ov, s w ν = 0` and `∀ ν ∈ V_aux2_ov, ⟪w, ν⟫_ℝ = ⟪ξ, ν⟫_ℝ`. -/
theorem a_secondBasisFun_le (ha_sym : a.IsSymm) (ξ : H) {w : H} (hw : w ∈ V_ov)
    (hs_w : ∀ ν ∈ V_aux_ov, s w ν = 0) (hi_w : ∀ ν ∈ V_aux2_ov, ⟪w, ν⟫_ℝ = ⟪ξ, ν⟫_ℝ) :
    a (secondBasisFun hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ)
      (secondBasisFun hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ) ≤ a w w := by
  have : FiniteDimensional ℝ V_aux_ov := finiteDimensional_of_le hsub₁
  have : FiniteDimensional ℝ (auxKernel V_ov hs_pos) :=
    finiteDimensional_of_le (auxKernel_le V_ov hs_pos)
  rw [secondBasisFun_eq_cemOnKernel hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ]
  exact a_cemBasisFun_le _ _ _ _ ha_sym ξ
    ((mem_auxKernel_iff_forall_s_eq_zero V_ov hs_pos).mpr ⟨hw, hs_w⟩) hi_w

/-- Equality in constrained energy minimization for `secondBasisFun` holds iff
`w = secondBasisFun`. -/
theorem a_secondBasisFun_eq_iff (ha_sym : a.IsSymm) (ξ : H) {w : H} (hw : w ∈ V_ov)
    (hs_w : ∀ ν ∈ V_aux_ov, s w ν = 0) (hi_w : ∀ ν ∈ V_aux2_ov, ⟪w, ν⟫_ℝ = ⟪ξ, ν⟫_ℝ) :
    a w w = a (secondBasisFun hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ)
        (secondBasisFun hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ) ↔
      w = secondBasisFun hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ := by
  have : FiniteDimensional ℝ V_aux_ov := finiteDimensional_of_le hsub₁
  have : FiniteDimensional ℝ (auxKernel V_ov hs_pos) :=
    finiteDimensional_of_le (auxKernel_le V_ov hs_pos)
  rw [secondBasisFun_eq_cemOnKernel hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ]
  exact a_cemBasisFun_eq_iff _ _ _ _ ha_sym ξ
    ((mem_auxKernel_iff_forall_s_eq_zero V_ov hs_pos).mpr ⟨hw, hs_w⟩) hi_w

end SecondBasisAPI

section SecondSpaceAPI

variable {κ : Type*} {V_ov V_aux_ov V_aux2_ov : κ → Submodule ℝ H}
  [∀ k, FiniteDimensional ℝ (V_ov k)] (hsub₁ : ∀ k, V_aux_ov k ≤ V_ov k)
  (hsub₂ : ∀ k, V_aux2_ov k ≤ V_ov k) {a s : LinearMap.BilinForm ℝ H}
  (hcompat : ∀ k, ∀ w ∈ V_aux2_ov k, ∀ ν ∈ V_aux_ov k, s w ν = 0)
  (ha_pos : ∀ k, ∀ v ∈ V_ov k, v ≠ 0 → 0 < a v v) (hs_sym : s.IsSymm)
  (hs_pos : ∀ k, ∀ ν ∈ V_aux_ov k, ν ≠ 0 → 0 < s ν ν) (ξ : κ → H)

/-- Second multiscale finite-element space spanned by an indexed family of second-stage basis
functions. -/
noncomputable def secondMultiscaleSpace : Submodule ℝ H :=
  Submodule.span ℝ (Set.range fun k ↦
    secondBasisFun (hsub₁ k) (hsub₂ k) (hcompat k) (ha_pos k) hs_sym (hs_pos k) (ξ k))

theorem secondMultiscaleSpace_def :
    secondMultiscaleSpace hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ =
      Submodule.span ℝ (Set.range fun k ↦
        secondBasisFun (hsub₁ k) (hsub₂ k) (hcompat k) (ha_pos k) hs_sym (hs_pos k) (ξ k)) := by
  rfl

/-- Each `k`-th second-subspace basis function belongs to `secondMultiscaleSpace`. -/
theorem secondBasisFun_mem_secondMultiscaleSpace (k : κ) :
    secondBasisFun (hsub₁ k) (hsub₂ k) (hcompat k) (ha_pos k) hs_sym (hs_pos k) (ξ k) ∈
      secondMultiscaleSpace hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ :=
  Submodule.subset_span ⟨k, rfl⟩

instance instFiniteDimensionalSecondMultiscaleSpace [Finite κ] :
    FiniteDimensional ℝ (secondMultiscaleSpace hsub₁ hsub₂ hcompat ha_pos hs_sym hs_pos ξ) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

end SecondSpaceAPI

end SecondMultiscaleSubspace

/-! ### 4. Global Disjointness, Strengthened Cauchy–Schwarz, and Multiscale Witness -/

section DisjointnessAndWitness

section GlobalBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι κ : Type*} {V V_aux : Submodule ℝ H} {a s : LinearMap.BilinForm ℝ H}

/-- Global CEM space intersects `auxKernel V hs_pos` trivially. -/
theorem cemSpace_inf_auxKernel_eq_bot [FiniteDimensional ℝ V] [FiniteDimensional ℝ V_aux]
    (hsub : V_aux ≤ V) (ha_pos : ∀ v ∈ V, v ≠ 0 → 0 < a v v) (hs_sym : s.IsSymm)
    (hs_pos : ∀ ν ∈ V_aux, ν ≠ 0 → 0 < s ν ν) (ψ : ι → H) :
    cemSpace (fun _ : ι ↦ hsub) (fun _ ↦ ha_pos) hs_sym (fun _ ↦ hs_pos) ψ ⊓
      auxKernel V hs_pos = ⊥ := by
  let M : Submodule ℝ H :=
    { carrier := {x : H | ∀ z ∈ auxKernel V hs_pos, a x z = 0}
      add_mem' := fun hx hy z hz ↦ by simp [map_add, hx z hz, hy z hz]
      zero_mem' := fun _ _ ↦ by simp
      smul_mem' := fun c x hx z hz ↦ by simp [map_smul, hx z hz] }
  have hle : cemSpace (fun _ : ι ↦ hsub) (fun _ ↦ ha_pos) hs_sym (fun _ ↦ hs_pos) ψ ≤ M := by
    rw [cemSpace_def, Submodule.span_le]; rintro _ ⟨k, rfl⟩ z hz
    have hvar := cemBasisFun_variational_eq hsub ha_pos hs_sym hs_pos (ψ k)
      (auxKernel_le V hs_pos hz)
    have hs0 : s (cemMultiplier hsub ha_pos hs_sym hs_pos (ψ k)) z = 0 :=
      (hs_sym.eq _ z).trans <| ((mem_auxKernel_iff_forall_s_eq_zero V hs_pos).mp hz).2 _
        (cemMultiplier_mem hsub ha_pos hs_sym hs_pos (ψ k))
    linarith
  rw [Submodule.eq_bot_iff]; rintro u ⟨hu_cem, hu_ker⟩
  have ha0 : a u u = 0 := hle hu_cem u hu_ker
  by_contra hne; exact (ha_pos u (auxKernel_le V hs_pos hu_ker) hne).ne' ha0

/-- Whenever every oversampled patch `V_ov k ≤ V` uses the global auxiliary space `V_aux`,
`secondMultiscaleSpace` lies inside `auxKernel V hs_pos`. -/
theorem secondMultiscaleSpace_le_auxKernel [FiniteDimensional ℝ V_aux] (hs_sym : s.IsSymm)
    (hs_pos : ∀ ν ∈ V_aux, ν ≠ 0 → 0 < s ν ν) {V_ov V_aux2_ov : κ → Submodule ℝ H}
    [∀ k, FiniteDimensional ℝ (V_ov k)] (hV : ∀ k, V_ov k ≤ V)
    (hsub₁ : ∀ k, V_aux ≤ V_ov k) (hsub₂ : ∀ k, V_aux2_ov k ≤ V_ov k)
    (hcompat : ∀ k, ∀ w ∈ V_aux2_ov k, ∀ ν ∈ V_aux, s w ν = 0)
    (ha_pos₂ : ∀ k, ∀ v ∈ V_ov k, v ≠ 0 → 0 < a v v) (ξ : κ → H) :
    secondMultiscaleSpace hsub₁ hsub₂ hcompat ha_pos₂ hs_sym (fun _ ↦ hs_pos) ξ ≤
      auxKernel V hs_pos := by
  rw [secondMultiscaleSpace_def, Submodule.span_le]; rintro _ ⟨k, rfl⟩
  exact (mem_auxKernel_iff_forall_s_eq_zero V hs_pos).mpr
    ⟨hV k (secondBasisFun_mem (hsub₁ k) (hsub₂ k) (hcompat k) (ha_pos₂ k) hs_sym hs_pos (ξ k)),
      fun _ hν ↦ s_secondBasisFun_eq_zero (hsub₁ k) (hsub₂ k) (hcompat k) (ha_pos₂ k) hs_sym
        hs_pos (ξ k) hν⟩

/-- Direct-sum disjointness `cemSpace ⊓ secondMultiscaleSpace = ⊥` when the CEM basis uses global
oversampling on `V`. -/
theorem cemSpace_inf_secondMultiscaleSpace_eq_bot [FiniteDimensional ℝ V] (hsub : V_aux ≤ V)
    (ha_pos : ∀ v ∈ V, v ≠ 0 → 0 < a v v) (hs_sym : s.IsSymm)
    (hs_pos : ∀ ν ∈ V_aux, ν ≠ 0 → 0 < s ν ν) {V_ov V_aux2_ov : κ → Submodule ℝ H}
    [∀ k, FiniteDimensional ℝ (V_ov k)] (hV : ∀ k, V_ov k ≤ V)
    (hsub₁ : ∀ k, V_aux ≤ V_ov k) (hsub₂ : ∀ k, V_aux2_ov k ≤ V_ov k)
    (hcompat : ∀ k, ∀ w ∈ V_aux2_ov k, ∀ ν ∈ V_aux, s w ν = 0) (ψ : ι → H) (ξ : κ → H) :
    cemSpace (fun _ : ι ↦ hsub) (fun _ ↦ ha_pos) hs_sym (fun _ ↦ hs_pos) ψ ⊓
      secondMultiscaleSpace hsub₁ hsub₂ hcompat (fun k v hv ↦ ha_pos v (hV k hv)) hs_sym
        (fun _ ↦ hs_pos) ξ = ⊥ := by
  have : FiniteDimensional ℝ V_aux := finiteDimensional_of_le hsub
  have hle := secondMultiscaleSpace_le_auxKernel hs_sym hs_pos hV hsub₁ hsub₂ hcompat
    (fun k v hv ↦ ha_pos v (hV k hv)) ξ
  have hbot := cemSpace_inf_auxKernel_eq_bot hsub ha_pos hs_sym hs_pos ψ
  exact le_bot_iff.mp ((inf_le_inf_left _ hle).trans hbot.le)

/-- Strict strengthened Cauchy–Schwarz inequality `γ < 1` between the global `cemSpace` and
`secondMultiscaleSpace`. -/
theorem cemSpace_strengthenedCauchySchwarzConst_lt_one [FiniteDimensional ℝ V] [Finite ι]
    [Finite κ] (hsub : V_aux ≤ V) (ha_pos : ∀ v ∈ V, v ≠ 0 → 0 < a v v) (hs_sym : s.IsSymm)
    (hs_pos : ∀ ν ∈ V_aux, ν ≠ 0 → 0 < s ν ν) {V_ov V_aux2_ov : κ → Submodule ℝ H}
    [∀ k, FiniteDimensional ℝ (V_ov k)] (hV : ∀ k, V_ov k ≤ V)
    (hsub₁ : ∀ k, V_aux ≤ V_ov k) (hsub₂ : ∀ k, V_aux2_ov k ≤ V_ov k)
    (hcompat : ∀ k, ∀ w ∈ V_aux2_ov k, ∀ ν ∈ V_aux, s w ν = 0) (ψ : ι → H) (ξ : κ → H) :
    (cemSpace (fun _ : ι ↦ hsub) (fun _ ↦ ha_pos) hs_sym
        (fun _ ↦ hs_pos) ψ).strengthenedCauchySchwarzConst
      (secondMultiscaleSpace hsub₁ hsub₂ hcompat (fun k v hv ↦ ha_pos v (hV k hv)) hs_sym
        (fun _ ↦ hs_pos) ξ) < 1 :=
  Submodule.strengthenedCauchySchwarzConst_lt_one_of_finiteDimensional _ _
    (cemSpace_inf_secondMultiscaleSpace_eq_bot hsub ha_pos hs_sym hs_pos hV hsub₁ hsub₂ hcompat
      ψ ξ)

end GlobalBridge

private def witnessEnergyBilin {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (w : H) : LinearMap.BilinForm ℝ H where
  toFun u :=
    { toFun := fun v ↦ ⟪u, v⟫_ℝ + ⟪w, u⟫_ℝ * ⟪w, v⟫_ℝ
      map_add' := fun _ _ ↦ by simp [inner_add_right]; ring
      map_smul' := fun _ _ ↦ by simp [inner_smul_right]; ring }
  map_add' _ _ := by ext v; simp [inner_add_left, inner_add_right]; ring
  map_smul' _ _ := by ext v; simp [inner_smul_left, inner_smul_right]; ring

/-- Concrete three-dimensional multiscale witness on `EuclideanSpace ℝ (Fin 3)` modeling an
anisotropic energy form `a` against the `L²` inner product `s`: the resulting `cemSpace` and
`secondMultiscaleSpace` generated by genuine first- and second-stage spectral eigenfunctions are
both nontrivial, intersect trivially, and have strengthened Cauchy–Schwarz constant strictly in
`(0, 1)`. -/
theorem exists_nonorthogonal_cem_multiscale_spaces_fin3 :
    ∃ (a s : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 3))) (hs_sym : s.IsSymm)
      (ha_pos : ∀ v ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))), v ≠ 0 → 0 < a v v)
      (hs_top : ∀ ν ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))), ν ≠ 0 → 0 < s ν ν)
      (ψ ξ : Fin 1 → EuclideanSpace ℝ (Fin 3))
      (V_loc₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))),
      let V_top : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := ⊤
      let hs_pos : ∀ ν ∈ localAuxSpace ψ, ν ≠ 0 → 0 < s ν ν := fun ν _ hν ↦ hs_top ν trivial hν
      a.IsSymm ∧ IsLocalCemEigenpair V_loc₁ a s (ψ 0) 2 ∧
      IsSecondAuxEigenpair V_top (auxKernel V_top hs_pos) a (ξ 0) 2 ∧
      ∃ hcompat : ∀ w ∈ secondAuxSpace ξ, ∀ ν ∈ localAuxSpace ψ, s w ν = 0,
        let V₁ := cemSpace (V_ov := fun _ : Fin 1 ↦ V_top) (fun _ ↦ le_top) (fun _ ↦ ha_pos)
          hs_sym (fun _ ↦ hs_pos) ψ
        let V₂ := secondMultiscaleSpace (V_ov := fun _ : Fin 1 ↦ V_top) (fun _ ↦ le_top)
          (fun _ ↦ le_top) (fun _ ↦ hcompat) (fun _ ↦ ha_pos) hs_sym (fun _ ↦ hs_pos) ξ
        Nontrivial V₁ ∧ Nontrivial V₂ ∧ V₁ ⊓ V₂ = ⊥ ∧
        0 < V₁.strengthenedCauchySchwarzConst V₂ ∧ V₁.strengthenedCauchySchwarzConst V₂ < 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let a := witnessEnergyBilin (e₀ + e₁)
  let s : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 3)) := innerBilin
  have ha_sym : a.IsSymm := ⟨fun u v ↦ by
    change ⟪u, v⟫_ℝ + ⟪e₀ + e₁, u⟫_ℝ * ⟪e₀ + e₁, v⟫_ℝ =
      ⟪v, u⟫_ℝ + ⟪e₀ + e₁, v⟫_ℝ * ⟪e₀ + e₁, u⟫_ℝ
    rw [real_inner_comm u v]; ring⟩
  have hs_sym : s.IsSymm := ⟨fun u v ↦ real_inner_comm v u⟩
  have ha_pos : ∀ v ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))), v ≠ 0 → 0 < a v v :=
    fun v _ hv ↦ add_pos_of_pos_of_nonneg (real_inner_self_pos.mpr hv) (mul_self_nonneg _)
  have hs_top : ∀ ν ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))), ν ≠ 0 → 0 < s ν ν :=
    fun _ _ hν ↦ real_inner_self_pos.mpr hν
  let ψ : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ e₀
  let ξ : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ e₁
  refine ⟨a, s, hs_sym, ha_pos, hs_top, ψ, ξ, (ℝ ∙ e₁)ᗮ, ha_sym, ?_⟩
  let V_top : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := ⊤
  let hs_pos : ∀ ν ∈ localAuxSpace ψ, ν ≠ 0 → 0 < s ν ν := fun ν _ hν ↦ hs_top ν trivial hν
  have he₀₀ : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
  have he₁₁ : ⟪e₁, e₁⟫_ℝ = 1 := by simp [e₁]
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he₀₁]
  have heig₁ : IsLocalCemEigenpair (ℝ ∙ e₁)ᗮ a s (ψ 0) 2 :=
    ⟨Submodule.mem_orthogonal_singleton_iff_inner_left.mpr he₀₁, fun v hv ↦ by
      have hv1 : ⟪e₁, v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv
      change ⟪e₀, v⟫_ℝ + ⟪e₀ + e₁, e₀⟫_ℝ * ⟪e₀ + e₁, v⟫_ℝ = 2 * ⟪e₀, v⟫_ℝ
      rw [inner_add_left, inner_add_left, he₀₀, he₁₀, hv1]; ring⟩
  have he₁_tilde : e₁ ∈ auxKernel V_top hs_pos :=
    (mem_auxKernel_iff_forall_s_eq_zero V_top hs_pos).mpr ⟨trivial, by
      have hker : localAuxSpace ψ ≤ LinearMap.ker (s e₁) := by
        rw [localAuxSpace_def, Submodule.span_le]; rintro _ ⟨_, rfl⟩; exact he₁₀
      exact fun _ hν ↦ hker hν⟩
  have heig₂ : IsSecondAuxEigenpair V_top (auxKernel V_top hs_pos) a (ξ 0) 2 :=
    ⟨⟨trivial, he₁_tilde⟩, fun v hv ↦ by
      have hv0 : ⟪e₀, v⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact ((mem_auxKernel_iff_forall_s_eq_zero V_top hs_pos).mp hv.2).2 e₀
          (mem_localAuxSpace ψ 0)
      change ⟪e₁, v⟫_ℝ + ⟪e₀ + e₁, e₁⟫_ℝ * ⟪e₀ + e₁, v⟫_ℝ = 2 * ⟪e₁, v⟫_ℝ
      rw [inner_add_left, inner_add_left, he₀₁, he₁₁, hv0]; ring⟩
  have hcompat : ∀ w ∈ secondAuxSpace ξ, ∀ ν ∈ localAuxSpace ψ, s w ν = 0 := fun w hw ↦
    ((mem_auxKernel_iff_forall_s_eq_zero V_top hs_pos).mp <|
      secondAuxSpace_le_of_eigenpairs (V_loc := fun _ ↦ V_top) (a_loc := fun _ ↦ a)
        (γ_eig := fun _ ↦ 2) (fun _ ↦ heig₂) hw).2
  refine ⟨heig₁, heig₂, hcompat, ?_⟩
  let φ₀ : EuclideanSpace ℝ (Fin 3) := e₀ - (1 / 2 : ℝ) • e₁
  have hφ_eq : cemBasisFun (V_ov := V_top) le_top ha_pos hs_sym hs_pos e₀ = φ₀ := by
    symm; refine (eq_cemBasisFun_of_isCemSaddleSolution le_top ha_pos hs_sym hs_pos
      (μ := -(3 / 2 : ℝ) • e₀) ⟨trivial,
        (localAuxSpace ψ).smul_mem (-(3 / 2 : ℝ)) (mem_localAuxSpace ψ 0), fun v _ ↦ ?_, ?_⟩).1
    · change (⟪φ₀, v⟫_ℝ + ⟪e₀ + e₁, φ₀⟫_ℝ * ⟪e₀ + e₁, v⟫_ℝ) + ⟪-(3 / 2 : ℝ) • e₀, v⟫_ℝ = 0
      simp only [φ₀, inner_sub_left, inner_sub_right, inner_add_left, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, he₀₀, he₁₁, he₀₁, he₁₀]; ring
    · have hker : localAuxSpace ψ ≤ LinearMap.ker (s (φ₀ - e₀)) := by
        rw [localAuxSpace_def, Submodule.span_le]; rintro _ ⟨_, rfl⟩
        change ⟪φ₀ - e₀, e₀⟫_ℝ = 0
        have hsub_eq : φ₀ - e₀ = -(1 / 2 : ℝ) • e₁ := by simp only [φ₀]; module
        rw [hsub_eq, inner_smul_left, RCLike.conj_to_real, he₁₀, mul_zero]
      intro ν hν; have h0 : s (φ₀ - e₀) ν = 0 := hker hν
      rw [map_sub, LinearMap.sub_apply] at h0; exact sub_eq_zero.mp h0
  have hζ_eq : secondBasisFun (V_ov := V_top) le_top le_top hcompat ha_pos hs_sym hs_pos e₁ =
      e₁ := by
    symm; refine eq_secondBasisFun_of_isSecondSubspaceSaddleSolution le_top le_top hcompat ha_pos
      hs_sym hs_pos (μ₁ := -e₀) (μ₂ := -(2 : ℝ) • e₁)
      ⟨trivial, (localAuxSpace ψ).neg_mem (mem_localAuxSpace ψ 0),
        (secondAuxSpace ξ).smul_mem (-(2 : ℝ)) (mem_secondAuxSpace ξ 0), fun v _ ↦ ?_,
        ((mem_auxKernel_iff_forall_s_eq_zero V_top hs_pos).mp he₁_tilde).2, fun _ _ ↦ rfl⟩
    change (⟪e₁, v⟫_ℝ + ⟪e₀ + e₁, e₁⟫_ℝ * ⟪e₀ + e₁, v⟫_ℝ) + ⟪-e₀, v⟫_ℝ +
      ⟪-(2 : ℝ) • e₁, v⟫_ℝ = 0
    simp only [inner_add_left, inner_neg_left, inner_smul_left, RCLike.conj_to_real,
      he₀₁, he₁₁]; ring
  let V₁ := cemSpace (V_ov := fun _ : Fin 1 ↦ V_top) (fun _ ↦ le_top) (fun _ ↦ ha_pos) hs_sym
    (fun _ ↦ hs_pos) ψ
  let V₂ := secondMultiscaleSpace (V_ov := fun _ : Fin 1 ↦ V_top) (fun _ ↦ le_top)
    (fun _ ↦ le_top) (fun _ ↦ hcompat) (fun _ ↦ ha_pos) hs_sym (fun _ ↦ hs_pos) ξ
  have hφ_mem : φ₀ ∈ V₁ := hφ_eq ▸ cemBasisFun_mem_cemSpace (V_ov := fun _ : Fin 1 ↦ V_top)
    (fun _ ↦ le_top) (fun _ ↦ ha_pos) hs_sym (fun _ ↦ hs_pos) ψ 0
  have hζ_mem : e₁ ∈ V₂ := hζ_eq ▸ secondBasisFun_mem_secondMultiscaleSpace
    (V_ov := fun _ : Fin 1 ↦ V_top) (fun _ ↦ le_top) (fun _ ↦ le_top) (fun _ ↦ hcompat)
    (fun _ ↦ ha_pos) hs_sym (fun _ ↦ hs_pos) ξ 0
  have hφ_ne : φ₀ ≠ 0 := fun h0 ↦ by
    have hval : ⟪φ₀, e₀⟫_ℝ = 0 := by rw [h0, inner_zero_left]
    simp only [φ₀, inner_sub_left, inner_smul_left, RCLike.conj_to_real, he₀₀, he₁₀] at hval
    norm_num at hval
  have hζ_ne : e₁ ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_left] at he₁₁; norm_num at he₁₁
  have hnot_orth : ¬ (V₁ ≤ V₂ᗮ) := fun horth ↦ by
    have hinner : ⟪e₁, φ₀⟫_ℝ = 0 := horth hφ_mem e₁ hζ_mem
    simp only [φ₀, inner_sub_right, inner_smul_right, he₁₀, he₁₁] at hinner
    norm_num at hinner
  exact ⟨⟨⟨⟨φ₀, hφ_mem⟩, 0, Subtype.coe_ne_coe.mp hφ_ne⟩⟩,
    ⟨⟨⟨e₁, hζ_mem⟩, 0, Subtype.coe_ne_coe.mp hζ_ne⟩⟩,
    cemSpace_inf_secondMultiscaleSpace_eq_bot le_top ha_pos hs_sym hs_pos
      (V_ov := fun _ : Fin 1 ↦ V_top) (fun _ ↦ le_top) (fun _ ↦ le_top) (fun _ ↦ le_top)
      (fun _ ↦ hcompat) ψ ξ,
    lt_of_le_of_ne (Submodule.strengthenedCauchySchwarzConst_nonneg V₁ V₂) fun h0 ↦
      hnot_orth ((Submodule.strengthenedCauchySchwarzConst_eq_zero_iff V₁ V₂).mp h0.symm),
    cemSpace_strengthenedCauchySchwarzConst_lt_one le_top ha_pos hs_sym hs_pos
      (V_ov := fun _ : Fin 1 ↦ V_top) (fun _ ↦ le_top) (fun _ ↦ le_top) (fun _ ↦ le_top)
      (fun _ ↦ hcompat) ψ ξ⟩

end DisjointnessAndWitness

end Papers.arxiv_2208_06790

end
