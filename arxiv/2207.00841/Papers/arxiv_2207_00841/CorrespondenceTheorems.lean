module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Peltre, "Local Max-Entropy and Free
   Energy Principles Solved by Belief Propagation", arXiv:2207.00841 (v1),
   https://arxiv.org/abs/2207.00841. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Papers.arxiv_2207_00841.GibbsAndBeliefs

import Mathlib.Data.Finset.Lattice.Fold

/-!
# Correspondence Theorems for Local Variational Principles

This module formalizes the equivalence between critical points of the three Bethe–Kikuchi
variational principles and consistent or weakly consistent conservative potentials:

1. **Variational free energy correspondence**: `thm1_forward`, `thm1_backward`, and `thm1`
   establish that for `\beta > 0` and `h \in C_0`, critical points `p \in \Gamma_0` of the
   Bethe–Kikuchi variational free energy `\check{\mathcal{F}}^\beta(\cdot, \zeta h)` correspond
   to consistent conservative potentials `v \in [h] \cap \mathrm{Fix}^\beta` via
   `p = \rho^\beta(\zeta v)`.
2. **Constrained entropy correspondence**: `thm2_forward`, `thm2_backward_repaired`,
   `thm2_repaired`, and `thm2_pos_temp` establish that for `\mathcal{U} \in \mathbb{R}` and
   `h \in C_0`, critical points `p \in \Gamma_0` of the constrained Bethe–Kikuchi entropy
   `\check{S}` subject to `\langle p, h \rangle = \mathcal{U}` correspond to unit-temperature
   consistent potentials `\bar{v} \in [\beta h] \cap \mathrm{Fix}^1` for some Lagrange
   multiplier `\beta \in \mathbb{R}` (and `\beta > 0` in the positive-temperature regime).
3. **Weakly consistent manifold and Helmholtz free energy correspondence**:
   `weaklyConsistentManifold` (`\mathrm{Fix}_+^\beta = \mathrm{Fix}^\beta + \Ker(c\zeta)`),
   `consistentManifold_subset_weaklyConsistentManifold`,
   `weaklyConsistentManifold_eq_consistentManifold_of_ne_zero`,
   `ker_betheKikuchiMul_zeta_subset_range_boundary`, `thm3_equiv`, and `thm3_mem_iff` prove that
   for `\beta \neq 0`, critical points `V = \zeta w` of `\check{F}^\beta` along `\Img(\zeta\delta)`
   correspond to weakly consistent conservative potentials `w \in [h] \cap \mathrm{Fix}_+^\beta`.
4. **Canonical retraction onto the consistent manifold**: `retractionEnergy` (`R^\beta`) and
   `retraction` (`r^\beta = \mu \circ R^\beta \circ \zeta`), together with
   `retraction_log_arg_pos`, `retraction_mem_consistentManifold`, `retraction_eq_self`,
   `retraction_mem_homologyClass`, `retraction_maps_onto`, and
   `gibbsMap_zeta_retraction_isCriticalVarFreeEnergy`, show that `r^\beta` maps
   `[h] \cap \mathrm{Fix}_+^\beta` surjectively onto `[h] \cap \mathrm{Fix}^\beta` and maps
   critical points of `\check{F}^\beta` onto solutions of the variational free energy principle.

## Main declarations

* `Papers.arxiv_2207_00841.thm1_forward`, `Papers.arxiv_2207_00841.thm1_backward`,
  `Papers.arxiv_2207_00841.thm1`.
* `Papers.arxiv_2207_00841.thm2_forward`, `Papers.arxiv_2207_00841.thm2_backward_repaired`,
  `Papers.arxiv_2207_00841.thm2_repaired`, `Papers.arxiv_2207_00841.thm2_pos_temp`.
* `Papers.arxiv_2207_00841.weaklyConsistentManifold`,
  `Papers.arxiv_2207_00841.mem_weaklyConsistentManifold_iff`,
  `Papers.arxiv_2207_00841.consistentManifold_subset_weaklyConsistentManifold`,
  `Papers.arxiv_2207_00841.weaklyConsistentManifold_eq_consistentManifold_of_ne_zero`,
  `Papers.arxiv_2207_00841.ker_betheKikuchiMul_zeta_subset_range_boundary`,
  `Papers.arxiv_2207_00841.thm3_equiv`, `Papers.arxiv_2207_00841.thm3_mem_iff`.
* `Papers.arxiv_2207_00841.retractionEnergy`, `Papers.arxiv_2207_00841.retraction`,
  `Papers.arxiv_2207_00841.retraction_log_arg_pos`,
  `Papers.arxiv_2207_00841.retraction_mem_consistentManifold`,
  `Papers.arxiv_2207_00841.retraction_eq_self`,
  `Papers.arxiv_2207_00841.retraction_mem_homologyClass`,
  `Papers.arxiv_2207_00841.retraction_maps_onto`,
  `Papers.arxiv_2207_00841.gibbsMap_zeta_retraction_isCriticalVarFreeEnergy`.

## Source correspondence

* `section3.tex` and
  `conclusion.tex`, in `arXiv:2207.00841v1`.

## Formalization Notes

* In `section3.tex` (`arXiv:2207.00841v1`), the constrained entropy
  correspondence asserts existence of a strictly positive Lagrange multiplier `\beta > 0` for
  arbitrary `\mathcal{U} \in \mathbb{R}`; in general `\beta \in \mathbb{R}` may be zero or
  negative (`thm2_repaired`), with `\beta > 0` recovered in the positive-temperature regime
  (`thm2_pos_temp`).
* In `section3.tex` (`arXiv:2207.00841v1`), the conjugate retraction
  display writes `- F_b^\beta(V_b)` instead of `+ F_b^\beta(V_b)` (`retractionEnergy`).
-/

@[expose] public section

namespace Papers.arxiv_2207_00841

section Helpers

variable {Ω : Type*}

private lemma gibbsMap_neg_inv_mul_log_add_const [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] {β : ℝ} (hβ : β ≠ 0) {p : C0Dual K E}
    (hp_pos : ∀ (a : K) (x : RegionState E a.1), 0 < p a x)
    (hp_sum : ∀ a : K, (∑ x : RegionState E a.1, p a x) = 1) (c : K → ℝ) :
    gibbsMap K E β (fun a x ↦ -(1 / β) * Real.log (p a x) + c a) = p := by
  ext a x
  have hexp : ∀ y : RegionState E a.1,
      Real.exp (-β * (-(1 / β) * Real.log (p a y) + c a)) = p a y * Real.exp (-β * c a) := by
    intro y
    have hmul : -β * (-(1 / β) * Real.log (p a y) + c a) = Real.log (p a y) + -β * c a := by
      field_simp [hβ]
      ring
    rw [hmul, Real.exp_add, Real.exp_log (hp_pos a y)]
  have hZ : localPartitionFn E β (fun y ↦ -(1 / β) * Real.log (p a y) + c a) =
      Real.exp (-β * c a) := by
    rw [localPartitionFn_apply]
    simp_rw [hexp]
    rw [← Finset.sum_mul, hp_sum a, one_mul]
  rw [gibbsMap_apply, localGibbsState_def, hexp x, hZ]
  exact mul_div_cancel_right₀ _ (Real.exp_ne_zero _)

private lemma pairing0_moebiusTransform_regionConst_eq_zero [DecidableEq Ω]
    (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)]
    {q : C0Dual K E} (hq : ∀ a : K, (∑ x : RegionState E a.1, q a x) = 0) (c : K → ℝ) :
    pairing0 K E q (moebiusTransform K E (fun a _ ↦ c a)) = 0 := by
  rw [pairing0_apply]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  have hconst : ∀ x : RegionState E b.1,
      moebiusTransform K E (fun a _ ↦ c a) b x =
        ∑ a : K, if a.1 ⊆ b.1 then (IncidenceAlgebra.mu ℤ a b : ℝ) * c a else 0 := fun x ↦
    moebiusTransform_apply K E (fun a _ ↦ c a) b x
  simp_rw [hconst, ← Finset.sum_mul, hq b, zero_mul]

private lemma exists_lagrange_decomposition [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] (u h : C0 K E)
    (hortho : ∀ q : C0Dual K E,
      (∀ a : K, (∑ x : RegionState E a.1, q a x) = 0) →
      coboundary K E q = 0 →
      pairing0 K E q h = 0 →
      pairing0 K E q u = 0) :
    ∃ (lam : K → ℝ) (φ : C1 K E) (β : ℝ),
      u = (fun a _ ↦ lam a) + β • h + boundary K E φ := by
  classical
  let L : C0Dual K E →ₗ[ℝ] (K → ℝ) × C1Dual K E × ℝ :=
    { toFun := fun q ↦
        (fun a ↦ ∑ x : RegionState E a.1, q a x, coboundary K E q, pairing0 K E q h)
      map_add' := fun q₁ q₂ ↦ Prod.ext
        (funext fun a ↦ by simp [Finset.sum_add_distrib])
        (Prod.ext (map_add _ _ _) (by simp [map_add]))
      map_smul' := fun r q ↦ Prod.ext
        (funext fun a ↦ by simp [Finset.mul_sum])
        (Prod.ext (map_smul _ _ _) (by simp [map_smul])) }
  let Φ : C0Dual K E →ₗ[ℝ] ℝ := (pairing0 K E).flip u
  have hker : LinearMap.ker L ≤ LinearMap.ker Φ := by
    intro q hq
    rw [LinearMap.mem_ker] at hq ⊢
    have h1 : ∀ a : K, (∑ x : RegionState E a.1, q a x) = 0 :=
      fun a ↦ congr_fun (Prod.mk.inj hq).1 a
    have h2 : coboundary K E q = 0 := (Prod.mk.inj (Prod.mk.inj hq).2).1
    have h3 : pairing0 K E q h = 0 := (Prod.mk.inj (Prod.mk.inj hq).2).2
    exact hortho q h1 h2 h3
  obtain ⟨ψ, hψ⟩ := exists_linearMap_comp_eq_of_ker_le L Φ hker
  let ι0 : (K → ℝ) →ₗ[ℝ] (K → ℝ) × C1Dual K E × ℝ :=
    { toFun := fun f ↦ (f, 0, 0)
      map_add' := fun _ _ ↦ Prod.ext rfl (Prod.ext (add_zero _).symm (add_zero _).symm)
      map_smul' := fun _ _ ↦ Prod.ext rfl (Prod.ext (smul_zero _).symm (smul_zero _).symm) }
  let ι1 : C1Dual K E →ₗ[ℝ] (K → ℝ) × C1Dual K E × ℝ :=
    { toFun := fun r ↦ (0, r, 0)
      map_add' := fun _ _ ↦ Prod.ext (add_zero _).symm (Prod.ext rfl (add_zero _).symm)
      map_smul' := fun _ _ ↦ Prod.ext (smul_zero _).symm (Prod.ext rfl (smul_zero _).symm) }
  let ι2 : ℝ →ₗ[ℝ] (K → ℝ) × C1Dual K E × ℝ :=
    { toFun := fun t ↦ (0, 0, t)
      map_add' := fun _ _ ↦ Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm rfl)
      map_smul' := fun _ _ ↦ Prod.ext (smul_zero _).symm (Prod.ext (smul_zero _).symm rfl) }
  let basis0 : K → (K → ℝ) := fun a a' ↦ if a' = a then 1 else 0
  let basis1 : (e : RegionEdge K) → RegionState E e.1.2.1 → C1Dual K E :=
    fun e x_b e' y ↦ if he : e' = e then if (he ▸ y) = x_b then (1 : ℝ) else 0 else 0
  let lam : K → ℝ := fun a ↦ (ψ.comp ι0) (basis0 a)
  let φ : C1 K E := fun e x_b ↦ (ψ.comp ι1) (basis1 e x_b)
  let β : ℝ := (ψ.comp ι2) 1
  have hdecomp0 : ∀ f : K → ℝ, f = ∑ a : K, f a • basis0 a :=
    fun f ↦ funext fun a' ↦ by simp [basis0]
  have hdecomp1 : ∀ r : C1Dual K E,
      r = ∑ e : RegionEdge K, ∑ x_b : RegionState E e.1.2.1, r e x_b • basis1 e x_b := by
    intro r
    ext e' y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single e']
    · simp only [basis1, ↓reduceDIte, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ y)]
    · intro e _ hee'
      simp [basis1, hee'.symm]
    · intro he'
      exact absurd (Finset.mem_univ e') he'
  refine ⟨lam, φ, β, (sub_eq_zero.mp (eq_zero_of_forall_pairing0_left_eq_zero K E fun q ↦ ?_)).symm⟩
  rw [map_sub, sub_eq_zero]
  have hsplit : L q =
      ι0 (fun a ↦ ∑ x : RegionState E a.1, q a x) +
      ι1 (coboundary K E q) +
      ι2 (pairing0 K E q h) :=
    Prod.ext (by dsimp [L, ι0, ι1, ι2]; simp)
      (Prod.ext (by dsimp [L, ι0, ι1, ι2]; simp) (by dsimp [L, ι0, ι1, ι2]; simp))
  have hterm0 : (ψ.comp ι0) (fun a ↦ ∑ x : RegionState E a.1, q a x) =
      pairing0 K E q (fun a _ ↦ lam a) := by
    conv_lhs => rw [hdecomp0 (fun a ↦ ∑ x : RegionState E a.1, q a x)]
    simp only [map_sum, map_smul, smul_eq_mul, lam, pairing0_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
  have hterm1 : (ψ.comp ι1) (coboundary K E q) = pairing0 K E q (boundary K E φ) := by
    conv_lhs => rw [hdecomp1 (coboundary K E q)]
    simp only [map_sum, map_smul, smul_eq_mul, φ, ← pairing1_apply,
      pairing1_coboundary_eq_pairing0_boundary]
  have hterm2 : (ψ.comp ι2) (pairing0 K E q h) = pairing0 K E q (β • h) := by
    have hsm : pairing0 K E q h = pairing0 K E q h • (1 : ℝ) :=
      ((smul_eq_mul (pairing0 K E q h) 1).trans (mul_one _)).symm
    conv_lhs => rw [hsm]
    rw [map_smul, smul_eq_mul, map_smul, smul_eq_mul, mul_comm]
  calc pairing0 K E q ((fun a _ ↦ lam a) + β • h + boundary K E φ)
      = pairing0 K E q (fun a _ ↦ lam a) + pairing0 K E q (β • h) +
          pairing0 K E q (boundary K E φ) := by simp only [map_add]
    _ = (ψ.comp ι0) (fun a ↦ ∑ x : RegionState E a.1, q a x) +
          (ψ.comp ι2) (pairing0 K E q h) +
          (ψ.comp ι1) (coboundary K E q) := by rw [hterm0, hterm1, hterm2]
    _ = ψ (L q) := by
          rw [hsplit, map_add, map_add]
          change (ψ.comp ι0) _ + (ψ.comp ι2) _ + (ψ.comp ι1) _ =
            (ψ.comp ι0) _ + (ψ.comp ι1) _ + (ψ.comp ι2) _
          ring
    _ = pairing0 K E q u := (DFunLike.congr_fun hψ q).symm

private lemma exists_lagrange_decomposition_hom [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] (u : C0 K E)
    (hortho : ∀ q : C0Dual K E,
      (∀ a : K, (∑ x : RegionState E a.1, q a x) = 0) →
      coboundary K E q = 0 →
      pairing0 K E q u = 0) :
    ∃ (lam : K → ℝ) (φ : C1 K E), u = (fun a _ ↦ lam a) + boundary K E φ := by
  obtain ⟨lam, φ, β, hu⟩ :=
    exists_lagrange_decomposition K E u 0 (fun q h1 h2 _ ↦ hortho q h1 h2)
  rw [smul_zero, add_zero] at hu
  exact ⟨lam, φ, hu⟩

end Helpers

section Theorem1

variable {Ω : Type*}

/-- Forward direction of the variational free energy correspondence: for `\beta > 0`, every
consistent conservative potential `v \in [h] \cap \mathrm{Fix}^\beta` induces a critical point
`p = \rho^\beta(\zeta v)` of `\check{\mathcal{F}}^\beta(\cdot, \zeta h)` on `\Gamma_0`. -/
theorem thm1_forward [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] {β : ℝ} (hβ : 0 < β) (h : C0 K E)
    {v : C0 K E} (hv : v ∈ homologyClass K E h ∩ consistentManifold K E β) :
    IsCriticalVarFreeEnergy K E β h (gibbsMap K E β (zetaTransform K E v)) := by
  obtain ⟨⟨φ, rfl⟩, hv_man⟩ := hv
  let p := gibbsMap K E β (zetaTransform K E (h + boundary K E φ))
  have hp : p ∈ consistentBeliefs K E := (mem_consistentManifold_iff K E β _).mp hv_man
  let V : C0 K E := fun a x ↦ -(1 / β) * Real.log (p a x)
  refine (isCriticalVarFreeEnergy_iff_pairing0 K E β h hp (fun _ _ ↦ rfl)).mpr fun q hq ↦ ?_
  rw [mem_tangentConsistentBeliefs_iff] at hq
  let c : K → ℝ := fun a ↦ -localFreeEnergy E β (zetaTransform K E (h + boundary K E φ) a)
  have hV : V = zetaTransform K E (h + boundary K E φ) + fun a _ ↦ c a := by
    ext a x
    simp only [V, c, p, gibbsMap_apply,
      log_localGibbsState_eq_neg_mul E hβ.ne' (zetaTransform K E (h + boundary K E φ) a) x,
      Pi.add_apply]
    field_simp [hβ.ne']
    ring
  have hmuV : moebiusTransform K E V =
      h + boundary K E φ + moebiusTransform K E (fun a _ ↦ c a) := by
    rw [hV, map_add, moebiusTransform_zetaTransform]
  have hsub : h - moebiusTransform K E V =
      -boundary K E φ - moebiusTransform K E (fun a _ ↦ c a) := by
    rw [hmuV]
    abel
  have hconst0 := pairing0_moebiusTransform_regionConst_eq_zero K E hq.1 c
  rw [hsub, map_sub, map_neg, hconst0, sub_zero, ← pairing1_coboundary_eq_pairing0_boundary, hq.2,
    map_zero, LinearMap.zero_apply, neg_zero]

/-- Backward direction of the variational free energy correspondence: for `\beta > 0`, every
critical point `p \in \Gamma_0` of `\check{\mathcal{F}}^\beta(\cdot, \zeta h)` arises as
`p = \rho^\beta(\zeta v)` for some `v \in [h] \cap \mathrm{Fix}^\beta`. -/
theorem thm1_backward [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] {β : ℝ} (hβ : 0 < β) (h : C0 K E)
    {p : C0Dual K E} (hp : IsCriticalVarFreeEnergy K E β h p) :
    ∃ v ∈ homologyClass K E h ∩ consistentManifold K E β,
      gibbsMap K E β (zetaTransform K E v) = p := by
  have hp_cons : p ∈ consistentBeliefs K E := hp.1
  have hp_mem := (mem_consistentBeliefs_iff K E p).mp hp_cons
  let V : C0 K E := fun a x ↦ -(1 / β) * Real.log (p a x)
  let v0 : C0 K E := moebiusTransform K E V
  have hortho : ∀ q : C0Dual K E,
      (∀ a : K, (∑ x : RegionState E a.1, q a x) = 0) →
      coboundary K E q = 0 →
      pairing0 K E q (h - v0) = 0 := by
    intro q h1 h2
    exact (isCriticalVarFreeEnergy_iff_pairing0 K E β h hp_cons (fun _ _ ↦ rfl)).mp hp q
      ((mem_tangentConsistentBeliefs_iff K E q).mpr ⟨h1, h2⟩)
  obtain ⟨lam, φ, hdecomp⟩ := exists_lagrange_decomposition_hom K E (h - v0) hortho
  let v : C0 K E := fun a x ↦ v0 a x + lam a
  have hv_hom : v ∈ homologyClass K E h := by
    refine ⟨-φ, ?_⟩
    ext a x
    have hax := congr_fun (congr_fun hdecomp a) x
    simp only [v, Pi.sub_apply, Pi.add_apply, map_neg, Pi.neg_apply] at hax ⊢
    linarith
  have hg0 : gibbsMap K E β (zetaTransform K E v0) = p := by
    rw [zetaTransform_moebiusTransform]
    simpa [V] using gibbsMap_neg_inv_mul_log_add_const K E hβ.ne'
      (fun a x ↦ (hp_mem.1 a).1 x) (fun a ↦ (hp_mem.1 a).2) 0
  have hgv : gibbsMap K E β (zetaTransform K E v) = p := by
    rw [gibbsMap_zeta_add_regionConst, hg0]
  have hv_man : v ∈ consistentManifold K E β := by
    rw [mem_consistentManifold_iff, hgv]
    exact hp_cons
  exact ⟨v, ⟨hv_hom, hv_man⟩, hgv⟩

/-- Equivalence between critical points of the Bethe–Kikuchi variational free energy and
consistent conservative potentials `v \in [h] \cap \mathrm{Fix}^\beta` for `\beta > 0`. -/
theorem thm1 [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] {β : ℝ} (hβ : 0 < β) (h : C0 K E)
    (p : C0Dual K E) :
    IsCriticalVarFreeEnergy K E β h p ↔
      ∃ v ∈ homologyClass K E h ∩ consistentManifold K E β,
        gibbsMap K E β (zetaTransform K E v) = p :=
  ⟨thm1_backward K E hβ h, fun ⟨_, hv, hp⟩ ↦ hp ▸ thm1_forward K E hβ h hv⟩

end Theorem1

section Theorem2

variable {Ω : Type*}

/-- Forward direction of the constrained entropy correspondence: for any Lagrange multiplier
`\beta \in \mathbb{R}`, every unit-temperature consistent potential
`\bar{v} \in [\beta h] \cap \mathrm{Fix}^1` with `\langle \rho^1(\zeta \bar{v}), h \rangle =
\mathcal{U}` induces a critical point `p = \rho^1(\zeta \bar{v})` of `\check{S}` under
`\langle p, h \rangle = \mathcal{U}`. -/
theorem thm2_forward [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (h : C0 K E) (U : ℝ) (β : ℝ)
    {vBar : C0 K E} (hvBar : vBar ∈ homologyClass K E (β • h) ∩ consistentManifoldOne K E)
    (hU : pairing0 K E (gibbsMap K E 1 (zetaTransform K E vBar)) h = U) :
    IsCriticalEntropy K E h U (gibbsMap K E 1 (zetaTransform K E vBar)) := by
  obtain ⟨⟨φ, rfl⟩, hvBar_man⟩ := hvBar
  let p := gibbsMap K E 1 (zetaTransform K E (β • h + boundary K E φ))
  have hp : p ∈ consistentBeliefs K E := (mem_consistentManifold_iff K E 1 _).mp hvBar_man
  let VBar : C0 K E := fun a x ↦ -Real.log (p a x)
  refine (isCriticalEntropy_iff_pairing0 K E h U hp hU (fun _ _ ↦ rfl)).mpr fun q hq ↦ ?_
  rw [mem_tangentConstrainedBeliefs_iff] at hq
  let c : K → ℝ :=
    fun a ↦ Real.log (localPartitionFn E 1 (zetaTransform K E (β • h + boundary K E φ) a))
  have hVBar : VBar = zetaTransform K E (β • h + boundary K E φ) + fun a _ ↦ c a := by
    ext a x
    simp only [VBar, c, p, gibbsMap_apply,
      log_localGibbsState E 1 (zetaTransform K E (β • h + boundary K E φ) a) x, Pi.add_apply]
    ring
  have hmuVBar : moebiusTransform K E VBar =
      β • h + boundary K E φ + moebiusTransform K E (fun a _ ↦ c a) := by
    rw [hVBar, map_add, moebiusTransform_zetaTransform]
  have hconst0 := pairing0_moebiusTransform_regionConst_eq_zero K E hq.1 c
  rw [hmuVBar, map_add, map_add, map_smul, smul_eq_mul, hq.2.2, mul_zero,
    ← pairing1_coboundary_eq_pairing0_boundary, hq.2.1, map_zero, LinearMap.zero_apply, hconst0,
    add_zero, add_zero]

/-- Backward direction of the repaired constrained entropy correspondence: every critical point
`p \in \Gamma_0` of `\check{S}` constrained to `\langle p, h \rangle = \mathcal{U}` arises as
`p = \rho^1(\zeta \bar{v})` for some `\beta \in \mathbb{R}` and
`\bar{v} \in [\beta h] \cap \mathrm{Fix}^1`. -/
theorem thm2_backward_repaired [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (h : C0 K E) (U : ℝ)
    {p : C0Dual K E} (hp : IsCriticalEntropy K E h U p) :
    ∃ β : ℝ, ∃ vBar ∈ homologyClass K E (β • h) ∩ consistentManifoldOne K E,
      gibbsMap K E 1 (zetaTransform K E vBar) = p ∧ pairing0 K E p h = U := by
  have hp_cons : p ∈ consistentBeliefs K E := hp.1
  have hpU : pairing0 K E p h = U := hp.2.1
  have hp_mem := (mem_consistentBeliefs_iff K E p).mp hp_cons
  let VBar : C0 K E := fun a x ↦ -Real.log (p a x)
  let vBar0 : C0 K E := moebiusTransform K E VBar
  have hortho : ∀ q : C0Dual K E,
      (∀ a : K, (∑ x : RegionState E a.1, q a x) = 0) →
      coboundary K E q = 0 →
      pairing0 K E q h = 0 →
      pairing0 K E q vBar0 = 0 := by
    intro q h1 h2 h3
    exact (isCriticalEntropy_iff_pairing0 K E h U hp_cons hpU (fun _ _ ↦ rfl)).mp hp q
      ((mem_tangentConstrainedBeliefs_iff K E h q).mpr ⟨h1, h2, h3⟩)
  obtain ⟨lam, φ, β, hdecomp⟩ := exists_lagrange_decomposition K E vBar0 h hortho
  let vBar : C0 K E := fun a x ↦ vBar0 a x - lam a
  have hvBar_hom : vBar ∈ homologyClass K E (β • h) := by
    refine ⟨φ, ?_⟩
    ext a x
    have hax := congr_fun (congr_fun hdecomp a) x
    simp only [vBar, Pi.add_apply] at hax ⊢
    linarith
  have hg0 : gibbsMap K E 1 (zetaTransform K E vBar0) = p := by
    rw [zetaTransform_moebiusTransform]
    simpa [VBar] using gibbsMap_neg_inv_mul_log_add_const K E one_ne_zero
      (fun a x ↦ (hp_mem.1 a).1 x) (fun a ↦ (hp_mem.1 a).2) 0
  have hgv : gibbsMap K E 1 (zetaTransform K E vBar) = p := by
    have hvBar_eq : vBar = fun a x ↦ vBar0 a x + (-lam a) := by
      ext a x
      ring
    rw [hvBar_eq, gibbsMap_zeta_add_regionConst, hg0]
  have hvBar_man : vBar ∈ consistentManifoldOne K E := by
    rw [mem_consistentManifoldOne_iff, mem_consistentManifold_iff, hgv]
    exact hp_cons
  exact ⟨β, vBar, ⟨hvBar_hom, hvBar_man⟩, hgv, hpU⟩

/-- Repaired constrained entropy correspondence: critical points `p \in \Gamma_0` of `\check{S}`
subject to `\langle p, h \rangle = \mathcal{U}` are characterized by
`p = \rho^1(\zeta \bar{v})` with `\bar{v} \in [\beta h] \cap \mathrm{Fix}^1` for some
Lagrange multiplier `\beta \in \mathbb{R}`. -/
theorem thm2_repaired [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (h : C0 K E) (U : ℝ)
    (p : C0Dual K E) :
    IsCriticalEntropy K E h U p ↔
      ∃ β : ℝ, ∃ vBar ∈ homologyClass K E (β • h) ∩ consistentManifoldOne K E,
        gibbsMap K E 1 (zetaTransform K E vBar) = p ∧ pairing0 K E p h = U :=
  ⟨thm2_backward_repaired K E h U,
    fun ⟨β, _, hvBar, hp, hU⟩ ↦ by subst hp; exact thm2_forward K E h U β hvBar hU⟩

/-- Positive-temperature specialization of the constrained entropy correspondence: when any
Lagrange multiplier `\beta` representing `p` satisfies `0 < \beta`, criticality for `\check{S}`
under `\langle p, h \rangle = \mathcal{U}` is equivalent to existence of `\beta > 0` and
`\bar{v} \in [\beta h] \cap \mathrm{Fix}^1` with `p = \rho^1(\zeta \bar{v})`. -/
theorem thm2_pos_temp [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] (h : C0 K E) (U : ℝ) (p : C0Dual K E)
    (hpos : ∀ β : ℝ,
      (∃ vBar ∈ homologyClass K E (β • h) ∩ consistentManifoldOne K E,
        gibbsMap K E 1 (zetaTransform K E vBar) = p) → 0 < β) :
    IsCriticalEntropy K E h U p ↔
      ∃ β : ℝ, 0 < β ∧ ∃ vBar ∈ homologyClass K E (β • h) ∩ consistentManifoldOne K E,
        gibbsMap K E 1 (zetaTransform K E vBar) = p ∧ pairing0 K E p h = U := by
  constructor
  · intro hp
    obtain ⟨β, vBar, hvBar, hgp, hpU⟩ := thm2_backward_repaired K E h U hp
    exact ⟨β, hpos β ⟨vBar, hvBar, hgp⟩, vBar, hvBar, hgp, hpU⟩
  · rintro ⟨β, _, vBar, hvBar, hp, hU⟩
    subst hp
    exact thm2_forward K E h U β hvBar hU

/-- Rescaling relation between unit-temperature potentials `\bar{v} \in [\beta h] \cap
\mathrm{Fix}^1` and inverse-temperature potentials `v \in [h] \cap \mathrm{Fix}^\beta`. -/
theorem gibbsMap_one_zeta_smul (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] (β : ℝ) (v : C0 K E) :
    gibbsMap K E 1 (zetaTransform K E (β • v)) = gibbsMap K E β (zetaTransform K E v) := by
  classical
  ext a x
  simp only [gibbsMap_apply, localGibbsState_def, localPartitionFn_apply, map_smul, Pi.smul_apply,
    smul_eq_mul]
  congr 1
  · congr 1
    ring
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    congr 1
    ring

/-- Equivalence between `\beta v \in [\beta h] \cap \mathrm{Fix}^1` and
`v \in [h] \cap \mathrm{Fix}^\beta` for `\beta \neq 0`. -/
theorem smul_mem_homologyClass_smul_inter_consistentManifoldOne_iff (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] {β : ℝ} (hβ : β ≠ 0) (h v : C0 K E) :
    β • v ∈ homologyClass K E (β • h) ∩ consistentManifoldOne K E ↔
      v ∈ homologyClass K E h ∩ consistentManifold K E β := by
  have hhom : β • v ∈ homologyClass K E (β • h) ↔ v ∈ homologyClass K E h := by
    constructor
    · rintro ⟨φ, hφ⟩
      refine ⟨(1 / β) • φ, ?_⟩
      calc v = (1 / β) • (β • v) := by rw [smul_smul, one_div_mul_cancel hβ, one_smul]
        _ = (1 / β) • (β • h + boundary K E φ) := by rw [hφ]
        _ = h + boundary K E ((1 / β) • φ) := by
          simp only [smul_add, smul_smul, one_div_mul_cancel hβ, one_smul, map_smul]
    · rintro ⟨φ, rfl⟩
      exact ⟨β • φ, by simp only [smul_add, map_smul]⟩
  have hman : β • v ∈ consistentManifoldOne K E ↔ v ∈ consistentManifold K E β := by
    rw [mem_consistentManifoldOne_iff, mem_consistentManifold_iff, mem_consistentManifold_iff,
      gibbsMap_one_zeta_smul]
  exact and_congr hhom hman

/-- Positive-temperature bridge from constrained entropy criticality to variational free energy
criticality: if `\bar{v} \in [\beta h] \cap \mathrm{Fix}^1` with `\beta > 0` and
`p = \rho^1(\zeta \bar{v})`, then `v = \beta^{-1} \bar{v} \in [h] \cap \mathrm{Fix}^\beta` and
`p` is critical for `\check{\mathcal{F}}^\beta(\cdot, \zeta h)`. -/
theorem thm2_pos_temp_varFreeEnergy [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] {β : ℝ} (hβ : 0 < β) (h : C0 K E)
    {vBar : C0 K E} (hvBar : vBar ∈ homologyClass K E (β • h) ∩ consistentManifoldOne K E) :
    (1 / β) • vBar ∈ homologyClass K E h ∩ consistentManifold K E β ∧
      IsCriticalVarFreeEnergy K E β h (gibbsMap K E 1 (zetaTransform K E vBar)) := by
  obtain ⟨⟨φ, rfl⟩, hvBar_man⟩ := hvBar
  let v := (1 / β) • (β • h + boundary K E φ)
  have hv_hom : v ∈ homologyClass K E h := by
    refine ⟨(1 / β) • φ, ?_⟩
    simp only [v, smul_add, smul_smul, one_div_mul_cancel hβ.ne', one_smul, map_smul]
  have hsmul : β • v = β • h + boundary K E φ := by
    simp only [v, smul_smul, mul_one_div_cancel hβ.ne', one_smul]
  have hgibbs : gibbsMap K E β (zetaTransform K E v) =
      gibbsMap K E 1 (zetaTransform K E (β • h + boundary K E φ)) := by
    rw [← hsmul, gibbsMap_one_zeta_smul]
  have hv_man : v ∈ consistentManifold K E β := by
    rw [mem_consistentManifold_iff, hgibbs]
    exact (mem_consistentManifold_iff K E 1 _).mp hvBar_man
  have hcrit := thm1_forward K E hβ h ⟨hv_hom, hv_man⟩
  rw [hgibbs] at hcrit
  exact ⟨⟨hv_hom, hv_man⟩, hcrit⟩

end Theorem2

section Theorem3AndRetraction

variable {Ω : Type*}

/-- Weakly consistent manifold `\mathrm{Fix}_+^\beta = \{ v + b \mid v \in \mathrm{Fix}^\beta,\,
b \in \Ker(c \zeta) \} \subseteq C_0(K, \mathbb{R}^E)`. -/
noncomputable def weaklyConsistentManifold (K : Finset (Finset Ω)) (E : Ω → Type*)
    [DecidableEq Ω] [∀ i, Fintype (E i)] (β : ℝ) : Set (C0 K E) :=
  { w | ∃ v ∈ consistentManifold K E β,
    ∃ b : C0 K E, betheKikuchiMul K E (zetaTransform K E b) = 0 ∧ w = v + b }

@[grind =]
theorem mem_weaklyConsistentManifold_iff (K : Finset (Finset Ω)) (E : Ω → Type*)
    [DecidableEq Ω] [∀ i, Fintype (E i)] (β : ℝ) (w : C0 K E) :
    w ∈ weaklyConsistentManifold K E β ↔
      ∃ v ∈ consistentManifold K E β,
        ∃ b : C0 K E, betheKikuchiMul K E (zetaTransform K E b) = 0 ∧ w = v + b :=
  Iff.rfl

/-- Every consistent potential belongs to the weakly consistent manifold:
`\mathrm{Fix}^\beta \subseteq \mathrm{Fix}_+^\beta`. -/
theorem consistentManifold_subset_weaklyConsistentManifold (K : Finset (Finset Ω))
    (E : Ω → Type*) [DecidableEq Ω] [∀ i, Fintype (E i)] (β : ℝ) :
    consistentManifold K E β ⊆ weaklyConsistentManifold K E β := by
  intro v hv
  refine ⟨v, hv, 0, ?_, (add_zero v).symm⟩
  rw [map_zero, map_zero]

/-- When all Bethe–Kikuchi overcounting coefficients `c_a` are nonzero, the weakly consistent
manifold coincides with the consistent manifold: `\mathrm{Fix}_+^\beta = \mathrm{Fix}^\beta`. -/
theorem weaklyConsistentManifold_eq_consistentManifold_of_ne_zero (K : Finset (Finset Ω))
    (E : Ω → Type*) [DecidableEq Ω] [∀ i, Fintype (E i)] (β : ℝ)
    (hc : ∀ a : K, betheKikuchiCoeff K a ≠ 0) :
    weaklyConsistentManifold K E β = consistentManifold K E β := by
  refine Set.Subset.antisymm ?_ (consistentManifold_subset_weaklyConsistentManifold K E β)
  rintro w ⟨v, hv, b, hb, rfl⟩
  have hzb : zetaTransform K E b = 0 := by
    ext a x
    have hmul : (betheKikuchiCoeff K a : ℝ) * zetaTransform K E b a x = 0 := by
      simpa [betheKikuchiMul_apply] using congr_fun (congr_fun hb a) x
    exact (mul_eq_zero.mp hmul).resolve_left (Int.cast_ne_zero.mpr (hc a))
  have hb0 : b = 0 := (zetaTransform K E).injective (by simp [hzb])
  simpa [hb0] using hv

/-- Any potential in `\Ker(c \zeta)` is a divergence boundary: if `c(\zeta b) = 0`, then
`b \in \Img(\delta)`. -/
theorem ker_betheKikuchiMul_zeta_subset_range_boundary [DecidableEq Ω]
    (K : Finset (Finset Ω)) (E : Ω → Type*) {b : C0 K E}
    (hb : betheKikuchiMul K E (zetaTransform K E b) = 0) :
    b ∈ LinearMap.range (boundary K E) := by
  refine ⟨-homotopyFlux K E (zetaTransform K E b), ?_⟩
  have hhom := lemma1_homotopy K E (zetaTransform K E b)
  rw [hb, moebiusTransform_zetaTransform, zero_sub] at hhom
  rw [map_neg, ← hhom, neg_neg]

private lemma betheKikuchiMul_gibbsMap_add_ker [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] (β : ℝ) (U B : C0 K E)
    (hB : betheKikuchiMul K E B = 0) :
    betheKikuchiMul K E (gibbsMap K E β (U + B)) = betheKikuchiMul K E (gibbsMap K E β U) := by
  ext a x
  simp only [betheKikuchiMul_apply]
  by_cases ha : betheKikuchiCoeff K a = 0
  · simp [ha]
  · have hBa : B a = 0 := by
      ext y
      have hmul : (betheKikuchiCoeff K a : ℝ) * B a y = 0 := by
        simpa [betheKikuchiMul_apply] using congr_fun (congr_fun hB a) y
      exact (mul_eq_zero.mp hmul).resolve_left (Int.cast_ne_zero.mpr ha)
    have hUV : (U + B) a = U a := by
      ext y
      simp [hBa]
    rw [gibbsMap_apply, gibbsMap_apply, hUV]

private lemma exists_maximal_region_above [DecidableEq Ω] (K : Finset (Finset Ω)) (b : K) :
    ∃ M : K, b.1 ⊆ M.1 ∧ betheKikuchiCoeff K M = 1 := by
  let S : Finset K := Finset.univ.filter (fun a : K ↦ b.1 ⊆ a.1)
  have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ b, Finset.Subset.rfl⟩
  obtain ⟨M, hMS, hMmax⟩ := Finset.exists_max_image S (fun a : K ↦ a.1.card) ⟨b, hbS⟩
  have hbM : b.1 ⊆ M.1 := (Finset.mem_filter.mp hMS).2
  refine ⟨M, hbM, ?_⟩
  rw [betheKikuchiCoeff_def, Finset.sum_eq_single M]
  · simp [IncidenceAlgebra.mu_self]
  · intro a _ haM
    refine ite_eq_right fun hMa ↦ ?_
    have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hbM.trans hMa⟩
    exact absurd (Subtype.ext (Finset.eq_of_subset_of_card_le hMa (hMmax a haS)).symm) haM
  · intro hnot
    exact absurd (Finset.mem_univ M) hnot

private lemma zetaAdjoint_betheKikuchiMul_gibbsMap_mem_consistentBeliefs [DecidableEq Ω]
    (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (β : ℝ) (V : C0 K E)
    (hcob : coboundary K E (zetaAdjoint K E (betheKikuchiMul K E (gibbsMap K E β V))) = 0) :
    zetaAdjoint K E (betheKikuchiMul K E (gibbsMap K E β V)) ∈ consistentBeliefs K E := by
  classical
  let p := gibbsMap K E β V
  let q := zetaAdjoint K E (betheKikuchiMul K E p)
  have hmul : betheKikuchiMul K E q = betheKikuchiMul K E p := by
    rw [betheKikuchiMul_eq_moebiusAdjoint_of_coboundary_eq_zero K E hcob,
      moebiusAdjoint_zetaAdjoint]
  have hdens : q ∈ consistentDensities K E := (mem_consistentDensities_iff K E q).mpr hcob
  refine (mem_consistentBeliefs_iff K E q).mpr ⟨fun b ↦ ?_, hcob⟩
  obtain ⟨M, hbM, hMc⟩ := exists_maximal_region_above K b
  have hqM : q M = p M := by
    ext x
    have hM := congr_fun (congr_fun hmul M) x
    simp only [betheKikuchiMul_apply, hMc, Int.cast_one, one_mul] at hM
    exact hM
  have hqb : q b = marginalProj hbM (q M) := (consistentDensities_marginal_eq K E hdens hbM).symm
  rw [hqb, hqM]
  refine ⟨fun x_b ↦ ?_, ?_⟩
  · rw [marginalProj_apply]
    obtain ⟨y₀, hy₀⟩ := restrictState_surjective (E := E) hbM x_b
    refine Finset.sum_pos' (fun y _ ↦ ?_) ⟨y₀, Finset.mem_univ y₀, ?_⟩
    · split_ifs
      · exact (localGibbsState_pos E β (V M) y).le
      · exact le_rfl
    · rw [ite_eq_left hy₀]
      exact localGibbsState_pos E β (V M) y₀
  · rw [sum_marginalProj_eq]
    exact sum_localGibbsState_eq_one E β (V M)

/-- Conjugate retraction map `R^\beta : C_0(K, \mathbb{R}^E) \to C_0(K, \mathbb{R}^E)` on local
energies, defined by `R^\beta(V)_b(x_b) = -\frac{1}{\beta} \ln (\zeta^*(c\,\rho^\beta(V)))_b(x_b)
+ F^\beta_b(V_b)`. -/
noncomputable def retractionEnergy (K : Finset (Finset Ω)) (E : Ω → Type*)
    [DecidableEq Ω] [∀ i, Fintype (E i)] (β : ℝ) (V : C0 K E) : C0 K E :=
  fun b x ↦
    -(1 / β) * Real.log (zetaAdjoint K E (betheKikuchiMul K E (gibbsMap K E β V)) b x) +
      localFreeEnergy E β (V b)

@[grind =]
theorem retractionEnergy_def (K : Finset (Finset Ω)) (E : Ω → Type*)
    [DecidableEq Ω] [∀ i, Fintype (E i)] (β : ℝ) (V : C0 K E) (b : K)
    (x : RegionState E b.1) :
    retractionEnergy K E β V b x =
      -(1 / β) * Real.log (zetaAdjoint K E (betheKikuchiMul K E (gibbsMap K E β V)) b x) +
        localFreeEnergy E β (V b) := rfl

/-- Canonical retraction `r^\beta = \mu \circ R^\beta \circ \zeta : C_0(K, \mathbb{R}^E) \to
C_0(K, \mathbb{R}^E)` mapping `\mathrm{Fix}_+^\beta` onto `\mathrm{Fix}^\beta`. -/
noncomputable def retraction (K : Finset (Finset Ω)) (E : Ω → Type*)
    [DecidableEq Ω] [∀ i, Fintype (E i)] (β : ℝ) (w : C0 K E) : C0 K E :=
  moebiusTransform K E (retractionEnergy K E β (zetaTransform K E w))

@[grind =]
theorem retraction_def (K : Finset (Finset Ω)) (E : Ω → Type*)
    [DecidableEq Ω] [∀ i, Fintype (E i)] (β : ℝ) (w : C0 K E) :
    retraction K E β w = moebiusTransform K E (retractionEnergy K E β (zetaTransform K E w)) :=
  rfl

private lemma betheKikuchiMul_retractionEnergy_eq [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] {β : ℝ} (hβ : β ≠ 0)
    (V : C0 K E)
    (hcob : coboundary K E (zetaAdjoint K E (betheKikuchiMul K E (gibbsMap K E β V))) = 0) :
    betheKikuchiMul K E (retractionEnergy K E β V) = betheKikuchiMul K E V := by
  let p := gibbsMap K E β V
  let q := zetaAdjoint K E (betheKikuchiMul K E p)
  have hmul : betheKikuchiMul K E q = betheKikuchiMul K E p := by
    rw [betheKikuchiMul_eq_moebiusAdjoint_of_coboundary_eq_zero K E hcob,
      moebiusAdjoint_zetaAdjoint]
  ext b x
  simp only [betheKikuchiMul_apply]
  by_cases hb : betheKikuchiCoeff K b = 0
  · simp [hb]
  · have hqb : q b x = p b x := by
      have hbx : (betheKikuchiCoeff K b : ℝ) * q b x = (betheKikuchiCoeff K b : ℝ) * p b x := by
        simpa [betheKikuchiMul_apply] using congr_fun (congr_fun hmul b) x
      exact mul_left_cancel₀ (Int.cast_ne_zero.mpr hb) hbx
    congr 1
    rw [retractionEnergy_def]
    change -(1 / β) * Real.log (q b x) + localFreeEnergy E β (V b) = V b x
    rw [hqb]
    dsimp only [p]
    rw [gibbsMap_apply, log_localGibbsState_eq_neg_mul E hβ (V b) x]
    field_simp [hβ]
    ring

private lemma gibbsMap_zeta_retraction_of_coboundary_eq_zero [DecidableEq Ω]
    (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    {β : ℝ} (hβ : β ≠ 0) (w : C0 K E)
    (hcob : coboundary K E
      (zetaAdjoint K E (betheKikuchiMul K E (gibbsMap K E β (zetaTransform K E w)))) = 0) :
    gibbsMap K E β (zetaTransform K E (retraction K E β w)) =
      zetaAdjoint K E (betheKikuchiMul K E (gibbsMap K E β (zetaTransform K E w))) := by
  let V := zetaTransform K E w
  let q := zetaAdjoint K E (betheKikuchiMul K E (gibbsMap K E β V))
  have hq_cons : q ∈ consistentBeliefs K E :=
    zetaAdjoint_betheKikuchiMul_gibbsMap_mem_consistentBeliefs K E β V hcob
  have hq_mem := (mem_consistentBeliefs_iff K E q).mp hq_cons
  rw [retraction_def, zetaTransform_moebiusTransform]
  exact gibbsMap_neg_inv_mul_log_add_const K E hβ
    (fun a x ↦ (hq_mem.1 a).1 x) (fun a ↦ (hq_mem.1 a).2) (fun a ↦ localFreeEnergy E β (V a))

private lemma mem_weaklyConsistentManifold_of_coboundary_eq_zero [DecidableEq Ω]
    (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    {β : ℝ} (hβ : β ≠ 0) (w : C0 K E)
    (hcob : coboundary K E
      (zetaAdjoint K E (betheKikuchiMul K E (gibbsMap K E β (zetaTransform K E w)))) = 0) :
    w ∈ weaklyConsistentManifold K E β := by
  have hq_cons :
      zetaAdjoint K E (betheKikuchiMul K E (gibbsMap K E β (zetaTransform K E w))) ∈
        consistentBeliefs K E :=
    zetaAdjoint_betheKikuchiMul_gibbsMap_mem_consistentBeliefs K E β (zetaTransform K E w) hcob
  have hv_man : retraction K E β w ∈ consistentManifold K E β := by
    rw [mem_consistentManifold_iff,
      gibbsMap_zeta_retraction_of_coboundary_eq_zero K E hβ w hcob]
    exact hq_cons
  refine ⟨retraction K E β w, hv_man, w - retraction K E β w, ?_,
    (add_sub_cancel (retraction K E β w) w).symm⟩
  rw [map_sub, retraction_def, zetaTransform_moebiusTransform, map_sub,
    betheKikuchiMul_retractionEnergy_eq K E hβ (zetaTransform K E w) hcob, sub_self]

private lemma coboundary_eq_zero_of_mem_weaklyConsistentManifold [DecidableEq Ω]
    (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)] (β : ℝ) {w : C0 K E}
    (hw : w ∈ weaklyConsistentManifold K E β) :
    coboundary K E
      (zetaAdjoint K E (betheKikuchiMul K E (gibbsMap K E β (zetaTransform K E w)))) = 0 := by
  obtain ⟨v, hv, b, hb, rfl⟩ := hw
  have hp_cons : gibbsMap K E β (zetaTransform K E v) ∈ consistentBeliefs K E :=
    (mem_consistentManifold_iff K E β v).mp hv
  have hp_cob : coboundary K E (gibbsMap K E β (zetaTransform K E v)) = 0 :=
    ((mem_consistentBeliefs_iff K E _).mp hp_cons).2
  rw [map_add, betheKikuchiMul_gibbsMap_add_ker K E β (zetaTransform K E v)
    (zetaTransform K E b) hb, zetaAdjoint_betheKikuchiMul_eq_of_coboundary_eq_zero K E hp_cob,
    hp_cob]

/-- Equivalence for the Bethe–Kikuchi Helmholtz free energy variational principle: for
`\beta \neq 0`, `V \in C_0` is critical for `\check{F}^\beta` along `\Img(\zeta\delta)` if and
only if `V = \zeta w` for some weakly consistent conservative potential
`w \in [h] \cap \mathrm{Fix}_+^\beta`. -/
theorem thm3_equiv [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] {β : ℝ} (hβ : β ≠ 0)
    (h : C0 K E) (V : C0 K E) :
    IsCriticalFreeEnergy K E β h V ↔
      ∃ w ∈ homologyClass K E h ∩ weaklyConsistentManifold K E β,
        zetaTransform K E w = V := by
  constructor
  · intro hcrit
    obtain ⟨w, hw_hom, hw_zeta⟩ := hcrit.1
    have hcob := (isCriticalFreeEnergy_iff_coboundary K E hβ h hw_hom hw_zeta.symm).mp hcrit
    rw [← hw_zeta] at hcob
    exact ⟨w, ⟨hw_hom, mem_weaklyConsistentManifold_of_coboundary_eq_zero K E hβ w hcob⟩,
      hw_zeta⟩
  · rintro ⟨w, ⟨hw_hom, hw_weak⟩, rfl⟩
    exact (isCriticalFreeEnergy_iff_coboundary K E hβ h hw_hom rfl).mpr
      (coboundary_eq_zero_of_mem_weaklyConsistentManifold K E β hw_weak)

/-- Membership characterization of critical points of `\check{F}^\beta`: for `w \in [h]` and
`\beta \neq 0`, `V = \zeta w` is critical for `\check{F}^\beta` along `\Img(\zeta\delta)` if
and only if `w \in \mathrm{Fix}_+^\beta`. -/
theorem thm3_mem_iff [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] {β : ℝ} (hβ : β ≠ 0)
    {h w : C0 K E} (hw : w ∈ homologyClass K E h) :
    IsCriticalFreeEnergy K E β h (zetaTransform K E w) ↔
      w ∈ weaklyConsistentManifold K E β := by
  rw [thm3_equiv K E hβ h (zetaTransform K E w)]
  constructor
  · rintro ⟨w', ⟨_, hw'_weak⟩, hw'_eq⟩
    obtain rfl : w' = w := (zetaTransform K E).injective hw'_eq
    exact hw'_weak
  · intro hw_weak
    exact ⟨w, ⟨hw, hw_weak⟩, rfl⟩

/-- Positivity of the logarithm argument in `retraction` on `\mathrm{Fix}_+^\beta`. -/
theorem retraction_log_arg_pos [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] {β : ℝ} {w : C0 K E}
    (hw : w ∈ weaklyConsistentManifold K E β) (b : K) (x : RegionState E b.1) :
    0 < zetaAdjoint K E (betheKikuchiMul K E (gibbsMap K E β (zetaTransform K E w))) b x := by
  obtain ⟨v, hv, b0, hb0, rfl⟩ := hw
  have hp_cons : gibbsMap K E β (zetaTransform K E v) ∈ consistentBeliefs K E :=
    (mem_consistentManifold_iff K E β v).mp hv
  have hp_cob : coboundary K E (gibbsMap K E β (zetaTransform K E v)) = 0 :=
    ((mem_consistentBeliefs_iff K E _).mp hp_cons).2
  rw [map_add, betheKikuchiMul_gibbsMap_add_ker K E β (zetaTransform K E v)
    (zetaTransform K E b0) hb0, zetaAdjoint_betheKikuchiMul_eq_of_coboundary_eq_zero K E hp_cob,
    gibbsMap_apply]
  exact localGibbsState_pos E β (zetaTransform K E v b) x

/-- The retraction `r^\beta` maps `\mathrm{Fix}_+^\beta` into `\mathrm{Fix}^\beta`. -/
theorem retraction_mem_consistentManifold [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] {β : ℝ} (hβ : β ≠ 0)
    {w : C0 K E} (hw : w ∈ weaklyConsistentManifold K E β) :
    retraction K E β w ∈ consistentManifold K E β := by
  have hcob := coboundary_eq_zero_of_mem_weaklyConsistentManifold K E β hw
  rw [mem_consistentManifold_iff, gibbsMap_zeta_retraction_of_coboundary_eq_zero K E hβ w hcob]
  exact zetaAdjoint_betheKikuchiMul_gibbsMap_mem_consistentBeliefs K E β (zetaTransform K E w) hcob

/-- The retraction `r^\beta` restricts to the identity on `\mathrm{Fix}^\beta`. -/
theorem retraction_eq_self [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] {β : ℝ} (hβ : β ≠ 0)
    {v : C0 K E} (hv : v ∈ consistentManifold K E β) :
    retraction K E β v = v := by
  have hp_cons : gibbsMap K E β (zetaTransform K E v) ∈ consistentBeliefs K E :=
    (mem_consistentManifold_iff K E β v).mp hv
  have hp_cob : coboundary K E (gibbsMap K E β (zetaTransform K E v)) = 0 :=
    ((mem_consistentBeliefs_iff K E _).mp hp_cons).2
  have hq_eq : zetaAdjoint K E
      (betheKikuchiMul K E (gibbsMap K E β (zetaTransform K E v))) =
      gibbsMap K E β (zetaTransform K E v) :=
    zetaAdjoint_betheKikuchiMul_eq_of_coboundary_eq_zero K E hp_cob
  have hR : retractionEnergy K E β (zetaTransform K E v) = zetaTransform K E v := by
    ext b x
    rw [retractionEnergy_def, hq_eq, gibbsMap_apply,
      log_localGibbsState_eq_neg_mul E hβ (zetaTransform K E v b) x]
    field_simp [hβ]
    ring
  rw [retraction_def, hR, moebiusTransform_zetaTransform]

/-- The retraction `r^\beta` preserves homology classes on `\mathrm{Fix}_+^\beta`:
`r^\beta(w) \in [w]`. -/
theorem retraction_mem_homologyClass [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] {β : ℝ} (hβ : β ≠ 0)
    {w : C0 K E} (hw : w ∈ weaklyConsistentManifold K E β) :
    retraction K E β w ∈ homologyClass K E w := by
  have hcob := coboundary_eq_zero_of_mem_weaklyConsistentManifold K E β hw
  have hker : betheKikuchiMul K E (zetaTransform K E (retraction K E β w - w)) = 0 := by
    rw [map_sub, retraction_def, zetaTransform_moebiusTransform, map_sub,
      betheKikuchiMul_retractionEnergy_eq K E hβ (zetaTransform K E w) hcob, sub_self]
  obtain ⟨φ, hφ⟩ := ker_betheKikuchiMul_zeta_subset_range_boundary K E hker
  refine ⟨φ, ?_⟩
  ext a x
  have hax := congr_fun (congr_fun hφ a) x
  simp only [Pi.sub_apply] at hax
  simp only [Pi.add_apply]
  linarith

/-- The retraction `r^\beta` maps `[h] \cap \mathrm{Fix}_+^\beta` into
`[h] \cap \mathrm{Fix}^\beta`. -/
theorem retraction_mem_homologyClass_inter_consistentManifold [DecidableEq Ω]
    (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    {β : ℝ} (hβ : β ≠ 0) {h w : C0 K E}
    (hw : w ∈ homologyClass K E h ∩ weaklyConsistentManifold K E β) :
    retraction K E β w ∈ homologyClass K E h ∩ consistentManifold K E β := by
  obtain ⟨⟨φ₁, rfl⟩, hw_weak⟩ := hw
  obtain ⟨φ₂, hφ₂⟩ := retraction_mem_homologyClass K E hβ hw_weak
  refine ⟨⟨φ₁ + φ₂, ?_⟩, retraction_mem_consistentManifold K E hβ hw_weak⟩
  rw [hφ₂, map_add, add_assoc]

/-- The retraction `r^\beta` maps `[h] \cap \mathrm{Fix}_+^\beta` surjectively onto
`[h] \cap \mathrm{Fix}^\beta`. -/
theorem retraction_maps_onto [DecidableEq Ω] (K : Finset (Finset Ω)) (E : Ω → Type*)
    [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] {β : ℝ} (hβ : β ≠ 0) (h : C0 K E) :
    retraction K E β '' (homologyClass K E h ∩ weaklyConsistentManifold K E β) =
      homologyClass K E h ∩ consistentManifold K E β := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact retraction_mem_homologyClass_inter_consistentManifold K E hβ hw
  · intro hv
    exact ⟨v, ⟨hv.1, consistentManifold_subset_weaklyConsistentManifold K E β hv.2⟩,
      retraction_eq_self K E hβ hv.2⟩

/-- For `w = v + b` with `v \in \mathrm{Fix}^\beta` and `b \in \Ker(c\zeta)`, the Gibbs belief of
`r^\beta(w)` equals `\rho^\beta(\zeta v)`. -/
theorem gibbsMap_zeta_retraction_eq [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] {β : ℝ} (hβ : β ≠ 0)
    {v b w : C0 K E} (hv : v ∈ consistentManifold K E β)
    (hb : betheKikuchiMul K E (zetaTransform K E b) = 0) (hw : w = v + b) :
    gibbsMap K E β (zetaTransform K E (retraction K E β w)) =
      gibbsMap K E β (zetaTransform K E v) := by
  have hw_weak : w ∈ weaklyConsistentManifold K E β := ⟨v, hv, b, hb, hw⟩
  have hcob := coboundary_eq_zero_of_mem_weaklyConsistentManifold K E β hw_weak
  rw [gibbsMap_zeta_retraction_of_coboundary_eq_zero K E hβ w hcob, hw, map_add,
    betheKikuchiMul_gibbsMap_add_ker K E β (zetaTransform K E v) (zetaTransform K E b) hb]
  have hp_cons : gibbsMap K E β (zetaTransform K E v) ∈ consistentBeliefs K E :=
    (mem_consistentManifold_iff K E β v).mp hv
  have hp_cob : coboundary K E (gibbsMap K E β (zetaTransform K E v)) = 0 :=
    ((mem_consistentBeliefs_iff K E _).mp hp_cons).2
  exact zetaAdjoint_betheKikuchiMul_eq_of_coboundary_eq_zero K E hp_cob

/-- For `\beta > 0` and any weakly consistent conservative potential
`w \in [h] \cap \mathrm{Fix}_+^\beta`, the Gibbs belief `\rho^\beta(\zeta r^\beta(w))` is a
critical point of the Bethe–Kikuchi variational free energy `\check{\mathcal{F}}^\beta(\cdot,
\zeta h)` on `\Gamma_0`. -/
theorem gibbsMap_zeta_retraction_isCriticalVarFreeEnergy [DecidableEq Ω]
    (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    {β : ℝ} (hβ : 0 < β) (h : C0 K E) {w : C0 K E}
    (hw : w ∈ homologyClass K E h ∩ weaklyConsistentManifold K E β) :
    IsCriticalVarFreeEnergy K E β h
      (gibbsMap K E β (zetaTransform K E (retraction K E β w))) :=
  thm1_forward K E hβ h
    (retraction_mem_homologyClass_inter_consistentManifold K E hβ.ne' hw)

end Theorem3AndRetraction

end Papers.arxiv_2207_00841
