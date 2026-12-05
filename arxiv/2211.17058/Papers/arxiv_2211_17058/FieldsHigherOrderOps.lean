module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Gaset, Manuel Lainz, Arnau Mas,
   Xavier Rivas, "The Herglotz variational principle for dissipative field theories",
   arXiv:2211.17058, https://arxiv.org/abs/2211.17058, DOI:
   https://doi.org/10.1142/S2972458924500060. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17058.FieldHigherOrderDefs
public import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Higher-Order Jet Derivatives, Herglotz Commutators, and Multiplier Conjugation

Analytical infrastructure for Section 4 of *The Herglotz variational principle for dissipative
field theories* (`arXiv:2211.17058`), proved under standard Lean axioms:

1. **Multi-index iteration and total derivatives (`§4`)**: ordered coordinate list `dirIndexList`,
   `Manifold.HasSameJetAt` bridge `jetProlong_u_eq_of_hasSameJetAt`, symmetry `dirDeriv_comm`,
   prolongation pullback `totalDeriv_jetProlong`, smoothness `contDiff_totalDeriv`, and
   commutativity `totalDeriv_comm`.
2. **Herglotz operators and Lemma 4.2 (`§4`)**: smoothness and linearity of `herglotzOp`, commutator
   identities `herglotzOp_comm_sub` and `herglotzSectionOp_comm_sub`, Lemma 4.2
   (`herglotzOp_comm_iff_closedActionDependence`, `herglotzSectionOp_comm_iff`), and prolongation
   pullbacks `herglotzOp_jetProlong`, `herglotzOpList_jetProlong`, `iteratedHerglotzOp_jetProlong`.
3. **Multiplier conjugation (`§4`)**: `dirDeriv_one_sub_lam_smul_at`, `dirDeriv_one_sub_lam_smul`,
   and the iterated multi-index conjugation identity `multiPartial_one_sub_lam_smul`.

## Main declarations

* `Papers.arxiv_2211_17058.jetProlong_u_eq_of_hasSameJetAt`,
  `Papers.arxiv_2211_17058.totalDeriv_jetProlong`, `Papers.arxiv_2211_17058.totalDeriv_comm`.
* `Papers.arxiv_2211_17058.herglotzOp_comm_iff_closedActionDependence`,
  `Papers.arxiv_2211_17058.herglotzSectionOp_comm_iff`,
  `Papers.arxiv_2211_17058.iteratedHerglotzOp_jetProlong`.
* `Papers.arxiv_2211_17058.multiPartial_one_sub_lam_smul`.

## Source correspondence

* Section 4 (`main.tex:856-886`, `987-989`): `totalDeriv_jetProlong`, `herglotzOp_comm_sub`,
  `herglotzOp_comm_iff_closedActionDependence`, `iteratedHerglotzOp_jetProlong`,
  `multiPartial_one_sub_lam_smul`.
-/

public section

namespace Papers.arxiv_2211_17058

open ContinuousLinearMap Filter Function Set Topology
open scoped ContDiff Manifold Topology

/-! ### 1. Multi-Index Iteration, `Manifold.HasSameJetAt` Bridge, and Total Derivatives -/

/-- Ordered list of coordinate directions expanding a multi-index `I : Fin m → ℕ`. -/
def dirIndexList {m : ℕ} (I : Fin m → ℕ) : List (Fin m) :=
  (List.finRange m).flatMap fun μ ↦ List.replicate (I μ) μ

private lemma dirIndexList_eq_multiIndexToList {m : ℕ} (I : Fin m → ℕ) :
    dirIndexList I = multiIndexToList I := by rw [dirIndexList, multiIndexToList_def]

private lemma foldr_replicate {α β : Type*} (f : α → β → β) (a : α) (n : ℕ) (acc : β) :
    (List.replicate n a).foldr f acc = (f a)^[n] acc := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldr_cons, ih, Function.iterate_succ_apply']

private lemma flatMap_finRange_succ {n : ℕ} (I : Fin (n + 1) → ℕ) :
    ((List.finRange n).flatMap fun a ↦ List.replicate (I a.succ) a.succ) =
      ((List.finRange n).flatMap fun a ↦ List.replicate (I a.succ) a).map Fin.succ := by
  rw [List.map_flatMap]; congr 1; ext a; rw [List.map_replicate]

/-- Expansion of `iteratedOp A I x` as a `foldr` over `dirIndexList I`. -/
theorem iteratedOp_eq_foldr {α : Type*} {m : ℕ} (A : Fin m → α → α) (I : Fin m → ℕ) (x : α) :
    iteratedOp A I x = (dirIndexList I).foldr A x := by
  rw [iteratedOp_def, dirIndexList]
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [Fin.foldr_succ, List.finRange_succ, List.flatMap_cons, List.foldr_append, foldr_replicate]
    congr 1; rw [List.flatMap_map, flatMap_finRange_succ, List.foldr_map]
    exact ih (fun i ↦ A i.succ) (fun i ↦ I i.succ)

/-- Length of `dirIndexList I` equals the total multi-index order `∑ μ, I μ`. -/
theorem dirIndexList_length {m : ℕ} (I : Fin m → ℕ) :
    (dirIndexList I).length = ∑ μ : Fin m, I μ := by
  rw [dirIndexList_eq_multiIndexToList, multiIndexToList_length]

private lemma dirIndexList_count {m : ℕ} (I : Fin m → ℕ) (ν : Fin m) :
    (dirIndexList I).count ν = I ν := by
  rw [dirIndexList]
  induction m with
  | zero => exact Fin.elim0 ν
  | succ n ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.count_append, List.flatMap_map,
      flatMap_finRange_succ]
    refine Fin.cases ?_ (fun i ↦ ?_) ν
    · rw [List.count_replicate_self, List.count_eq_zero.mpr fun hm ↦ by
          rcases List.mem_map.mp hm with ⟨_, _, ha⟩; exact Fin.succ_ne_zero _ ha, add_zero]
    · rw [List.count_eq_zero.mpr fun hm ↦ Fin.succ_ne_zero i (List.eq_of_mem_replicate hm),
        zero_add, List.count_map_of_injective _ Fin.succ (Fin.succ_injective n) i]
      exact ih (fun a ↦ I a.succ) i

private lemma dirIndexList_step_perm {m : ℕ} (I : Fin m → ℕ) (μ : Fin m) :
    (μ :: dirIndexList I).Perm (dirIndexList (I + Pi.single μ 1)) := by
  rw [List.perm_iff_count]; intro ν
  rw [List.count_cons, dirIndexList_count, dirIndexList_count, Pi.add_apply, Pi.single_apply]
  by_cases h : ν = μ <;> [subst h; skip] <;> simp [*, beq_false_of_ne (Ne.symm _)]

private lemma foldr_dirDeriv_eq_iteratedFDerivAlong {m : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (l : List (Fin m)) (f : (Fin m → ℝ) → F) :
    l.foldr dirDeriv f =
      TauCeti.iteratedFDerivAlong ℝ (l.map fun μ ↦ (Pi.single μ 1 : Fin m → ℝ)) f := by
  induction l with
  | nil => simp
  | cons μ rest ih =>
    ext x; simp only [List.foldr_cons, List.map_cons, TauCeti.iteratedFDerivAlong_cons_apply,
      dirDeriv_apply, ih]

/-- Identification of `multiPartial I f` with `TauCeti.iteratedFDerivAlong`. -/
theorem multiPartial_eq_iteratedFDerivAlong {m : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (I : Fin m → ℕ) (f : (Fin m → ℝ) → F) :
    multiPartial I f = TauCeti.iteratedFDerivAlong ℝ
      ((dirIndexList I).map fun μ ↦ (Pi.single μ 1 : Fin m → ℝ)) f := by
  ext x; rw [multiPartial_def, iteratedOp_eq_foldr, ← foldr_dirDeriv_eq_iteratedFDerivAlong]

/-- First-order reduction: `multiPartial (Pi.single μ 1) f x = dirDeriv μ f x`. -/
theorem multiPartial_single {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Fin m) (f : (Fin m → ℝ) → F) (x : Fin m → ℝ) :
    multiPartial (Pi.single μ 1) f x = dirDeriv μ f x := by
  have hlen : (dirIndexList (Pi.single μ 1)).length = 1 := by simp [dirIndexList_length]
  have hcnt : (dirIndexList (Pi.single μ 1)).count μ = 1 := by simp [dirIndexList_count]
  obtain ⟨ν, hν⟩ := List.length_eq_one_iff.mp hlen
  have hμν : ν = μ := by
    rw [hν, List.count_singleton] at hcnt; by_cases h : ν = μ <;> simp_all
  subst hμν; rw [multiPartial_def, iteratedOp_eq_foldr, hν, List.foldr_cons, List.foldr_nil]

/-- Smoothness preservation of `multiPartial I`. -/
theorem contDiff_multiPartial {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin m → ℝ) → F} (hf : ContDiff ℝ ∞ f) (I : Fin m → ℕ) :
    ContDiff ℝ ∞ (multiPartial I f) := by
  rw [multiPartial_eq_iteratedFDerivAlong]; exact hf.iteratedFDerivAlong _ (by simp)

/-- Domain-smoothness preservation of `multiPartial I` on an open set `D`. -/
theorem contDiffOn_multiPartial {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → F} (hf : ContDiffOn ℝ ∞ f D) (hD : IsOpen D)
    (I : Fin m → ℕ) : ContDiffOn ℝ ∞ (multiPartial I f) D := by
  rw [multiPartial_eq_iteratedFDerivAlong]; exact hf.iteratedFDerivAlong hD _ (by simp)

/-- Smoothness preservation of `dirDeriv μ`. -/
theorem contDiff_dirDeriv {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin m → ℝ) → F} (hf : ContDiff ℝ ∞ f) (μ : Fin m) : ContDiff ℝ ∞ (dirDeriv μ f) := by
  have h : dirDeriv μ f = multiPartial (Pi.single μ 1) f :=
    funext fun x ↦ (multiPartial_single μ f x).symm
  rw [h]; exact contDiff_multiPartial hf (Pi.single μ 1)

/-- Domain-smoothness preservation of `dirDeriv μ` on an open set `D`. -/
theorem contDiffOn_dirDeriv_of_isOpen {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {D : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → F} (hf : ContDiffOn ℝ ∞ f D)
    (hD : IsOpen D) (μ : Fin m) : ContDiffOn ℝ ∞ (dirDeriv μ f) D := by
  have h : dirDeriv μ f = multiPartial (Pi.single μ 1) f :=
    funext fun x ↦ (multiPartial_single μ f x).symm
  rw [h]; exact contDiffOn_multiPartial hf hD (Pi.single μ 1)

/-- Permutation invariance of iterated directional derivatives on smooth functions on open `D`. -/
theorem foldr_dirDeriv_perm_of_contDiffOn {m : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → F}
    (hf : ContDiffOn ℝ ∞ f D) (hD : IsOpen D) {l₁ l₂ : List (Fin m)} (hp : l₁.Perm l₂)
    {x : Fin m → ℝ} (hx : x ∈ D) :
    l₁.foldr dirDeriv f x = l₂.foldr dirDeriv f x := by
  obtain ⟨ψ, hψ, _, hxψ, _, hψD⟩ :=
    isCompact_singleton.exists_contDiff_cutoff hD (singleton_subset_iff.mpr hx)
  let g : (Fin m → ℝ) → F := fun y ↦ ψ y • f y
  have hg : ContDiff ℝ ∞ g := hf.contDiff_smul_of_tsupport_subset hD hψ.contDiffOn hψD
  have hev : g =ᶠ[𝓝 x] f := by
    filter_upwards [isOpen_interior.mem_nhds (hxψ (mem_singleton x))] with y hy
    simp [g, show ψ y = 1 from interior_subset hy]
  have hev1 := (hev.iteratedFDerivAlong (𝕜 := ℝ)
    (l₁.map fun μ ↦ (Pi.single μ 1 : Fin m → ℝ))).eq_of_nhds
  have hev2 := (hev.iteratedFDerivAlong (𝕜 := ℝ)
    (l₂.map fun μ ↦ (Pi.single μ 1 : Fin m → ℝ))).eq_of_nhds
  rw [foldr_dirDeriv_eq_iteratedFDerivAlong, foldr_dirDeriv_eq_iteratedFDerivAlong,
    ← hev1, ← hev2]
  exact congrFun ((hp.map (fun μ ↦ (Pi.single μ 1 : Fin m → ℝ))).iteratedFDerivAlong_eq hg
    (by simp)) x

private lemma dirDeriv_multiPartial_of_contDiffOn {m : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → F}
    (hf : ContDiffOn ℝ ∞ f D) (hD : IsOpen D) (I : Fin m → ℕ) (μ : Fin m)
    {x : Fin m → ℝ} (hx : x ∈ D) :
    dirDeriv μ (multiPartial I f) x = multiPartial (I + Pi.single μ 1) f x := by
  rw [show multiPartial I f = (dirIndexList I).foldr dirDeriv f from
      funext fun y ↦ by rw [multiPartial_def, iteratedOp_eq_foldr],
    multiPartial_def, iteratedOp_eq_foldr]
  exact foldr_dirDeriv_perm_of_contDiffOn hf hD (dirIndexList_step_perm I μ) hx

/-- Bridge to `Manifold.HasSameJetAt`: if two smooth field sections `σ₁, σ₂ : (Fin m → ℝ) → U`
have the same `r`-jet at `x`, then their `r`-th jet prolongations have identical field-derivative
coordinates at `x`. -/
theorem jetProlong_u_eq_of_hasSameJetAt {m r : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {σ₁ σ₂ : (Fin m → ℝ) → U}
    (hσ₁ : ContDiff ℝ ∞ σ₁) (hσ₂ : ContDiff ℝ ∞ σ₂) (ζ : (Fin m → ℝ) → Fin m → ℝ)
    {x : Fin m → ℝ} (hjet : Manifold.HasSameJetAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, U) r x σ₁ σ₂) :
    (jetProlong r (σ₁, ζ) x).2.1 = (jetProlong r (σ₂, ζ) x).2.1 := by
  ext I; rw [jetProlong_u, jetProlong_u]; by_contra hne
  have hnorm_ne : ‖multiPartial I.1 σ₁ x - multiPartial I.1 σ₂ x‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨L, hL⟩ := exists_dual_vector ℝ _ hnorm_ne
  have hL_mdiff : ContMDiff 𝓘(ℝ, U) 𝓘(ℝ, ℝ) ∞ L := contMDiff_iff_contDiff.mpr L.contDiff
  have hcomp : Manifold.HasSameJetAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, ℝ) r x (L ∘ σ₁) (L ∘ σ₂) := by
    rw [Manifold.hasSameJetAt_def] at hjet ⊢
    exact fun γ hγ h0 ↦ by simpa [Function.comp_assoc] using (hjet γ hγ h0).comp hL_mdiff
  have hchart := (Manifold.hasSameJetAt_iff_extChartAt
    (hL_mdiff.comp (contMDiff_iff_contDiff.mpr hσ₁))
    (hL_mdiff.comp (contMDiff_iff_contDiff.mpr hσ₂))).mp hcomp
  let vs : List (Fin m → ℝ) := (dirIndexList I.1).map fun μ ↦ (Pi.single μ 1 : Fin m → ℝ)
  have h_ifd : iteratedFDeriv ℝ vs.length (L ∘ σ₁) x = iteratedFDeriv ℝ vs.length (L ∘ σ₂) x := by
    simpa using hchart.2 vs.length (by simpa [vs, dirIndexList_length] using I.2)
  have h_along {σ : (Fin m → ℝ) → U} (hσ : ContDiff ℝ ∞ σ) :
      L (multiPartial I.1 σ x) = iteratedFDeriv ℝ vs.length (L ∘ σ) x vs.get := by
    rw [multiPartial_eq_iteratedFDerivAlong]
    have hcomp_left := L.iteratedFDerivAlong_comp_left hσ vs (by simp)
    have h_fn := TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
      ((L.contDiff.comp hσ).of_le (by simp)) vs.get x
    rw [List.ofFn_get] at h_fn; exact (congrFun hcomp_left x).symm.trans h_fn
  have h_eq : L (multiPartial I.1 σ₁ x - multiPartial I.1 σ₂ x) = 0 := by
    rw [map_sub, h_along hσ₁, h_along hσ₂, h_ifd, sub_self]
  exact hnorm_ne (hL.2.symm.trans (by simpa using h_eq))

/-- Symmetry of directional partial derivatives on `C²` functions on an open set `D`. -/
theorem dirDeriv_comm {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (Fin m → ℝ)} (hD : IsOpen D) {f : (Fin m → ℝ) → F} (hf : ContDiffOn ℝ 2 f D)
    {x : Fin m → ℝ} (hx : x ∈ D) (μ ν : Fin m) :
    dirDeriv μ (dirDeriv ν f) x = dirDeriv ν (dirDeriv μ f) x := by
  have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (hD.mem_nhds hx)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hfx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd (τ σ : Fin m) :
      dirDeriv τ (dirDeriv σ f) x = fderiv ℝ (fderiv ℝ f) x (Pi.single τ 1) (Pi.single σ 1) := by
    rw [show dirDeriv σ f = ⇑(ContinuousLinearMap.apply ℝ F (Pi.single σ 1)) ∘ fderiv ℝ f from
        funext fun y ↦ by rw [dirDeriv_apply, Function.comp_apply, apply_apply], dirDeriv_apply,
      ((ContinuousLinearMap.apply ℝ F (Pi.single σ 1)).hasFDerivAt.comp x hdf.hasFDerivAt).fderiv]
    rfl
  rw [hd μ ν, hd ν μ]; exact (hfx.isSymmSndFDerivAt (by simp)).eq (Pi.single μ 1) (Pi.single ν 1)

/-- Local neighborhood congruence of `dirDeriv μ`. -/
theorem dirDeriv_congr_nhds {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f₁ f₂ : (Fin m → ℝ) → F} {x : Fin m → ℝ} (h : f₁ =ᶠ[𝓝 x] f₂) (μ : Fin m) :
    dirDeriv μ f₁ x = dirDeriv μ f₂ x := by
  rw [dirDeriv_apply, dirDeriv_apply, (h.fderiv (𝕜 := ℝ)).eq_of_nhds]

/-- Directional derivative vanishes outside the topological support. -/
theorem dirDeriv_eq_zero_of_notMem_tsupport {m : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Fin m) {η : (Fin m → ℝ) → F}
    {x : Fin m → ℝ} (hx : x ∉ tsupport η) : dirDeriv μ η x = 0 := by
  rw [dirDeriv_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp hx) μ, dirDeriv_apply]; simp

/-- Topological support inclusion `tsupport (dirDeriv μ η) ⊆ tsupport η`. -/
theorem tsupport_dirDeriv_subset {m : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Fin m) (η : (Fin m → ℝ) → F) :
    tsupport (dirDeriv μ η) ⊆ tsupport η :=
  closure_minimal (fun x hx ↦ by
    by_contra hx_not; exact hx (dirDeriv_eq_zero_of_notMem_tsupport μ hx_not)) (isClosed_tsupport η)

/-- **Prolongation pullback identity for total derivatives** (`main.tex:579`, generalized to order
`k`): `(j^{k+1} ρ)^*(D_μ G) = ∂_μ ((j^k ρ)^* G)` for smooth `ρ` on open `D` and differentiable `G`
at `j^k ρ(x)`. -/
theorem totalDeriv_jetProlong_at {m k : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (Fin m → ℝ)} (hD : IsOpen D) {ρ : FieldSection m U}
    (hρ1 : ContDiffOn ℝ ∞ ρ.1 D) (hρ2 : ContDiffOn ℝ ∞ ρ.2 D)
    {G : JetSpace m U k → F} {x : Fin m → ℝ} (hx : x ∈ D)
    (hG : DifferentiableAt ℝ G (jetProlong k ρ x)) (μ : Fin m) :
    totalDeriv μ G (jetProlong (k + 1) ρ x) = dirDeriv μ (fun y ↦ G (jetProlong k ρ y)) x := by
  have hρ2_ν (ν : Fin m) : ContDiffOn ℝ ∞ (fun y ↦ ρ.2 y ν) D :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) ν).contDiff.comp_contDiffOn hρ2
  have hu (I : JetMultiIndex m k) : HasFDerivAt (multiPartial I.1 ρ.1)
      (fderiv ℝ (multiPartial I.1 ρ.1) x) x :=
    ((contDiffOn_multiPartial hρ1 hD I.1).contDiffAt (hD.mem_nhds hx)).differentiableAt
      (by simp) |>.hasFDerivAt
  have hz (ν : Fin m) (I : JetMultiIndex m k) : HasFDerivAt (multiPartial I.1 (fun y ↦ ρ.2 y ν))
      (fderiv ℝ (multiPartial I.1 (fun y ↦ ρ.2 y ν)) x) x :=
    ((contDiffOn_multiPartial (hρ2_ν ν) hD I.1).contDiffAt (hD.mem_nhds hx)).differentiableAt
      (by simp) |>.hasFDerivAt
  have hprol_fd : HasFDerivAt (jetProlong k ρ)
      ((ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod
        ((ContinuousLinearMap.pi fun I ↦ fderiv ℝ (multiPartial I.1 ρ.1) x).prod
          (ContinuousLinearMap.pi fun ν ↦ ContinuousLinearMap.pi fun I ↦
            fderiv ℝ (multiPartial I.1 (fun z ↦ ρ.2 z ν)) x))) x := by
    rw [show jetProlong k ρ = fun y ↦ (y, fun I ↦ multiPartial I.1 ρ.1 y,
        fun ν I ↦ multiPartial I.1 (fun z ↦ ρ.2 z ν) y) by ext y <;> simp]
    exact (hasFDerivAt_id x).prodMk
      ((hasFDerivAt_pi.mpr hu).prodMk (hasFDerivAt_pi.mpr fun ν ↦ hasFDerivAt_pi.mpr (hz ν)))
  have hcomp := hG.hasFDerivAt.comp x hprol_fd
  change totalDeriv μ G (jetProlong (k + 1) ρ x) = dirDeriv μ (G ∘ jetProlong k ρ) x
  rw [dirDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply, totalDeriv_apply,
    jetProj_jetProlong, totalTangent_apply]
  congr 1; refine Prod.ext rfl (Prod.ext ?_ ?_)
  · ext I; simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, jetProlong_u,
      JetMultiIndex.step_val, ← dirDeriv_apply]
    exact (dirDeriv_multiPartial_of_contDiffOn hρ1 hD I.1 μ hx).symm
  · ext ν I; simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply, jetProlong_z,
      JetMultiIndex.step_val, ← dirDeriv_apply]
    exact (dirDeriv_multiPartial_of_contDiffOn (hρ2_ν ν) hD I.1 μ hx).symm

/-- Global-differentiability wrapper for `totalDeriv_jetProlong_at` (`main.tex:579`). -/
theorem totalDeriv_jetProlong {m k : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (Fin m → ℝ)} (hD : IsOpen D) {ρ : FieldSection m U}
    (hρ1 : ContDiffOn ℝ ∞ ρ.1 D) (hρ2 : ContDiffOn ℝ ∞ ρ.2 D)
    {G : JetSpace m U k → F} (hG : Differentiable ℝ G) {x : Fin m → ℝ} (hx : x ∈ D)
    (μ : Fin m) :
    totalDeriv μ G (jetProlong (k + 1) ρ x) = dirDeriv μ (fun y ↦ G (jetProlong k ρ y)) x :=
  totalDeriv_jetProlong_at hD hρ1 hρ2 hx (hG (jetProlong k ρ x)) μ

private def jetStepLinear {m k : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (μ : Fin m) : JetSpace m U (k + 1) →L[ℝ] JetSpace m U k where
  toFun p := (0, fun J ↦ p.2.1 (J.step μ), fun ν J ↦ p.2.2 ν (J.step μ))
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  cont := continuous_const.prodMk <|
    (continuous_pi fun J ↦ (continuous_apply (J.step μ)).comp continuous_snd.fst).prodMk
      (continuous_pi fun ν ↦ continuous_pi fun J ↦
        (continuous_apply (J.step μ)).comp ((continuous_apply ν).comp continuous_snd.snd))

private lemma totalTangent_eq_const_add_jetStepLinear {m k : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] (μ : Fin m) (p : JetSpace m U (k + 1)) :
    totalTangent μ p = ((Pi.single μ 1 : Fin m → ℝ), (0 : JetMultiIndex m k → U),
      (0 : Fin m → JetMultiIndex m k → ℝ)) + jetStepLinear μ p := by
  rw [totalTangent_apply]; ext <;> simp [jetStepLinear]

/-- Smoothness preservation of jet-space total derivatives `totalDeriv μ`. -/
theorem contDiff_totalDeriv {m k : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : JetSpace m U k → F} (hG : ContDiff ℝ ∞ G) (μ : Fin m) :
    ContDiff ℝ ∞ (totalDeriv μ G) := by
  rw [totalDeriv_def]
  have h1 : ContDiff ℝ ∞
      (fun q : JetSpace m U (k + 1) ↦ fderiv ℝ G (jetProj (Nat.le_succ k) q)) :=
    (hG.fderiv_right (m := ∞) (by simp)).comp
      (ContinuousLinearMap.contDiff (jetProj (m := m) (U := U) (Nat.le_succ k)))
  have h2 : ContDiff ℝ ∞ (totalTangent (m := m) (U := U) (k := k) μ) := by
    rw [funext (totalTangent_eq_const_add_jetStepLinear (U := U) μ)]
    exact contDiff_const.add (jetStepLinear (U := U) μ).contDiff
  exact h1.clm_apply h2

/-- **Commutativity of jet-space total derivatives**: `D_μ (D_ν G) = D_ν (D_μ G)` on `J^{k+2}` for
every `C²` function `G : JetSpace m U k → F`. -/
theorem totalDeriv_comm {m k : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : JetSpace m U k → F} (hG : ContDiff ℝ 2 G) (p : JetSpace m U (k + 2)) (μ ν : Fin m) :
    totalDeriv μ (totalDeriv ν G) p = totalDeriv ν (totalDeriv μ G) p := by
  let q₀ : JetSpace m U (k + 1) := jetProj (Nat.le_succ (k + 1)) p
  let p₀ : JetSpace m U k := jetProj (Nat.le_succ k) q₀
  have hdfG : Differentiable ℝ (fderiv ℝ G) :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hexpand (α β : Fin m) : totalDeriv α (totalDeriv β G) p =
      fderiv ℝ (fderiv ℝ G) p₀ (jetProj (Nat.le_succ k) (totalTangent α p)) (totalTangent β q₀) +
        fderiv ℝ G p₀ (jetStepLinear β (totalTangent α p)) := by
    let proj_k : JetSpace m U (k + 1) →L[ℝ] JetSpace m U k := jetProj (Nat.le_succ k)
    have hA : HasFDerivAt (fun q : JetSpace m U (k + 1) ↦ fderiv ℝ G (proj_k q))
        ((fderiv ℝ (fderiv ℝ G) p₀).comp proj_k) q₀ :=
      (hdfG p₀).hasFDerivAt.comp q₀ proj_k.hasFDerivAt
    have hv : HasFDerivAt (totalTangent β) (jetStepLinear β) q₀ := by
      rw [funext (totalTangent_eq_const_add_jetStepLinear (U := U) β)]
      exact (jetStepLinear (U := U) β).hasFDerivAt.const_add _
    rw [totalDeriv_apply, totalDeriv_def, show jetProj (Nat.le_succ (k + 1)) p = q₀ from rfl]
    change fderiv ℝ (fun q ↦ fderiv ℝ G (proj_k q) (totalTangent β q)) q₀ (totalTangent α p) = _
    rw [(hA.clm_apply hv).fderiv]
    simp only [add_apply, flip_apply, ContinuousLinearMap.comp_apply, proj_k, p₀]; rw [add_comm]
  have hproj_tan (α : Fin m) : jetProj (Nat.le_succ k) (totalTangent α p) = totalTangent α q₀ := by
    have hJ (J : JetMultiIndex m k) :
        (J.mono (Nat.le_succ k)).step α = (J.step α).mono (Nat.le_succ (k + 1)) :=
      Subtype.ext (by simp)
    rw [jetProj_apply, totalTangent_apply, totalTangent_apply]
    exact Prod.ext rfl (Prod.ext (by ext J; simp [q₀, hJ]) (by ext τ J; simp [q₀, hJ]))
  have hstep_comm : jetStepLinear ν (totalTangent μ p) = jetStepLinear μ (totalTangent ν p) := by
    have hJ (J : JetMultiIndex m k) : (J.step ν).step μ = (J.step μ).step ν :=
      Subtype.ext (by simp [add_right_comm])
    simp only [jetStepLinear, coe_mk', LinearMap.coe_mk, AddHom.coe_mk, totalTangent_apply, hJ]
  rw [hexpand μ ν, hexpand ν μ, hproj_tan μ, hproj_tan ν, hstep_comm]; congr 1
  exact (hG.contDiffAt.isSymmSndFDerivAt (by simp)).eq (totalTangent μ q₀) (totalTangent ν q₀)

/-! ### 2. Herglotz Operator Linearity, Commutator, and Lemma 4.2 -/

/-- Projection of `JetSpace m U r` onto the arguments `(x, u_I, z)` of `HigherOrderLagrangian`. -/
def jetLagrangianEval {m r : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] :
    JetSpace m U r →L[ℝ] (Fin m → ℝ) × (JetMultiIndex m r → U) × (Fin m → ℝ) where
  toFun p := (p.1, p.2.1, fun τ ↦ p.2.2 τ (JetMultiIndex.zero m r))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.prodMk <| continuous_snd.fst.prodMk (continuous_pi fun τ ↦
    (continuous_apply (JetMultiIndex.zero m r)).comp ((continuous_apply τ).comp continuous_snd.snd))

@[simp]
theorem jetLagrangianEval_apply {m r : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] (p : JetSpace m U r) :
    jetLagrangianEval p = (p.1, p.2.1, fun τ ↦ p.2.2 τ (JetMultiIndex.zero m r)) := by rfl

/-- Continuous linear inclusion of fiber-derivative slot `u_I` into Lagrangian arguments. -/
def jetUIn {m r : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (I : JetMultiIndex m r) :
    U →L[ℝ] (Fin m → ℝ) × (JetMultiIndex m r → U) × (Fin m → ℝ) :=
  (0 : U →L[ℝ] Fin m → ℝ).prod
    ((ContinuousLinearMap.single (R := ℝ) (φ := fun _ : JetMultiIndex m r ↦ U) I).prod
      (0 : U →L[ℝ] Fin m → ℝ))

@[simp]
theorem jetUIn_apply {m r : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (I : JetMultiIndex m r) (w : U) :
    jetUIn I w = ((0 : Fin m → ℝ), Pi.single I w, (0 : Fin m → ℝ)) := by rfl

/-- Identification of `partialZHO L p ν` with the Fréchet derivative of `L`. -/
theorem partialZHO_eq_fderiv {m r : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {L : HigherOrderLagrangian m U r} {p : JetSpace m U r}
    (hL : DifferentiableAt ℝ L (jetLagrangianEval p)) (ν : Fin m) :
    partialZHO L p ν = fderiv ℝ L (jetLagrangianEval p) (0, 0, Pi.single ν 1) := by
  let z₀ : Fin m → ℝ := fun τ ↦ p.2.2 τ (JetMultiIndex.zero m r)
  let v : (Fin m → ℝ) × (JetMultiIndex m r → U) × (Fin m → ℝ) := (0, 0, Pi.single ν 1)
  have hcurve_eq : (fun s : ℝ ↦ L (p.1, p.2.1, Function.update z₀ ν s)) =
      fun s : ℝ ↦ L (jetLagrangianEval p + (s - z₀ ν) • v) := by
    ext s; congr 1; refine Prod.ext (by simp [v]) (Prod.ext (by simp [v]) ?_)
    ext τ; simp only [Function.update_apply, Prod.snd_add, Prod.smul_mk, Pi.add_apply,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul, jetLagrangianEval_apply, v, z₀]
    split_ifs with hτ <;> [subst hτ; skip] <;> simp [*]
  have hlin : HasDerivAt (fun s : ℝ ↦ jetLagrangianEval p + (s - z₀ ν) • v) v (z₀ ν) := by
    simpa [one_smul] using (((hasDerivAt_id (z₀ ν)).sub_const (z₀ ν)).smul_const v).const_add
      (jetLagrangianEval p)
  have hL' : HasFDerivAt L (fderiv ℝ L (jetLagrangianEval p))
      (jetLagrangianEval p + (z₀ ν - z₀ ν) • v) := by
    rw [sub_self, zero_smul, add_zero]; exact hL.hasFDerivAt
  rw [partialZHO_apply, show (fun τ ↦ p.2.2 τ (JetMultiIndex.zero m r)) = z₀ from rfl,
    show p.2.2 ν (JetMultiIndex.zero m r) = z₀ ν from rfl, hcurve_eq]
  exact (hL'.comp_hasDerivAt (z₀ ν) hlin).deriv

/-- Identification of `partialUHO L p I` with the Fréchet derivative of `L` via `jetUIn I`. -/
theorem partialUHO_eq_fderiv {m r : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {L : HigherOrderLagrangian m U r} {p : JetSpace m U r}
    (hL : DifferentiableAt ℝ L (jetLagrangianEval p)) (I : JetMultiIndex m r) :
    partialUHO L p I = (fderiv ℝ L (jetLagrangianEval p)).comp (jetUIn I) := by
  let u₀ : U := p.2.1 I
  have hcurve_eq : (fun w : U ↦ L (p.1, Function.update p.2.1 I w,
        fun ν ↦ p.2.2 ν (JetMultiIndex.zero m r))) =
      L ∘ fun w : U ↦ jetLagrangianEval p + jetUIn I (w - u₀) := by
    ext w; simp only [Function.comp_apply]; congr 1
    refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
    ext J; simp only [Function.update_apply, jetLagrangianEval_apply, jetUIn_apply,
      Prod.mk_add_mk, add_zero, Pi.add_apply, u₀]
    by_cases hJI : J = I <;> simp [hJI]
  have hlin : HasFDerivAt (fun w : U ↦ jetLagrangianEval p + jetUIn I (w - u₀)) (jetUIn I) u₀ := by
    have h1 : HasFDerivAt (⇑(jetUIn I) ∘ fun w : U ↦ w - u₀) (jetUIn I) u₀ := by
      rw [← ContinuousLinearMap.comp_id (jetUIn I)]
      exact (ContinuousLinearMap.hasFDerivAt (jetUIn I)).comp u₀ ((hasFDerivAt_id u₀).sub_const u₀)
    exact h1.const_add (jetLagrangianEval p)
  have hL' : HasFDerivAt L (fderiv ℝ L (jetLagrangianEval p))
      (jetLagrangianEval p + jetUIn I (u₀ - u₀)) := by
    rw [sub_self, map_zero, add_zero]; exact hL.hasFDerivAt
  rw [partialUHO_apply, show p.2.1 I = u₀ from rfl, hcurve_eq]; exact (hL'.comp u₀ hlin).fderiv

private lemma contDiff_partialZHO_of_le {m r : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {n : ℕ∞ω} (hn : n ≠ 0)
    {L : HigherOrderLagrangian m U r} (hL : ContDiff ℝ (n + 1) L) (ν : Fin m) :
    ContDiff ℝ n (fun p : JetSpace m U r ↦ partialZHO L p ν) := by
  have hdL : Differentiable ℝ L := hL.differentiable (by simp [hn])
  rw [show (fun p : JetSpace m U r ↦ partialZHO L p ν) = fun p ↦ (ContinuousLinearMap.apply ℝ ℝ
      (0, 0, Pi.single ν 1)) (fderiv ℝ L (jetLagrangianEval p)) from
    funext fun p ↦ by rw [partialZHO_eq_fderiv (hdL _), apply_apply]]
  exact (ContinuousLinearMap.apply ℝ ℝ (0, 0, Pi.single ν 1)).contDiff.comp
    ((hL.fderiv_right (m := n) le_rfl).comp (jetLagrangianEval (m := m) (r := r) (U := U)).contDiff)

/-- Smoothness of `p ↦ partialZHO L p ν` on `JetSpace m U r`. -/
theorem contDiff_partialZHO {m r : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {L : HigherOrderLagrangian m U r} (hL : ContDiff ℝ ∞ L) (ν : Fin m) :
    ContDiff ℝ ∞ (fun p : JetSpace m U r ↦ partialZHO L p ν) :=
  contDiff_partialZHO_of_le (by simp) (by simpa using hL) ν

/-- Smoothness of `p ↦ partialUHO L p I` on `JetSpace m U r`. -/
theorem contDiff_partialUHO {m r : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {L : HigherOrderLagrangian m U r} (hL : ContDiff ℝ ∞ L) (I : JetMultiIndex m r) :
    ContDiff ℝ ∞ (fun p : JetSpace m U r ↦ partialUHO L p I) := by
  have hdL : Differentiable ℝ L := hL.differentiable (by simp)
  let compRight : ((Fin m → ℝ) × (JetMultiIndex m r → U) × (Fin m → ℝ) →L[ℝ] ℝ) →L[ℝ]
      (U →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ U
    ((Fin m → ℝ) × (JetMultiIndex m r → U) × (Fin m → ℝ)) ℝ).flip (jetUIn I)
  rw [show (fun p : JetSpace m U r ↦ partialUHO L p I) =
      fun p ↦ compRight (fderiv ℝ L (jetLagrangianEval p)) from funext fun p ↦ by
    ext w; rw [partialUHO_eq_fderiv (hdL _)]; rfl]
  exact compRight.contDiff.comp ((hL.fderiv_right (m := ∞) (by simp)).comp
    (jetLagrangianEval (m := m) (r := r) (U := U)).contDiff)

/-- Smoothness preservation of the jet-space Herglotz operator `herglotzOp`. -/
theorem contDiff_herglotzOp {m r k : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hk : r ≤ k + 1) {L : HigherOrderLagrangian m U r} (hL : ContDiff ℝ ∞ L)
    (μ : Fin m) {G : JetSpace m U k → F} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (herglotzOp hk L μ G) := by
  rw [herglotzOp_def]
  exact (contDiff_totalDeriv hG μ).sub <| (((contDiff_partialZHO hL μ).comp
    (jetProj (m := m) (U := U) hk).contDiff).smul
      (hG.comp (jetProj (m := m) (U := U) (Nat.le_succ k)).contDiff))

/-- Additivity of the Herglotz operator `D^ℒ_μ`. -/
theorem herglotzOp_add {m r k : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hk : r ≤ k + 1) (L : HigherOrderLagrangian m U r) (μ : Fin m)
    {G₁ G₂ : JetSpace m U k → F} (hG₁ : Differentiable ℝ G₁) (hG₂ : Differentiable ℝ G₂)
    (p : JetSpace m U (k + 1)) :
    herglotzOp hk L μ (G₁ + G₂) p = herglotzOp hk L μ G₁ p + herglotzOp hk L μ G₂ p := by
  rw [herglotzOp_apply, herglotzOp_apply, herglotzOp_apply, totalDeriv_apply, totalDeriv_apply,
    totalDeriv_apply, ((hG₁ _).hasFDerivAt.add (hG₂ _).hasFDerivAt).fderiv, add_apply,
    Pi.add_apply, smul_add]; abel

/-- Scalar linearity of the Herglotz operator `D^ℒ_μ`. -/
theorem herglotzOp_smul {m r k : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hk : r ≤ k + 1) (L : HigherOrderLagrangian m U r) (μ : Fin m) (c : ℝ)
    {G : JetSpace m U k → F} (hG : Differentiable ℝ G) (p : JetSpace m U (k + 1)) :
    herglotzOp hk L μ (c • G) p = c • herglotzOp hk L μ G p := by
  rw [herglotzOp_apply, herglotzOp_apply, totalDeriv_apply, totalDeriv_apply,
    fderiv_const_smul (hG _) c, smul_apply, Pi.smul_apply, smul_sub, smul_comm]

/-- **Prolongation pullback identity for the Herglotz operator**:
`(j^{k+1} ρ)^*(D^ℒ_μ G) = D^{ℒ,ρ}_μ ((j^k ρ)^* G)` on open `D`. -/
theorem herglotzOp_jetProlong {m r k : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hk : r ≤ k + 1) {D : Set (Fin m → ℝ)} (hD : IsOpen D) {L : HigherOrderLagrangian m U r}
    {ρ : FieldSection m U} (hρ1 : ContDiffOn ℝ ∞ ρ.1 D) (hρ2 : ContDiffOn ℝ ∞ ρ.2 D)
    {G : JetSpace m U k → F} (hG : Differentiable ℝ G) {x : Fin m → ℝ} (hx : x ∈ D)
    (μ : Fin m) :
    herglotzOp hk L μ G (jetProlong (k + 1) ρ x) =
      herglotzSectionOp L ρ μ (fun y ↦ G (jetProlong k ρ y)) x := by
  rw [herglotzOp_apply, herglotzSectionOp_apply, totalDeriv_jetProlong hD hρ1 hρ2 hG hx μ,
    jetProj_jetProlong, jetProj_jetProlong]

private lemma jetProj_comp_apply {m a b c : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] (hab : a ≤ b) (hbc : b ≤ c) (p : JetSpace m U c) :
    jetProj hab (jetProj hbc p) = jetProj (hab.trans hbc) p := by
  have hI (I : JetMultiIndex m a) : (I.mono hab).mono hbc = I.mono (hab.trans hbc) :=
    Subtype.ext (by simp)
  rw [jetProj_apply, jetProj_apply, jetProj_apply]
  exact Prod.ext rfl (Prod.ext (by ext I; simp [hI]) (by ext ν I; simp [hI]))

private lemma totalDeriv_comp_jetProj {m l k : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hlk : l ≤ k + 1) {H : JetSpace m U l → F} {p : JetSpace m U (k + 2)}
    (hH : DifferentiableAt ℝ H (jetProj (Nat.le_succ l) (jetProj (Nat.add_le_add_right hlk 1) p)))
    (μ : Fin m) :
    totalDeriv μ (fun q : JetSpace m U (k + 1) ↦ H (jetProj hlk q)) p =
      totalDeriv μ H (jetProj (Nat.add_le_add_right hlk 1) p) := by
  let q₀ : JetSpace m U (k + 1) := jetProj (Nat.le_succ (k + 1)) p
  let p' : JetSpace m U (l + 1) := jetProj (Nat.add_le_add_right hlk 1) p
  have hpt : jetProj hlk q₀ = jetProj (Nat.le_succ l) p' := by
    simp only [q₀, p', jetProj_comp_apply]
  let proj_l : JetSpace m U (k + 1) →L[ℝ] JetSpace m U l := jetProj hlk
  have hcomp : HasFDerivAt (H ∘ proj_l) ((fderiv ℝ H (jetProj hlk q₀)).comp proj_l) q₀ :=
    (hpt ▸ hH).hasFDerivAt.comp q₀ proj_l.hasFDerivAt
  rw [totalDeriv_apply, totalDeriv_apply, show jetProj (Nat.le_succ (k + 1)) p = q₀ from rfl]
  change fderiv ℝ (H ∘ proj_l) q₀ (totalTangent μ p) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hpt]; congr 1
  have hJ (J : JetMultiIndex m l) :
      (J.mono hlk).step μ = (J.step μ).mono (Nat.add_le_add_right hlk 1) := Subtype.ext (by simp)
  change proj_l (totalTangent μ p) = totalTangent μ p'
  simp only [proj_l, p', jetProj_apply, totalTangent_apply]
  exact Prod.ext rfl (Prod.ext (by ext J; simp [hJ]) (by ext τ J; simp [hJ]))

/-- **Commutator identity for Herglotz operators** (`main.tex:877`):
`(D^ℒ_μ D^ℒ_ν - D^ℒ_ν D^ℒ_μ) G = (D_ν(∂L/∂z^μ) - D_μ(∂L/∂z^ν)) • G`. -/
theorem herglotzOp_comm_sub {m r k : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hk : r ≤ k + 1) {L : HigherOrderLagrangian m U r} (hL : ContDiff ℝ 2 L)
    {G : JetSpace m U k → F} (hG : ContDiff ℝ 2 G) (p : JetSpace m U (k + 2)) (μ ν : Fin m) :
    herglotzOp (by omega) L μ (herglotzOp hk L ν G) p -
        herglotzOp (by omega) L ν (herglotzOp hk L μ G) p =
      (totalDeriv ν (fun q ↦ partialZHO L q μ) (jetProj (by omega) p) -
        totalDeriv μ (fun q ↦ partialZHO L q ν) (jetProj (by omega) p)) •
        G (jetProj (by omega) p) := by
  have hdG : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hd_tdG (β : Fin m) : Differentiable ℝ (totalDeriv β G) := by
    rw [totalDeriv_def]
    have h1 : ContDiff ℝ 1 (fun q : JetSpace m U (k + 1) ↦
        fderiv ℝ G (jetProj (Nat.le_succ k) q)) := (hG.fderiv_right (m := 1) (by norm_num)).comp
      (jetProj (m := m) (U := U) (Nat.le_succ k)).contDiff
    have h2 : ContDiff ℝ 1 (totalTangent (m := m) (U := U) (k := k) β) := by
      rw [funext (totalTangent_eq_const_add_jetStepLinear (U := U) β)]
      exact contDiff_const.add (jetStepLinear (U := U) β).contDiff
    exact (h1.clm_apply h2).differentiable one_ne_zero
  have hd_pZ (β : Fin m) : Differentiable ℝ (fun q : JetSpace m U r ↦ partialZHO L q β) :=
    (contDiff_partialZHO_of_le one_ne_zero (by norm_num; exact hL) β).differentiable one_ne_zero
  let q₀ : JetSpace m U (k + 1) := jetProj (Nat.le_succ (k + 1)) p
  have hexpand (α β : Fin m) : herglotzOp (by omega) L α (herglotzOp hk L β G) p =
      totalDeriv α (totalDeriv β G) p -
        totalDeriv α (fun q ↦ partialZHO L q β) (jetProj (by omega) p) •
          G (jetProj (by omega) p) -
        partialZHO L (jetProj (by omega) p) β • totalDeriv α G q₀ -
        partialZHO L (jetProj (by omega) p) α • totalDeriv β G q₀ +
        (partialZHO L (jetProj (by omega) p) α * partialZHO L (jetProj (by omega) p) β) •
          G (jetProj (by omega) p) := by
    let proj_r : JetSpace m U (k + 1) →L[ℝ] JetSpace m U r := jetProj hk
    let proj_k : JetSpace m U (k + 1) →L[ℝ] JetSpace m U k := jetProj (Nat.le_succ k)
    have hsub_fd := (hd_tdG β q₀).hasFDerivAt.sub
      (((hd_pZ β _).comp q₀ proj_r.differentiableAt).hasFDerivAt.smul
        ((hdG _).comp q₀ proj_k.differentiableAt).hasFDerivAt)
    rw [herglotzOp_apply, herglotzOp_def, totalDeriv_apply,
      show jetProj (Nat.le_succ (k + 1)) p = q₀ from rfl]
    change fderiv ℝ (totalDeriv β G - ((fun q ↦ partialZHO L q β) ∘ proj_r) • (G ∘ proj_k)) q₀
      (totalTangent α p) - _ = _
    rw [hsub_fd.fderiv]; simp only [sub_apply, add_apply, smul_apply, smulRight_apply]
    have htd_fβ : fderiv ℝ ((fun q ↦ partialZHO L q β) ∘ proj_r) q₀ (totalTangent α p) =
        totalDeriv α (fun q ↦ partialZHO L q β) (jetProj (by omega) p) := by
      rw [show q₀ = jetProj (Nat.le_succ (k + 1)) p from rfl, ← totalDeriv_apply]
      exact totalDeriv_comp_jetProj hk (hd_pZ β _) α
    have htd_Gk : fderiv ℝ (G ∘ proj_k) q₀ (totalTangent α p) = totalDeriv α G q₀ := by
      rw [show q₀ = jetProj (Nat.le_succ (k + 1)) p from rfl, ← totalDeriv_apply]
      exact totalDeriv_comp_jetProj (Nat.le_succ k) (hdG _) α
    rw [htd_fβ, htd_Gk, ← totalDeriv_apply]
    simp only [Function.comp_apply, proj_r, proj_k, q₀, jetProj_comp_apply, smul_sub, smul_smul]
    abel
  rw [hexpand μ ν, hexpand ν μ, totalDeriv_comm hG p μ ν,
    mul_comm (partialZHO L (jetProj (by omega) p) ν) (partialZHO L (jetProj (by omega) p) μ),
    sub_smul]; abel

private lemma jetProj_surjective {m k l : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] (hkl : k ≤ l) :
    Function.Surjective (jetProj (m := m) (U := U) hkl) := by
  intro q
  refine ⟨(q.1, fun I ↦ if hI : ∑ τ : Fin m, I.1 τ ≤ k then q.2.1 ⟨I.1, hI⟩ else 0,
    fun ν I ↦ if hI : ∑ τ : Fin m, I.1 τ ≤ k then q.2.2 ν ⟨I.1, hI⟩ else 0), ?_⟩
  rw [jetProj_apply]; refine Prod.ext rfl (Prod.ext ?_ ?_) <;> [ext J; (ext ν J)] <;> dsimp only
  · split_ifs with hI
    · exact congrArg q.2.1 (Subtype.ext (JetMultiIndex.mono_val hkl J))
    · exact False.elim (hI (by rw [JetMultiIndex.mono_val]; exact J.2))
  · split_ifs with hI
    · exact congrArg (q.2.2 ν) (Subtype.ext (JetMultiIndex.mono_val hkl J))
    · exact False.elim (hI (by rw [JetMultiIndex.mono_val]; exact J.2))

/-- **Lemma 4.2** (`main.tex:880-882`): for a smooth `r`-th order Lagrangian `L`, the Herglotz
operators `D^ℒ_μ` commute on all `C²` scalar functions on `J^r` if and only if `L` has closed
action dependence (`HasClosedActionDependenceHO L`). -/
theorem herglotzOp_comm_iff_closedActionDependence {m r : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {L : HigherOrderLagrangian m U r}
    (hL : ContDiff ℝ ∞ L) :
    (∀ (G : JetSpace m U r → ℝ), ContDiff ℝ 2 G →
      ∀ (p : JetSpace m U (r + 2)) (μ ν : Fin m),
        herglotzOp (Nat.le_add_right r 2) L μ (herglotzOp (Nat.le_succ r) L ν G) p =
          herglotzOp (Nat.le_add_right r 2) L ν (herglotzOp (Nat.le_succ r) L μ G) p) ↔
      HasClosedActionDependenceHO L := by
  have hL2 : ContDiff ℝ 2 L := hL.of_le (by simp)
  rw [hasClosedActionDependenceHO_iff]; constructor
  · intro hcomm q μ ν
    obtain ⟨p, hp⟩ := jetProj_surjective (U := U) (Nat.le_succ (r + 1)) q
    have hsub := herglotzOp_comm_sub (Nat.le_succ r) hL2 (contDiff_const (c := (1 : ℝ))) p μ ν
    rw [hcomm (fun _ ↦ 1) contDiff_const p μ ν, sub_self, smul_eq_mul, mul_one,
      show jetProj (by omega) p = q from hp] at hsub
    exact (sub_eq_zero.mp hsub.symm).symm
  · intro hcl G hG p μ ν
    have hsub := herglotzOp_comm_sub (Nat.le_succ r) hL2 hG p μ ν
    rw [hcl (jetProj (by omega) p) ν μ, sub_self, zero_smul] at hsub; exact sub_eq_zero.mp hsub

/-- Smoothness of `jetProlong k ρ` on an open set `D`. -/
theorem contDiffOn_jetProlong {m k : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {D : Set (Fin m → ℝ)} (hD : IsOpen D)
    {ρ : FieldSection m U} (hρ1 : ContDiffOn ℝ ∞ ρ.1 D) (hρ2 : ContDiffOn ℝ ∞ ρ.2 D) :
    ContDiffOn ℝ ∞ (jetProlong k ρ) D := by
  have hρ2_τ (τ : Fin m) : ContDiffOn ℝ ∞ (fun y ↦ ρ.2 y τ) D :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) τ).contDiff.comp_contDiffOn hρ2
  rw [show jetProlong k ρ = fun y ↦ (y, fun (I : JetMultiIndex m k) ↦ multiPartial I.1 ρ.1 y,
      fun τ (I : JetMultiIndex m k) ↦ multiPartial I.1 (fun z ↦ ρ.2 z τ) y) by ext y <;> simp]
  exact contDiffOn_id.prodMk <|
    (contDiffOn_pi.mpr fun (I : JetMultiIndex m k) ↦ contDiffOn_multiPartial hρ1 hD I.1).prodMk
      (contDiffOn_pi.mpr fun τ ↦ contDiffOn_pi.mpr fun (I : JetMultiIndex m k) ↦
        contDiffOn_multiPartial (hρ2_τ τ) hD I.1)

/-- Section-level commutator identity for `herglotzSectionOp` on an open set `D`. -/
theorem herglotzSectionOp_comm_sub {m r : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (Fin m → ℝ)} (hD : IsOpen D) {L : HigherOrderLagrangian m U r}
    (hL : ContDiff ℝ ∞ L) {ρ : FieldSection m U}
    (hρ1 : ContDiffOn ℝ ∞ ρ.1 D) (hρ2 : ContDiffOn ℝ ∞ ρ.2 D)
    {G : (Fin m → ℝ) → F} (hG : ContDiffOn ℝ 2 G D) {x : Fin m → ℝ} (hx : x ∈ D)
    (μ ν : Fin m) :
    herglotzSectionOp L ρ μ (herglotzSectionOp L ρ ν G) x -
        herglotzSectionOp L ρ ν (herglotzSectionOp L ρ μ G) x =
      (dirDeriv ν (fun y ↦ partialZHO L (jetProlong r ρ y) μ) x -
        dirDeriv μ (fun y ↦ partialZHO L (jetProlong r ρ y) ν) x) • G x := by
  have hpZ_cd (β : Fin m) : ContDiffOn ℝ ∞ (fun y ↦ partialZHO L (jetProlong r ρ y) β) D :=
    (contDiff_partialZHO hL β).comp_contDiffOn (contDiffOn_jetProlong hD hρ1 hρ2)
  have hGx : DifferentiableAt ℝ G x :=
    (hG.contDiffAt (hD.mem_nhds hx)).differentiableAt (by norm_num)
  have hexpand (α β : Fin m) : herglotzSectionOp L ρ α (herglotzSectionOp L ρ β G) x =
      dirDeriv α (dirDeriv β G) x -
        dirDeriv α (fun y ↦ partialZHO L (jetProlong r ρ y) β) x • G x -
        partialZHO L (jetProlong r ρ x) β • dirDeriv α G x -
        partialZHO L (jetProlong r ρ x) α • dirDeriv β G x +
        (partialZHO L (jetProlong r ρ x) α * partialZHO L (jetProlong r ρ x) β) • G x := by
    have hd_Gβ : DifferentiableAt ℝ (dirDeriv β G) x := by
      have hdf : DifferentiableAt ℝ (fderiv ℝ G) x := ((hG.contDiffAt (hD.mem_nhds hx)).fderiv_right
        (m := 1) (by norm_num)).differentiableAt one_ne_zero
      rw [show dirDeriv β G = ⇑(ContinuousLinearMap.apply ℝ F (Pi.single β 1)) ∘ fderiv ℝ G by
        ext y; rw [dirDeriv_apply, Function.comp_apply, apply_apply]]
      exact (ContinuousLinearMap.differentiableAt _).comp x hdf
    let fβ : (Fin m → ℝ) → ℝ := fun y ↦ partialZHO L (jetProlong r ρ y) β
    have hd_pZ : DifferentiableAt ℝ fβ x :=
      ((hpZ_cd β).contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp)
    have hfd := hd_Gβ.hasFDerivAt.sub (hd_pZ.hasFDerivAt.smul hGx.hasFDerivAt)
    rw [herglotzSectionOp_apply, herglotzSectionOp_apply,
      show herglotzSectionOp L ρ β G = dirDeriv β G - fβ • G by
        ext y; rw [herglotzSectionOp_apply]; rfl, dirDeriv_apply, hfd.fderiv]
    simp only [sub_apply, add_apply, smul_apply, smulRight_apply, ← dirDeriv_apply, fβ, smul_sub,
      smul_smul]; abel
  rw [hexpand μ ν, hexpand ν μ, dirDeriv_comm hD hG hx μ ν,
    mul_comm (partialZHO L (jetProlong r ρ x) ν) (partialZHO L (jetProlong r ρ x) μ), sub_smul]
  abel

/-- Section-level analogue of Lemma 4.2: on open `D`, the pullback Herglotz operators
`herglotzSectionOp L ρ μ` commute on all `C²` scalar functions on `D` if and only if
`HasClosedActionDependenceAlongHO D L ρ`. -/
theorem herglotzSectionOp_comm_iff {m r : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {D : Set (Fin m → ℝ)} (hD : IsOpen D)
    {L : HigherOrderLagrangian m U r} (hL : ContDiff ℝ ∞ L) {ρ : FieldSection m U}
    (hρ1 : ContDiffOn ℝ ∞ ρ.1 D) (hρ2 : ContDiffOn ℝ ∞ ρ.2 D) :
    (∀ (G : (Fin m → ℝ) → ℝ), ContDiffOn ℝ 2 G D →
      ∀ x ∈ D, ∀ μ ν : Fin m,
        herglotzSectionOp L ρ μ (herglotzSectionOp L ρ ν G) x =
          herglotzSectionOp L ρ ν (herglotzSectionOp L ρ μ G) x) ↔
      HasClosedActionDependenceAlongHO D L ρ := by
  rw [hasClosedActionDependenceAlongHO_iff]; constructor
  · intro hcomm x hx μ ν
    have hsub := herglotzSectionOp_comm_sub hD hL hρ1 hρ2 (contDiffOn_const (c := (1 : ℝ))) hx μ ν
    rw [hcomm (fun _ ↦ 1) contDiffOn_const x hx μ ν, sub_self, smul_eq_mul, mul_one] at hsub
    exact sub_eq_zero.mp hsub.symm
  · intro hcl G hG x hx μ ν
    have hsub := herglotzSectionOp_comm_sub hD hL hρ1 hρ2 hG hx μ ν
    rw [hcl x hx μ ν, sub_self, zero_smul] at hsub; exact sub_eq_zero.mp hsub

/-- Smoothness preservation of list-iterated Herglotz operators `herglotzOpList`. -/
theorem contDiff_herglotzOpList {m r : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : HigherOrderLagrangian m U r} (hL : ContDiff ℝ ∞ L)
    (idxs : List (Fin m)) {k : ℕ} (hk : r ≤ k + 1)
    {G : JetSpace m U k → F} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (herglotzOpList L idxs hk G) := by
  induction idxs with
  | nil =>
    rw [funext fun p ↦ herglotzOpList_nil L hk G p]
    exact hG.comp (jetProj (m := m) (U := U) (by omega)).contDiff
  | cons μ rest ih =>
    rw [funext fun p ↦ herglotzOpList_cons L μ rest hk G p]
    exact (contDiff_herglotzOp (by omega) hL μ ih).comp
      (jetProj (m := m) (U := U) (by simp)).contDiff

private lemma herglotzSectionOp_congr_nhds {m r : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : HigherOrderLagrangian m U r} {ρ : FieldSection m U}
    {f₁ f₂ : (Fin m → ℝ) → F} {x : Fin m → ℝ} (h : f₁ =ᶠ[𝓝 x] f₂) (μ : Fin m) :
    herglotzSectionOp L ρ μ f₁ x = herglotzSectionOp L ρ μ f₂ x := by
  rw [herglotzSectionOp_apply, herglotzSectionOp_apply, dirDeriv_congr_nhds h μ, h.eq_of_nhds]

/-- **Pullback identity for list-iterated Herglotz operators**: along a smooth section `ρ` on open
`D`, `herglotzOpList` evaluated on `j^{k + |idxs|} ρ` equals `idxs.foldr (herglotzSectionOp L ρ)`
evaluated on `(j^k ρ)^* G`. -/
theorem herglotzOpList_jetProlong {m r : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (Fin m → ℝ)} (hD : IsOpen D) {L : HigherOrderLagrangian m U r}
    (hL : ContDiff ℝ ∞ L) {ρ : FieldSection m U}
    (hρ1 : ContDiffOn ℝ ∞ ρ.1 D) (hρ2 : ContDiffOn ℝ ∞ ρ.2 D)
    (idxs : List (Fin m)) {k : ℕ} (hk : r ≤ k + 1)
    {G : JetSpace m U k → F} (hG : ContDiff ℝ ∞ G) {x : Fin m → ℝ} (hx : x ∈ D) :
    herglotzOpList L idxs hk G (jetProlong (k + idxs.length) ρ x) =
      idxs.foldr (herglotzSectionOp L ρ) (fun y ↦ G (jetProlong k ρ y)) x := by
  revert x; induction idxs with
  | nil => intro x _; rw [herglotzOpList_nil, jetProj_jetProlong, List.foldr_nil]
  | cons μ rest ih =>
    intro x hx
    rw [herglotzOpList_cons, jetProj_jetProlong, herglotzOp_jetProlong (by omega) hD hρ1 hρ2
      ((contDiff_herglotzOpList hL rest hk hG).differentiable (by simp)) hx μ, List.foldr_cons]
    have hev : (fun y ↦ herglotzOpList L rest hk G (jetProlong (k + rest.length) ρ y)) =ᶠ[𝓝 x]
        rest.foldr (herglotzSectionOp L ρ) (fun y ↦ G (jetProlong k ρ y)) := by
      filter_upwards [hD.mem_nhds hx] with y hy; exact ih hy
    exact herglotzSectionOp_congr_nhds hev μ

/-- **Multi-index prolongation identity for `iteratedHerglotzOp`** (`main.tex:886, 929`): along a
smooth section `ρ` on open `D`, `iteratedHerglotzOp L I G` evaluated at `j^{2r} ρ(x)` equals
`iteratedOp (herglotzSectionOp L ρ) I.1 ((j^r ρ)^* G)(x)`. -/
theorem iteratedHerglotzOp_jetProlong {m r : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (Fin m → ℝ)} (hD : IsOpen D) {L : HigherOrderLagrangian m U r}
    (hL : ContDiff ℝ ∞ L) {ρ : FieldSection m U}
    (hρ1 : ContDiffOn ℝ ∞ ρ.1 D) (hρ2 : ContDiffOn ℝ ∞ ρ.2 D)
    (I : JetMultiIndex m r) {G : JetSpace m U r → F} (hG : ContDiff ℝ ∞ G)
    {x : Fin m → ℝ} (hx : x ∈ D) :
    iteratedHerglotzOp L I G (jetMultiIndex_len_le I) (jetProlong (2 * r) ρ x) =
      iteratedOp (herglotzSectionOp L ρ) I.1 (fun y ↦ G (jetProlong r ρ y)) x := by
  rw [iteratedHerglotzOp_apply, jetProj_jetProlong,
    herglotzOpList_jetProlong hD hL hρ1 hρ2 (multiIndexToList I.1) (Nat.le_succ r) hG hx,
    ← dirIndexList_eq_multiIndexToList, iteratedOp_eq_foldr]

/-! ### 3. Multiplier Conjugation Identity -/

/-- **Multiplier conjugation identity** (`main.tex:987`, single step): whenever
`(1 - λ(x)) (∂L / ∂z^μ)(j^r ρ(x)) - ∂_μ λ(x) = 0`, differentiating `(1 - λ) • G` in direction `μ`
equals `(1 - λ(x)) • D^{ℒ,ρ}_μ G(x)`. -/
theorem dirDeriv_one_sub_lam_smul_at {m r : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : HigherOrderLagrangian m U r} {ρ : FieldSection m U}
    {lam : (Fin m → ℝ) → ℝ} {G : (Fin m → ℝ) → F} {x : Fin m → ℝ} {μ : Fin m}
    (hlam : DifferentiableAt ℝ lam x) (hG : DifferentiableAt ℝ G x)
    (hz : (1 - lam x) * partialZHO L (jetProlong r ρ x) μ - dirDeriv μ lam x = 0) :
    dirDeriv μ (fun y ↦ (1 - lam y) • G y) x = (1 - lam x) • herglotzSectionOp L ρ μ G x := by
  have hfd := (hlam.hasFDerivAt.const_sub (1 : ℝ)).smul hG.hasFDerivAt
  have hz' : dirDeriv μ lam x = (1 - lam x) * partialZHO L (jetProlong r ρ x) μ :=
    (sub_eq_zero.mp hz).symm
  change dirDeriv μ ((fun y ↦ 1 - lam y) • G) x = _
  rw [dirDeriv_apply, hfd.fderiv]
  simp only [add_apply, smul_apply, smulRight_apply, neg_apply, ← dirDeriv_apply,
    herglotzSectionOp_apply, hz', neg_smul, smul_sub, smul_smul]; abel

/-- Global-differentiability wrapper for `dirDeriv_one_sub_lam_smul_at` (`main.tex:987`). -/
theorem dirDeriv_one_sub_lam_smul {m r : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (Fin m → ℝ)} (hD : IsOpen D) {L : HigherOrderLagrangian m U r}
    {ρ : FieldSection m U} {lam : (Fin m → ℝ) → ℝ} (hlam : ContDiffOn ℝ 1 lam D)
    {G : (Fin m → ℝ) → F} (hG : Differentiable ℝ G) {x : Fin m → ℝ} (hx : x ∈ D)
    {μ : Fin m} (hz : (1 - lam x) * partialZHO L (jetProlong r ρ x) μ - dirDeriv μ lam x = 0) :
    dirDeriv μ (fun y ↦ (1 - lam y) • G y) x = (1 - lam x) • herglotzSectionOp L ρ μ G x :=
  dirDeriv_one_sub_lam_smul_at
    ((hlam.contDiffAt (hD.mem_nhds hx)).differentiableAt one_ne_zero) (hG x) hz

private lemma contDiffOn_herglotzSectionOp {m r : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (Fin m → ℝ)} (hD : IsOpen D) {L : HigherOrderLagrangian m U r}
    (hL : ContDiff ℝ ∞ L) {ρ : FieldSection m U}
    (hρ1 : ContDiffOn ℝ ∞ ρ.1 D) (hρ2 : ContDiffOn ℝ ∞ ρ.2 D)
    (μ : Fin m) {H : (Fin m → ℝ) → F} (hH : ContDiffOn ℝ ∞ H D) :
    ContDiffOn ℝ ∞ (herglotzSectionOp L ρ μ H) D := by
  have hpZ : ContDiffOn ℝ ∞ (fun y ↦ partialZHO L (jetProlong r ρ y) μ) D :=
    (contDiff_partialZHO hL μ).comp_contDiffOn (contDiffOn_jetProlong hD hρ1 hρ2)
  rw [funext fun y ↦ herglotzSectionOp_apply L ρ μ H y]
  exact (contDiffOn_dirDeriv_of_isOpen hH hD μ).sub (hpZ.smul hH)

/-- **Iterated multiplier conjugation identity** (`main.tex:987-989`): under the multiplier
`z`-PDE `(1 - λ) (∂L / ∂z^μ) - ∂_μ λ = 0` on open `D`, every multi-index partial derivative
satisfies `∂^I ((1 - λ) • G)(x) = (1 - λ(x)) • (∏_μ (D^{ℒ,ρ}_μ)^{I_μ} G)(x)`. -/
theorem multiPartial_one_sub_lam_smul {m r : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (Fin m → ℝ)} (hD : IsOpen D) {L : HigherOrderLagrangian m U r}
    (hL : ContDiff ℝ ∞ L) {ρ : FieldSection m U}
    (hρ1 : ContDiffOn ℝ ∞ ρ.1 D) (hρ2 : ContDiffOn ℝ ∞ ρ.2 D)
    {lam : (Fin m → ℝ) → ℝ} (hlam : ContDiffOn ℝ ∞ lam D)
    (hz : ∀ y ∈ D, ∀ μ : Fin m,
      (1 - lam y) * partialZHO L (jetProlong r ρ y) μ - dirDeriv μ lam y = 0)
    {G : (Fin m → ℝ) → F} (hG : ContDiffOn ℝ ∞ G D) (I : Fin m → ℕ) {x : Fin m → ℝ}
    (hx : x ∈ D) :
    multiPartial I (fun y ↦ (1 - lam y) • G y) x =
      (1 - lam x) • iteratedOp (herglotzSectionOp L ρ) I G x := by
  suffices hlist : ∀ l : List (Fin m),
      ContDiffOn ℝ ∞ (l.foldr (herglotzSectionOp L ρ) G) D ∧
        ∀ y ∈ D, l.foldr dirDeriv (fun z ↦ (1 - lam z) • G z) y =
          (1 - lam y) • l.foldr (herglotzSectionOp L ρ) G y by
    rw [multiPartial_def, iteratedOp_eq_foldr, iteratedOp_eq_foldr]
    exact (hlist (dirIndexList I)).2 x hx
  intro l; induction l with
  | nil => exact ⟨hG, fun _ _ ↦ rfl⟩
  | cons μ rest ih =>
    rcases ih with ⟨hH_cd, hH_eq⟩
    refine ⟨contDiffOn_herglotzSectionOp hD hL hρ1 hρ2 μ hH_cd, fun y hy ↦ ?_⟩
    have hev : rest.foldr dirDeriv (fun z ↦ (1 - lam z) • G z) =ᶠ[𝓝 y]
        fun z ↦ (1 - lam z) • rest.foldr (herglotzSectionOp L ρ) G z := by
      filter_upwards [hD.mem_nhds hy] with z hzD; exact hH_eq z hzD
    rw [List.foldr_cons, List.foldr_cons, dirDeriv_congr_nhds hev μ]
    exact dirDeriv_one_sub_lam_smul_at
      ((hlam.contDiffAt (hD.mem_nhds hy)).differentiableAt (by simp))
      ((hH_cd.contDiffAt (hD.mem_nhds hy)).differentiableAt (by simp)) (hz y hy μ)

end Papers.arxiv_2211_17058
