/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toru Kan, Rolando Magnanini, Michiaki
   Onodera, "The interior Backus problem: Local resolution in Hölder spaces", arXiv:2212.00413,
   https://arxiv.org/abs/2212.00413, DOI: https://doi.org/10.1016/j.jde.2023.10.050. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00413.MultiIndex
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Multi-Index Derivative Symmetry, Inductive Calculus, and Jet Reconstruction

This module proves full permutation symmetry of `iteratedFDeriv` and `iteratedFDerivWithin` on
closed balls (`iteratedFDeriv_perm`, `iteratedFDerivWithin_closedBall_perm`), inductive
differentiation via `multiDeriv` (`multiDeriv_add_single`,
`multiDerivWithin_closedBall_add_single`), linearity, continuous jet reconstruction
(`multiIndexReconstruct`), and the Euclidean Laplacian trace identity
(`laplacian_eq_sum_multiDeriv`).

## Main declarations

* `Papers.arxiv_2212_00413.iteratedFDeriv_perm`,
  `Papers.arxiv_2212_00413.iteratedFDerivWithin_closedBall_perm`.
* `Papers.arxiv_2212_00413.multiDeriv_add_single`,
  `Papers.arxiv_2212_00413.multiDerivWithin_closedBall_add_single`,
  `Papers.arxiv_2212_00413.multiDeriv_single`.
* `Papers.arxiv_2212_00413.multiIndexReconstruct`,
  `Papers.arxiv_2212_00413.iteratedFDeriv_eq_multiIndexReconstruct`,
  `Papers.arxiv_2212_00413.iteratedFDerivWithin_closedBall_eq_multiIndexReconstruct`,
  `Papers.arxiv_2212_00413.norm_iteratedFDerivWithin_closedBall_le`.
* `Papers.arxiv_2212_00413.laplacian_eq_sum_multiDeriv`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00413`) Sections 1–4
multi-index calculus ($D^\gamma u$) and Laplacian coordinate decomposition on $\overline{B}$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_00413

open Filter Metric Set Topology
open scoped ContDiff Laplacian

variable {N : ℕ}

/-- **Permutation symmetry of `iteratedFDeriv` at a `C^m` point.** -/
theorem iteratedFDeriv_perm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ {m : ℕ} {f : E → F} {x : E}, ContDiffAt ℝ m f x →
      ∀ (σ : Equiv.Perm (Fin m)) (v : Fin m → E),
        iteratedFDeriv ℝ m f x (v ∘ σ) = iteratedFDeriv ℝ m f x v
  | 0, _, _, _, σ, v => by
    have hv : v ∘ σ = v := funext fun i ↦ Fin.elim0 i
    rw [hv]
  | 1, _, _, _, σ, v => by
    rw [Subsingleton.elim σ 1, Equiv.Perm.coe_one, Function.comp_id]
  | m + 2, f, x, hf, σ, v => by
    have hfix : ∀ (ρ : Equiv.Perm (Fin (m + 2))), ρ 0 = 0 → ∀ w : Fin (m + 2) → E,
        iteratedFDeriv ℝ (m + 2) f x (w ∘ ρ) = iteratedFDeriv ℝ (m + 2) f x w := by
      intro ρ hρ0 w
      have hρ_succ : ∀ i : Fin (m + 1), ρ i.succ ≠ 0 := fun i h ↦
        Fin.succ_ne_zero i (ρ.injective (h.trans hρ0.symm))
      have hρ_inv_succ : ∀ i : Fin (m + 1), ρ.symm i.succ ≠ 0 := fun i h ↦ by
        have := congrArg ρ h
        rw [ρ.apply_symm_apply, hρ0] at this
        exact Fin.succ_ne_zero i this
      let ρ' : Equiv.Perm (Fin (m + 1)) :=
        { toFun := fun i ↦ (ρ i.succ).pred (hρ_succ i)
          invFun := fun i ↦ (ρ.symm i.succ).pred (hρ_inv_succ i)
          left_inv := fun i ↦ by ext; simp
          right_inv := fun i ↦ by ext; simp }
      have htail : Fin.tail (w ∘ ρ) = (Fin.tail w) ∘ ρ' := by
        ext i; simp [Fin.tail, ρ', Function.comp_apply]
      have hcm : (m + 1 : ℕ∞ω) ≤ (m + 2 : ℕ) := by exact_mod_cast Nat.le_succ (m + 1)
      have hev : (fun y ↦ iteratedFDeriv ℝ (m + 1) f y (Fin.tail (w ∘ ρ))) =ᶠ[𝓝 x]
          (fun y ↦ iteratedFDeriv ℝ (m + 1) f y (Fin.tail w)) := by
        filter_upwards [(hf.of_le hcm).eventually (by simp)] with y hy
        rw [htail]
        exact iteratedFDeriv_perm hy ρ' (Fin.tail w)
      have hdiff_iter : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + 1) f) x :=
        (hf.iteratedFDeriv_right (i := m + 1) (m := 1)
          (by exact_mod_cast Nat.le_of_eq (add_comm 1 (m + 1)))).differentiableAt one_ne_zero
      have hev_eval : ∀ u_t : Fin (m + 1) → E,
          fderiv ℝ (iteratedFDeriv ℝ (m + 1) f) x (w 0) u_t =
            fderiv ℝ (fun y ↦ iteratedFDeriv ℝ (m + 1) f y u_t) x (w 0) := by
        intro u_t
        let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) ↦ E) F u_t
        have hcomp := (ev.hasFDerivAt.comp x hdiff_iter.hasFDerivAt).fderiv
        exact (congrArg (fun L : E →L[ℝ] F ↦ L (w 0)) hcomp).symm
      rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left, Function.comp_apply,
        hρ0, hev_eval, hev_eval, hev.fderiv_eq]
    have hswap01 : ∀ w : Fin (m + 2) → E,
        iteratedFDeriv ℝ (m + 2) f x (w ∘ Equiv.swap (0 : Fin (m + 2)) 1) =
          iteratedFDeriv ℝ (m + 2) f x w := by
      intro w
      let u_tail : Fin m → E := Fin.tail (Fin.tail w)
      let g : E → F := fun y ↦ iteratedFDeriv ℝ m f y u_tail
      have htail2 : Fin.tail (Fin.tail (w ∘ Equiv.swap (0 : Fin (m + 2)) 1)) = u_tail := by
        ext i
        have h0 : i.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
        have h1 : i.succ.succ ≠ (1 : Fin (m + 2)) := fun h ↦ by
          have := congrArg Fin.val h
          rw [Fin.val_one] at this
          simp at this
        change w ((Equiv.swap (0 : Fin (m + 2)) 1) i.succ.succ) = w i.succ.succ
        rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
      have hg_cd : ContDiffAt ℝ 2 g x :=
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) F u_tail).contDiff.contDiffAt.comp
          x (hf.iteratedFDeriv_right (i := m) (m := 2)
            (by exact_mod_cast Nat.le_of_eq (add_comm 2 m))))
      have hg_diff : DifferentiableAt ℝ (fderiv ℝ g) x :=
        (hg_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
      have hdiff_iter : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + 1) f) x :=
        (hf.iteratedFDeriv_right (i := m + 1) (m := 1)
          (by exact_mod_cast Nat.le_of_eq (add_comm 1 (m + 1)))).differentiableAt one_ne_zero
      have hev_eval : ∀ u_t : Fin (m + 1) → E, ∀ z : E,
          fderiv ℝ (iteratedFDeriv ℝ (m + 1) f) x z u_t =
            fderiv ℝ (fun y ↦ iteratedFDeriv ℝ (m + 1) f y u_t) x z := by
        intro u_t z
        let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) ↦ E) F u_t
        have hcomp := (ev.hasFDerivAt.comp x hdiff_iter.hasFDerivAt).fderiv
        exact (congrArg (fun L : E →L[ℝ] F ↦ L z) hcomp).symm
      have hderiv_id : ∀ t : Fin (m + 2) → E, Fin.tail (Fin.tail t) = u_tail →
          (fun y ↦ iteratedFDeriv ℝ (m + 1) f y (Fin.tail t)) =ᶠ[𝓝 x]
            (fun y ↦ fderiv ℝ g y (t 1)) := by
        intro t ht
        filter_upwards [hf.eventually (fun h ↦ absurd (WithTop.coe_inj.mp h)
          (ENat.natCast_ne_top (m + 2)))] with y hy
        rw [iteratedFDeriv_succ_apply_left]
        have hdiff_m : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) y :=
          (hy.iteratedFDeriv_right (i := m) (m := 1)
            (by exact_mod_cast (by omega : 1 + m ≤ m + 2))).differentiableAt one_ne_zero
        let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) F u_tail
        have hev_m : fderiv ℝ (iteratedFDeriv ℝ m f) y (t 1) u_tail = fderiv ℝ g y (t 1) := by
          have hcomp := (ev.hasFDerivAt.comp y hdiff_m.hasFDerivAt).fderiv
          have hcg : (⇑ev ∘ iteratedFDeriv ℝ m f) = g := rfl
          rw [hcg] at hcomp
          exact (congrArg (fun L : E →L[ℝ] F ↦ L (t 1)) hcomp).symm
        change (fderiv ℝ (iteratedFDeriv ℝ m f) y (t 1)) (Fin.tail (Fin.tail t)) =
          fderiv ℝ g y (t 1)
        rw [ht, hev_m]
      have hsymm : fderiv ℝ (fderiv ℝ g) x (w 1) (w 0) = fderiv ℝ (fderiv ℝ g) x (w 0) (w 1) :=
        (hg_cd.isSymmSndFDerivAt (by simp)) (w 1) (w 0)
      rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left,
        hev_eval, hev_eval, (hderiv_id _ htail2).fderiv_eq, (hderiv_id w rfl).fderiv_eq,
        fderiv_clm_apply hg_diff (differentiableAt_const _),
        fderiv_clm_apply hg_diff (differentiableAt_const _)]
      simp only [add_apply, ContinuousLinearMap.comp_apply, fderiv_const_apply,
        ContinuousLinearMap.flip_apply, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right, zero_apply, map_zero, zero_add]
      exact hsymm
    rcases eq_or_ne (σ 0) 0 with h0 | hk
    · exact hfix σ h0 v
    · let τ₀ : Equiv.Perm (Fin (m + 2)) := Equiv.swap (0 : Fin (m + 2)) 1
      let ρ₁ : Equiv.Perm (Fin (m + 2)) := Equiv.swap (1 : Fin (m + 2)) (σ 0)
      let ρ₂ : Equiv.Perm (Fin (m + 2)) := τ₀ * ρ₁ * σ
      have hρ₁0 : ρ₁ 0 = 0 :=
        Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one hk.symm
      have hρ₂0 : ρ₂ 0 = 0 := by
        simp only [ρ₂, τ₀, ρ₁, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      have hfac : v ∘ σ = ((v ∘ ρ₁) ∘ τ₀) ∘ ρ₂ := by
        ext i; simp [ρ₂, τ₀, ρ₁]
      rw [hfac, hfix ρ₂ hρ₂0, hswap01, hfix ρ₁ hρ₁0]

/-- Permutation symmetry of `iteratedFDerivWithin` on any positive-radius closed ball. -/
theorem iteratedFDerivWithin_closedBall_perm {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {f : E → F}
    {x₀ : E} {R : ℝ} (hR : 0 < R) (hf : ContDiffOn ℝ m f (Metric.closedBall x₀ R))
    {x : E} (hx : x ∈ Metric.closedBall x₀ R) (σ : Equiv.Perm (Fin m)) (v : Fin m → E) :
    iteratedFDerivWithin ℝ m f (Metric.closedBall x₀ R) x (v ∘ σ) =
      iteratedFDerivWithin ℝ m f (Metric.closedBall x₀ R) x v := by
  have hc : ContinuousOn (iteratedFDerivWithin ℝ m f (Metric.closedBall x₀ R))
      (Metric.closedBall x₀ R) :=
    hf.continuousOn_iteratedFDerivWithin le_rfl (uniqueDiffOn_closedBall hR)
  have hc1 : ContinuousOn
      (fun y ↦ iteratedFDerivWithin ℝ m f (Metric.closedBall x₀ R) y (v ∘ σ))
      (Metric.closedBall x₀ R) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) F (v ∘ σ)).continuous.comp_continuousOn
      hc
  have hc2 : ContinuousOn
      (fun y ↦ iteratedFDerivWithin ℝ m f (Metric.closedBall x₀ R) y v)
      (Metric.closedBall x₀ R) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) F v).continuous.comp_continuousOn hc
  have heq : Set.EqOn
      (fun y ↦ iteratedFDerivWithin ℝ m f (Metric.closedBall x₀ R) y (v ∘ σ))
      (fun y ↦ iteratedFDerivWithin ℝ m f (Metric.closedBall x₀ R) y v)
      (Metric.ball x₀ R) := fun y hy ↦ by
    dsimp only
    rw [iteratedFDerivWithin_closedBall_of_mem_ball hy]
    exact iteratedFDeriv_perm
      ((hf.mono ball_subset_closedBall).contDiffAt (isOpen_ball.mem_nhds hy)) σ v
  exact eqOn_closedBall_of_ball hR hc1 hc2 heq hx

private lemma exists_perm_ofFn_of_list_perm {α : Type*} :
    ∀ {m : ℕ} {v w : Fin m → α}, List.Perm (List.ofFn v) (List.ofFn w) →
      ∃ σ : Equiv.Perm (Fin m), v = w ∘ σ
  | 0, v, w, _ => ⟨1, funext fun i ↦ Fin.elim0 i⟩
  | m + 1, v, w, hperm => by
    have hmem : v 0 ∈ List.ofFn w :=
      hperm.subset (List.mem_ofFn.mpr ⟨0, rfl⟩)
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hmem
    let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j
    have hwτ0 : (w ∘ τ) 0 = v 0 := by simp [τ, hj]
    have hperm' : List.Perm (v 0 :: List.ofFn (Fin.tail v))
        (v 0 :: List.ofFn (Fin.tail (w ∘ τ))) := by
      have hv1 : List.ofFn v = v 0 :: List.ofFn (Fin.tail v) := List.ofFn_succ
      have hw1 : List.ofFn (w ∘ τ) = v 0 :: List.ofFn (Fin.tail (w ∘ τ)) := by
        rw [← hwτ0]; exact List.ofFn_succ
      rw [← hv1, ← hw1]
      exact hperm.trans (Equiv.Perm.ofFn_comp_perm τ w).symm
    obtain ⟨σ', hσ'⟩ := exists_perm_ofFn_of_list_perm ((List.perm_cons (v 0)).mp hperm')
    let σ : Equiv.Perm (Fin (m + 1)) :=
      { toFun := Fin.cases 0 (fun i ↦ (σ' i).succ)
        invFun := Fin.cases 0 (fun i ↦ (σ'.symm i).succ)
        left_inv := fun i ↦ Fin.cases (by simp) (fun k ↦ by simp) i
        right_inv := fun i ↦ Fin.cases (by simp) (fun k ↦ by simp) i }
    refine ⟨τ * σ, ?_⟩
    ext i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp [σ, τ, hj]
    · have := congrFun hσ' k
      simpa [σ, Fin.tail] using this

private theorem iteratedFDeriv_perm_of_list_perm {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {f : E → F} {x : E}
    (hf : ContDiffAt ℝ m f x) {v w : Fin m → E} (hp : List.Perm (List.ofFn v) (List.ofFn w)) :
    iteratedFDeriv ℝ m f x v = iteratedFDeriv ℝ m f x w := by
  obtain ⟨σ, rfl⟩ := exists_perm_ofFn_of_list_perm hp
  exact iteratedFDeriv_perm hf σ w

private theorem iteratedFDerivWithin_closedBall_perm_of_list_perm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    {f : E → F} {x₀ : E} {R : ℝ} (hR : 0 < R) (hf : ContDiffOn ℝ m f (Metric.closedBall x₀ R))
    {x : E} (hx : x ∈ Metric.closedBall x₀ R) {v w : Fin m → E}
    (hp : List.Perm (List.ofFn v) (List.ofFn w)) :
    iteratedFDerivWithin ℝ m f (Metric.closedBall x₀ R) x v =
      iteratedFDerivWithin ℝ m f (Metric.closedBall x₀ R) x w := by
  obtain ⟨σ, rfl⟩ := exists_perm_ofFn_of_list_perm hp
  exact iteratedFDerivWithin_closedBall_perm hR hf hx σ w

private lemma iteratedFDeriv_cast {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n₁ n₂ : ℕ} (h : n₁ = n₂) (u : E → F) (x : E)
    (v : Fin n₂ → E) :
    iteratedFDeriv ℝ n₁ u x (v ∘ Fin.cast h) = iteratedFDeriv ℝ n₂ u x v := by
  subst h; rfl

private lemma iteratedFDerivWithin_cast {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n₁ n₂ : ℕ} (h : n₁ = n₂) (u : E → F) (s : Set E)
    (x : E) (v : Fin n₂ → E) :
    iteratedFDerivWithin ℝ n₁ u s x (v ∘ Fin.cast h) =
      iteratedFDerivWithin ℝ n₂ u s x v := by
  subst h; rfl

private lemma list_ofFn_multiIndexTuple (γ : Fin N → ℕ) :
    List.ofFn (multiIndexTuple γ) =
      (List.ofFn (multiIndexCoord γ)).map (fun j : Fin N ↦ EuclideanSpace.single j (1 : ℝ)) := by
  rw [List.map_ofFn]
  congr 1; funext r; exact multiIndexTuple_apply γ r

private lemma list_perm_multiIndexTuple_add_single (γ : Fin N → ℕ) (i : Fin N)
    (hord : multiOrder (γ + Pi.single i 1) = multiOrder γ + 1) :
    List.Perm (List.ofFn (multiIndexTuple (γ + Pi.single i 1)))
      (List.ofFn ((Fin.cons (EuclideanSpace.single i (1 : ℝ)) (multiIndexTuple γ)) ∘
        Fin.cast hord)) := by
  have hcoord : List.Perm (List.ofFn (multiIndexCoord (γ + Pi.single i 1)))
      (i :: List.ofFn (multiIndexCoord γ)) := by
    rw [List.perm_iff_count]
    intro j
    rw [list_ofFn_multiIndexCoord_count, List.count_cons, list_ofFn_multiIndexCoord_count,
      Pi.add_apply, Pi.single_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Ne.symm hji]
  have hmap := hcoord.map (fun j : Fin N ↦ EuclideanSpace.single j (1 : ℝ))
  rw [← list_ofFn_multiIndexTuple, List.map_cons, ← list_ofFn_multiIndexTuple] at hmap
  have hR : List.ofFn ((Fin.cons (EuclideanSpace.single i (1 : ℝ)) (multiIndexTuple γ)) ∘
        Fin.cast hord) =
      EuclideanSpace.single i (1 : ℝ) :: List.ofFn (multiIndexTuple γ) := by
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_cons, List.length_ofFn, hord])
      fun r hr _ ↦ ?_
    rcases r with _ | r'
    · rw [List.getElem_ofFn, List.getElem_cons_zero]; rfl
    · rw [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_ofFn]; rfl
  rw [hR]
  exact hmap

/-- Inductive differentiation of `multiDeriv`: `multiDeriv (γ + Pi.single i 1) u x` equals the
directional derivative of `multiDeriv γ u` along `EuclideanSpace.single i 1`. -/
theorem multiDeriv_add_single (γ : Fin N → ℕ) (i : Fin N)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffAt ℝ (multiOrder γ + 1) u x) :
    multiDeriv (γ + Pi.single i 1) u x =
      fderiv ℝ (multiDeriv γ u) x (EuclideanSpace.single i 1) := by
  have hord : multiOrder (γ + Pi.single i 1) = multiOrder γ + 1 := by
    rw [multiOrder_add, multiOrder_single]
  rw [multiDeriv_def]
  let w : Fin (multiOrder γ + 1) → EuclideanSpace ℝ (Fin N) :=
    Fin.cons (EuclideanSpace.single i 1) (multiIndexTuple γ)
  have hperm := list_perm_multiIndexTuple_add_single γ i hord
  rw [iteratedFDeriv_perm_of_list_perm (by rw [hord]; exact hu) hperm,
    iteratedFDeriv_cast hord u x w, iteratedFDeriv_succ_apply_left]
  simp only [w, Fin.cons_zero, Fin.tail_cons]
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ (multiOrder γ) u) x :=
    (hu.iteratedFDeriv_right (i := multiOrder γ) (m := 1)
      (by exact_mod_cast le_of_eq (add_comm 1 (multiOrder γ)))).differentiableAt one_ne_zero
  let ev := ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin (multiOrder γ) ↦ EuclideanSpace ℝ (Fin N)) ℝ (multiIndexTuple γ)
  have hcomp := (ev.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  have hcg : (⇑ev ∘ iteratedFDeriv ℝ (multiOrder γ) u) = multiDeriv γ u := by
    funext z; exact (multiDeriv_def γ u z).symm
  rw [hcg] at hcomp
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single i 1)) hcomp).symm

/-- Inductive differentiation of `multiDerivWithin` on `closedBall x₀ R` (`0 < R`). -/
theorem multiDerivWithin_closedBall_add_single (γ : Fin N → ℕ) (i : Fin N)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ x : EuclideanSpace ℝ (Fin N)} {R : ℝ} (hR : 0 < R)
    (hu : ContDiffOn ℝ (multiOrder γ + 1) u (Metric.closedBall x₀ R))
    (hx : x ∈ Metric.closedBall x₀ R) :
    multiDerivWithin (γ + Pi.single i 1) u (Metric.closedBall x₀ R) x =
      fderivWithin ℝ (multiDerivWithin γ u (Metric.closedBall x₀ R))
        (Metric.closedBall x₀ R) x (EuclideanSpace.single i 1) := by
  have hord : multiOrder (γ + Pi.single i 1) = multiOrder γ + 1 := by
    rw [multiOrder_add, multiOrder_single]
  rw [multiDerivWithin_def]
  set S := Metric.closedBall x₀ R
  let w : Fin (multiOrder γ + 1) → EuclideanSpace ℝ (Fin N) :=
    Fin.cons (EuclideanSpace.single i 1) (multiIndexTuple γ)
  have hperm := list_perm_multiIndexTuple_add_single γ i hord
  rw [iteratedFDerivWithin_closedBall_perm_of_list_perm hR (by rw [hord]; exact hu) hx hperm,
    iteratedFDerivWithin_cast hord u S x w, iteratedFDerivWithin_succ_apply_left w]
  simp only [w, Fin.cons_zero, Fin.tail_cons]
  have hdiff : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ (multiOrder γ) u S) S x :=
    hu.differentiableOn_iteratedFDerivWithin (m := multiOrder γ)
      (by exact_mod_cast Nat.lt_succ_self (multiOrder γ)) (uniqueDiffOn_closedBall hR) x hx
  let ev := ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin (multiOrder γ) ↦ EuclideanSpace ℝ (Fin N)) ℝ (multiIndexTuple γ)
  have hcomp := (ev.hasFDerivAt.comp_hasFDerivWithinAt x hdiff.hasFDerivWithinAt).fderivWithin
    (uniqueDiffOn_closedBall hR x hx)
  have hcg : (⇑ev ∘ iteratedFDerivWithin ℝ (multiOrder γ) u S) = multiDerivWithin γ u S := by
    funext z; exact (multiDerivWithin_def γ u S z).symm
  rw [hcg] at hcomp
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single i 1)) hcomp).symm

theorem multiDeriv_single (i : Fin N) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    multiDeriv (Pi.single i 1) u x = fderiv ℝ u x (EuclideanSpace.single i 1) := by
  rw [multiDeriv_def]
  have hord : multiOrder (Pi.single i 1) = 1 := multiOrder_single i 1
  have htu : ∀ r : Fin (multiOrder (Pi.single i 1)),
      multiIndexTuple (Pi.single i 1) r = EuclideanSpace.single i 1 := by
    intro r
    have hmem : multiIndexCoord (Pi.single i 1) r ∈ List.ofFn (multiIndexCoord (Pi.single i 1)) :=
      List.mem_ofFn.mpr ⟨r, rfl⟩
    have hcnt := List.count_pos_iff.mpr hmem
    rw [list_ofFn_multiIndexCoord_count] at hcnt
    have heq : multiIndexCoord (Pi.single i 1) r = i := by
      by_contra hne
      simp [hne] at hcnt
    rw [multiIndexTuple_apply, heq]
  have hcast : multiIndexTuple (Pi.single i 1) =
      (fun _ : Fin 1 ↦ EuclideanSpace.single i 1) ∘ Fin.cast hord := by
    funext r; exact htu r
  rw [hcast, iteratedFDeriv_cast hord u x, iteratedFDeriv_one_apply]

theorem multiDerivWithin_closedBall_eq_multiDeriv (γ : Fin N → ℕ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) {x₀ x : EuclideanSpace ℝ (Fin N)} {R : ℝ}
    (hx : x ∈ Metric.ball x₀ R) :
    multiDerivWithin γ u (Metric.closedBall x₀ R) x = multiDeriv γ u x := by
  rw [multiDerivWithin_def, multiDeriv_def, iteratedFDerivWithin_closedBall_of_mem_ball hx]

theorem abs_multiDeriv_le_iteratedFDeriv (γ : Fin N → ℕ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    |multiDeriv γ u x| ≤ ‖iteratedFDeriv ℝ (multiOrder γ) u x‖ := by
  rw [multiDeriv_def, ← Real.norm_eq_abs]
  simpa using (iteratedFDeriv ℝ (multiOrder γ) u x).le_opNorm (multiIndexTuple γ)

theorem abs_multiDerivWithin_le_iteratedFDerivWithin (γ : Fin N → ℕ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (s : Set (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) :
    |multiDerivWithin γ u s x| ≤ ‖iteratedFDerivWithin ℝ (multiOrder γ) u s x‖ := by
  rw [multiDerivWithin_def, ← Real.norm_eq_abs]
  simpa using (iteratedFDerivWithin ℝ (multiOrder γ) u s x).le_opNorm (multiIndexTuple γ)

theorem multiDerivWithin_congr (γ : Fin N → ℕ) {u₁ u₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin N))} (h : Set.EqOn u₁ u₂ s) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ s) :
    multiDerivWithin γ u₁ s x = multiDerivWithin γ u₂ s x := by
  rw [multiDerivWithin_def, multiDerivWithin_def, iteratedFDerivWithin_congr h hx]

theorem multiDerivWithin_add (γ : Fin N → ℕ) {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin N))} (hs : UniqueDiffOn ℝ s)
    (hu : ContDiffOn ℝ (multiOrder γ) u s) (hv : ContDiffOn ℝ (multiOrder γ) v s)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ s) :
    multiDerivWithin γ (u + v) s x = multiDerivWithin γ u s x + multiDerivWithin γ v s x := by
  rw [multiDerivWithin_def, multiDerivWithin_def, multiDerivWithin_def,
    iteratedFDerivWithin_add_apply (hu.contDiffWithinAt hx) (hv.contDiffWithinAt hx) hs hx]
  rfl

theorem multiDerivWithin_sub (γ : Fin N → ℕ) {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin N))} (hs : UniqueDiffOn ℝ s)
    (hu : ContDiffOn ℝ (multiOrder γ) u s) (hv : ContDiffOn ℝ (multiOrder γ) v s)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ s) :
    multiDerivWithin γ (u - v) s x = multiDerivWithin γ u s x - multiDerivWithin γ v s x := by
  rw [multiDerivWithin_def, multiDerivWithin_def, multiDerivWithin_def,
    iteratedFDerivWithin_sub_apply (hu.contDiffWithinAt hx) (hv.contDiffWithinAt hx) hs hx]
  rfl

theorem multiDerivWithin_neg (γ : Fin N → ℕ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    {s : Set (EuclideanSpace ℝ (Fin N))} (hs : UniqueDiffOn ℝ s)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ s) :
    multiDerivWithin γ (-u) s x = -multiDerivWithin γ u s x := by
  rw [multiDerivWithin_def, multiDerivWithin_def, iteratedFDerivWithin_neg_apply hs hx]
  rfl

theorem multiDerivWithin_smul (γ : Fin N → ℕ) (c : ℝ) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin N))} (hs : UniqueDiffOn ℝ s)
    (hu : ContDiffOn ℝ (multiOrder γ) u s) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ s) :
    multiDerivWithin γ (c • u) s x = c * multiDerivWithin γ u s x := by
  rw [multiDerivWithin_def, multiDerivWithin_def,
    iteratedFDerivWithin_const_smul_apply (hu.contDiffWithinAt hx) hs hx]
  rfl

theorem multiDeriv_add (γ : Fin N → ℕ) {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)}
    (hu : ContDiffAt ℝ (multiOrder γ) u x) (hv : ContDiffAt ℝ (multiOrder γ) v x) :
    multiDeriv γ (u + v) x = multiDeriv γ u x + multiDeriv γ v x := by
  rw [multiDeriv_def, multiDeriv_def, multiDeriv_def,
    iteratedFDeriv_add_apply hu hv]
  rfl

theorem multiDeriv_smul (γ : Fin N → ℕ) (c : ℝ) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ (multiOrder γ) u x) :
    multiDeriv γ (c • u) x = c * multiDeriv γ u x := by
  rw [multiDeriv_def, multiDeriv_def, iteratedFDeriv_const_smul_apply hu]
  rfl

theorem multiOrder_coordHist {m : ℕ} (f : Fin m → Fin N) :
    multiOrder (coordHist f) = m := by
  simp only [multiOrder_def, coordHist_def]
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
    hij (h1.symm.trans h2))]
  have huniv : Finset.univ.biUnion (fun i : Fin N ↦ Finset.univ.filter fun r : Fin m ↦ f r = i) =
      Finset.univ := by
    ext r; simp
  rw [huniv, Finset.card_univ, Fintype.card_fin]

theorem count_ofFn_eq_coordHist :
    ∀ {m : ℕ} (f : Fin m → Fin N) (i : Fin N), (List.ofFn f).count i = coordHist f i
  | 0, f, i => by simp [coordHist_def]
  | m + 1, f, i => by
    rw [List.ofFn_succ, List.count_cons, count_ofFn_eq_coordHist (fun r : Fin m ↦ f r.succ) i,
      coordHist_def, coordHist_def]
    dsimp only
    have hdisj : (Finset.univ.filter fun r : Fin (m + 1) ↦ f r = i).card =
        (if f 0 = i then 1 else 0) +
          (Finset.univ.filter fun r : Fin m ↦ f r.succ = i).card := by
      rw [← Finset.card_map (Fin.succEmb m)]
      by_cases hf0 : f 0 = i
      · have heq : Finset.univ.filter (fun r : Fin (m + 1) ↦ f r = i) =
            insert 0 ((Finset.univ.filter fun r : Fin m ↦ f r.succ = i).map (Fin.succEmb m)) := by
          ext r; refine Fin.cases ?_ ?_ r <;> simp [hf0]
        rw [heq, Finset.card_insert_of_notMem (by simp), Finset.card_map]
        simp [hf0, add_comm]
      · have heq : Finset.univ.filter (fun r : Fin (m + 1) ↦ f r = i) =
            (Finset.univ.filter fun r : Fin m ↦ f r.succ = i).map (Fin.succEmb m) := by
          ext r; refine Fin.cases ?_ ?_ r <;> simp [hf0]
        rw [heq, Finset.card_map]
        simp [hf0]
    rw [hdisj, add_comm]
    congr 1
    by_cases hf0 : f 0 = i <;> simp [hf0]

theorem prod_eq_multiMonomial_coordHist {m : ℕ} (z : EuclideanSpace ℝ (Fin N))
    (f : Fin m → Fin N) :
    (∏ r : Fin m, z (f r)) = multiMonomial z (coordHist f) := by
  rw [multiMonomial_def, ← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_congr rfl (fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]),
    Finset.prod_const, coordHist_def]

/-- Reconstruct a symmetric continuous `m`-multilinear map on $\mathbb{R}^N$ from its values on
`multiIndexTuple γ` (`γ ∈ multiIndicesEq N m`). -/
def multiIndexReconstruct {N m : ℕ} (c : (Fin N → ℕ) → ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin N)) ℝ :=
  ∑ f : Fin m → Fin N,
    c (coordHist f) •
      (ContinuousMultilinearMap.mkPiRing ℝ (Fin m) (1 : ℝ)).compContinuousLinearMap
        (fun r ↦ PiLp.proj 2 (fun _ : Fin N ↦ ℝ) (f r))

theorem multiIndexReconstruct_apply {N m : ℕ} (c : (Fin N → ℕ) → ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin N)) :
    multiIndexReconstruct (m := m) c v =
      ∑ f : Fin m → Fin N, c (coordHist f) * ∏ r : Fin m, v r (f r) := by
  simp [multiIndexReconstruct, mul_comm]

theorem iteratedFDeriv_eq_multiIndexReconstruct {m : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hu : ContDiffAt ℝ m u x) :
    iteratedFDeriv ℝ m u x =
      multiIndexReconstruct (m := m) (fun γ ↦ multiDeriv γ u x) := by
  ext v
  rw [multiIndexReconstruct_apply]
  have hv : ∀ r : Fin m, v r = ∑ i : Fin N, v r i • EuclideanSpace.single i (1 : ℝ) := by
    intro r
    refine PiLp.ext fun j ↦ ?_
    change v r j = (∑ i : Fin N, v r i • EuclideanSpace.single i (1 : ℝ)) j
    simp [Pi.single_apply]
  conv_lhs => arg 2; ext r; rw [hv r]
  rw [ContinuousMultilinearMap.map_sum_finset]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 1
  have hord := multiOrder_coordHist f
  have hc : List.Perm (List.ofFn f)
      (List.ofFn (multiIndexCoord (coordHist f) ∘ Fin.cast hord.symm)) := by
    rw [List.perm_iff_count]
    intro i
    rw [count_ofFn_eq_coordHist]
    have hof : List.ofFn (multiIndexCoord (coordHist f) ∘ Fin.cast hord.symm) =
        List.ofFn (multiIndexCoord (coordHist f)) := by
      refine List.ext_getElem (by simp [hord]) fun k hk _ ↦ ?_
      simp
    rw [hof, list_ofFn_multiIndexCoord_count]
  have hperm : List.Perm (List.ofFn (fun r : Fin m ↦ EuclideanSpace.single (f r) (1 : ℝ)))
      (List.ofFn (multiIndexTuple (coordHist f) ∘ Fin.cast hord.symm)) := by
    simpa [List.map_ofFn, Function.comp_def, multiIndexTuple_apply] using
      hc.map (fun i : Fin N ↦ EuclideanSpace.single i (1 : ℝ))
  rw [iteratedFDeriv_perm_of_list_perm hu hperm, iteratedFDeriv_cast hord.symm, multiDeriv_def]

theorem iteratedFDerivWithin_closedBall_eq_multiIndexReconstruct {m : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ x : EuclideanSpace ℝ (Fin N)} {R : ℝ} (hR : 0 < R)
    (hu : ContDiffOn ℝ m u (Metric.closedBall x₀ R)) (hx : x ∈ Metric.closedBall x₀ R) :
    iteratedFDerivWithin ℝ m u (Metric.closedBall x₀ R) x =
      multiIndexReconstruct (m := m) (fun γ ↦ multiDerivWithin γ u (Metric.closedBall x₀ R) x) := by
  have hc1 : ContinuousOn (iteratedFDerivWithin ℝ m u (Metric.closedBall x₀ R))
      (Metric.closedBall x₀ R) :=
    hu.continuousOn_iteratedFDerivWithin le_rfl (uniqueDiffOn_closedBall hR)
  have hc2 : ContinuousOn
      (fun y ↦ multiIndexReconstruct (m := m) (fun γ ↦
        multiDerivWithin γ u (Metric.closedBall x₀ R) y)) (Metric.closedBall x₀ R) := by
    simp only [multiIndexReconstruct]
    refine continuousOn_finsetSum Finset.univ fun f _ ↦ ?_
    have hm_le : (multiOrder (coordHist f) : ℕ∞ω) ≤ m := by rw [multiOrder_coordHist]
    have hmd : ContinuousOn
        (fun y ↦ multiDerivWithin (coordHist f) u (Metric.closedBall x₀ R) y)
        (Metric.closedBall x₀ R) :=
      ((ContinuousMultilinearMap.apply ℝ _ ℝ
        (multiIndexTuple (coordHist f))).continuous.comp_continuousOn
        (hu.continuousOn_iteratedFDerivWithin hm_le (uniqueDiffOn_closedBall hR))).congr
        fun z _ ↦ multiDerivWithin_def _ _ _ z
    exact hmd.smul continuousOn_const
  have heq : Set.EqOn (iteratedFDerivWithin ℝ m u (Metric.closedBall x₀ R))
      (fun y ↦ multiIndexReconstruct (m := m) (fun γ ↦
        multiDerivWithin γ u (Metric.closedBall x₀ R) y))
      (Metric.ball x₀ R) := fun y hy ↦ by
    dsimp only
    rw [iteratedFDerivWithin_closedBall_of_mem_ball hy,
      iteratedFDeriv_eq_multiIndexReconstruct ((hu.mono ball_subset_closedBall).contDiffAt
        (isOpen_ball.mem_nhds hy))]
    ext v
    simp only [multiIndexReconstruct_apply]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [multiDerivWithin_closedBall_eq_multiDeriv _ _ hy]
  exact eqOn_closedBall_of_ball hR hc1 hc2 heq hx

theorem norm_iteratedFDerivWithin_closedBall_le {m : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin N)} {R : ℝ} (hR : 0 < R)
    (hu : ContDiffOn ℝ m u (Metric.closedBall x₀ R)) (hx : x ∈ Metric.closedBall x₀ R) :
    ‖iteratedFDerivWithin ℝ m u (Metric.closedBall x₀ R) x‖ ≤
      ∑ f : Fin m → Fin N, |multiDerivWithin (coordHist f) u (Metric.closedBall x₀ R) x| := by
  rw [iteratedFDerivWithin_closedBall_eq_multiIndexReconstruct hR hu hx]
  refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    fun v ↦ ?_
  rw [multiIndexReconstruct_apply]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ ↦ ?_)).trans_eq
    (Finset.sum_mul _ _ _).symm
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  have hprod : (∏ r : Fin m, |v r (f r)|) ≤ ∏ r : Fin m, ‖v r‖ := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ ?_
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (v r) (f r)
  exact mul_le_mul_of_nonneg_left hprod (abs_nonneg _)

theorem laplacian_eq_sum_multiDeriv (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    Δ u x = ∑ i : Fin N, multiDeriv (2 • Pi.single i 1) u x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin N) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [EuclideanSpace.basisFun_apply, multiDeriv_def]
  have h2 : (2 • Pi.single i 1 : Fin N → ℕ) = Pi.single i 2 := by
    funext j; by_cases hj : j = i <;> simp [hj]
  have hord : multiOrder (2 • Pi.single i 1) = 2 := by
    rw [h2, multiOrder_single]
  have htu : ∀ r : Fin (multiOrder (2 • Pi.single i 1)),
      multiIndexTuple (2 • Pi.single i 1) r = EuclideanSpace.single i 1 := by
    intro r
    have hcnt : 0 < (List.ofFn (multiIndexCoord (2 • Pi.single i 1))).count
        (multiIndexCoord (2 • Pi.single i 1) r) :=
      List.count_pos_iff.mpr (List.mem_ofFn.mpr ⟨r, rfl⟩)
    rw [list_ofFn_multiIndexCoord_count] at hcnt
    have heq : multiIndexCoord (2 • Pi.single i 1) r = i := by
      by_contra hne; simp [hne] at hcnt
    rw [multiIndexTuple_apply, heq]
  have hcast : multiIndexTuple (2 • Pi.single i 1) =
      (![EuclideanSpace.single i 1, EuclideanSpace.single i 1]) ∘ Fin.cast hord := by
    funext r
    have hr : (Fin.cast hord r).1 = 0 ∨ (Fin.cast hord r).1 = 1 := by omega
    rcases hr with hr0 | hr1
    · have h0 : Fin.cast hord r = 0 := Fin.ext hr0
      simp [htu r, h0]
    · have h1 : Fin.cast hord r = 1 := Fin.ext hr1
      simp [htu r, h1]
  rw [hcast, iteratedFDeriv_cast hord u x]

end Papers.arxiv_2212_00413
