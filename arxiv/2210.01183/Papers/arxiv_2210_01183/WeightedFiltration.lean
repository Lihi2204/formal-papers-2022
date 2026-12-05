module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandar Juvekar, Arian Nadjimzadah, "Notions
   of Tensor Rank", arXiv:2210.01183, https://arxiv.org/abs/2210.01183. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2210_01183.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subspace Slice Rank and Weighted Filtrations

This module develops the linear-algebraic foundations for Derksen's $G$-stable rank and field
descent of $3$-tensor slice rank (`main.tex:629`):

1. **Subspace characterization of $3$-tensor slice rank**
   (`sliceRank_le_iff_exists_vanishing_subspaces`): $\mathrm{SR}(T) \le r$ if and only if there
   exist subspaces $U_0, U_1, U_2$ with $\sum_{s=0}^2 \mathrm{codim}(U_s) \le r$ on which $T$
   vanishes.
2. **Weighted filtrations** (`WeightedFiltration`), basis-independent $\ell^1$ and squared $\ell^2$
   norms (`WeightedFiltration.l1Norm`, `WeightedFiltration.l2NormSq`), and the existence of a common
   adapted basis for any two filtrations (`exists_common_adapted_basis`, Jordan–Hölder/Bruhat
   decomposition).

## Main definitions

* `Papers.arxiv_2210_01183.WeightedFiltration`: a $[0, 1]$-weighted subspace filtration on a
  finite-dimensional vector space.
* `Papers.arxiv_2210_01183.filtrationOfBasis`: construction of a weighted filtration from a basis
  and weights in $[0, 1]$.
* `Papers.arxiv_2210_01183.IsAdaptedBasis`: predicate for a weighted basis adapted to a
  filtration.
* `Papers.arxiv_2210_01183.WeightedFiltration.l1Norm`,
  `Papers.arxiv_2210_01183.WeightedFiltration.l2NormSq`: basis-independent $\ell^1$ and squared
  $\ell^2$ norms of a weighted filtration.

## Main results

* `Papers.arxiv_2210_01183.sliceRank_le_iff_exists_vanishing_subspaces`: subspace
  characterization of $3$-tensor slice rank.
* `Papers.arxiv_2210_01183.exists_common_adapted_basis`: existence of a simultaneous adapted
  basis for any two weighted filtrations on a finite-dimensional vector space.
-/

public section

namespace Papers.arxiv_2210_01183

/-! ### Subspace characterization of $3$-tensor slice rank -/

section SubspaceSliceRank

private lemma multilinear_sum_apply_three {F : Type*} [Field F] {V : Fin 3 → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] {ι : Type*} (s : Finset ι)
    (Ts : ι → MultilinearMap (RingHom.id F) V F) (x : ∀ i, V i) :
    (∑ k ∈ s, Ts k) x = ∑ k ∈ s, Ts k x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma sliceRank_comp_vanish_le {F : Type*} [Field F] {V : Fin 3 → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Module.Finite F (V i)]
    (T : MultilinearMap (RingHom.id F) V F) (i₀ : Fin 3)
    (U : Submodule F (V i₀)) (hU : ∀ x : ∀ i, V i, x i₀ ∈ U → T x = 0) :
    sliceRank T ≤ Module.finrank F (V i₀) - Module.finrank F U := by
  classical
  obtain ⟨C, hcompl⟩ := Submodule.exists_isCompl U
  let π : V i₀ →ₗ[F] C := C.projectionOnto U hcompl.symm
  let c := Module.finrank F C
  let b : Module.Basis (Fin c) F C := Module.finBasis F C
  have hc : c = Module.finrank F (V i₀) - Module.finrank F U := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    omega
  let term (t : Fin c) : MultilinearMap (RingHom.id F) V F :=
    { toFun := fun x ↦ (b.repr (π (x i₀)) t) * T (Function.update x i₀ (b t : V i₀))
      map_update_add' := fun {d} x j u v ↦ by
        by_cases hj : j = i₀
        · subst hj
          have hupd (d₁ d₂ : DecidableEq (Fin 3)) (w : V j) :
              @Function.update (Fin 3) V d₁ (@Function.update (Fin 3) V d₂ x j w) j (b t : V j) =
                @Function.update (Fin 3) V d₁ x j (b t : V j) := by
            funext k; by_cases hk : k = j
            · subst hk; simp
            · simp [hk]
          rw [hupd _ d (u + v), hupd _ d u, hupd _ d v]
          simp only [Function.update_self, map_add, Finsupp.add_apply, add_mul]
        · have hupd (d₁ d₂ : DecidableEq (Fin 3)) (w : V j) :
              @Function.update (Fin 3) V d₁
                (@Function.update (Fin 3) V d₂ x j w) i₀ (b t : V i₀) =
              @Function.update (Fin 3) V d₂
                (@Function.update (Fin 3) V d₁ x i₀ (b t : V i₀)) j w := by
            funext k
            by_cases hki : k = i₀
            · subst hki; simp [Ne.symm hj]
            · by_cases hkj : k = j
              · subst hkj; simp [hj]
              · simp [hki, hkj]
          simp only [Function.update_of_ne (Ne.symm hj)]
          rw [hupd _ d (u + v), hupd _ d u, hupd _ d v, T.map_update_add, mul_add]
      map_update_smul' := fun {d} x j a u ↦ by
        by_cases hj : j = i₀
        · subst hj
          have hupd (d₁ d₂ : DecidableEq (Fin 3)) (w : V j) :
              @Function.update (Fin 3) V d₁ (@Function.update (Fin 3) V d₂ x j w) j (b t : V j) =
                @Function.update (Fin 3) V d₁ x j (b t : V j) := by
            funext k; by_cases hk : k = j
            · subst hk; simp
            · simp [hk]
          rw [hupd _ d (a • u), hupd _ d u]
          simp only [Function.update_self, map_smul, Finsupp.smul_apply,
            RingHom.id_apply, smul_eq_mul, mul_assoc]
        · have hupd (d₁ d₂ : DecidableEq (Fin 3)) (w : V j) :
              @Function.update (Fin 3) V d₁
                (@Function.update (Fin 3) V d₂ x j w) i₀ (b t : V i₀) =
              @Function.update (Fin 3) V d₂
                (@Function.update (Fin 3) V d₁ x i₀ (b t : V i₀)) j w := by
            funext k
            by_cases hki : k = i₀
            · subst hki; simp [Ne.symm hj]
            · by_cases hkj : k = j
              · subst hkj; simp [hj]
              · simp [hki, hkj]
          simp only [Function.update_of_ne (Ne.symm hj)]
          rw [hupd _ d (a • u), hupd _ d u, T.map_update_smul, RingHom.id_apply, smul_eq_mul]
          ring }
  have h1 (t : Fin c) : IsSliceRankOne (term t) := by
    let T₁ : V i₀ →ₗ[F] F := (Finsupp.lapply t).comp (b.repr.toLinearMap.comp π)
    let T₂ : MultilinearMap (RingHom.id F) (fun j : {j : Fin 3 // j ≠ i₀} ↦ V j.1) F :=
      { toFun := fun y ↦ T (fun j ↦ if hj : j = i₀ then hj ▸ (b t : V i₀) else y ⟨j, hj⟩)
        map_update_add' := fun {_} y k u v ↦ by
          have hupd (w : V k.1) :
              (fun j : Fin 3 ↦ if hj : j = i₀ then hj ▸ (b t : V i₀) else
                  Function.update y k w ⟨j, hj⟩) =
                Function.update (fun j : Fin 3 ↦ if hj : j = i₀ then hj ▸ (b t : V i₀) else
                  y ⟨j, hj⟩) k.1 w := by
            funext j
            by_cases hjk : j = k.1
            · subst hjk; simp [k.2]
            · have hne : ∀ hj : j ≠ i₀, (⟨j, hj⟩ : {j // j ≠ i₀}) ≠ k :=
                fun _ h ↦ hjk (congrArg Subtype.val h)
              by_cases hj : j = i₀
              · subst hj; simp [hjk]
              · simp [hj, hjk, Function.update_of_ne, hne]
          rw [hupd (u + v), hupd u, hupd v, T.map_update_add]
        map_update_smul' := fun {_} y k a u ↦ by
          have hupd (w : V k.1) :
              (fun j : Fin 3 ↦ if hj : j = i₀ then hj ▸ (b t : V i₀) else
                  Function.update y k w ⟨j, hj⟩) =
                Function.update (fun j : Fin 3 ↦ if hj : j = i₀ then hj ▸ (b t : V i₀) else
                  y ⟨j, hj⟩) k.1 w := by
            funext j
            by_cases hjk : j = k.1
            · subst hjk; simp [k.2]
            · have hne : ∀ hj : j ≠ i₀, (⟨j, hj⟩ : {j // j ≠ i₀}) ≠ k :=
                fun _ h ↦ hjk (congrArg Subtype.val h)
              by_cases hj : j = i₀
              · subst hj; simp [hjk]
              · simp [hj, hjk, Function.update_of_ne, hne]
          rw [hupd (a • u), hupd u, T.map_update_smul] }
    refine ⟨i₀, T₁, T₂, fun x ↦ ?_⟩
    simp only [term, T₁, T₂, MultilinearMap.coe_mk, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, Finsupp.lapply_apply]
    have harg : Function.update x i₀ (b t : V i₀) =
        (fun j ↦ if hj : j = i₀ then hj ▸ (b t : V i₀) else x j) := by
      funext j
      by_cases hj : j = i₀
      · subst hj; simp
      · simp [hj]
    rw [harg]
  have hsum : T = ∑ t : Fin c, term t := by
    ext x
    rw [multilinear_sum_apply_three]
    have hdecomp : x i₀ - (π (x i₀) : V i₀) ∈ U := by
      have hmem : x i₀ ∈ C ⊔ U := by rw [hcompl.symm.sup_eq_top]; trivial
      obtain ⟨c₁, hc₁, u₁, hu₁, hcu⟩ := Submodule.mem_sup.mp hmem
      have hπ : (π (x i₀) : V i₀) = c₁ := by
        rw [← hcu, map_add]
        have h1 : π c₁ = ⟨c₁, hc₁⟩ :=
          Submodule.projectionOnto_apply_left hcompl.symm ⟨c₁, hc₁⟩
        have h2 : π u₁ = 0 :=
          Submodule.projectionOnto_apply_right hcompl.symm ⟨u₁, hu₁⟩
        rw [h1, h2, add_zero]
      rw [hπ, ← hcu, add_sub_cancel_left]
      exact hu₁
    have hzero : T (Function.update x i₀ (x i₀ - (π (x i₀) : V i₀))) = 0 :=
      hU _ (by simp [hdecomp])
    have hsub : T x = T (Function.update x i₀ (π (x i₀) : V i₀)) := by
      have h1 : x = Function.update x i₀ ((x i₀ - (π (x i₀) : V i₀)) + (π (x i₀) : V i₀)) := by
        funext j
        by_cases hj : j = i₀
        · subst hj; simp
        · simp [hj]
      conv_lhs => rw [h1]
      rw [T.map_update_add, hzero, zero_add]
    rw [hsub]
    have hrepr : (π (x i₀) : V i₀) = ∑ t : Fin c, b.repr (π (x i₀)) t • (b t : V i₀) := by
      have h := congrArg Subtype.val (b.sum_repr (π (x i₀)))
      rw [Submodule.coe_sum] at h
      simpa using h.symm
    rw [hrepr, T.map_update_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [T.map_update_smul, RingHom.id_apply, smul_eq_mul]
    rfl
  rw [← hc]
  exact sliceRank_le_of_sum term h1 hsum

/-- **Subspace characterization of $3$-tensor slice rank**: a $3$-tensor $T$ on finite-dimensional
vector spaces has $\mathrm{SR}(T) \le r$ if and only if there exist subspaces $U_0, U_1, U_2$ with
$\sum_{i=0}^2 (\dim V_i - \dim U_i) \le r$ such that $T$ vanishes on $U_0 \times U_1 \times U_2$. -/
theorem sliceRank_le_iff_exists_vanishing_subspaces {F : Type*} [Field F] {V : Fin 3 → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Module.Finite F (V i)]
    (T : MultilinearMap (RingHom.id F) V F) (r : ℕ) :
    sliceRank T ≤ r ↔
      ∃ U : ∀ i : Fin 3, Submodule F (V i),
        (∑ i : Fin 3, (Module.finrank F (V i) - Module.finrank F (U i))) ≤ r ∧
        (∀ x : ∀ i : Fin 3, V i, (∀ i, x i ∈ U i) → T x = 0) := by
  classical
  constructor
  · intro hr
    obtain ⟨Ts, h1, hsum⟩ := exists_sliceRank_decomp (by decide) T
    choose idx f S hf using h1
    let s := sliceRank T
    let Φ (j : Fin 3) : V j →ₗ[F] ({k : Fin s // idx k = j} → F) :=
      { toFun := fun v k ↦ f k.1 (k.2.symm ▸ v)
        map_add' := fun u v ↦ by
          funext k; rcases k with ⟨k, rfl⟩; simp [map_add]
        map_smul' := fun c u ↦ by
          funext k; rcases k with ⟨k, rfl⟩; simp [map_smul] }
    refine ⟨fun j ↦ LinearMap.ker (Φ j), ?_, ?_⟩
    · have hcodim (j : Fin 3) :
          Module.finrank F (V j) - Module.finrank F (LinearMap.ker (Φ j)) ≤
            Fintype.card {k : Fin s // idx k = j} := by
        have hrn := LinearMap.finrank_range_add_finrank_ker (Φ j)
        have hrg : Module.finrank F (LinearMap.range (Φ j)) ≤
            Fintype.card {k : Fin s // idx k = j} := by
          calc Module.finrank F (LinearMap.range (Φ j))
              ≤ Module.finrank F ({k : Fin s // idx k = j} → F) := Submodule.finrank_le _
            _ = Fintype.card {k : Fin s // idx k = j} := by
                rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
                  Module.finrank_self, mul_one]
        omega
      calc ∑ j : Fin 3, (Module.finrank F (V j) - Module.finrank F (LinearMap.ker (Φ j)))
          ≤ ∑ j : Fin 3, Fintype.card {k : Fin s // idx k = j} :=
            Finset.sum_le_sum fun j _ ↦ hcodim j
        _ = s := by
            have heq : Fintype.card (Σ j : Fin 3, {k : Fin s // idx k = j}) = s := by
              let e : (Σ j : Fin 3, {k : Fin s // idx k = j}) ≃ Fin s :=
                { toFun := fun p ↦ p.2.1
                  invFun := fun k ↦ ⟨idx k, ⟨k, rfl⟩⟩
                  left_inv := fun ⟨j, ⟨k, hkj⟩⟩ ↦ by subst hkj; rfl
                  right_inv := fun _ ↦ rfl }
              rw [Fintype.card_congr e, Fintype.card_fin]
            rw [← Fintype.card_sigma, heq]
        _ ≤ r := hr
    · intro x hx
      rw [hsum, multilinear_sum_apply_three]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hf k]
      have h0 : f k (x (idx k)) = 0 := by
        have hmem := hx (idx k)
        rw [LinearMap.mem_ker] at hmem
        exact congrFun hmem ⟨k, rfl⟩
      rw [h0, zero_mul]
  · rintro ⟨U, hcodim, hvan⟩
    choose C hcompl using fun i : Fin 3 ↦ Submodule.exists_isCompl (U i)
    let π (i : Fin 3) : V i →ₗ[F] V i :=
      (C i).subtype.comp ((C i).projectionOnto (U i) (hcompl i).symm)
    let u (i : Fin 3) : V i →ₗ[F] V i := LinearMap.id - π i
    have hu_mem (i : Fin 3) (v : V i) : u i v ∈ U i := by
      have hmem : v ∈ C i ⊔ U i := by rw [(hcompl i).symm.sup_eq_top]; trivial
      obtain ⟨c₁, hc₁, u₁, hu₁, hcu⟩ := Submodule.mem_sup.mp hmem
      have hπ : π i v = c₁ := by
        rw [← hcu, map_add]
        have h1 : π i c₁ = c₁ := by
          simp only [π, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
          rw [Submodule.projectionOnto_apply_left (hcompl i).symm ⟨c₁, hc₁⟩]
        have h2 : π i u₁ = 0 := by
          simp only [π, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
          rw [Submodule.projectionOnto_apply_right (hcompl i).symm ⟨u₁, hu₁⟩]
          rfl
        rw [h1, h2, add_zero]
      change v - π i v ∈ U i
      rw [hπ, ← hcu, add_sub_cancel_left]
      exact hu₁
    have hπ_zero (i : Fin 3) (v : V i) (hv : v ∈ U i) : π i v = 0 := by
      simp only [π, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
      rw [Submodule.projectionOnto_apply_right (hcompl i).symm ⟨v, hv⟩]
      rfl
    let f0 : ∀ j : Fin 3, V j →ₗ[F] V j := fun j ↦
      match j with | 0 => π 0 | 1 => LinearMap.id | 2 => LinearMap.id
    let f1 : ∀ j : Fin 3, V j →ₗ[F] V j := fun j ↦
      match j with | 0 => u 0 | 1 => π 1 | 2 => LinearMap.id
    let f2 : ∀ j : Fin 3, V j →ₗ[F] V j := fun j ↦
      match j with | 0 => u 0 | 1 => u 1 | 2 => π 2
    let T0 : MultilinearMap (RingHom.id F) V F := T.compLinearMap f0
    let T1 : MultilinearMap (RingHom.id F) V F := T.compLinearMap f1
    let T2 : MultilinearMap (RingHom.id F) V F := T.compLinearMap f2
    have hT0 : sliceRank T0 ≤ Module.finrank F (V 0) - Module.finrank F (U 0) :=
      sliceRank_comp_vanish_le T0 0 (U 0) fun x hx ↦ by
        rw [MultilinearMap.compLinearMap_apply]
        exact T.map_coord_zero 0 (hπ_zero 0 (x 0) hx)
    have hT1 : sliceRank T1 ≤ Module.finrank F (V 1) - Module.finrank F (U 1) :=
      sliceRank_comp_vanish_le T1 1 (U 1) fun x hx ↦ by
        rw [MultilinearMap.compLinearMap_apply]
        exact T.map_coord_zero 1 (hπ_zero 1 (x 1) hx)
    have hT2 : sliceRank T2 ≤ Module.finrank F (V 2) - Module.finrank F (U 2) :=
      sliceRank_comp_vanish_le T2 2 (U 2) fun x hx ↦ by
        rw [MultilinearMap.compLinearMap_apply]
        exact T.map_coord_zero 2 (hπ_zero 2 (x 2) hx)
    have hTsum : T = T0 + T1 + T2 := by
      ext x
      have hx0 : x 0 = π 0 (x 0) + u 0 (x 0) := by
        change x 0 = π 0 (x 0) + (x 0 - π 0 (x 0)); abel
      have hx1 : x 1 = π 1 (x 1) + u 1 (x 1) := by
        change x 1 = π 1 (x 1) + (x 1 - π 1 (x 1)); abel
      have hx2 : x 2 = π 2 (x 2) + u 2 (x 2) := by
        change x 2 = π 2 (x 2) + (x 2 - π 2 (x 2)); abel
      have hstep0 : T x = T0 x + T (Function.update x 0 (u 0 (x 0))) := by
        have h1 : x = Function.update x 0 (π 0 (x 0) + u 0 (x 0)) := by
          funext j; by_cases hj : j = 0
          · subst hj; rw [Function.update_self, ← hx0]
          · rw [Function.update_of_ne hj]
        have h2 : Function.update x 0 (π 0 (x 0)) = fun j ↦ f0 j (x j) := by
          funext j; fin_cases j
          · simp only [Fin.zero_eta, Fin.isValue, Function.update_self, f0]
          · simp only [Fin.mk_one, Fin.isValue,
              Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0), f0, LinearMap.id_apply]
          · simp only [Fin.reduceFinMk, Fin.isValue,
              Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0), f0, LinearMap.id_apply]
        conv_lhs => rw [h1]
        rw [T.map_update_add, h2]
        rfl
      let x' := Function.update x 0 (u 0 (x 0))
      have hstep1 : T x' = T1 x + T (Function.update x' 1 (u 1 (x 1))) := by
        have hx'1 : x' 1 = x 1 := by simp [x']
        have h1 : x' = Function.update x' 1 (π 1 (x 1) + u 1 (x 1)) := by
          funext j; by_cases hj : j = 1
          · subst hj; rw [Function.update_self, hx'1, ← hx1]
          · rw [Function.update_of_ne hj]
        have h2 : Function.update x' 1 (π 1 (x 1)) = fun j ↦ f1 j (x j) := by
          funext j; fin_cases j
          · simp only [Fin.zero_eta, Fin.isValue,
              Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), x', Function.update_self, f1]
          · simp only [Fin.mk_one, Fin.isValue, Function.update_self, f1]
          · simp only [Fin.reduceFinMk, Fin.isValue,
              Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1), x',
              Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0), f1, LinearMap.id_apply]
        conv_lhs => rw [h1]
        rw [T.map_update_add, h2]
        rfl
      let x'' := Function.update x' 1 (u 1 (x 1))
      have hstep2 : T x'' = T2 x + T (Function.update x'' 2 (u 2 (x 2))) := by
        have hx''2 : x'' 2 = x 2 := by simp [x'', x']
        have h1 : x'' = Function.update x'' 2 (π 2 (x 2) + u 2 (x 2)) := by
          funext j; by_cases hj : j = 2
          · subst hj; rw [Function.update_self, hx''2, ← hx2]
          · rw [Function.update_of_ne hj]
        have h2 : Function.update x'' 2 (π 2 (x 2)) = fun j ↦ f2 j (x j) := by
          funext j; fin_cases j
          · simp only [Fin.zero_eta, Fin.isValue,
              Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2), x'',
              Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), x', Function.update_self, f2]
          · simp only [Fin.mk_one, Fin.isValue,
              Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), x'', Function.update_self, f2]
          · simp only [Fin.reduceFinMk, Fin.isValue, Function.update_self, f2]
        conv_lhs => rw [h1]
        rw [T.map_update_add, h2]
        rfl
      have hstep3 : T (Function.update x'' 2 (u 2 (x 2))) = 0 :=
        hvan _ fun j ↦ by
          fin_cases j
          · simp only [Fin.zero_eta, Fin.isValue,
              Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2), x'',
              Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), x', Function.update_self]
            exact hu_mem 0 (x 0)
          · simp only [Fin.mk_one, Fin.isValue, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
              x'', Function.update_self]
            exact hu_mem 1 (x 1)
          · simp only [Fin.reduceFinMk, Fin.isValue, Function.update_self]
            exact hu_mem 2 (x 2)
      rw [hstep0, hstep1, hstep2, hstep3, add_zero, ← add_assoc]
      rfl
    rw [hTsum]
    have hadd1 := sliceRank_add_le (by decide) (T0 + T1) T2
    have hadd0 := sliceRank_add_le (by decide) T0 T1
    rw [Fin.sum_univ_three] at hcodim
    omega

end SubspaceSliceRank

/-! ### Weighted filtrations, basis-independent norms, and common adapted bases -/

section WeightedFiltrations

/-- A $[0, 1]$-weighted subspace filtration on a finite-dimensional vector space $V$: an
increasing family `sub : ℝ → Submodule K V` generated by some basis with weights in $[0, 1]$. -/
@[ext]
structure WeightedFiltration (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V]
    [Module.Finite K V] where
  /-- The subspace at threshold $t \in \mathbb{R}$. -/
  sub : ℝ → Submodule K V
  /-- Existence of an adapted basis with weights in $[0, 1]$. -/
  exists_adapted :
    ∃ (b : Module.Basis (Fin (Module.finrank K V)) K V) (w : Fin (Module.finrank K V) → ℝ),
      (∀ i, w i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ t : ℝ, sub t = Submodule.span K {v | ∃ i, w i ≤ t ∧ b i = v}

/-- Construct a `WeightedFiltration` from a basis `b` and weights `w : Fin n → [0, 1]`. -/
noncomputable def filtrationOfBasis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (b : Module.Basis (Fin (Module.finrank K V)) K V)
    (w : Fin (Module.finrank K V) → ℝ) (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) :
    WeightedFiltration K V where
  sub t := Submodule.span K {v | ∃ i, w i ≤ t ∧ b i = v}
  exists_adapted := ⟨b, w, hw, fun _ ↦ rfl⟩

/-- A basis `(b, w)` is adapted to a weighted filtration `F`. -/
@[expose] def IsAdaptedBasis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (F : WeightedFiltration K V)
    (b : Module.Basis (Fin (Module.finrank K V)) K V) (w : Fin (Module.finrank K V) → ℝ) : Prop :=
  (∀ i, w i ∈ Set.Icc (0 : ℝ) 1) ∧
  ∀ t : ℝ, F.sub t = Submodule.span K {v | ∃ i, w i ≤ t ∧ b i = v}

theorem filtrationOfBasis_sub {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (b : Module.Basis (Fin (Module.finrank K V)) K V)
    (w : Fin (Module.finrank K V) → ℝ) (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    (filtrationOfBasis b w hw).sub t = Submodule.span K {v | ∃ i, w i ≤ t ∧ b i = v} := by
  rfl

theorem isAdaptedBasis_filtrationOfBasis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (b : Module.Basis (Fin (Module.finrank K V)) K V)
    (w : Fin (Module.finrank K V) → ℝ) (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) :
    IsAdaptedBasis (filtrationOfBasis b w hw) b w := by
  exact ⟨hw, filtrationOfBasis_sub b w hw⟩

theorem WeightedFiltration.monotone {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (F : WeightedFiltration K V) : Monotone F.sub := by
  intro s t hst
  obtain ⟨b, w, _, hsub⟩ := F.exists_adapted
  rw [hsub s, hsub t]
  refine Submodule.span_mono ?_
  rintro v ⟨i, hi, rfl⟩
  exact ⟨i, hi.trans hst, rfl⟩

theorem WeightedFiltration.sub_eq_bot_of_lt_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (F : WeightedFiltration K V) {t : ℝ} (ht : t < 0) :
    F.sub t = ⊥ := by
  obtain ⟨b, w, hw, hsub⟩ := F.exists_adapted
  rw [hsub t]
  have hempty : {v : V | ∃ i, w i ≤ t ∧ b i = v} = ∅ := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro i hi _
    linarith [(hw i).1]
  rw [hempty, Submodule.span_empty]

theorem WeightedFiltration.sub_eq_top_of_one_le {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (F : WeightedFiltration K V) {t : ℝ} (ht : 1 ≤ t) :
    F.sub t = ⊤ := by
  obtain ⟨b, w, hw, hsub⟩ := F.exists_adapted
  rw [hsub t]
  have hrange : {v : V | ∃ i, w i ≤ t ∧ b i = v} = Set.range b := by
    ext v; constructor
    · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, (hw i).2.trans ht, rfl⟩
  rw [hrange, b.span_eq]

theorem finrank_sub_eq_card_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {F : WeightedFiltration K V}
    {b : Module.Basis (Fin (Module.finrank K V)) K V} {w : Fin (Module.finrank K V) → ℝ}
    (had : IsAdaptedBasis F b w) (t : ℝ) :
    Module.finrank K (F.sub t) = (Finset.univ.filter fun i ↦ w i ≤ t).card := by
  classical
  rw [had.2 t]
  let S := {i : Fin (Module.finrank K V) // w i ≤ t}
  have hset : {v : V | ∃ i, w i ≤ t ∧ b i = v} = Set.range (fun i : S ↦ b i.1) := by
    ext v; constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨i, hi, rfl⟩
  rw [hset]
  have hli : LinearIndependent K (fun i : S ↦ b i.1) :=
    b.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [finrank_span_eq_card hli, Fintype.card_subtype]

/-- Two real tuples with identical cumulative distribution functions have the same sum under any
function `g : ℝ → ℝ`. -/
theorem sum_comp_eq_of_card_le_eq {n : ℕ} {w w' : Fin n → ℝ}
    (hcard : ∀ t : ℝ, (Finset.univ.filter fun i ↦ w i ≤ t).card =
      (Finset.univ.filter fun i ↦ w' i ≤ t).card)
    (g : ℝ → ℝ) : ∑ i : Fin n, g (w i) = ∑ i : Fin n, g (w' i) := by
  classical
  let A : Finset ℝ := Finset.univ.image w ∪ Finset.univ.image w'
  have hfib (a : ℝ) :
      (Finset.univ.filter fun i ↦ w i = a).card =
        (Finset.univ.filter fun i ↦ w' i = a).card := by
    let B := A.filter fun x ↦ x < a
    have hlt_eq : (Finset.univ.filter fun i ↦ w i < a).card =
        (Finset.univ.filter fun i ↦ w' i < a).card := by
      by_cases hB : B.Nonempty
      · let m := B.max' hB
        have hm_lt : m < a := (Finset.mem_filter.mp (Finset.max'_mem B hB)).2
        have h1 : (Finset.univ.filter fun i ↦ w i < a) = Finset.univ.filter fun i ↦ w i ≤ m := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hi
            exact Finset.le_max' B (w i) (Finset.mem_filter.mpr
              ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hi⟩)
          · intro hi; exact hi.trans_lt hm_lt
        have h2 : (Finset.univ.filter fun i ↦ w' i < a) = Finset.univ.filter fun i ↦ w' i ≤ m := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hi
            exact Finset.le_max' B (w' i) (Finset.mem_filter.mpr
              ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hi⟩)
          · intro hi; exact hi.trans_lt hm_lt
        rw [h1, h2, hcard m]
      · rw [Finset.not_nonempty_iff_eq_empty] at hB
        have h1 : (Finset.univ.filter fun i ↦ w i < a) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          have hmem : w i ∈ B := Finset.mem_filter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
              (Finset.mem_filter.mp hi).2⟩
          rw [hB] at hmem; exact Finset.notMem_empty _ hmem
        have h2 : (Finset.univ.filter fun i ↦ w' i < a) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          have hmem : w' i ∈ B := Finset.mem_filter.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
              (Finset.mem_filter.mp hi).2⟩
          rw [hB] at hmem; exact Finset.notMem_empty _ hmem
        rw [h1, h2]
    have hsplit (u : Fin n → ℝ) :
        (Finset.univ.filter fun i ↦ u i ≤ a).card =
          (Finset.univ.filter fun i ↦ u i < a).card +
          (Finset.univ.filter fun i ↦ u i = a).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        exact le_iff_lt_or_eq
      · rw [Finset.disjoint_left]
        intro i h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        linarith
    have h1 := hsplit w
    have h2 := hsplit w'
    have h3 := hcard a
    omega
  have hsum_eq (u : Fin n → ℝ) (hu : ∀ i, u i ∈ A) :
      ∑ i : Fin n, g (u i) =
        ∑ a ∈ A, ((Finset.univ.filter fun i ↦ u i = a).card : ℝ) * g a := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := A) (g := u)
      (fun i _ ↦ hu i) (fun i ↦ g (u i))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hconst : ∑ i ∈ Finset.univ.filter (fun i ↦ u i = a), g (u i) =
        ∑ _i ∈ Finset.univ.filter (fun i ↦ u i = a), g a :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq w fun i ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
    hsum_eq w' fun i ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
  refine Finset.sum_congr rfl fun a _ ↦ by rw [hfib a]

/-- The $\ell^1$ norm $\sum_i w_i$ of a weighted filtration, independent of adapted basis. -/
noncomputable def WeightedFiltration.l1Norm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (F : WeightedFiltration K V) : ℝ :=
  ∑ i : Fin (Module.finrank K V), Classical.choose (Classical.choose_spec F.exists_adapted) i

/-- The squared $\ell^2$ norm $\sum_i w_i^2$ of a weighted filtration, independent of adapted
basis. -/
noncomputable def WeightedFiltration.l2NormSq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (F : WeightedFiltration K V) : ℝ :=
  ∑ i : Fin (Module.finrank K V), (Classical.choose (Classical.choose_spec F.exists_adapted) i) ^ 2

theorem WeightedFiltration.l1Norm_eq_sum {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {F : WeightedFiltration K V}
    {b : Module.Basis (Fin (Module.finrank K V)) K V} {w : Fin (Module.finrank K V) → ℝ}
    (had : IsAdaptedBasis F b w) :
    F.l1Norm = ∑ i : Fin (Module.finrank K V), w i := by
  let w₀ := Classical.choose (Classical.choose_spec F.exists_adapted)
  have had₀ : IsAdaptedBasis F (Classical.choose F.exists_adapted) w₀ :=
    Classical.choose_spec (Classical.choose_spec F.exists_adapted)
  change ∑ i, w₀ i = ∑ i, w i
  exact sum_comp_eq_of_card_le_eq
    (fun t ↦ (finrank_sub_eq_card_le had₀ t).symm.trans (finrank_sub_eq_card_le had t)) id

theorem WeightedFiltration.l2NormSq_eq_sum {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {F : WeightedFiltration K V}
    {b : Module.Basis (Fin (Module.finrank K V)) K V} {w : Fin (Module.finrank K V) → ℝ}
    (had : IsAdaptedBasis F b w) :
    F.l2NormSq = ∑ i : Fin (Module.finrank K V), (w i) ^ 2 := by
  let w₀ := Classical.choose (Classical.choose_spec F.exists_adapted)
  have had₀ : IsAdaptedBasis F (Classical.choose F.exists_adapted) w₀ :=
    Classical.choose_spec (Classical.choose_spec F.exists_adapted)
  change ∑ i, (w₀ i) ^ 2 = ∑ i, (w i) ^ 2
  exact sum_comp_eq_of_card_le_eq
    (fun t ↦ (finrank_sub_eq_card_le had₀ t).symm.trans (finrank_sub_eq_card_le had t))
    (fun x ↦ x ^ 2)

/-- **Common adapted basis for two filtrations (Jordan–Hölder/Bruhat decomposition)**:
any two weighted filtrations `F` and `F'` on a finite-dimensional vector space admit a single
basis adapted simultaneously to both. -/
theorem exists_common_adapted_basis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (F F' : WeightedFiltration K V) :
    ∃ (b : Module.Basis (Fin (Module.finrank K V)) K V)
      (w w' : Fin (Module.finrank K V) → ℝ),
      IsAdaptedBasis F b w ∧ IsAdaptedBasis F' b w' := by
  classical
  obtain ⟨b₁, w₁, hw₁, hsub₁⟩ := F.exists_adapted
  obtain ⟨b₂, w₂, hw₂, hsub₂⟩ := F'.exists_adapted
  by_cases hdim : Module.finrank K V = 0
  · refine ⟨b₁, w₁, w₂, ⟨hw₁, hsub₁⟩, ⟨hw₂, fun t ↦ ?_⟩⟩
    have hV : Subsingleton V := Module.finrank_zero_iff.mp hdim
    exact Subsingleton.elim _ _
  have hpos : 0 < Module.finrank K V := Nat.pos_of_ne_zero hdim
  let S : Finset ℝ := Finset.univ.image w₁ ∪ Finset.univ.image w₂
  have hS_ne : S.Nonempty :=
    ⟨w₁ ⟨0, hpos⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let p := S.card
  have hp : 0 < p := Finset.card_pos.mpr hS_ne
  let t : Fin p ↪o ℝ := S.orderEmbOfFin rfl
  have ht_mem (k : Fin p) : t k ∈ S := Finset.orderEmbOfFin_mem S rfl k
  have ht_Icc (k : Fin p) : t k ∈ Set.Icc (0 : ℝ) 1 := by
    rcases Finset.mem_union.mp (ht_mem k) with h1 | h2
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1; exact hi ▸ hw₁ i
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h2; exact hi ▸ hw₂ i
  let A : Fin (p + 1) → Submodule K V := fun k ↦
    if h : k.val = 0 then ⊥ else F.sub (t ⟨k.val - 1, by omega⟩)
  let B : Fin (p + 1) → Submodule K V := fun k ↦
    if h : k.val = 0 then ⊥ else F'.sub (t ⟨k.val - 1, by omega⟩)
  have hA_mono : Monotone A := by
    intro a b hab
    dsimp only [A]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact bot_le
    · omega
    · exact F.monotone (t.monotone (by simp only [Fin.le_def]; omega))
  have hB_mono : Monotone B := by
    intro a b hab
    dsimp only [B]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact bot_le
    · omega
    · exact F'.monotone (t.monotone (by simp only [Fin.le_def]; omega))
  have hA_last : A (Fin.last p) = ⊤ := by
    have hne : (Fin.last p).val ≠ 0 := by simp; omega
    have hAeq : A (Fin.last p) = F.sub (t ⟨p - 1, by omega⟩) := by
      dsimp only [A]; split_ifs with h0
      · exact absurd h0 hne
      · rfl
    rw [hAeq, hsub₁]
    have hrange : {v : V | ∃ i, w₁ i ≤ t ⟨p - 1, by omega⟩ ∧ b₁ i = v} = Set.range b₁ := by
      ext v; constructor
      · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        have hmem : w₁ i ∈ Set.range t := by
          rw [Finset.range_orderEmbOfFin S rfl]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        obtain ⟨k, hk⟩ := hmem
        refine ⟨i, ?_, rfl⟩
        rw [← hk]
        exact t.monotone (by simp only [Fin.le_def]; omega)
    rw [hrange, b₁.span_eq]
  have hB_last : B (Fin.last p) = ⊤ := by
    have hne : (Fin.last p).val ≠ 0 := by simp; omega
    have hBeq : B (Fin.last p) = F'.sub (t ⟨p - 1, by omega⟩) := by
      dsimp only [B]; split_ifs with h0
      · exact absurd h0 hne
      · rfl
    rw [hBeq, hsub₂]
    have hrange : {v : V | ∃ i, w₂ i ≤ t ⟨p - 1, by omega⟩ ∧ b₂ i = v} = Set.range b₂ := by
      ext v; constructor
      · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        have hmem : w₂ i ∈ Set.range t := by
          rw [Finset.range_orderEmbOfFin S rfl]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        obtain ⟨k, hk⟩ := hmem
        refine ⟨i, ?_, rfl⟩
        rw [← hk]
        exact t.monotone (by simp only [Fin.le_def]; omega)
    rw [hrange, b₂.span_eq]
  let M (a b : Fin p) : Submodule K V := A a.succ ⊓ B b.succ
  let N (a b : Fin p) : Submodule K V :=
    (A a.castSucc ⊓ B b.succ) ⊔ (A a.succ ⊓ B b.castSucc)
  have hNM (a b : Fin p) : N a b ≤ M a b :=
    sup_le (inf_le_inf_right _ (hA_mono (Fin.castSucc_le_succ a)))
      (inf_le_inf_left _ (hB_mono (Fin.castSucc_le_succ b)))
  have hcompl_ex (a b : Fin p) :
      ∃ C : Submodule K V, C ≤ M a b ∧ C ⊔ N a b = M a b ∧ Disjoint C (N a b) := by
    obtain ⟨Csub, hC⟩ := Submodule.exists_isCompl ((N a b).comap (M a b).subtype)
    refine ⟨Csub.map (M a b).subtype, Submodule.map_subtype_le _ _, ?_, ?_⟩
    · have h1 : Csub.map (M a b).subtype ⊔ ((N a b).comap (M a b).subtype).map (M a b).subtype =
          (Csub ⊔ (N a b).comap (M a b).subtype).map (M a b).subtype :=
        (Submodule.map_sup _ _ _).symm
      rw [Submodule.map_comap_eq_of_le ((Submodule.range_subtype (M a b)).symm ▸ hNM a b)] at h1
      rw [h1, sup_comm, hC.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
    · rw [Submodule.disjoint_def]
      rintro v ⟨⟨x, hxM⟩, hxC, rfl⟩ hvN
      have hxN : (⟨x, hxM⟩ : M a b) ∈ (N a b).comap (M a b).subtype := hvN
      have hbot : (⟨x, hxM⟩ : M a b) ∈ (N a b).comap (M a b).subtype ⊓ Csub := ⟨hxN, hxC⟩
      rw [hC.inf_eq_bot, Submodule.mem_bot] at hbot
      exact congrArg Subtype.val hbot
  choose C hCM hCsup hCdisj using hcompl_ex
  -- Span identity: `⨆_{a' < a, b' < b} C a' b' = A a ⊓ B b`.
  have hspan_grid : ∀ (s : ℕ) (a b : Fin (p + 1)), a.val + b.val = s →
      (⨆ ab ∈ Finset.univ.filter (fun ab : Fin p × Fin p ↦ ab.1.val < a.val ∧ ab.2.val < b.val),
        C ab.1 ab.2) = A a ⊓ B b := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro a b hab
      by_cases ha : a.val = 0
      · have hA0 : A a = ⊥ := by dsimp only [A]; simp [ha]
        rw [hA0, bot_inf_eq]
        have hf : Finset.univ.filter
            (fun ab : Fin p × Fin p ↦ ab.1.val < a.val ∧ ab.2.val < b.val) = ∅ := by
          ext ⟨x, y⟩; simp [ha]
        rw [hf]; simp
      · by_cases hb : b.val = 0
        · have hB0 : B b = ⊥ := by dsimp only [B]; simp [hb]
          rw [hB0, inf_bot_eq]
          have hf : Finset.univ.filter
              (fun ab : Fin p × Fin p ↦ ab.1.val < a.val ∧ ab.2.val < b.val) = ∅ := by
            ext ⟨x, y⟩; simp [hb]
          rw [hf]; simp
        · let a₀ : Fin p := ⟨a.val - 1, by omega⟩
          let b₀ : Fin p := ⟨b.val - 1, by omega⟩
          have ha_eq : a = a₀.succ := Fin.ext (by simp [a₀]; omega)
          have hb_eq : b = b₀.succ := Fin.ext (by simp [b₀]; omega)
          have ih1 := ih (a₀.castSucc.val + b₀.succ.val)
            (by simp only [a₀, b₀, Fin.val_castSucc, Fin.val_succ]; omega)
            a₀.castSucc b₀.succ rfl
          have ih2 := ih (a₀.succ.val + b₀.castSucc.val)
            (by simp only [a₀, b₀, Fin.val_castSucc, Fin.val_succ]; omega)
            a₀.succ b₀.castSucc rfl
          have hset_eq : Finset.univ.filter
              (fun ab : Fin p × Fin p ↦ ab.1.val < a₀.succ.val ∧ ab.2.val < b₀.succ.val) =
              insert (a₀, b₀)
                ((Finset.univ.filter fun ab : Fin p × Fin p ↦
                    ab.1.val < a₀.castSucc.val ∧ ab.2.val < b₀.succ.val) ∪
                 (Finset.univ.filter fun ab : Fin p × Fin p ↦
                    ab.1.val < a₀.succ.val ∧ ab.2.val < b₀.castSucc.val)) := by
            ext ⟨x, y⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_union, Prod.mk.injEq, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
            omega
          rw [ha_eq, hb_eq, hset_eq, Finset.iSup_insert, Finset.iSup_union, ih1, ih2]
          exact hCsup a₀ b₀
  -- Independence of the grid submodules `C a b`.
  have hindep : ∀ x : Fin p × Fin p → V, (∀ ab, x ab ∈ C ab.1 ab.2) →
      ∑ ab, x ab = 0 → ∀ ab, x ab = 0 := by
    intro x hx hsum ab
    by_contra hne
    let Snz := Finset.univ.filter fun q : Fin p × Fin p ↦ x q ≠ 0
    have hSnz : Snz.Nonempty := ⟨ab, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
    let a₀ : Fin p := (Snz.image Prod.fst).max' (hSnz.image Prod.fst)
    let Snz_a := Snz.filter fun q ↦ q.1 = a₀
    have hSnz_a : Snz_a.Nonempty := by
      obtain ⟨q, hq, hqa⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hSnz.image Prod.fst))
      exact ⟨q, Finset.mem_filter.mpr ⟨hq, hqa⟩⟩
    let b₀ : Fin p := (Snz_a.image Prod.snd).max' (hSnz_a.image Prod.snd)
    have hmax_mem : (a₀, b₀) ∈ Snz := by
      obtain ⟨q, hq, hqb⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hSnz_a.image Prod.snd))
      have hqa := (Finset.mem_filter.mp hq).2
      have hq_eq : q = (a₀, b₀) := Prod.ext hqa hqb
      exact hq_eq ▸ (Finset.mem_filter.mp hq).1
    have hx_ne : x (a₀, b₀) ≠ 0 := (Finset.mem_filter.mp hmax_mem).2
    have hsum_nz : ∑ q ∈ Snz, x q = 0 := by
      rw [← hsum]
      exact (Finset.sum_subset (Finset.subset_univ Snz) fun q _ hq ↦ by
        by_contra hq0; exact hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq0⟩))
    let S_lt := Snz.filter fun q ↦ q.1 < a₀
    let S_same := Snz.filter fun q ↦ q.1 = a₀ ∧ q.2 < b₀
    have hpart : Snz = insert (a₀, b₀) (S_lt ∪ S_same) := by
      ext q
      simp only [Finset.mem_insert, Finset.mem_union, S_lt, S_same, Finset.mem_filter]
      constructor
      · intro hq
        have hle_a : q.1 ≤ a₀ := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hq)
        rcases hle_a.lt_or_eq with hlt | heq
        · exact Or.inr (Or.inl ⟨hq, hlt⟩)
        · have hqa : q ∈ Snz_a := Finset.mem_filter.mpr ⟨hq, heq⟩
          have hle_b : q.2 ≤ b₀ := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hqa)
          rcases hle_b.lt_or_eq with hltb | heqb
          · exact Or.inr (Or.inr ⟨hq, heq, hltb⟩)
          · exact Or.inl (Prod.ext heq heqb)
      · rintro (rfl | ⟨hq, _⟩ | ⟨hq, _⟩)
        · exact hmax_mem
        · exact hq
        · exact hq
    have hnotmem : (a₀, b₀) ∉ S_lt ∪ S_same := by
      simp [S_lt, S_same]
    have hdisj_S : Disjoint S_lt S_same := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2.1
      exact (ne_of_lt ‹_›) ‹_›
    rw [hpart, Finset.sum_insert hnotmem, Finset.sum_union hdisj_S] at hsum_nz
    have hSlt_A : ∑ q ∈ S_lt, x q ∈ A a₀.castSucc := by
      refine Submodule.sum_mem _ fun q hq ↦ ?_
      have hqlt : q.1 < a₀ := (Finset.mem_filter.mp hq).2
      have hmem : x q ∈ A q.1.succ := (hCM q.1 q.2 (hx q)).1
      exact hA_mono (by simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; exact hqlt) hmem
    have hSsame_N : ∑ q ∈ S_same, x q ∈ A a₀.succ ⊓ B b₀.castSucc := by
      refine Submodule.sum_mem _ fun q hq ↦ ?_
      have hqa : q.1 = a₀ := (Finset.mem_filter.mp hq).2.1
      have hqb : q.2 < b₀ := (Finset.mem_filter.mp hq).2.2
      have hmem := hCM q.1 q.2 (hx q)
      refine ⟨hqa ▸ hmem.1, hB_mono
        (by simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; exact hqb) hmem.2⟩
    have hSlt_B : ∑ q ∈ S_lt, x q ∈ B b₀.succ := by
      have heq : ∑ q ∈ S_lt, x q = -(x (a₀, b₀) + ∑ q ∈ S_same, x q) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← hsum_nz]; abel
      rw [heq]
      exact Submodule.neg_mem _ (Submodule.add_mem _ (hCM a₀ b₀ (hx (a₀, b₀))).2
        (hB_mono (Fin.castSucc_le_succ b₀) hSsame_N.2))
    have hNmem : x (a₀, b₀) ∈ N a₀ b₀ := by
      have heq : x (a₀, b₀) = -((∑ q ∈ S_lt, x q) + ∑ q ∈ S_same, x q) := by
        apply eq_neg_of_add_eq_zero_left
        exact hsum_nz
      rw [heq]
      exact Submodule.neg_mem _ (Submodule.add_mem _
        (Submodule.mem_sup_left ⟨hSlt_A, hSlt_B⟩) (Submodule.mem_sup_right hSsame_N))
    have hzero : x (a₀, b₀) = 0 :=
      Submodule.disjoint_def.mp (hCdisj a₀ b₀) _ (hx (a₀, b₀)) hNmem
    exact hx_ne hzero
  -- Assemble a basis of `V` from bases of each `C a b`.
  let dC (ab : Fin p × Fin p) : ℕ := Module.finrank K (C ab.1 ab.2)
  let bc (ab : Fin p × Fin p) : Module.Basis (Fin (dC ab)) K (C ab.1 ab.2) :=
    Module.finBasis K (C ab.1 ab.2)
  let ι := Σ ab : Fin p × Fin p, Fin (dC ab)
  let vfam : ι → V := fun ⟨ab, j⟩ ↦ (bc ab j : V)
  have hli : LinearIndependent K vfam := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum0 : ∑ ab : Fin p × Fin p, ∑ j : Fin (dC ab), c ⟨ab, j⟩ • (bc ab j : V) = 0 := by
      rw [← Fintype.sum_sigma (fun x : ι ↦ c x • vfam x)]
      exact hc
    have hterm_mem (ab : Fin p × Fin p) :
        ∑ j : Fin (dC ab), c ⟨ab, j⟩ • (bc ab j : V) ∈ C ab.1 ab.2 :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bc ab j).2
    have hzero_ab := hindep (fun ab ↦ ∑ j : Fin (dC ab), c ⟨ab, j⟩ • (bc ab j : V))
      hterm_mem hsum0
    rintro ⟨ab, j⟩
    have hab0 : ∑ j' : Fin (dC ab), c ⟨ab, j'⟩ • bc ab j' = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      exact hzero_ab ab
    exact Fintype.linearIndependent_iff.mp (bc ab).linearIndependent (fun j' ↦ c ⟨ab, j'⟩) hab0 j
  have hspan_top : Submodule.span K (Set.range vfam) = ⊤ := by
    have hgrid_top := hspan_grid (p + p) (Fin.last p) (Fin.last p) rfl
    rw [hA_last, hB_last, top_inf_eq] at hgrid_top
    rw [← hgrid_top]
    have hfilt : Finset.univ.filter
        (fun ab : Fin p × Fin p ↦ ab.1.val < (Fin.last p).val ∧ ab.2.val < (Fin.last p).val) =
        Finset.univ := by
      ext ⟨a, b⟩; simp
    rw [hfilt]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨⟨ab, j⟩, rfl⟩
      exact Submodule.mem_iSup_of_mem ab
        (Submodule.mem_iSup_of_mem (Finset.mem_univ _) (bc ab j).2)
    · refine iSup₂_le fun ab _ ↦ ?_
      rw [← Submodule.range_subtype (C ab.1 ab.2), LinearMap.range_eq_map,
        ← (bc ab).span_eq, Submodule.map_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨⟨ab, j⟩, rfl⟩
  let b_sig : Module.Basis ι K V := Module.Basis.mk hli hspan_top.ge
  have hcard_ι : Fintype.card ι = Module.finrank K V :=
    (Module.finrank_eq_card_basis b_sig).symm
  let eqv : ι ≃ Fin (Module.finrank K V) := Fintype.equivFinOfCardEq hcard_ι
  let b_common : Module.Basis (Fin (Module.finrank K V)) K V := b_sig.reindex eqv
  let w_common : Fin (Module.finrank K V) → ℝ := fun idx ↦ t (eqv.symm idx).1.1
  let w'_common : Fin (Module.finrank K V) → ℝ := fun idx ↦ t (eqv.symm idx).1.2
  have hspan_block (a b : Fin (p + 1)) :
      Submodule.span K {v : V | ∃ idx : Fin (Module.finrank K V),
        (eqv.symm idx).1.1.val < a.val ∧ (eqv.symm idx).1.2.val < b.val ∧ b_common idx = v} =
      A a ⊓ B b := by
    rw [← hspan_grid (a.val + b.val) a b rfl]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨idx, ha, hb, rfl⟩
      let u := eqv.symm idx
      have hmem : b_common idx ∈ C u.1.1 u.1.2 := by
        rw [show b_common idx = vfam u by simp [b_common, b_sig, u]]
        exact (bc u.1 u.2).2
      exact Submodule.mem_iSup_of_mem u.1
        (Submodule.mem_iSup_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb⟩) hmem)
    · refine iSup₂_le fun ab hab ↦ ?_
      have hab' := (Finset.mem_filter.mp hab).2
      rw [← Submodule.range_subtype (C ab.1 ab.2), LinearMap.range_eq_map,
        ← (bc ab).span_eq, Submodule.map_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      refine ⟨eqv ⟨ab, j⟩, by simpa using hab'.1, by simpa using hab'.2, ?_⟩
      simp [b_common, b_sig, vfam]
  refine ⟨b_common, w_common, w'_common, ⟨fun idx ↦ ht_Icc _, fun r ↦ ?_⟩,
    ⟨fun idx ↦ ht_Icc _, fun r ↦ ?_⟩⟩
  · -- Adaptedness to `F`:
    by_cases hlt : r < t ⟨0, hp⟩
    · have hFr : F.sub r = ⊥ := by
        rw [hsub₁ r]
        have hempty : {v : V | ∃ i, w₁ i ≤ r ∧ b₁ i = v} = ∅ := by
          ext v
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro i hi _
          have hmem : w₁ i ∈ Set.range t := by
            rw [Finset.range_orderEmbOfFin S rfl]
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          obtain ⟨k, hk⟩ := hmem
          have hk0 : t ⟨0, hp⟩ ≤ t k := t.monotone (show (⟨0, hp⟩ : Fin p) ≤ k from Nat.zero_le _)
          linarith
        rw [hempty, Submodule.span_empty]
      have hempty' : {v : V | ∃ idx, w_common idx ≤ r ∧ b_common idx = v} = ∅ := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro idx hi _
        have hk0 : t ⟨0, hp⟩ ≤ t (eqv.symm idx).1.1 :=
          t.monotone (show (⟨0, hp⟩ : Fin p) ≤ _ from Nat.zero_le _)
        linarith
      rw [hFr, hempty', Submodule.span_empty]
    · push Not at hlt
      let K_le := Finset.univ.filter fun k : Fin p ↦ t k ≤ r
      have hK_ne : K_le.Nonempty := ⟨⟨0, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      let k₀ : Fin p := K_le.max' hK_ne
      have hk₀_le : t k₀ ≤ r := (Finset.mem_filter.mp (Finset.max'_mem K_le hK_ne)).2
      have hk₀_iff (k : Fin p) : t k ≤ r ↔ k.val < k₀.succ.val := by
        constructor
        · intro hk
          have hle : k ≤ k₀ := Finset.le_max' K_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
          simp only [Fin.val_succ]; exact Nat.lt_succ_of_le hle
        · intro hk
          have hle : k ≤ k₀ := Nat.lt_succ_iff.mp hk
          exact (t.monotone hle).trans hk₀_le
      have hFr : F.sub r = A k₀.succ := by
        have hAeq : A k₀.succ = F.sub (t k₀) := by dsimp only [A]; simp
        rw [hAeq, hsub₁ r, hsub₁ (t k₀)]
        congr 1; ext v; constructor
        · rintro ⟨i, hi, rfl⟩
          have hmem : w₁ i ∈ Set.range t := by
            rw [Finset.range_orderEmbOfFin S rfl]
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          obtain ⟨k, hk⟩ := hmem
          refine ⟨i, ?_, rfl⟩
          rw [← hk] at hi ⊢
          exact t.monotone (Nat.lt_succ_iff.mp ((hk₀_iff k).mp hi))
        · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi.trans hk₀_le, rfl⟩
      rw [hFr, ← inf_top_eq (A k₀.succ), ← hB_last, ← hspan_block k₀.succ (Fin.last p)]
      congr 1; ext v
      simp only [Set.mem_ofPred_eq, w_common, Fin.val_last]
      exact exists_congr fun idx ↦ by
        simp only [hk₀_iff, (eqv.symm idx).1.2.isLt, true_and]
  · -- Adaptedness to `F'`:
    by_cases hlt : r < t ⟨0, hp⟩
    · have hFr : F'.sub r = ⊥ := by
        rw [hsub₂ r]
        have hempty : {v : V | ∃ i, w₂ i ≤ r ∧ b₂ i = v} = ∅ := by
          ext v
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro i hi _
          have hmem : w₂ i ∈ Set.range t := by
            rw [Finset.range_orderEmbOfFin S rfl]
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          obtain ⟨k, hk⟩ := hmem
          have hk0 : t ⟨0, hp⟩ ≤ t k := t.monotone (show (⟨0, hp⟩ : Fin p) ≤ k from Nat.zero_le _)
          linarith
        rw [hempty, Submodule.span_empty]
      have hempty' : {v : V | ∃ idx, w'_common idx ≤ r ∧ b_common idx = v} = ∅ := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro idx hi _
        have hk0 : t ⟨0, hp⟩ ≤ t (eqv.symm idx).1.2 :=
          t.monotone (show (⟨0, hp⟩ : Fin p) ≤ _ from Nat.zero_le _)
        linarith
      rw [hFr, hempty', Submodule.span_empty]
    · push Not at hlt
      let K_le := Finset.univ.filter fun k : Fin p ↦ t k ≤ r
      have hK_ne : K_le.Nonempty := ⟨⟨0, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      let k₀ : Fin p := K_le.max' hK_ne
      have hk₀_le : t k₀ ≤ r := (Finset.mem_filter.mp (Finset.max'_mem K_le hK_ne)).2
      have hk₀_iff (k : Fin p) : t k ≤ r ↔ k.val < k₀.succ.val := by
        constructor
        · intro hk
          have hle : k ≤ k₀ := Finset.le_max' K_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
          simp only [Fin.val_succ]; exact Nat.lt_succ_of_le hle
        · intro hk
          have hle : k ≤ k₀ := Nat.lt_succ_iff.mp hk
          exact (t.monotone hle).trans hk₀_le
      have hFr : F'.sub r = B k₀.succ := by
        have hBeq : B k₀.succ = F'.sub (t k₀) := by dsimp only [B]; simp
        rw [hBeq, hsub₂ r, hsub₂ (t k₀)]
        congr 1; ext v; constructor
        · rintro ⟨i, hi, rfl⟩
          have hmem : w₂ i ∈ Set.range t := by
            rw [Finset.range_orderEmbOfFin S rfl]
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          obtain ⟨k, hk⟩ := hmem
          refine ⟨i, ?_, rfl⟩
          rw [← hk] at hi ⊢
          exact t.monotone (Nat.lt_succ_iff.mp ((hk₀_iff k).mp hi))
        · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi.trans hk₀_le, rfl⟩
      rw [hFr, ← top_inf_eq (B k₀.succ), ← hA_last, ← hspan_block (Fin.last p) k₀.succ]
      congr 1; ext v
      simp only [Set.mem_ofPred_eq, w'_common, Fin.val_last]
      exact exists_congr fun idx ↦ by
        simp only [hk₀_iff, (eqv.symm idx).1.1.isLt, true_and]

end WeightedFiltrations

end Papers.arxiv_2210_01183
