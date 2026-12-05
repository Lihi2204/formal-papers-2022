module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kenichi Bannai and Makiko Sasada, "Varadhan's Decomposition of Shift-Invariant Closed Uniform Forms
for Large Scale Interacting Systems on General Crystal Lattices", arXiv:2208.14917 (v1),
https://arxiv.org/abs/2208.14917v1. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2208_14917.PairingIndependence

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dimension-1 Order Dependence Counterexample for Local Pairings

Exhibits a concrete `dim = 1` counterexample (`exists_dim_one_localPairing_ne`) to order-free
well-definedness of `localPairing` over separated block balls (`\label{def: pairing}` in
`arXiv:2208.14917v1`, §3.1): on `euclideanCrystalLattice 1` with `multiSpeciesExclusion 2`
(`base = 0 : Fin 3`), the pairwise signed-charge function `asymPairFn` has `1`-uniform
differential (`isRUniformForm_one_asymPairFn`), yet `localPairing` yields `1` on
`(B(0, 0), B(10, 0))` and `-1` on `(B(10, 0), B(0, 0))` for single-particle charges `1, 2`.
-/

@[expose] public section
namespace Papers.arxiv_2208_14917
open SymMultigraph Multiplicative

section DimOneCounterexample

private def pairWeight (s₁ s₂ : Fin 3) : ℝ :=
  if s₁ = 1 ∧ s₂ = 2 then 1 else if s₁ = 2 ∧ s₂ = 1 then -1 else 0

@[simp] private lemma pairWeight_zero_left (s : Fin 3) : pairWeight 0 s = 0 := by
  fin_cases s <;> simp [pairWeight]

@[simp] private lemma pairWeight_zero_right (s : Fin 3) : pairWeight s 0 = 0 := by
  fin_cases s <;> simp [pairWeight]

private noncomputable def asymPairFn
    (η : PointedConfig (Fin 3) 0 (euclideanCrystalLattice 1 Nat.one_pos).toSymMultigraph.V) : ℝ :=
  ∑ x ∈ η.support, ∑ y ∈ η.support, if x 0 < y 0 then pairWeight (η x) (η y) else 0

private lemma asymPairFn_eq_sum_of_support_subset
    (η : PointedConfig (Fin 3) 0 (euclideanCrystalLattice 1 Nat.one_pos).toSymMultigraph.V)
    {U : Finset (euclideanCrystalLattice 1 Nat.one_pos).toSymMultigraph.V}
    (hU : η.support ⊆ U) :
    asymPairFn η = ∑ x ∈ U, ∑ y ∈ U, if x 0 < y 0 then pairWeight (η x) (η y) else 0 := by
  classical
  rw [asymPairFn]
  have h1 : ∀ x ∈ η.support,
      (∑ y ∈ η.support, if x 0 < y 0 then pairWeight (η x) (η y) else 0) =
      (∑ y ∈ U, if x 0 < y 0 then pairWeight (η x) (η y) else 0) := fun x _ ↦
    Finset.sum_subset hU fun y _ hy ↦ by
      have hy0 : η y = 0 := not_ne_iff.mp (mt PointedConfig.mem_support.mpr hy)
      simp [hy0]
  rw [Finset.sum_congr rfl h1]
  exact Finset.sum_subset hU fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by
    have hx0 : η x = 0 := not_ne_iff.mp (mt PointedConfig.mem_support.mpr hx)
    simp [hx0]

private lemma asymPairFn_pointedTransition_sub (η : PointedConfig (Fin 3) 0 (Fin 1 → ℤ))
    (e : (euclideanMultigraph 1).E) :
    asymPairFn ((multiSpeciesExclusion 2).pointedTransition 0 (euclideanMultigraph 1) η e) -
      asymPairFn η =
      if e.1.1 0 < e.1.2 0 then pairWeight (η e.1.2) (η e.1.1) - pairWeight (η e.1.1) (η e.1.2)
      else if e.1.2 0 < e.1.1 0 then pairWeight (η e.1.1) (η e.1.2) - pairWeight (η e.1.2) (η e.1.1)
      else 0 := by
  classical
  let X := euclideanMultigraph 1
  let η' : PointedConfig (Fin 3) 0 (Fin 1 → ℤ) :=
    (multiSpeciesExclusion 2).pointedTransition 0 X η e
  let a : Fin 1 → ℤ := e.1.1
  let b : Fin 1 → ℤ := e.1.2
  have he : (a 0 - b 0).natAbs = 1 := by
    have := e.2
    simpa only [Fin.sum_univ_one] using this
  have hab : a ≠ b := fun h ↦ by
    have h0 : a 0 = b 0 := congrFun h 0
    rw [h0] at he; simp at he
  have hη' : ∀ z : Fin 1 → ℤ, η' z = η (Equiv.swap a b z) := fun z ↦ by
    change (multiSpeciesExclusion 2).transition X η e z = _
    rw [multiSpeciesExclusion_transition (m := 2) X η e]
    refine congrArg η ?_
    change (@Equiv.swap (Fin 1 → ℤ) (Classical.decEq _) a b) z =
      (@Equiv.swap (Fin 1 → ℤ) inferInstance a b) z
    by_cases hza : z = a
    · subst hza
      exact (@Equiv.swap_apply_left _ (Classical.decEq _) a b).trans
        (@Equiv.swap_apply_left _ inferInstance a b).symm
    · by_cases hzb : z = b
      · subst hzb
        exact (@Equiv.swap_apply_right _ (Classical.decEq _) a b).trans
          (@Equiv.swap_apply_right _ inferInstance a b).symm
      · exact (@Equiv.swap_apply_of_ne_of_ne _ (Classical.decEq _) a b z hza hzb).trans
          (@Equiv.swap_apply_of_ne_of_ne _ inferInstance a b z hza hzb).symm
  let U : Finset (Fin 1 → ℤ) := insert a (insert b (η.support ∪ η'.support))
  have hU1 : η.support ⊆ U :=
    Finset.subset_union_left.trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
  have hU2 : η'.support ⊆ U :=
    Finset.subset_union_right.trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
  change asymPairFn η' - asymPairFn η = _
  rw [asymPairFn_eq_sum_of_support_subset η' hU2, asymPairFn_eq_sum_of_support_subset η hU1]
  let g' : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℝ := fun x y ↦
    if x 0 < y 0 then pairWeight (η' x) (η' y) else 0
  let g : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℝ := fun x y ↦
    if x 0 < y 0 then pairWeight (η x) (η y) else 0
  have haU : a ∈ U := Finset.mem_insert_self _ _
  have hbU : b ∈ U.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_insert_of_mem
    (Finset.mem_insert_self _ _)⟩
  let V := (U.erase a).erase b
  have hdecomp : ∀ F : (Fin 1 → ℤ) → (Fin 1 → ℤ) → ℝ,
      (∀ x, F x x = 0) →
      (∑ x ∈ U, ∑ y ∈ U, F x y) =
        F a b + F b a + (∑ x ∈ V, (F a x + F x a + F b x + F x b)) +
          ∑ x ∈ V, ∑ y ∈ V, F x y := by
    intro F hF
    have hsplit : ∀ h : (Fin 1 → ℤ) → ℝ,
        ∑ x ∈ U, h x = h a + h b + ∑ x ∈ V, h x := fun h ↦ by
      rw [← Finset.add_sum_erase U h haU, ← Finset.add_sum_erase (U.erase a) h hbU]; ring
    rw [hsplit (fun x ↦ ∑ y ∈ U, F x y)]
    have hA : ∑ y ∈ U, F a y = F a b + ∑ y ∈ V, F a y := by rw [hsplit (F a), hF a]; ring
    have hB : ∑ y ∈ U, F b y = F b a + ∑ y ∈ V, F b y := by rw [hsplit (F b), hF b]; ring
    have hRest : ∑ x ∈ V, ∑ y ∈ U, F x y =
        (∑ x ∈ V, (F x a + F x b)) + ∑ x ∈ V, ∑ y ∈ V, F x y := by
      rw [Finset.sum_congr rfl fun x _ ↦ hsplit (F x), Finset.sum_add_distrib,
        Finset.sum_add_distrib]
    rw [hA, hB, hRest]
    have hC : ∑ x ∈ V, (F a x + F x a + F b x + F x b) =
        ∑ x ∈ V, F a x + ∑ x ∈ V, F b x + ∑ x ∈ V, (F x a + F x b) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hC]; ring
  change (∑ x ∈ U, ∑ y ∈ U, g' x y) - (∑ x ∈ U, ∑ y ∈ U, g x y) = _
  rw [hdecomp g' (fun x ↦ by simp [g']), hdecomp g (fun x ↦ by simp [g])]
  have hVV : ∑ x ∈ V, ∑ y ∈ V, g' x y = ∑ x ∈ V, ∑ y ∈ V, g x y := by
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hyb : y ≠ b := (Finset.mem_erase.mp hy).1
    have hya : y ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
    simp [g', g, hη', Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hya hyb]
  have hmid : (∑ x ∈ V, (g' a x + g' x a + g' b x + g' x b)) =
      ∑ x ∈ V, (g a x + g x a + g b x + g x b) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hneq0 : x 0 ≠ a 0 ∧ x 0 ≠ b 0 := ⟨fun h ↦ hxa (funext fun i ↦ by
      rw [Subsingleton.elim i 0, h]), fun h ↦ hxb (funext fun i ↦ by
      rw [Subsingleton.elim i 0, h])⟩
    have hord_x : (a 0 < x 0 ↔ b 0 < x 0) ∧ (x 0 < a 0 ↔ x 0 < b 0) := by omega
    simp only [g', g, hη', Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hxa hxb, hord_x.1, hord_x.2]
    ring
  rw [hVV, hmid]
  have hab_cases : a 0 < b 0 ∨ b 0 < a 0 := by omega
  rcases hab_cases with hlt | hgt
  · simp only [g', g, hη', Equiv.swap_apply_left, Equiv.swap_apply_right, hlt, ↓reduceIte,
      not_lt.mpr hlt.le, a, b]
    ring
  · have hnlt : ¬ a 0 < b 0 := not_lt.mpr hgt.le
    simp only [g', g, hη', Equiv.swap_apply_left, Equiv.swap_apply_right, hnlt, hgt, ↓reduceIte,
      a, b]
    ring

private lemma isRUniformForm_one_asymPairFn :
    IsRUniformForm 1 (formDiff (multiSpeciesExclusion 2) 0
      (euclideanCrystalLattice 1 Nat.one_pos).toSymMultigraph asymPairFn) := by
  intro e η₁ η₂ hball
  simp only [ConfigForm.edgeComp_apply]
  change asymPairFn ((multiSpeciesExclusion 2).pointedTransition 0 (euclideanMultigraph 1) η₁ e) -
      asymPairFn η₁ =
    asymPairFn ((multiSpeciesExclusion 2).pointedTransition 0 (euclideanMultigraph 1) η₂ e) -
      asymPairFn η₂
  rw [asymPairFn_pointedTransition_sub η₁ e, asymPairFn_pointedTransition_sub η₂ e]
  have ho : η₁ e.1.1 = η₂ e.1.1 := hball e.1.1 ((euclideanMultigraph 1).mem_ball_self e.1.1 1)
  have ht : η₁ e.1.2 = η₂ e.1.2 := hball e.1.2 (mem_ball.mpr <|
    (euclideanMultigraph 1).edist_o_t_le_one e)
  rw [ho, ht]

/-- Counterexample in `dim = 1` showing that `localPairing` depends on the relative left-to-right
order of separated block balls: on `euclideanCrystalLattice 1` with `multiSpeciesExclusion 2`, the
function `asymPairFn` has `1`-uniform differential, yet `localPairing` evaluates to `1` on
`(B(0, 0), B(10, 0))` and `-1` on `(B(10, 0), B(0, 0))` at the standard particle evaluations
`α, β ∈ conservedImageCard 1`. -/
theorem exists_dim_one_localPairing_ne :
    ∃ (f : PointedConfig (Fin 3) 0 (euclideanCrystalLattice 1 Nat.one_pos).toSymMultigraph.V → ℝ)
      (C : BlockCoordinate (euclideanCrystalLattice 1 Nat.one_pos)
        (euclideanCrystalLattice 1 Nat.one_pos).dim)
      (x₁ x₂ : (euclideanCrystalLattice 1 Nat.one_pos).toSymMultigraph.V)
      (α β : Module.Dual ℝ (ConservedSubspace (multiSpeciesExclusion 2) 0)),
      IsRUniformForm 1 (formDiff (multiSpeciesExclusion 2) 0
        (euclideanCrystalLattice 1 Nat.one_pos).toSymMultigraph f) ∧
      C.IsEssentiallyEuclideanCoord ∧
      C.blockBall x₂ 0 ⊆ Set.univ \ C.blockSetBall (C.blockBall x₁ 0) 1 ∧
      C.blockBall x₁ 0 ⊆ Set.univ \ C.blockSetBall (C.blockBall x₂ 0) 1 ∧
      α ∈ conservedImageCard (multiSpeciesExclusion 2) 0 (C.blockBall x₁ 0).ncard ∧
      β ∈ conservedImageCard (multiSpeciesExclusion 2) 0 (C.blockBall x₂ 0).ncard ∧
      localPairing (multiSpeciesExclusion 2) 0 f (C.blockBall x₁ 0) (C.blockBall x₂ 0) α β ≠
        localPairing (multiSpeciesExclusion 2) 0 f (C.blockBall x₂ 0) (C.blockBall x₁ 0) α β := by
  classical
  let L := euclideanCrystalLattice 1 Nat.one_pos
  have hdim : L.dim = 1 := dim_euclideanCrystalLattice 1 Nat.one_pos
  let x₁ : L.toSymMultigraph.V := (fun _ ↦ 0 : Fin 1 → ℤ)
  let x₂ : L.toSymMultigraph.V := (fun _ ↦ 10 : Fin 1 → ℤ)
  let eAdd : (Fin L.dim → ℤ) ≃+ (Fin 1 → ℤ) :=
    { toFun := fun v i ↦ v (finCongr hdim.symm i)
      invFun := fun v j ↦ v (finCongr hdim j)
      left_inv := fun v ↦ funext fun j ↦ by simp
      right_inv := fun v ↦ funext fun i ↦ by simp
      map_add' := fun _ _ ↦ rfl }
  let eG : Multiplicative (Fin L.dim → ℤ) ≃* Multiplicative (Fin 1 → ℤ) :=
    MulEquiv.toAdditive.symm eAdd
  let C : BlockCoordinate L L.dim :=
    { subgrp := ⊤, finiteIndex := inferInstance, fundDom := {x₁}
      isFundamentalDomain :=
        ⟨fun x hx y hy ↦ by subst hx hy; exact ⟨.nil, fun _ h ↦ by cases h⟩,
        ⟨x₁, rfl⟩, fun x ↦ ⟨⟨ofAdd (x : Fin 1 → ℤ), trivial⟩,
          ⟨x₁, rfl, funext fun i ↦ by
            change toAdd (ofAdd (x : Fin 1 → ℤ)) i + (0 : ℤ) = (x : Fin 1 → ℤ) i
            rw [add_zero, toAdd_ofAdd]⟩,
          fun ⟨g, _⟩ ⟨y, hy, hyg⟩ ↦ Subtype.ext <| by
            subst hy
            have hyg' : toAdd g + (fun _ : Fin 1 ↦ (0 : ℤ)) = (x : Fin 1 → ℤ) := hyg
            have hadd : toAdd g = (x : Fin 1 → ℤ) := by
              ext i; have := congrFun hyg' i; simp only [Pi.add_apply, add_zero] at this; exact this
            apply toAdd.injective
            rw [hadd]
            exact (toAdd_ofAdd (x : Fin 1 → ℤ)).symm⟩⟩
      basisEquiv := eG.trans Subgroup.topEquiv.symm }
  have hcoord : ∀ z : L.toSymMultigraph.V, C.coord z = fun i ↦ z (finCongr hdim i) := fun z ↦ by
    rw [BlockCoordinate.coord_def]
    let g₀ : Multiplicative (Fin 1 → ℤ) := ofAdd (z : Fin 1 → ℤ)
    have hmem : (z : L.toSymMultigraph.V) ∈ (fun y ↦ L.action g₀ • y) '' {x₁} :=
      ⟨x₁, rfl, funext fun i ↦ by
        change toAdd g₀ i + (0 : ℤ) = z i
        rw [add_zero]; exact congrFun (toAdd_ofAdd (z : Fin 1 → ℤ)) i⟩
    have hoc : (C.isFundamentalDomain.orbitCoeff z : Multiplicative (Fin 1 → ℤ)) = g₀ :=
      congrArg Subtype.val ((C.isFundamentalDomain.2.2 z).choose_spec.2 ⟨g₀, trivial⟩ hmem).symm
    change toAdd (eG.symm (Subgroup.topEquiv (C.isFundamentalDomain.orbitCoeff z))) = _
    rw [Subgroup.topEquiv_apply, hoc]; rfl
  have hEE : C.IsEssentiallyEuclideanCoord := fun v w ↦ by
    let v' : L.toSymMultigraph.V := fun j ↦ v (finCongr hdim.symm j)
    let w' : L.toSymMultigraph.V := fun j ↦ w (finCongr hdim.symm j)
    have hv : C.coord v' = v := by ext i; rw [hcoord]; simp [v']
    have hw : C.coord w' = w := by ext i; rw [hcoord]; simp [w']
    have h1 : ∀ {a b : L.toSymMultigraph.V} (p : L.toSymMultigraph.Path a b),
        C.blockMultigraph.edist (C.coord a) (C.coord b) ≤ (p.length : ℕ∞) := by
      intro a b p; induction p with
      | nil => exact (edist_self _).le
      | cons eb ho ht q ih =>
          have hstep : C.blockMultigraph.edist (C.coord eb.1.1) (C.coord eb.1.2) ≤ 1 :=
            C.blockMultigraph.edist_o_t_le_one ⟨(C.coord eb.1.1, C.coord eb.1.2), eb, rfl, rfl⟩
          calc C.blockMultigraph.edist (C.coord _) (C.coord _)
              ≤ C.blockMultigraph.edist (C.coord _) (C.coord (L.toSymMultigraph.t eb)) +
                  C.blockMultigraph.edist (C.coord (L.toSymMultigraph.t eb)) (C.coord _) :=
                edist_triangle _ _ _
            _ ≤ 1 + (q.length : ℕ∞) := add_le_add (ho ▸ hstep) (ht ▸ ih)
            _ = ((Path.cons eb ho ht q).length : ℕ∞) := by
                rw [Path.length_cons]; push_cast; rw [add_comm]
    have h2 : ∀ {a b : C.blockMultigraph.V} (p : C.blockMultigraph.Path a b),
        (euclideanMultigraph L.dim).edist a b ≤ (p.length : ℕ∞) := by
      intro a b p; induction p with
      | nil => exact (edist_self _).le
      | cons eb ho ht q ih =>
          have hstep : (euclideanMultigraph L.dim).edist eb.1.1 eb.1.2 ≤ 1 := by
            obtain ⟨e, hoe, hte⟩ := eb.2
            have he1 : (euclideanMultigraph 1).edist e.1.1 e.1.2 ≤ 1 :=
              (euclideanMultigraph 1).edist_o_t_le_one e
            rw [edist_euclideanMultigraph] at he1 ⊢
            have hoe' : C.coord e.1.1 = eb.1.1 := hoe
            have hte' : C.coord e.1.2 = eb.1.2 := hte
            have hsum_e : ∑ i : Fin L.dim,
                (eb.1.1 i - eb.1.2 i).natAbs = ∑ i : Fin 1, (e.1.1 i - e.1.2 i).natAbs := by
              rw [← hoe', ← hte', hcoord e.1.1, hcoord e.1.2]
              exact (Equiv.sum_comp (finCongr hdim) fun j ↦ (e.1.1 j - e.1.2 j).natAbs)
            rw [hsum_e]; exact he1
          calc (euclideanMultigraph L.dim).edist _ _
              ≤ (euclideanMultigraph L.dim).edist _ (C.blockMultigraph.t eb) +
                  (euclideanMultigraph L.dim).edist (C.blockMultigraph.t eb) _ :=
                edist_triangle _ _ _
            _ ≤ 1 + (q.length : ℕ∞) := add_le_add (ho ▸ hstep) (ht ▸ ih)
            _ = ((Path.cons eb ho ht q).length : ℕ∞) := by
                rw [Path.length_cons]; push_cast; rw [add_comm]
    refine le_antisymm ?_ ?_
    · have hedL : C.blockMultigraph.edist (C.coord v') (C.coord w') ≤
          (euclideanMultigraph 1).edist v' w' := by
        change C.blockMultigraph.edist (C.coord v') (C.coord w') ≤ L.toSymMultigraph.edist v' w'
        rw [L.toSymMultigraph.edist_def v' w']; exact le_iInf fun p ↦ h1 p
      rw [hv, hw, edist_euclideanMultigraph] at hedL
      refine hedL.trans ?_
      rw [edist_euclideanMultigraph]
      have hsum : ∑ i : Fin 1, (v' i - w' i).natAbs = ∑ i : Fin L.dim, (v i - w i).natAbs :=
        Equiv.sum_comp (finCongr hdim.symm) (fun i ↦ (v i - w i).natAbs)
      rw [hsum]
    · change (euclideanMultigraph L.dim).edist v w ≤ C.blockMultigraph.edist v w
      rw [C.blockMultigraph.edist_def v w]; exact le_iInf fun p ↦ h2 p
  have hball_eq : ∀ z : L.toSymMultigraph.V, C.blockBall z 0 = {z} := fun z ↦ by
    ext y; rw [C.mem_blockBall]
    have hed : (C.blockDist z y : ℕ∞) = ∑ i : Fin L.dim, (C.coord z i - C.coord y i).natAbs := by
      rw [C.coe_blockDist_eq_blockEdist, BlockCoordinate.blockEdist_def, hEE,
        edist_euclideanMultigraph]
    have hnat : C.blockDist z y = ∑ i : Fin L.dim, (C.coord z i - C.coord y i).natAbs := by
      exact_mod_cast hed
    constructor
    · intro hle; have h0 : C.blockDist z y = 0 := Nat.eq_zero_of_le_zero hle
      rw [hnat, Finset.sum_eq_zero_iff] at h0
      have heq : C.coord z = C.coord y := funext fun i ↦ by
        have := h0 i (Finset.mem_univ i); omega
      exact funext fun j ↦ by
        have hc := congrFun heq (finCongr hdim.symm j)
        rw [hcoord z, hcoord y] at hc; simpa using hc.symm
    · intro hy; rw [hy, C.blockDist_self]
  have hsep12 : C.blockBall x₂ 0 ⊆ Set.univ \ C.blockSetBall (C.blockBall x₁ 0) 1 :=
    blockBall_subset_compl_blockSetBall_of_coord0 hEE <| by
      have h1 : C.coord x₁ ⟨0, L.rank_pos⟩ = 0 := by rw [hcoord x₁]
      have h2 : C.coord x₂ ⟨0, L.rank_pos⟩ = 10 := by rw [hcoord x₂]
      rw [h1, h2]; norm_num
  have hsep21 : C.blockBall x₁ 0 ⊆ Set.univ \ C.blockSetBall (C.blockBall x₂ 0) 1 :=
    fun y hy ↦ ⟨trivial, fun hm ↦ by
      obtain ⟨w, hw, hwy⟩ := C.mem_blockSetBall.mp hm
      exact (hsep12 hw).2 (C.mem_blockSetBall.mpr ⟨y, hy, C.blockDist_comm y w ▸ hwy⟩)⟩
  let α : Module.Dual ℝ (ConservedSubspace (multiSpeciesExclusion 2) 0) :=
    conservedEvalOn (multiSpeciesExclusion 2) {x₁} (PointedConfig.single x₁ 1)
  let β : Module.Dual ℝ (ConservedSubspace (multiSpeciesExclusion 2) 0) :=
    conservedEvalOn (multiSpeciesExclusion 2) {x₂} (PointedConfig.single x₂ 2)
  have hα_card : α ∈ conservedImageCard (multiSpeciesExclusion 2) 0 (C.blockBall x₁ 0).ncard := by
    rw [hball_eq x₁, Set.ncard_singleton]
    refine ⟨fun _ ↦ 1, LinearMap.ext fun ξ ↦ ?_⟩
    rw [conservedEvalFin_apply, Fin.sum_univ_one, conservedEvalOn_apply, conservedSumOn_eq_sum]
    have hs : (PointedConfig.single (base := (0 : Fin 3)) x₁ 1).support = {x₁} := by
      ext z; simp only [Finset.mem_singleton, PointedConfig.mem_support]
      by_cases hz : z = x₁ <;> simp [hz]
    have hf : ((PointedConfig.single (base := (0 : Fin 3)) x₁ 1).support.filter
        (· ∈ ({x₁} : Set L.toSymMultigraph.V))) = {x₁} := by
      rw [hs]; ext z; simp
    rw [hf, Finset.sum_singleton, PointedConfig.single_apply_self]
  have hβ_card : β ∈ conservedImageCard (multiSpeciesExclusion 2) 0 (C.blockBall x₂ 0).ncard := by
    rw [hball_eq x₂, Set.ncard_singleton]
    refine ⟨fun _ ↦ 2, LinearMap.ext fun ξ ↦ ?_⟩
    rw [conservedEvalFin_apply, Fin.sum_univ_one, conservedEvalOn_apply, conservedSumOn_eq_sum]
    have hs : (PointedConfig.single (base := (0 : Fin 3)) x₂ 2).support = {x₂} := by
      ext z; simp only [Finset.mem_singleton, PointedConfig.mem_support]
      by_cases hz : z = x₂ <;> simp [hz]
    have hf : ((PointedConfig.single (base := (0 : Fin 3)) x₂ 2).support.filter
        (· ∈ ({x₂} : Set L.toSymMultigraph.V))) = {x₂} := by
      rw [hs]; ext z; simp
    rw [hf, Finset.sum_singleton, PointedConfig.single_apply_self]
  have hIQ := isIrreduciblyQuantified_multiSpeciesExclusion 2
  have hdist12 : (1 : ℕ∞) < L.toSymMultigraph.setEdist (C.blockBall x₁ 0) (C.blockBall x₂ 0) :=
    (lt_blockSetEdist_of_subset_compl_blockSetBall C hsep12).2
  have hdist21 : (1 : ℕ∞) < L.toSymMultigraph.setEdist (C.blockBall x₂ 0) (C.blockBall x₁ 0) :=
    (lt_blockSetEdist_of_subset_compl_blockSetBall C hsep21).2
  let η₁₂ : PointedConfig (Fin 3) 0 L.toSymMultigraph.V :=
    gluePair {x₁} (PointedConfig.single x₁ 1) (PointedConfig.single x₂ 2)
  let η₂₁ : PointedConfig (Fin 3) 0 L.toSymMultigraph.V :=
    gluePair {x₁} (PointedConfig.single x₁ 2) (PointedConfig.single x₂ 1)
  have hx12 : x₁ ≠ x₂ := fun h ↦ by
    have := congrFun h 0; dsimp [x₁, x₂] at this; omega
  have heval_single : ∀ (p q : L.toSymMultigraph.V) (sp sq : Fin 3) (h : p ≠ q)
      (hp : C.blockBall p 0 = {p}) (τ : PointedConfig (Fin 3) 0 L.toSymMultigraph.V),
      τ p = sp →
      conservedEvalOn (multiSpeciesExclusion 2) (C.blockBall p 0) τ =
        conservedEvalOn (multiSpeciesExclusion 2) {p} (PointedConfig.single p sp) :=
    fun p _ sp _ _ hp τ hτp ↦ by
      rw [hp]; refine LinearMap.ext fun ξ ↦ ?_
      rw [conservedEvalOn_apply, conservedEvalOn_apply, conservedSumOn_eq_sum,
        conservedSumOn_eq_sum]
      have hterm : ∀ σ : PointedConfig (Fin 3) 0 L.toSymMultigraph.V,
          (∑ x ∈ σ.support with x ∈ ({p} : Set L.toSymMultigraph.V), ξ.1 (σ x)) =
            ξ.1 (σ p) := fun σ ↦ by
        by_cases h0 : σ p = 0
        · have hem : (σ.support.filter (· ∈ ({p} : Set L.toSymMultigraph.V))) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun z hz hzp ↦ by
              obtain rfl : z = p := hzp
              exact PointedConfig.mem_support.mp hz h0
          rw [hem, Finset.sum_empty, h0, ξ.2.1]
        · have hs : (σ.support.filter (· ∈ ({p} : Set L.toSymMultigraph.V))) = {p} := by
            ext z; simp only [Finset.mem_filter, PointedConfig.mem_support, Set.mem_singleton_iff,
              Finset.mem_singleton]
            exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simpa [h] using h0, h⟩⟩
          rw [hs, Finset.sum_singleton]
      rw [hterm τ, hterm (PointedConfig.single p sp), hτp, PointedConfig.single_apply_self]
  have he12_1 : conservedEvalOn (multiSpeciesExclusion 2) (C.blockBall x₁ 0) η₁₂ = α :=
    heval_single x₁ x₂ 1 2 hx12 (hball_eq x₁) η₁₂ (by simp [η₁₂])
  have he12_2 : conservedEvalOn (multiSpeciesExclusion 2) (C.blockBall x₂ 0) η₁₂ = β :=
    heval_single x₂ x₁ 2 1 hx12.symm (hball_eq x₂) η₁₂ (by simp [η₁₂, hx12.symm])
  have he21_2 : conservedEvalOn (multiSpeciesExclusion 2) (C.blockBall x₂ 0) η₂₁ = α := by
    have h1 := heval_single x₂ x₁ 1 2 hx12.symm (hball_eq x₂) η₂₁ (by simp [η₂₁, hx12.symm])
    refine h1.trans (LinearMap.ext fun ξ ↦ ?_)
    have hpt (p : L.toSymMultigraph.V) :
        conservedEvalOn (multiSpeciesExclusion 2) {p} (PointedConfig.single p 1) ξ = ξ.1 1 := by
      rw [conservedEvalOn_apply, conservedSumOn_eq_sum]
      have hs : ((PointedConfig.single (base := (0 : Fin 3)) p 1).support.filter
          (· ∈ ({p} : Set L.toSymMultigraph.V))) = {p} := by
        ext z; simp only [Finset.mem_filter, PointedConfig.mem_support, Set.mem_singleton_iff,
          Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simp [h], h⟩⟩
      rw [hs, Finset.sum_singleton, PointedConfig.single_apply_self]
    rw [hpt x₂, hpt x₁]
  have he21_1 : conservedEvalOn (multiSpeciesExclusion 2) (C.blockBall x₁ 0) η₂₁ = β := by
    have h1 := heval_single x₁ x₂ 2 1 hx12 (hball_eq x₁) η₂₁ (by simp [η₂₁])
    refine h1.trans (LinearMap.ext fun ξ ↦ ?_)
    have hpt (p : L.toSymMultigraph.V) :
        conservedEvalOn (multiSpeciesExclusion 2) {p} (PointedConfig.single p 2) ξ = ξ.1 2 := by
      rw [conservedEvalOn_apply, conservedSumOn_eq_sum]
      have hs : ((PointedConfig.single (base := (0 : Fin 3)) p 2).support.filter
          (· ∈ ({p} : Set L.toSymMultigraph.V))) = {p} := by
        ext z; simp only [Finset.mem_filter, PointedConfig.mem_support, Set.mem_singleton_iff,
          Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simp [h], h⟩⟩
      rw [hs, Finset.sum_singleton, PointedConfig.single_apply_self]
    rw [hpt x₁, hpt x₂]
  have hsingle0 : ∀ (x : L.toSymMultigraph.V) (s : Fin 3),
      asymPairFn (PointedConfig.single x s) = 0 := fun x s ↦ by
    rw [asymPairFn_eq_sum_of_support_subset _ (U := {x}) fun z hz ↦ by
      rw [Finset.mem_singleton]; by_contra hne
      exact PointedConfig.mem_support.mp hz (by simp [hne])]
    simp
  have hpair_val : ∀ (a b : L.toSymMultigraph.V) (sa sb : Fin 3), a ≠ b →
      asymPairFn (gluePair {a} (PointedConfig.single a sa) (PointedConfig.single b sb)) =
        if a 0 < b 0 then pairWeight sa sb else if b 0 < a 0 then pairWeight sb sa else 0 :=
    fun a b sa sb hab ↦ by
      let τ : PointedConfig (Fin 3) 0 L.toSymMultigraph.V :=
        gluePair {a} (PointedConfig.single a sa) (PointedConfig.single b sb)
      have hU : τ.support ⊆ ({a, b} : Finset L.toSymMultigraph.V) := fun z hz ↦ by
        by_contra hno
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hno
        exact PointedConfig.mem_support.mp hz (by simp [τ, hno.1, hno.2])
      change asymPairFn τ = _
      rw [asymPairFn_eq_sum_of_support_subset τ hU, Finset.sum_pair hab,
        Finset.sum_pair hab, Finset.sum_pair hab]
      have hτa : τ a = sa := by simp [τ]
      have hτb : τ b = sb := by simp [τ, hab.symm]
      rw [hτa, hτb]
      simp only [lt_irrefl, ↓reduceIte, zero_add, add_zero]
      by_cases hlt : a 0 < b 0
      · have hnlt : ¬ b 0 < a 0 := not_lt.mpr hlt.le
        simp [hlt, hnlt]
      · by_cases hgt : b 0 < a 0
        · simp [hlt, hgt]
        · simp [hlt, hgt]
  have hres_single : ∀ (p q : L.toSymMultigraph.V) (sp sq : Fin 3) (hpq : p ≠ q),
      (gluePair {p} (PointedConfig.single (base := (0 : Fin 3)) p sp)
        (PointedConfig.single (base := (0 : Fin 3)) q sq)).restrict
        (C.blockBall p 0) = PointedConfig.single (base := (0 : Fin 3)) p sp :=
    fun p q sp sq _ ↦ PointedConfig.ext fun z ↦ by
      have hmem : ∀ u, u ∈ C.blockBall p 0 ↔ u = p := fun u ↦ by rw [hball_eq p]; exact Iff.rfl
      by_cases hz : z = p
      · subst hz
        rw [PointedConfig.restrict_apply_of_mem _ ((hmem z).mpr rfl)]
        simp
      · rw [PointedConfig.restrict_apply_of_notMem _ (fun h ↦ hz ((hmem z).mp h)),
          PointedConfig.single_apply_of_ne _ hz]
  have hres_single2 : ∀ (p q : L.toSymMultigraph.V) (sp sq : Fin 3) (hpq : p ≠ q),
      (gluePair {p} (PointedConfig.single (base := (0 : Fin 3)) p sp)
        (PointedConfig.single (base := (0 : Fin 3)) q sq)).restrict
        (C.blockBall q 0) = PointedConfig.single (base := (0 : Fin 3)) q sq :=
    fun p q sp sq hpq ↦ PointedConfig.ext fun z ↦ by
      have hmem : ∀ u, u ∈ C.blockBall q 0 ↔ u = q := fun u ↦ by rw [hball_eq q]; exact Iff.rfl
      by_cases hz : z = q
      · subst hz
        rw [PointedConfig.restrict_apply_of_mem _ ((hmem z).mpr rfl)]
        simp [hpq.symm]
      · rw [PointedConfig.restrict_apply_of_notMem _ (fun h ↦ hz ((hmem z).mp h)),
          PointedConfig.single_apply_of_ne _ hz]
  have hres_union : ∀ (A B : Set L.toSymMultigraph.V) (p q : L.toSymMultigraph.V)
      (sp sq : Fin 3), p ∈ A → q ∈ B →
      (gluePair {p} (PointedConfig.single (base := (0 : Fin 3)) p sp)
        (PointedConfig.single (base := (0 : Fin 3)) q sq)).restrict (A ∪ B) =
        gluePair {p} (PointedConfig.single (base := (0 : Fin 3)) p sp)
          (PointedConfig.single (base := (0 : Fin 3)) q sq) :=
    fun A B p q sp sq hpA hqB ↦ PointedConfig.ext fun z ↦ by
      by_cases hzp : z = p
      · subst hzp
        rw [PointedConfig.restrict_apply_of_mem _ (Or.inl hpA)]
      · by_cases hzq : z = q
        · subst hzq
          rw [PointedConfig.restrict_apply_of_mem _ (Or.inr hqB)]
        · by_cases hzU : z ∈ A ∪ B
          · rw [PointedConfig.restrict_apply_of_mem _ hzU]
          · rw [PointedConfig.restrict_apply_of_notMem _ hzU]
            simp [hzp, hzq]
  have hval12 : localPairing (multiSpeciesExclusion 2) 0 asymPairFn
      (C.blockBall x₁ 0) (C.blockBall x₂ 0) α β = 1 := by
    rw [← he12_1, ← he12_2, ← localPairing_conservedEvalOn L.isLocallyFinite hIQ
      isRUniformForm_one_asymPairFn (C.blockBall_isConnectedSubset x₁ 0)
      (C.blockBall_isConnectedSubset x₂ 0) hdist12 η₁₂]
    have hηU := hres_union (C.blockBall x₁ 0) (C.blockBall x₂ 0) x₁ x₂ 1 2
      ((hball_eq x₁).symm ▸ rfl) ((hball_eq x₂).symm ▸ rfl)
    have hη1 := hres_single x₁ x₂ 1 2 hx12
    have hη2 := hres_single2 x₁ x₂ 1 2 hx12
    change trunc 0 (C.blockBall x₁ 0 ∪ C.blockBall x₂ 0) asymPairFn η₁₂ -
      trunc 0 (C.blockBall x₁ 0) asymPairFn η₁₂ -
      trunc 0 (C.blockBall x₂ 0) asymPairFn η₁₂ = 1
    rw [trunc_apply, hηU, trunc_apply, hη1, trunc_apply, hη2, hsingle0, hsingle0,
      hpair_val x₁ x₂ 1 2 hx12]
    have hlt : x₁ 0 < x₂ 0 := by dsimp [x₁, x₂]; omega
    simp [hlt, pairWeight]
  have hval21 : localPairing (multiSpeciesExclusion 2) 0 asymPairFn
      (C.blockBall x₂ 0) (C.blockBall x₁ 0) α β = -1 := by
    rw [← he21_2, ← he21_1, ← localPairing_conservedEvalOn L.isLocallyFinite hIQ
      isRUniformForm_one_asymPairFn (C.blockBall_isConnectedSubset x₂ 0)
      (C.blockBall_isConnectedSubset x₁ 0) hdist21 η₂₁]
    have hηU : (gluePair {x₁} (PointedConfig.single (base := (0 : Fin 3)) x₁ 2)
        (PointedConfig.single (base := (0 : Fin 3)) x₂ 1)).restrict
        (C.blockBall x₂ 0 ∪ C.blockBall x₁ 0) =
        gluePair {x₁} (PointedConfig.single (base := (0 : Fin 3)) x₁ 2)
          (PointedConfig.single (base := (0 : Fin 3)) x₂ 1) := by
      rw [Set.union_comm]
      exact hres_union (C.blockBall x₁ 0) (C.blockBall x₂ 0) x₁ x₂ 2 1
        ((hball_eq x₁).symm ▸ rfl) ((hball_eq x₂).symm ▸ rfl)
    have hη2 := hres_single2 x₁ x₂ 2 1 hx12
    have hη1 := hres_single x₁ x₂ 2 1 hx12
    change trunc 0 (C.blockBall x₂ 0 ∪ C.blockBall x₁ 0) asymPairFn η₂₁ -
      trunc 0 (C.blockBall x₂ 0) asymPairFn η₂₁ -
      trunc 0 (C.blockBall x₁ 0) asymPairFn η₂₁ = -1
    rw [trunc_apply, hηU, trunc_apply, hη2, trunc_apply, hη1, hsingle0, hsingle0,
      hpair_val x₁ x₂ 2 1 hx12]
    have hlt : x₁ 0 < x₂ 0 := by dsimp [x₁, x₂]; omega
    simp [hlt, pairWeight]
  exact ⟨asymPairFn, C, x₁, x₂, α, β, isRUniformForm_one_asymPairFn, hEE, hsep12, hsep21,
    hα_card, hβ_card, by rw [hval12, hval21]; norm_num⟩

end DimOneCounterexample

end Papers.arxiv_2208_14917
