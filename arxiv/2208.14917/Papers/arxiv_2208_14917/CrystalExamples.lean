module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kenichi Bannai and Makiko Sasada, "Varadhan's Decomposition of Shift-Invariant Closed Uniform Forms
for Large Scale Interacting Systems on General Crystal Lattices", arXiv:2208.14917 (v1),
https://arxiv.org/abs/2208.14917v1. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Papers.arxiv_2208_14917.BlockCoord
public import Papers.arxiv_2208_14917.MaximalAbelian

import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Maximal Abelian Coverings and Examples of Essentially Euclidean Crystal Lattices

Formalizes `\label{lem: maximal2}` (essentially Euclidean property of maximal abelian coverings
of connected crystals with positive first Betti rank) and `\label{example: more}`
(`arXiv:2208.14917v1`, §3.3):
- the Euclidean lattice `ℤᵈ` (`d > 0`) is essentially Euclidean;
- the hexagonal lattice (`dim = 2`, `|V₀| = 2`, `|E₀| = 6`) is essentially Euclidean and is
  isomorphic to the maximal abelian covering of its quotient crystal;
- the triangular lattice (`dim = 2`) is not essentially Euclidean;
- the nearest-$n$-neighbor lattice `ℤᵈₙ` is not essentially Euclidean for `d > 1` and `n > 1`.
-/

public section
universe u v
namespace Papers.arxiv_2208_14917
open SymMultigraph Multiplicative Additive Matrix

/-! ### Lemma 3.11 and Euclidean lattices -/

/-- For any connected crystal `X₀` with positive first Betti rank
(`0 < finrank ℤ (Additive (CrystalPi1Ab X₀ hss v₀))`, equivalently
`2 * Nat.card X₀.V < 2 + Nat.card X₀.E`), its maximal abelian covering crystal lattice is
essentially Euclidean. -/
theorem isEssentiallyEuclidean_maximalAbelianCrystalLattice (X₀ : SymMultigraph.{u, v})
    (hcrys : X₀.IsCrystal) (hc : X₀.IsConnected) (v₀ : X₀.V)
    (hrank : 0 < Module.finrank ℤ (Additive (CrystalPi1Ab X₀ hcrys.1 v₀))) :
    @CrystalLattice.IsEssentiallyEuclidean _ _ (crystalPi1Ab_fg hcrys.1 hc hcrys.2 v₀)
      (maximalAbelianCrystalLattice X₀ hcrys hc v₀ hrank) := by
  let instFG := crystalPi1Ab_fg hcrys.1 hc hcrys.2 v₀
  have _ : Module.Free ℤ (Additive (CrystalPi1Ab X₀ hcrys.1 v₀)) :=
    crystalPi1Ab_moduleFree hcrys.1 hc v₀
  let L := maximalAbelianCrystalLattice X₀ hcrys hc v₀ hrank
  let iso := maximalAbelianQuotientIso X₀ hcrys.1 hc v₀
  have hV : Nat.card (L.toSymMultigraph.quotient L.action).V = Nat.card X₀.V :=
    Nat.card_congr iso.equivV
  have hE : Nat.card (L.toSymMultigraph.quotient L.action).E = Nat.card X₀.E :=
    Nat.card_congr iso.equivE
  have hbetti := two_mul_finrank_crystalPi1Ab_add_two_mul_card_V hcrys.1 hc hcrys.2 v₀
  have heuler : 2 * L.dim + 2 * Nat.card (L.toSymMultigraph.quotient L.action).V =
      2 + Nat.card (L.toSymMultigraph.quotient L.action).E := by
    rw [show L.dim = Module.finrank ℤ (Additive (CrystalPi1Ab X₀ hcrys.1 v₀)) from
      dim_maximalAbelianCrystalLattice X₀ hcrys hc v₀ hrank, hV, hE]
    exact hbetti
  exact @CrystalLattice.isEssentiallyEuclidean_of_euler_eq _ _ instFG L inferInstance heuler

/-- Euclidean crystal lattice `ℤᵈ` (`d > 0`) is essentially Euclidean. -/
theorem isEssentiallyEuclidean_euclideanCrystalLattice (d : ℕ) (hd : 0 < d) :
    (euclideanCrystalLattice d hd).IsEssentiallyEuclidean := by
  have hdim : (euclideanCrystalLattice d hd).dim = d := dim_euclideanCrystalLattice d hd
  rw [CrystalLattice.isEssentiallyEuclidean_def, hdim]
  let z0 : (euclideanCrystalLattice d hd).toSymMultigraph.V := (0 : Fin d → ℤ)
  let C : BlockCoordinate (euclideanCrystalLattice d hd) d :=
    { subgrp := ⊤, finiteIndex := inferInstance, fundDom := {z0},
      isFundamentalDomain :=
        ⟨fun x hx y hy ↦ by subst hx hy; exact ⟨.nil, fun _ h ↦ by cases h⟩,
        ⟨z0, rfl⟩, fun x ↦ ⟨⟨ofAdd (x : Fin d → ℤ), trivial⟩,
          ⟨z0, rfl, funext fun i ↦ by
            change toAdd (ofAdd (x : Fin d → ℤ)) i + (0 : Fin d → ℤ) i = (x : Fin d → ℤ) i
            simp⟩,
          fun ⟨g, _⟩ ⟨y, hy, hyg⟩ ↦ Subtype.ext <| by
            subst hy
            have hyg' : toAdd g + (0 : Fin d → ℤ) = (x : Fin d → ℤ) := hyg
            rw [add_zero] at hyg'
            exact toAdd.injective (hyg'.trans (toAdd_ofAdd _).symm)⟩⟩,
      basisEquiv := Subgroup.topEquiv.symm }
  refine ⟨C, fun v w ↦ ?_⟩
  have hcoord : ∀ z : Fin d → ℤ,
      C.coord (z : (euclideanCrystalLattice d hd).toSymMultigraph.V) = z :=
    fun z ↦ by
    let z' : (euclideanCrystalLattice d hd).toSymMultigraph.V := z
    change C.coord z' = z
    rw [C.coord_def]
    have hmem : z' ∈ (fun y ↦ (euclideanCrystalLattice d hd).action (ofAdd z) • y) '' {z0} :=
      ⟨z0, rfl, funext fun i ↦ by
        change toAdd (ofAdd z) i + (0 : Fin d → ℤ) i = z i
        simp⟩
    have hoc : (C.isFundamentalDomain.orbitCoeff z' : Multiplicative (Fin d → ℤ)) = ofAdd z :=
      congrArg Subtype.val ((C.isFundamentalDomain.2.2 z').choose_spec.2
        ⟨ofAdd z, trivial⟩ hmem).symm
    change toAdd (Subgroup.topEquiv (C.isFundamentalDomain.orbitCoeff z')) = z
    rw [Subgroup.topEquiv_apply, hoc, toAdd_ofAdd]
  have h1 : ∀ {a b : (euclideanMultigraph d).V} (p : (euclideanMultigraph d).Path a b),
      C.blockMultigraph.edist a b ≤ (p.length : ℕ∞) := by
    intro a b p; induction p with
    | nil => exact (edist_self _).le
    | cons eb ho ht p ih =>
        have hstep : C.blockMultigraph.edist eb.1.1 eb.1.2 ≤ 1 :=
          C.blockMultigraph.edist_o_t_le_one
            ⟨(eb.1.1, eb.1.2), ⟨(eb.1.1, eb.1.2), eb.2⟩, hcoord _, hcoord _⟩
        calc C.blockMultigraph.edist _ _
            ≤ C.blockMultigraph.edist _ ((euclideanMultigraph d).t eb) +
                C.blockMultigraph.edist ((euclideanMultigraph d).t eb) _ :=
              edist_triangle _ _ _
          _ ≤ 1 + (p.length : ℕ∞) := add_le_add (ho ▸ hstep) (ht ▸ ih)
          _ = ((Path.cons eb ho ht p).length : ℕ∞) := by
              rw [Path.length_cons]; push_cast; rw [add_comm]
  have h2 : ∀ {a b : C.blockMultigraph.V} (p : C.blockMultigraph.Path a b),
      (euclideanMultigraph d).edist a b ≤ (p.length : ℕ∞) := by
    intro a b p; induction p with
    | nil => exact (edist_self _).le
    | cons eb ho ht p ih =>
        have hstep : (euclideanMultigraph d).edist eb.1.1 eb.1.2 ≤ 1 := by
          obtain ⟨e, hoe, hte⟩ := eb.2
          have hoe' : C.coord e.1.1 = eb.1.1 := hoe
          have hte' : C.coord e.1.2 = eb.1.2 := hte
          rw [← hoe', ← hte', hcoord, hcoord]
          exact (euclideanMultigraph d).edist_o_t_le_one e
        calc (euclideanMultigraph d).edist _ _
            ≤ (euclideanMultigraph d).edist _ (C.blockMultigraph.t eb) +
                (euclideanMultigraph d).edist (C.blockMultigraph.t eb) _ :=
              edist_triangle _ _ _
          _ ≤ 1 + (p.length : ℕ∞) := add_le_add (ho ▸ hstep) (ht ▸ ih)
          _ = ((Path.cons eb ho ht p).length : ℕ∞) := by
              rw [Path.length_cons]; push_cast; rw [add_comm]
  apply le_antisymm
  · change C.blockMultigraph.edist v w ≤ (euclideanMultigraph d).edist v w
    rw [(euclideanMultigraph d).edist_def v w]; exact le_iInf fun p ↦ h1 p
  · change (euclideanMultigraph d).edist v w ≤ C.blockMultigraph.edist v w
    rw [C.blockMultigraph.edist_def v w]; exact le_iInf fun p ↦ h2 p

/-! ### Example 3.12(i) (`\label{example: more}` (i)): Hexagonal lattice -/

/-- Edge displacement vectors in `ℤ²` for the hexagonal lattice. -/
@[expose] def hexDelta : Fin 3 → (Fin 2 → ℤ)
  | 0 => fun _ ↦ 0
  | 1 => fun i ↦ if i = 0 then 1 else 0
  | 2 => fun i ↦ if i = 1 then 1 else 0

/-- The hexagonal (honeycomb) symmetric multigraph on `(Fin 2 → ℤ) × Bool`. -/
@[expose] def hexagonalMultigraph : SymMultigraph.{0, 0} where
  V := (Fin 2 → ℤ) × Bool
  E := (Fin 2 → ℤ) × Fin 3 × Bool
  o | (p, _, false) => (p, false)
    | (p, j, true) => (p + hexDelta j, true)
  t | (p, j, false) => (p + hexDelta j, true)
    | (p, _, true) => (p, false)
  inv | (p, j, b) => (p, j, !b)
  inv_inv | (_, _, b) => by cases b <;> rfl
  o_inv | (_, _, b) => by cases b <;> rfl
  t_inv | (_, _, b) => by cases b <;> rfl

/-- Translation action of `Multiplicative (Fin 2 → ℤ)` on `hexagonalMultigraph`. -/
@[expose] def hexagonalAction : Multiplicative (Fin 2 → ℤ) →* hexagonalMultigraph.Aut where
  toFun g :=
    { equivV :=
        { toFun := fun v ↦ (toAdd g + v.1, v.2)
          invFun := fun v ↦ (-toAdd g + v.1, v.2)
          left_inv := fun ⟨_, _⟩ ↦ Prod.ext (neg_add_cancel_left _ _) rfl
          right_inv := fun ⟨_, _⟩ ↦ Prod.ext (add_neg_cancel_left _ _) rfl }
      equivE :=
        { toFun := fun e ↦ (toAdd g + e.1, e.2)
          invFun := fun e ↦ (-toAdd g + e.1, e.2)
          left_inv := fun ⟨_, _, _⟩ ↦ Prod.ext (neg_add_cancel_left _ _) rfl
          right_inv := fun ⟨_, _, _⟩ ↦ Prod.ext (add_neg_cancel_left _ _) rfl }
      map_o | (_, _, false) => rfl
            | (p, j, true) => Prod.ext (add_assoc (toAdd g) p (hexDelta j)) rfl
      map_t | (p, j, false) => Prod.ext (add_assoc (toAdd g) p (hexDelta j)) rfl
            | (_, _, true) => rfl
      map_inv _ := rfl }
  map_one' := Aut.ext (fun ⟨_, _⟩ ↦ Prod.ext (zero_add _) rfl)
    (fun ⟨_, _, _⟩ ↦ Prod.ext (zero_add _) rfl)
  map_mul' _ _ := Aut.ext (fun ⟨_, _⟩ ↦ Prod.ext (add_assoc _ _ _) rfl)
    (fun ⟨_, _, _⟩ ↦ Prod.ext (add_assoc _ _ _) rfl)

@[simp] theorem hexagonalAction_smul_V (g : Multiplicative (Fin 2 → ℤ))
    (v : hexagonalMultigraph.V) : hexagonalAction g • v = (toAdd g + v.1, v.2) := rfl

@[simp] theorem hexagonalAction_smul_E (g : Multiplicative (Fin 2 → ℤ))
    (e : hexagonalMultigraph.E) : hexagonalAction g • e = (toAdd g + e.1, e.2) := rfl

/-- The hexagonal multigraph is connected. -/
theorem hexagonal_isConnected : hexagonalMultigraph.IsConnected := by
  refine ⟨⟨((0 : Fin 2 → ℤ), false)⟩, fun a b ↦ ?_⟩
  let toFalse : ∀ v : hexagonalMultigraph.V, Nonempty (hexagonalMultigraph.Path (v.1, false) v)
    | (_, false) => ⟨.nil⟩
    | (p, true) => ⟨.cons (p, 0, false) rfl
        (show (p + hexDelta 0, true) = (p, true) from
          Prod.ext (by ext i; fin_cases i <;> simp [hexDelta]) rfl) .nil⟩
  have step : ∀ (p : Fin 2 → ℤ) (i : Fin 2) (s : ℤ), (s = 1 ∨ s = -1) →
      Nonempty (hexagonalMultigraph.Path (p, false)
        (p + fun k ↦ if k = i then s else 0, false)) := by
    intro p i s hs
    have hj : ∃ j : Fin 3, hexDelta j = fun k ↦ if k = i then 1 else 0 := by
      fin_cases i
      · exact ⟨1, by ext k; fin_cases k <;> rfl⟩
      · exact ⟨2, by ext k; fin_cases k <;> rfl⟩
    obtain ⟨j, hj⟩ := hj
    rcases hs with rfl | rfl
    · refine ⟨.cons (p, j, false) rfl rfl (.cons (p + hexDelta j, 0, true) ?_ ?_ .nil)⟩
      · exact Prod.ext (by ext k; fin_cases k <;> simp [hexagonalMultigraph, hexDelta]) rfl
      · simp [hexagonalMultigraph, hj]
    · let q := p + fun k ↦ if k = i then (-1 : ℤ) else 0
      have hqp : q + hexDelta j = p := by ext k; fin_cases k <;> fin_cases i <;> simp [q, hj]
      refine ⟨.cons (p, 0, false) rfl
        (show (p + hexDelta 0, true) = (p, true) from
          Prod.ext (by ext k; fin_cases k <;> simp [hexDelta]) rfl)
        (.cons (q, j, true) ?_ rfl .nil)⟩
      exact Prod.ext hqp rfl
  have walk : ∀ (n : ℕ) (p : Fin 2 → ℤ), ∑ i : Fin 2, (p i).natAbs = n →
      Nonempty (hexagonalMultigraph.Path (0, false) (p, false)) := by
    intro n; induction n with
    | zero =>
        intro p hp
        have hp0 : p = 0 := funext fun i ↦ by
          have := Finset.sum_eq_zero_iff.mp hp i (Finset.mem_univ i)
          exact Int.natAbs_eq_zero.mp this
        subst hp0; exact ⟨.nil⟩
    | succ n ih =>
        intro p hp
        have hex : ∃ i : Fin 2, p i ≠ 0 := by
          by_contra hall; push Not at hall
          have hz : ∑ i : Fin 2, (p i).natAbs = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
          omega
        obtain ⟨i, hi⟩ := hex
        let s : ℤ := if 0 < p i then 1 else -1
        have hs : s = 1 ∨ s = -1 := by dsimp only [s]; split_ifs <;> simp
        let p' := fun k ↦ p k - (if k = i then s else 0)
        have hp' : ∑ k : Fin 2, (p' k).natAbs = n := by
          have hsum : (p 0).natAbs + (p 1).natAbs = n + 1 := by
            simpa [Fin.sum_univ_two] using hp
          rw [Fin.sum_univ_two]
          fin_cases i
          · change p 0 ≠ 0 at hi
            have hp'0 : p' 0 = p 0 - (if 0 < p 0 then 1 else -1) := rfl
            have hp'1 : p' 1 = p 1 := by simp [p', show (1 : Fin 2) ≠ 0 by decide]
            rw [hp'0, hp'1]; split_ifs at * <;> omega
          · change p 1 ≠ 0 at hi
            have hp'0 : p' 0 = p 0 := by simp [p', show (0 : Fin 2) ≠ 1 by decide]
            have hp'1 : p' 1 = p 1 - (if 0 < p 1 then 1 else -1) := rfl
            rw [hp'0, hp'1]; split_ifs at * <;> omega
        obtain ⟨q⟩ := ih p' hp'
        obtain ⟨r⟩ := step p' i s hs
        have hp'eq : (p' + fun k ↦ if k = i then s else 0) = p := by
          ext k; by_cases hk : k = i <;> simp [p', hk]
        exact ⟨q.append (hp'eq ▸ r)⟩
  obtain ⟨pa⟩ := walk (∑ i, (a.1 i).natAbs) a.1 rfl
  obtain ⟨pb⟩ := walk (∑ i, (b.1 i).natAbs) b.1 rfl
  obtain ⟨ta⟩ := toFalse a; obtain ⟨tb⟩ := toFalse b
  exact ⟨(pa.append ta).reverse.append (pb.append tb)⟩

/-- The quotient of the hexagonal multigraph by `ℤ²` is a crystal. -/
theorem hexagonal_quotient_isCrystal :
    (hexagonalMultigraph.quotient hexagonalAction).IsCrystal := by
  refine ⟨fun e₀ he₀ ↦ ?_, ?_, ?_⟩
  · obtain ⟨⟨p, j, b⟩, rfl⟩ := Quotient.mk_surjective e₀
    obtain ⟨g, hg⟩ := (hexagonalMultigraph.quotientProj_mapE_eq_iff hexagonalAction).mp he₀
    have hb : b = !b := congrArg (fun e : hexagonalMultigraph.E ↦ e.2.2) hg
    cases b <;> cases hb
  · have hSurj : Function.Surjective fun b : Bool ↦
        (hexagonalMultigraph.quotientProj hexagonalAction).mapV ((0 : Fin 2 → ℤ), b) := fun v ↦ by
      obtain ⟨⟨p, b⟩, rfl⟩ := Quotient.mk_surjective v
      refine ⟨b, (hexagonalMultigraph.quotientProj_mapV_eq_iff hexagonalAction).mpr
        ⟨ofAdd (-p), Prod.ext (by change toAdd (ofAdd (-p)) + p = 0; simp) rfl⟩⟩
    exact Finite.of_surjective _ hSurj
  · have hSurj : Function.Surjective fun jb : Fin 3 × Bool ↦
        (hexagonalMultigraph.quotientProj hexagonalAction).mapE ((0 : Fin 2 → ℤ), jb) := fun e ↦ by
      obtain ⟨⟨p, j, b⟩, rfl⟩ := Quotient.mk_surjective e
      refine ⟨(j, b), (hexagonalMultigraph.quotientProj_mapE_eq_iff hexagonalAction).mpr
        ⟨ofAdd (-p), Prod.ext (by change toAdd (ofAdd (-p)) + p = 0; simp) rfl⟩⟩
    exact Finite.of_surjective _ hSurj

/-- The hexagonal crystal lattice of dimension `2`. -/
@[expose] def hexagonalCrystalLattice : CrystalLattice.{0, 0, 0} (Multiplicative (Fin 2 → ℤ)) where
  toSymMultigraph := hexagonalMultigraph
  action := hexagonalAction
  isConnected := hexagonal_isConnected
  isFree g v h := by
    have hv : toAdd g + v.1 = v.1 := congrArg Prod.fst h
    exact toAdd.injective (add_right_cancel (hv.trans (zero_add v.1).symm))
  rank_pos := by
    rw [show Module.finrank ℤ (Additive (Multiplicative (Fin 2 → ℤ))) = 2 from
      ((AddEquiv.additiveMultiplicative (Fin 2 → ℤ)).toIntLinearEquiv.finrank_eq.trans
        (Module.finrank_pi ℤ)).trans (Fintype.card_fin 2)]
    decide
  quotient_isCrystal := hexagonal_quotient_isCrystal

@[simp] theorem hexagonalCrystalLattice_toSymMultigraph :
    hexagonalCrystalLattice.toSymMultigraph = hexagonalMultigraph := rfl

@[simp] theorem hexagonalCrystalLattice_action :
    hexagonalCrystalLattice.action = hexagonalAction := rfl

@[simp] theorem dim_hexagonalCrystalLattice : hexagonalCrystalLattice.dim = 2 := by
  rw [CrystalLattice.dim_def]
  exact ((AddEquiv.additiveMultiplicative (Fin 2 → ℤ)).toIntLinearEquiv.finrank_eq.trans
    (Module.finrank_pi ℤ)).trans (Fintype.card_fin 2)

/-- The hexagonal seed crystal `X₀ = hexagonalMultigraph / ℤ²` has `2` vertices and `6` edges. -/
theorem hexagonal_quotient_cards :
    Nat.card (hexagonalMultigraph.quotient hexagonalAction).V = 2 ∧
    Nat.card (hexagonalMultigraph.quotient hexagonalAction).E = 6 := by
  let eV : Bool ≃ (hexagonalMultigraph.quotient hexagonalAction).V := Equiv.ofBijective
    (fun b ↦ (hexagonalMultigraph.quotientProj hexagonalAction).mapV ((0 : Fin 2 → ℤ), b))
    ⟨fun b₁ b₂ h ↦ by
      obtain ⟨g, hg⟩ := (hexagonalMultigraph.quotientProj_mapV_eq_iff hexagonalAction).mp h
      exact (congrArg (fun v : hexagonalMultigraph.V ↦ v.2) hg).symm,
     fun v ↦ by
      obtain ⟨⟨p, b⟩, rfl⟩ := Quotient.mk_surjective v
      refine ⟨b, (hexagonalMultigraph.quotientProj_mapV_eq_iff hexagonalAction).mpr
        ⟨ofAdd (-p), Prod.ext (by change toAdd (ofAdd (-p)) + p = 0; simp) rfl⟩⟩⟩
  let eE : (Fin 3 × Bool) ≃ (hexagonalMultigraph.quotient hexagonalAction).E := Equiv.ofBijective
    (fun jb ↦ (hexagonalMultigraph.quotientProj hexagonalAction).mapE ((0 : Fin 2 → ℤ), jb))
    ⟨fun jb₁ jb₂ h ↦ by
      obtain ⟨g, hg⟩ := (hexagonalMultigraph.quotientProj_mapE_eq_iff hexagonalAction).mp h
      exact (congrArg (fun e : hexagonalMultigraph.E ↦ e.2) hg).symm,
     fun e ↦ by
      obtain ⟨⟨p, j, b⟩, rfl⟩ := Quotient.mk_surjective e
      refine ⟨(j, b), (hexagonalMultigraph.quotientProj_mapE_eq_iff hexagonalAction).mpr
        ⟨ofAdd (-p), Prod.ext (by change toAdd (ofAdd (-p)) + p = 0; simp) rfl⟩⟩⟩
  exact ⟨(Nat.card_congr eV).symm.trans (by simp), (Nat.card_congr eE).symm.trans (by simp)⟩

/-- The hexagonal crystal lattice is essentially Euclidean. -/
theorem isEssentiallyEuclidean_hexagonalCrystalLattice :
    hexagonalCrystalLattice.IsEssentiallyEuclidean := by
  have ⟨hV, hE⟩ := hexagonal_quotient_cards
  have _ : Module.Free ℤ (Additive (Multiplicative (Fin 2 → ℤ))) :=
    Module.Free.of_equiv (AddEquiv.additiveMultiplicative (Fin 2 → ℤ)).toIntLinearEquiv.symm
  refine hexagonalCrystalLattice.isEssentiallyEuclidean_of_euler_eq ?_
  rw [dim_hexagonalCrystalLattice]
  change 2 * 2 + 2 * Nat.card (hexagonalMultigraph.quotient hexagonalAction).V =
    2 + Nat.card (hexagonalMultigraph.quotient hexagonalAction).E
  rw [hV, hE]

/-- `hexagonalMultigraph` is isomorphic to the maximal abelian covering of its seed crystal
`X₀ = hexagonalMultigraph / ℤ²`. -/
theorem nonempty_iso_hexagonal_maximalAbelianCover :
    Nonempty (hexagonalMultigraph.Iso (maximalAbelianCover
      (hexagonalMultigraph.quotient hexagonalAction)
      hexagonal_quotient_isCrystal.1
      (hexagonalMultigraph.isConnected_quotient hexagonalAction hexagonal_isConnected)
      ((hexagonalMultigraph.quotientProj hexagonalAction).mapV ((0 : Fin 2 → ℤ), false)))) := by
  let L := hexagonalCrystalLattice
  let x₀ : L.toSymMultigraph.V := ((0 : Fin 2 → ℤ), false)
  let φ := crystalLatticeMonodromy L x₀
  have hKerBot : φ.ker = ⊥ := by
    let G₁ := CrystalPi1Ab L.seedCrystal L.quotient_isCrystal.1 (L.seedProj.mapV x₀)
    have _ : Module.Free ℤ (Additive G₁) :=
      crystalPi1Ab_moduleFree L.quotient_isCrystal.1 L.quotient_isConnected (L.seedProj.mapV x₀)
    have _ : Group.FG G₁ :=
      crystalPi1Ab_fg L.quotient_isCrystal.1 L.quotient_isConnected L.quotient_isCrystal.2
        (L.seedProj.mapV x₀)
    have _ : Module.Finite ℤ (Additive G₁) :=
      Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp inferInstance)
    have hRkG₁ : Module.finrank ℤ (Additive G₁) = 2 := by
      have hb := two_mul_finrank_crystalPi1Ab_add_two_mul_card_V L.quotient_isCrystal.1
        L.quotient_isConnected L.quotient_isCrystal.2 (L.seedProj.mapV x₀)
      obtain ⟨hV, hE⟩ := hexagonal_quotient_cards
      change 2 * Module.finrank ℤ (Additive G₁) +
        2 * Nat.card (hexagonalMultigraph.quotient hexagonalAction).V =
        2 + Nat.card (hexagonalMultigraph.quotient hexagonalAction).E at hb
      rw [hV, hE] at hb; omega
    let eqQ : Additive (G₁ ⧸ φ.ker) ≃ₗ[ℤ] Additive (Multiplicative (Fin 2 → ℤ)) :=
      (MulEquiv.toAdditive (crystalLatticeQuotientMulEquiv L x₀)).toIntLinearEquiv
    let πLin : Additive G₁ →ₗ[ℤ] Additive (G₁ ⧸ φ.ker) :=
      (MonoidHom.toAdditive (QuotientGroup.mk' φ.ker)).toIntLinearMap
    have hπSurj : Function.Surjective πLin := fun y ↦
      let ⟨g, hg⟩ := QuotientGroup.mk_surjective (toMul y)
      ⟨ofMul g, ofMul.injective hg⟩
    let b₁ := Module.Free.chooseBasis ℤ (Additive G₁)
    have hb₁Card : Fintype.card (Module.Free.ChooseBasisIndex ℤ (Additive G₁)) = 2 := by
      simpa [← hRkG₁] using (Module.finrank_eq_card_chooseBasisIndex ℤ (Additive G₁)).symm
    let eIdx := Fintype.equivFinOfCardEq hb₁Card
    let e₁ : Additive G₁ ≃ₗ[ℤ] (Fin 2 → ℤ) :=
      b₁.equivFun.trans (LinearEquiv.funCongrLeft ℤ ℤ eIdx.symm)
    let e₂ : Additive (G₁ ⧸ φ.ker) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
      eqQ.trans (AddEquiv.additiveMultiplicative (Fin 2 → ℤ)).toIntLinearEquiv
    let ψ : Additive (G₁ ⧸ φ.ker) ≃ₗ[ℤ] Additive G₁ := e₂.trans e₁.symm
    have _ : Module.Finite ℤ (Additive (G₁ ⧸ φ.ker)) := Module.Finite.equiv e₂.symm
    have hSurjEnd : Function.Surjective (πLin.comp ψ.toLinearMap) :=
      hπSurj.comp ψ.surjective
    have hInjEnd : Function.Injective (πLin.comp ψ.toLinearMap) :=
      IsNoetherian.injective_of_surjective_endomorphism (πLin.comp ψ.toLinearMap) hSurjEnd
    have hInjπ : Function.Injective πLin := fun x₁ x₂ hx ↦ by
      have h' : (πLin.comp ψ.toLinearMap) (ψ.symm x₁) = (πLin.comp ψ.toLinearMap) (ψ.symm x₂) := by
        simpa [LinearMap.comp_apply, ψ.apply_symm_apply] using hx
      exact ψ.symm.injective (hInjEnd h')
    ext g; refine ⟨fun hg ↦ ?_, fun hg ↦ hg ▸ φ.ker.one_mem⟩
    have hEq : πLin (ofMul g) = πLin 0 := by
      change ofMul (QuotientGroup.mk g) = ofMul (QuotientGroup.mk 1)
      congr 1; exact (QuotientGroup.eq_one_iff g).mpr hg
    exact ofMul.injective (hInjπ hEq)
  have hIso := crystalLatticeIsoMaximalAbelianQuotient hexagonalCrystalLattice x₀
  let X₀ := hexagonalCrystalLattice.seedCrystal
  have hc₀ : X₀.IsConnected := hexagonalCrystalLattice.quotient_isConnected
  let v₀ := hexagonalCrystalLattice.seedProj.mapV x₀
  let Xab := maximalAbelianCover X₀ hexagonalCrystalLattice.quotient_isCrystal.1 hc₀ v₀
  let actH := (maximalAbelianAction X₀ hexagonalCrystalLattice.quotient_isCrystal.1 hc₀ v₀).comp
    φ.ker.subtype
  have hActBot : ∀ (h : φ.ker) (p : Xab.V), actH h • p = p := fun ⟨h, hh⟩ p ↦ by
    have : h = 1 := by rw [hKerBot] at hh; exact hh
    subst this
    change (maximalAbelianAction X₀ hexagonalCrystalLattice.quotient_isCrystal.1 hc₀ v₀ 1) •
      p = p
    rw [map_one, one_smul]
  have hActEBot : ∀ (h : φ.ker) (e : Xab.E), actH h • e = e := fun ⟨h, hh⟩ e ↦ by
    have : h = 1 := by rw [hKerBot] at hh; exact hh
    subst this
    change (maximalAbelianAction X₀ hexagonalCrystalLattice.quotient_isCrystal.1 hc₀ v₀ 1) •
      e = e
    rw [map_one, one_smul]
  let qIso : Xab.Iso (Xab.quotient actH) :=
    { equivV := Equiv.ofBijective (Xab.quotientProj actH).mapV
        ⟨fun _ _ h ↦ let ⟨k, hk⟩ := (Xab.quotientProj_mapV_eq_iff actH).mp h
          hk.symm.trans (hActBot k _), Quotient.mk_surjective⟩
      equivE := Equiv.ofBijective (Xab.quotientProj actH).mapE
        ⟨fun _ _ h ↦ let ⟨k, hk⟩ := (Xab.quotientProj_mapE_eq_iff actH).mp h
          hk.symm.trans (hActEBot k _), Quotient.mk_surjective⟩
      map_o _ := rfl, map_t _ := rfl, map_inv _ := rfl }
  exact ⟨hIso.trans qIso.symm⟩

/-! ### Topological/combinatorial degree obstruction for `not_isEssentiallyEuclidean` -/

private lemma basis_det_ne_zero {d : ℕ} (F : Subgroup (Multiplicative (Fin d → ℤ)))
    (bEq : Multiplicative (Fin d → ℤ) ≃* F) (k : ℕ) (hk : 0 < k)
    (hkv : ∀ v : Fin d → ℤ, ofAdd (k • v) ∈ F) :
    (Matrix.of fun r c : Fin d ↦
      toAdd (bEq.symm ⟨ofAdd (k • (fun i j : Fin d ↦ if j = i then (1 : ℤ) else 0) c),
        hkv _⟩) r).det ≠ 0 := by
  classical
  let eStd : Fin d → (Fin d → ℤ) := fun i j ↦ if j = i then 1 else 0
  let W : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun r c ↦
    toAdd (bEq.symm ⟨ofAdd (k • eStd c), hkv _⟩) r
  intro hdet
  have hcol : ∃ c : Fin d → ℚ, c ≠ 0 ∧ (W.map (algebraMap ℤ ℚ)) *ᵥ c = 0 := by
    have hqdet : (W.map (algebraMap ℤ ℚ)).det = 0 := by
      change (RingHom.mapMatrix (algebraMap ℤ ℚ) W).det = 0
      rw [← RingHom.map_det, hdet, map_zero]
    exact Matrix.exists_mulVec_eq_zero_iff.mpr hqdet
  obtain ⟨c, hc0, hWc⟩ := hcol
  let M : ℕ := ∏ i : Fin d, (c i).den
  have hMpos : 0 < M := Finset.prod_pos fun i _ ↦ (c i).den_pos
  let z : Fin d → ℤ := fun i ↦ (M : ℤ) / ((c i).den : ℤ) * (c i).num
  have hzc : ∀ i : Fin d, (z i : ℚ) = (M : ℚ) * c i := fun i ↦ by
    have hdiv : ((c i).den : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr
      (Finset.dvd_prod_of_mem (fun j ↦ (c j).den) (Finset.mem_univ i))
    have hden0 : (((c i).den : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast (c i).den_ne_zero
    have hq := Int.cast_mul (α := ℚ) ((M : ℤ) / ((c i).den : ℤ)) (c i).num
    rw [Int.cast_div hdiv hden0] at hq
    change (((M : ℤ) / ((c i).den : ℤ) * (c i).num : ℤ) : ℚ) = (M : ℚ) * c i
    rw [hq, Int.cast_natCast]
    have hcd : c i * ((c i).den : ℚ) = ((c i).num : ℚ) := Rat.mul_den_eq_num (c i)
    rw [← hcd, div_mul_eq_mul_div, ← mul_assoc]
    exact mul_div_cancel_right₀ ((M : ℚ) * c i) (mod_cast (c i).den_ne_zero)
  have hz0 : z ≠ 0 := by
    intro hz; apply hc0; ext i
    have hi : (z i : ℚ) = 0 := by rw [congrFun hz i]; simp
    rw [hzc] at hi
    exact (mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr hMpos.ne')
  have hWz : W *ᵥ z = 0 := by
    ext r
    have hqr : (((W *ᵥ z) r : ℤ) : ℚ) = 0 := by
      have h0 := congrFun hWc r
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Pi.zero_apply] at h0 ⊢
      push_cast
      have hMmul : ∀ j, (W r j : ℚ) * (z j : ℚ) = (M : ℚ) * ((W r j : ℚ) * c j) := fun j ↦ by
        rw [hzc]; ring
      simp_rw [hMmul, ← Finset.mul_sum]
      simpa [Matrix.mulVec, dotProduct] using mul_eq_zero_of_right (M : ℚ) h0
    exact Int.cast_eq_zero.mp hqr
  have hSum : ∑ cIdx : Fin d, (z cIdx • (k • eStd cIdx)) = 0 := by
    let gSum : F := ∏ cIdx : Fin d, ⟨ofAdd (k • eStd cIdx), hkv _⟩ ^ (z cIdx)
    have hg1 : bEq.symm gSum = 1 := by
      apply toAdd.injective; ext r
      rw [show toAdd (1 : Multiplicative (Fin d → ℤ)) r = 0 from rfl,
        map_prod bEq.symm, toAdd_prod]
      have hW' : ∑ cIdx : Fin d, W r cIdx * z cIdx = 0 := congrFun hWz r
      simp only [W, Matrix.of_apply, Finset.sum_apply, map_zpow, toAdd_zpow, Pi.smul_apply,
        smul_eq_mul] at hW' ⊢
      simpa [mul_comm] using hW'
    have hg1' : (gSum : Multiplicative (Fin d → ℤ)) = 1 :=
      congrArg Subtype.val (bEq.symm.injective (hg1.trans (map_one bEq.symm).symm))
    have hAdd : toAdd (gSum : Multiplicative (Fin d → ℤ)) = 0 := by
      rw [hg1', toAdd_one]
    dsimp only [gSum] at hAdd
    have hcoe : (gSum : Multiplicative (Fin d → ℤ)) =
        ∏ cIdx : Fin d, (ofAdd (k • eStd cIdx)) ^ (z cIdx) := by
      change F.subtype (∏ cIdx : Fin d, (⟨ofAdd (k • eStd cIdx), hkv _⟩ : F) ^ (z cIdx)) = _
      rw [map_prod F.subtype]
      refine Finset.prod_congr rfl fun cIdx _ ↦ ?_
      rw [map_zpow F.subtype]; rfl
    have hAdd' : toAdd (∏ cIdx : Fin d, (ofAdd (k • eStd cIdx)) ^ (z cIdx)) = 0 := by
      rwa [← hcoe]
    rw [toAdd_prod] at hAdd'
    simpa only [toAdd_zpow, toAdd_ofAdd] using hAdd'
  apply hz0; ext r
  have hr := congrFun hSum r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, eStd, Pi.zero_apply] at hr
  have hsumr : ∑ x : Fin d, z x * ((k : ℤ) * (if r = x then 1 else 0)) = z r * (k : ℤ) := by
    rw [Finset.sum_eq_single r (fun x _ hx ↦ by simp [Ne.symm hx])
      (fun hm ↦ absurd (Finset.mem_univ r) hm)]
    simp
  change (∑ x : Fin d, z x * ((k : ℤ) * (if r = x then 1 else 0))) = 0 at hr
  rw [hsumr] at hr
  have hk0 : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  rcases mul_eq_zero.mp hr with hzr | hkr
  · exact hzr
  · exact absurd hkr hk0

private lemma parity_no_triangle {d : ℕ}
    {a b c : Fin d → ℤ}
    (hab : ∑ i : Fin d, (a i - b i).natAbs ≤ 1)
    (hbc : ∑ i : Fin d, (b i - c i).natAbs ≤ 1)
    (hac : ∑ i : Fin d, (a i - c i).natAbs ≤ 1) :
    a = b ∨ b = c ∨ a = c := by
  by_contra h
  push Not at h; obtain ⟨hab', hbc', hac'⟩ := h
  have hpar : ∀ u v : Fin d → ℤ, u ≠ v → ∑ i : Fin d, (u i - v i).natAbs ≤ 1 →
      (∑ i : Fin d, u i) % 2 ≠ (∑ i : Fin d, v i) % 2 := by
    intro u v huv hle
    have hex : ∃ i : Fin d, u i ≠ v i := by
      by_contra ha; push Not at ha; exact huv (funext ha)
    obtain ⟨i, _⟩ := hex
    have hoth : ∀ j ≠ i, u j = v j := fun j hj ↦ by
      by_contra hne
      have h1 := Finset.sum_pair hj.symm (f := fun k ↦ (u k - v k).natAbs)
      have h2 := Finset.sum_le_sum_of_subset (f := fun k ↦ (u k - v k).natAbs)
        (Finset.subset_univ ({i, j} : Finset (Fin d)))
      omega
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hoth j hj])
      (fun hm ↦ absurd (Finset.mem_univ i) hm)] at hle
    have hdiff : u i - v i = 1 ∨ u i - v i = -1 := by omega
    have hsum : ∑ j : Fin d, u j - ∑ j : Fin d, v j = u i - v i := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hoth j hj])
        (fun hm ↦ absurd (Finset.mem_univ i) hm)]
    omega
  have p1 := hpar a b hab' hab
  have p2 := hpar b c hbc' hbc
  have p3 := hpar a c hac' hac
  omega

/-- 2D determinant helper for the triangular-lattice boundary-telescoping proof. -/
private def det2 (a b : Fin 2 → ℤ) : ℤ := a 0 * b 1 - a 1 * b 0

private lemma det2_sub_add_det2_sub (a b c d : Fin 2 → ℤ) :
    det2 (b - a) (c - a) + det2 (c - a) (d - a) =
      det2 a b + det2 b c + det2 c d + det2 d a := by
  simp only [det2, Pi.sub_apply]; ring

private lemma det2_eq_zero_of_eq_or {a b c : Fin 2 → ℤ} (h : a = b ∨ b = c ∨ a = c) :
    det2 (b - a) (c - a) = 0 := by
  rcases h with rfl | rfl | rfl <;> simp only [det2, Pi.sub_apply, sub_self] <;> ring

private lemma sum_range_sub_rev (f : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ Finset.range k, (f i - f (i + 1)) = f 0 - f k := by
  have hs := congrArg Neg.neg (Finset.sum_range_sub f k)
  simp only [← Finset.sum_neg_distrib, neg_sub] at hs
  exact hs

private lemma det2_grid_obstruction (coord2 : ℕ × ℕ → Fin 2 → ℤ)
    (k : ℕ) (vA vB : Fin 2 → ℤ)
    (hperA : ∀ i j : ℕ, coord2 (i + k, j) = coord2 (i, j) + vA)
    (hperB : ∀ i j : ℕ, coord2 (i, j + k) = coord2 (i, j) + vB)
    (hGrid0 : ∀ i j : ℕ,
      let f := coord2 (i, j); let fx := coord2 (i + 1, j)
      let fxy := coord2 (i + 1, j + 1); let fy := coord2 (i, j + 1)
      det2 f fx + det2 fx fxy + det2 fxy fy + det2 fy f = 0) :
    det2 vA vB = 0 := by
  have hTele : ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
      (det2 (coord2 (i, j)) (coord2 (i + 1, j)) +
       det2 (coord2 (i + 1, j)) (coord2 (i + 1, j + 1)) +
       det2 (coord2 (i + 1, j + 1)) (coord2 (i, j + 1)) +
       det2 (coord2 (i, j + 1)) (coord2 (i, j))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ hGrid0 i j
  have hDet2Antisymm : ∀ a b : Fin 2 → ℤ, det2 b a = -det2 a b := fun a b ↦ by
    simp only [det2]; ring
  have hSumSep :
      ∑ i ∈ Finset.range k, det2 (coord2 (i, 0)) (coord2 (i + 1, 0)) +
      ∑ j ∈ Finset.range k, det2 (coord2 (k, j)) (coord2 (k, j + 1)) -
      ∑ i ∈ Finset.range k, det2 (coord2 (i, k)) (coord2 (i + 1, k)) -
      ∑ j ∈ Finset.range k, det2 (coord2 (0, j)) (coord2 (0, j + 1)) = 0 := by
    have hV : ∀ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
        (det2 (coord2 (i + 1, j)) (coord2 (i + 1, j + 1)) +
         det2 (coord2 (i, j + 1)) (coord2 (i, j))) =
        ∑ j ∈ Finset.range k,
          (det2 (coord2 (i + 1, j)) (coord2 (i + 1, j + 1)) -
           det2 (coord2 (i, j)) (coord2 (i, j + 1))) := fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [hDet2Antisymm (coord2 (i, j))]; ring
    have hH : ∀ j ∈ Finset.range k, ∑ i ∈ Finset.range k,
        (det2 (coord2 (i, j)) (coord2 (i + 1, j)) +
         det2 (coord2 (i + 1, j + 1)) (coord2 (i, j + 1))) =
        ∑ i ∈ Finset.range k,
          (det2 (coord2 (i, j)) (coord2 (i + 1, j)) -
           det2 (coord2 (i, j + 1)) (coord2 (i + 1, j + 1))) := fun j _ ↦
      Finset.sum_congr rfl fun i _ ↦ by rw [hDet2Antisymm (coord2 (i, j + 1))]; ring
    have hSplit :
        (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
          (det2 (coord2 (i, j)) (coord2 (i + 1, j)) +
           det2 (coord2 (i + 1, j + 1)) (coord2 (i, j + 1)))) +
        (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
          (det2 (coord2 (i + 1, j)) (coord2 (i + 1, j + 1)) +
           det2 (coord2 (i, j + 1)) (coord2 (i, j)))) = 0 := by
      rw [← Finset.sum_add_distrib]
      convert hTele using 2 with i _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hVSum : (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
        (det2 (coord2 (i + 1, j)) (coord2 (i + 1, j + 1)) +
         det2 (coord2 (i, j + 1)) (coord2 (i, j)))) =
        ∑ j ∈ Finset.range k, det2 (coord2 (k, j)) (coord2 (k, j + 1)) -
        ∑ j ∈ Finset.range k, det2 (coord2 (0, j)) (coord2 (0, j + 1)) := by
      rw [Finset.sum_congr rfl hV]
      simpa [Finset.sum_sub_distrib] using Finset.sum_range_sub (fun i ↦
        ∑ j ∈ Finset.range k, det2 (coord2 (i, j)) (coord2 (i, j + 1))) k
    have hHSum : (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
        (det2 (coord2 (i, j)) (coord2 (i + 1, j)) +
         det2 (coord2 (i + 1, j + 1)) (coord2 (i, j + 1)))) =
        ∑ i ∈ Finset.range k, det2 (coord2 (i, 0)) (coord2 (i + 1, 0)) -
        ∑ i ∈ Finset.range k, det2 (coord2 (i, k)) (coord2 (i + 1, k)) := by
      rw [Finset.sum_comm, Finset.sum_congr rfl hH]
      have hs := Finset.sum_range_sub (fun j ↦ ∑ i ∈ Finset.range k,
        det2 (coord2 (i, j)) (coord2 (i + 1, j))) k
      simp_rw [Finset.sum_sub_distrib] at hs ⊢; linarith
    linarith
  have hDetShift : ∀ a b c : Fin 2 → ℤ,
      det2 (a + c) (b + c) - det2 a b = det2 (a - b) c := fun a b c ↦ by
    simp only [det2, Pi.add_apply, Pi.sub_apply]; ring
  have hTop : ∑ i ∈ Finset.range k, det2 (coord2 (i, k)) (coord2 (i + 1, k)) =
      ∑ i ∈ Finset.range k, det2 (coord2 (i, 0) + vB) (coord2 (i + 1, 0) + vB) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← Nat.zero_add k, hperB i 0, hperB (i + 1) 0]
  have hRight : ∑ j ∈ Finset.range k, det2 (coord2 (k, j)) (coord2 (k, j + 1)) =
      ∑ j ∈ Finset.range k, det2 (coord2 (0, j) + vA) (coord2 (0, j + 1) + vA) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← Nat.zero_add k, hperA 0 j, hperA 0 (j + 1)]
  have hTopDiff : (∑ i ∈ Finset.range k, det2 (coord2 (i, k)) (coord2 (i + 1, k))) -
      (∑ i ∈ Finset.range k, det2 (coord2 (i, 0)) (coord2 (i + 1, 0))) = det2 vB vA := by
    rw [hTop, ← Finset.sum_sub_distrib]; simp_rw [hDetShift]
    have hsplit : ∑ i ∈ Finset.range k, det2 (coord2 (i, 0) - coord2 (i + 1, 0)) vB =
        (∑ i ∈ Finset.range k, (coord2 (i, 0) 0 - coord2 (i + 1, 0) 0)) * vB 1 -
        (∑ i ∈ Finset.range k, (coord2 (i, 0) 1 - coord2 (i + 1, 0) 1)) * vB 0 := by
      simp only [det2, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hsplit, sum_range_sub_rev (fun i ↦ coord2 (i, 0) 0) k,
      sum_range_sub_rev (fun i ↦ coord2 (i, 0) 1) k]
    have h0a := congrFun (hperA 0 0) 0
    have h1a := congrFun (hperA 0 0) 1
    simp only [Nat.zero_add, Pi.add_apply] at h0a h1a
    change (coord2 (0, 0) 0 - coord2 (k, 0) 0) * vB 1 -
      (coord2 (0, 0) 1 - coord2 (k, 0) 1) * vB 0 = vB 0 * vA 1 - vB 1 * vA 0
    rw [h0a, h1a]; ring
  have hRightDiff : (∑ j ∈ Finset.range k, det2 (coord2 (k, j)) (coord2 (k, j + 1))) -
      (∑ j ∈ Finset.range k, det2 (coord2 (0, j)) (coord2 (0, j + 1))) = det2 vA vB := by
    rw [hRight, ← Finset.sum_sub_distrib]; simp_rw [hDetShift]
    have hsplit : ∑ j ∈ Finset.range k, det2 (coord2 (0, j) - coord2 (0, j + 1)) vA =
        (∑ j ∈ Finset.range k, (coord2 (0, j) 0 - coord2 (0, j + 1) 0)) * vA 1 -
        (∑ j ∈ Finset.range k, (coord2 (0, j) 1 - coord2 (0, j + 1) 1)) * vA 0 := by
      simp only [det2, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hsplit, sum_range_sub_rev (fun j ↦ coord2 (0, j) 0) k,
      sum_range_sub_rev (fun j ↦ coord2 (0, j) 1) k]
    have h0b := congrFun (hperB 0 0) 0
    have h1b := congrFun (hperB 0 0) 1
    simp only [Nat.zero_add, Pi.add_apply] at h0b h1b
    change (coord2 (0, 0) 0 - coord2 (0, k) 0) * vA 1 -
      (coord2 (0, 0) 1 - coord2 (0, k) 1) * vA 0 = vA 0 * vB 1 - vA 1 * vB 0
    rw [h0b, h1b]; ring
  have hba := hDet2Antisymm vA vB
  omega

/-! ### Example 3.12(ii) (`\label{example: more}` (ii)): Triangular lattice -/

/-- Edge displacement set in `ℤ²` defining `triangularMultigraph`. -/
@[expose] def triDirs : Set (Fin 2 → ℤ) :=
  { fun i ↦ if i = 0 then 1 else 0, fun i ↦ if i = 0 then -1 else 0,
    fun i ↦ if i = 1 then 1 else 0, fun i ↦ if i = 1 then -1 else 0,
    fun _ ↦ 1, fun _ ↦ -1 }

private lemma triDirs_neg {v : Fin 2 → ℤ} (hv : v ∈ triDirs) : -v ∈ triDirs := by
  simp only [triDirs, Set.mem_insert_iff, Set.mem_singleton_iff] at hv ⊢
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · right; left; ext i; fin_cases i <;> rfl
  · left; ext i; fin_cases i <;> rfl
  · right; right; right; left; ext i; fin_cases i <;> rfl
  · right; right; left; ext i; fin_cases i <;> rfl
  · right; right; right; right; right; ext i; fin_cases i <;> rfl
  · right; right; right; right; left; ext i; fin_cases i <;> rfl

/-- The triangular symmetric multigraph on `Fin 2 → ℤ`. -/
@[expose] def triangularMultigraph : SymMultigraph.{0, 0} where
  V := Fin 2 → ℤ
  E := {p : (Fin 2 → ℤ) × (Fin 2 → ℤ) // p.2 - p.1 ∈ triDirs}
  o p := p.1.1; t p := p.1.2
  inv p := ⟨(p.1.2, p.1.1), by rw [← neg_sub]; exact triDirs_neg p.2⟩
  inv_inv _ := Subtype.ext (Prod.ext rfl rfl); o_inv _ := rfl; t_inv _ := rfl

@[simp] theorem triangularMultigraph_o (p : triangularMultigraph.E) :
    triangularMultigraph.o p = p.1.1 := rfl
@[simp] theorem triangularMultigraph_t (p : triangularMultigraph.E) :
    triangularMultigraph.t p = p.1.2 := rfl

/-- Translation action of `Multiplicative (Fin 2 → ℤ)` on `triangularMultigraph`. -/
@[expose] def triangularAction : Multiplicative (Fin 2 → ℤ) →* triangularMultigraph.Aut where
  toFun g :=
    { equivV :=
        { toFun := fun (v : Fin 2 → ℤ) ↦ toAdd g + v
          invFun := fun (v : Fin 2 → ℤ) ↦ -toAdd g + v
          left_inv := fun (v : Fin 2 → ℤ) ↦ neg_add_cancel_left _ v
          right_inv := fun (v : Fin 2 → ℤ) ↦ add_neg_cancel_left _ v }
      equivE :=
        { toFun p := ⟨(toAdd g + p.1.1, toAdd g + p.1.2), by
            simpa [add_sub_add_left_eq_sub] using p.2⟩
          invFun p := ⟨(-toAdd g + p.1.1, -toAdd g + p.1.2), by
            simpa [add_sub_add_left_eq_sub] using p.2⟩
          left_inv p := Subtype.ext (Prod.ext (neg_add_cancel_left _ _) (neg_add_cancel_left _ _))
          right_inv p := Subtype.ext (Prod.ext (add_neg_cancel_left _ _)
            (add_neg_cancel_left _ _)) }
      map_o _ := rfl
      map_t _ := rfl
      map_inv _ := rfl }
  map_one' := Aut.ext (fun (x : Fin 2 → ℤ) ↦ zero_add x)
    (fun p ↦ Subtype.ext (Prod.ext (zero_add (p.1.1 : Fin 2 → ℤ)) (zero_add (p.1.2 : Fin 2 → ℤ))))
  map_mul' _ _ := Aut.ext (fun (x : Fin 2 → ℤ) ↦ add_assoc _ _ x)
    (fun p ↦ Subtype.ext (Prod.ext (add_assoc _ _ (p.1.1 : Fin 2 → ℤ))
      (add_assoc _ _ (p.1.2 : Fin 2 → ℤ))))

@[simp] theorem triangularAction_smul_V (g : Multiplicative (Fin 2 → ℤ))
    (v : triangularMultigraph.V) :
    triangularAction g • v =
      (show triangularMultigraph.V from fun i ↦ toAdd g i + (v : Fin 2 → ℤ) i) := rfl

@[simp] theorem triangularAction_smul_E_fst (g : Multiplicative (Fin 2 → ℤ))
    (e : triangularMultigraph.E) :
    ((triangularAction g • e : triangularMultigraph.E).1).1 = toAdd g + (e.1.1 : Fin 2 → ℤ) := rfl

@[simp] theorem triangularAction_smul_E_snd (g : Multiplicative (Fin 2 → ℤ))
    (e : triangularMultigraph.E) :
    ((triangularAction g • e : triangularMultigraph.E).1).2 = toAdd g + (e.1.2 : Fin 2 → ℤ) := rfl

/-- The triangular multigraph is connected. -/
theorem triangular_isConnected : triangularMultigraph.IsConnected := by
  refine ⟨⟨(0 : Fin 2 → ℤ)⟩, fun a b ↦ ?_⟩
  have hEucStep : ∀ (p q : Fin 2 → ℤ), ∑ i : Fin 2, (p i - q i).natAbs = 1 →
      Nonempty (triangularMultigraph.Path p q) := by
    intro p q h1
    have hpq : q - p ∈ triDirs := by
      have hfin : (p 0 - q 0).natAbs + (p 1 - q 1).natAbs = 1 := by
        simpa [Fin.sum_univ_two] using h1
      have hcase : (q 0 - p 0 = 1 ∧ q 1 - p 1 = 0) ∨ (q 0 - p 0 = -1 ∧ q 1 - p 1 = 0) ∨
          (q 0 - p 0 = 0 ∧ q 1 - p 1 = 1) ∨ (q 0 - p 0 = 0 ∧ q 1 - p 1 = -1) := by omega
      simp only [triDirs, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hcase with ⟨h0, h1'⟩ | ⟨h0, h1'⟩ | ⟨h0, h1'⟩ | ⟨h0, h1'⟩
      · left; ext i; fin_cases i <;> simp [h0, h1']
      · right; left; ext i; fin_cases i <;> simp [h0, h1']
      · right; right; left; ext i; fin_cases i <;> simp [h0, h1']
      · right; right; right; left; ext i; fin_cases i <;> simp [h0, h1']
    exact ⟨.cons (X := triangularMultigraph) ⟨(p, q), hpq⟩ rfl rfl .nil⟩
  have hWalk : ∀ {x y : (euclideanMultigraph 2).V}, (euclideanMultigraph 2).Path x y →
      Nonempty (triangularMultigraph.Path x y) := by
    intro x y p; induction p with
    | nil => exact ⟨.nil⟩
    | @cons u v _ e ho ht _ ih =>
        have ho' : e.1.1 = u := ho
        have ht' : e.1.2 = v := ht
        have hstep : ∑ i : Fin 2, ((u : Fin 2 → ℤ) i - (v : Fin 2 → ℤ) i).natAbs = 1 := by
          rw [← ho', ← ht']; exact e.2
        obtain ⟨q₁⟩ := hEucStep u v hstep
        obtain ⟨q₂⟩ := ih
        exact ⟨q₁.append q₂⟩
  exact hWalk ((euclideanCrystalLattice 2 (by decide)).isConnected.2 a b).some

/-- The quotient of the triangular multigraph by `ℤ²` is a crystal. -/
theorem triangular_quotient_isCrystal :
    (triangularMultigraph.quotient triangularAction).IsCrystal := by
  refine ⟨fun e₀ he₀ ↦ ?_, ?_, ?_⟩
  · obtain ⟨e, rfl⟩ := Quotient.mk_surjective e₀
    obtain ⟨g, hg⟩ := (triangularMultigraph.quotientProj_mapE_eq_iff triangularAction).mp he₀
    have hg' : triangularAction g • e = triangularMultigraph.inv e := hg
    have h1 : toAdd g + e.1.1 = e.1.2 := by
      have h := congrArg (fun p : triangularMultigraph.E ↦ p.1.1) hg'
      rwa [triangularAction_smul_E_fst] at h
    have h2 : toAdd g + e.1.2 = e.1.1 := by
      have h := congrArg (fun p : triangularMultigraph.E ↦ p.1.2) hg'
      rwa [triangularAction_smul_E_snd] at h
    have hba : (2 : ℤ) • (e.1.2 - e.1.1) = 0 := by
      ext i; have hi1 := congrFun h1 i; have hi2 := congrFun h2 i
      change toAdd g i + e.1.1 i = e.1.2 i at hi1
      change toAdd g i + e.1.2 i = e.1.1 i at hi2
      change (2 : ℤ) * (e.1.2 i - e.1.1 i) = 0; omega
    have heq : e.1.2 - e.1.1 = 0 := (smul_eq_zero.mp hba).resolve_left (by decide)
    have hdiff0 : (e.1.2 - e.1.1) 0 = 0 := congrFun heq 0
    have hdiff1 : (e.1.2 - e.1.1) 1 = 0 := congrFun heq 1
    rcases e.2 with h | h | h | h | h | h
    · have hc := congrFun h 0; change _ = (1 : ℤ) at hc; omega
    · have hc := congrFun h 0; change _ = (-1 : ℤ) at hc; omega
    · have hc := congrFun h 1; change _ = (1 : ℤ) at hc; omega
    · have hc := congrFun h 1; change _ = (-1 : ℤ) at hc; omega
    · have hc := congrFun h 0; change _ = (1 : ℤ) at hc; omega
    · have hc := congrFun h 0; change _ = (-1 : ℤ) at hc; omega
  · exact Finite.of_surjective (fun _ : Unit ↦
        (triangularMultigraph.quotientProj triangularAction).mapV (0 : Fin 2 → ℤ)) fun v ↦ by
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective v
      let x' : Fin 2 → ℤ := x
      refine ⟨(), (triangularMultigraph.quotientProj_mapV_eq_iff triangularAction).mpr
        ⟨ofAdd (-x'), ?_⟩⟩
      let v0 : triangularMultigraph.V := (0 : Fin 2 → ℤ)
      let xV : triangularMultigraph.V := x'
      change triangularAction (ofAdd (-x')) • xV = v0
      rw [triangularAction_smul_V, toAdd_ofAdd]
      exact funext fun i ↦ neg_add_cancel (x' i)
  · have : triDirs.Finite := by simp [triDirs]
    have _ : Finite ↥triDirs := this.to_subtype
    refine Finite.of_surjective (fun d : ↥triDirs ↦
      (triangularMultigraph.quotientProj triangularAction).mapE
        (⟨((0 : Fin 2 → ℤ), d.1), by
          change (d.1 - (0 : Fin 2 → ℤ)) ∈ triDirs
          rw [sub_zero]; exact d.2⟩ : triangularMultigraph.E)) fun e₀ ↦ by
      obtain ⟨e, rfl⟩ := Quotient.mk_surjective e₀
      let eD : triangularMultigraph.E :=
        ⟨((0 : Fin 2 → ℤ), e.1.2 - e.1.1), by simpa using e.2⟩
      refine ⟨⟨e.1.2 - e.1.1, e.2⟩,
        (triangularMultigraph.quotientProj_mapE_eq_iff triangularAction).mpr
          ⟨ofAdd (-e.1.1), ?_⟩⟩
      change triangularAction (ofAdd (-e.1.1)) • e = eD
      apply Subtype.ext; apply Prod.ext
      · rw [triangularAction_smul_E_fst, toAdd_ofAdd]
        exact neg_add_cancel (e.1.1 : Fin 2 → ℤ)
      · rw [triangularAction_smul_E_snd, toAdd_ofAdd]
        exact funext fun i ↦ by
          change -(e.1.1 i) + e.1.2 i = e.1.2 i - e.1.1 i; omega

/-- The triangular crystal lattice of dimension `2`. -/
@[expose] def triangularCrystalLattice :
    CrystalLattice.{0, 0, 0} (Multiplicative (Fin 2 → ℤ)) where
  toSymMultigraph := triangularMultigraph
  action := triangularAction
  isConnected := triangular_isConnected
  isFree g x h := by
    let xV : triangularMultigraph.V := x
    change triangularAction g • xV = xV at h
    rw [triangularAction_smul_V] at h
    apply toAdd.injective; ext i
    have hi := congrFun h i
    change toAdd g i + (x : Fin 2 → ℤ) i = (x : Fin 2 → ℤ) i at hi
    change toAdd g i = 0; omega
  rank_pos := by
    change 0 < (euclideanCrystalLattice 2 (by decide)).dim
    rw [dim_euclideanCrystalLattice]; decide
  quotient_isCrystal := triangular_quotient_isCrystal

@[simp] theorem triangularCrystalLattice_toSymMultigraph :
    triangularCrystalLattice.toSymMultigraph = triangularMultigraph := rfl

@[simp] theorem triangularCrystalLattice_action :
    triangularCrystalLattice.action = triangularAction := rfl

@[simp] theorem dim_triangularCrystalLattice : triangularCrystalLattice.dim = 2 := by
  change (euclideanCrystalLattice 2 (by decide)).dim = 2
  exact dim_euclideanCrystalLattice 2 (by decide)

/-- The triangular crystal lattice is not essentially Euclidean. -/
theorem not_isEssentiallyEuclidean_triangular :
    ¬ triangularCrystalLattice.IsEssentiallyEuclidean := by
  rintro ⟨C0, hEE⟩
  let hdim : triangularCrystalLattice.dim = 2 := dim_triangularCrystalLattice
  let eDim : Fin 2 ≃ Fin triangularCrystalLattice.dim := (finCongr hdim).symm
  let eqV : Multiplicative (Fin 2 → ℤ) ≃* Multiplicative (Fin triangularCrystalLattice.dim → ℤ) :=
    { toFun g := ofAdd fun i ↦ toAdd g (eDim.symm i)
      invFun g := ofAdd fun j ↦ toAdd g (eDim j)
      left_inv g := toAdd.injective (funext fun j ↦ by simp)
      right_inv g := toAdd.injective (funext fun i ↦ by simp)
      map_mul' _ _ := rfl }
  let bEq : Multiplicative (Fin 2 → ℤ) ≃* C0.subgrp := eqV.trans C0.basisEquiv
  let coord2 : (Fin 2 → ℤ) → (Fin 2 → ℤ) := fun x j ↦
    C0.coord (x : triangularCrystalLattice.toSymMultigraph.V) (eDim j)
  have hcoord2_per : ∀ (k : ℕ) (hkv : ∀ v : Fin 2 → ℤ, ofAdd (k • v) ∈ C0.subgrp)
      (x v : Fin 2 → ℤ),
      coord2 (x + k • v) = coord2 x + toAdd (bEq.symm ⟨ofAdd (k • v), hkv v⟩) := by
    intro k hkv x v
    let u : Fin triangularCrystalLattice.dim → ℤ :=
      toAdd (C0.basisEquiv.symm ⟨ofAdd (k • v), hkv v⟩)
    let xV : triangularCrystalLattice.toSymMultigraph.V := x
    let gV : triangularCrystalLattice.toSymMultigraph.V :=
      triangularCrystalLattice.action (C0.basisEquiv (ofAdd u)) • xV
    have h2 : (x + k • v : Fin 2 → ℤ) = gV := by
      have hg : toAdd (C0.basisEquiv (ofAdd u) : Multiplicative (Fin 2 → ℤ)) = k • v := by
        simp only [u, ofAdd_toAdd, MulEquiv.apply_symm_apply, toAdd_ofAdd]
      exact funext fun i ↦ by
        change (x + k • v) i = toAdd (C0.basisEquiv (ofAdd u) : Multiplicative (Fin 2 → ℤ)) i + x i
        rw [hg]; simp [add_comm]
    ext j
    change C0.coord (x + k • v : triangularCrystalLattice.toSymMultigraph.V) (eDim j) = _
    rw [show (x + k • v : triangularCrystalLattice.toSymMultigraph.V) = gV from h2]
    dsimp only [gV]
    rw [C0.coord_smul_basisEquiv]
    simp only [coord2, u, Pi.add_apply, add_comm]
    congr 1
  have hF : C0.subgrp.FiniteIndex := C0.finiteIndex
  have _ : Finite (Multiplicative (Fin 2 → ℤ) ⧸ C0.subgrp) :=
    Subgroup.finiteIndex_iff_finite_quotient.mp hF
  let k : ℕ := C0.subgrp.index
  have hkpos : 0 < k := C0.subgrp.index_pos
  have hkv : ∀ v : Fin 2 → ℤ, ofAdd (k • v) ∈ C0.subgrp := fun v ↦ by
    simpa only [← ofAdd_nsmul] using C0.subgrp.pow_index_mem (ofAdd v)
  let eStd : Fin 2 → (Fin 2 → ℤ) := fun i j ↦ if j = i then 1 else 0
  let W : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun r c ↦
    toAdd (bEq.symm ⟨ofAdd (k • eStd c), hkv (eStd c)⟩) r
  have hWdet : W.det ≠ 0 := basis_det_ne_zero C0.subgrp bEq k hkpos hkv
  let vA : Fin 2 → ℤ := fun i ↦ toAdd (bEq.symm ⟨ofAdd (k • eStd 0), hkv (eStd 0)⟩) i
  let vB : Fin 2 → ℤ := fun i ↦ toAdd (bEq.symm ⟨ofAdd (k • eStd 1), hkv (eStd 1)⟩) i
  have hvAB : det2 vA vB = W.det := by
    dsimp only [det2, vA, vB]; rw [Matrix.det_fin_two]; dsimp only [W, Matrix.of_apply]; ring
  have hadj : ∀ a b : Fin 2 → ℤ, (b - a) ∈ triDirs →
      ∑ j : Fin 2, (coord2 a j - coord2 b j).natAbs ≤ 1 := fun a b hab ↦ by
    have hle : C0.blockMultigraph.edist (C0.coord a) (C0.coord b) ≤ 1 :=
      C0.blockMultigraph.edist_o_t_le_one ⟨(C0.coord a, C0.coord b), ⟨(a, b), hab⟩, rfl, rfl⟩
    rw [hEE, edist_euclideanMultigraph] at hle
    have hsum : ∑ j : Fin 2, (coord2 a j - coord2 b j).natAbs =
        ∑ i : Fin triangularCrystalLattice.dim, (C0.coord a i - C0.coord b i).natAbs :=
      Equiv.sum_comp eDim (fun i ↦ (C0.coord a i - C0.coord b i).natAbs)
    rw [hsum]; exact_mod_cast hle
  have htri : ∀ a b c : Fin 2 → ℤ,
      (b - a) ∈ triDirs → (c - b) ∈ triDirs → (c - a) ∈ triDirs →
      det2 (coord2 b - coord2 a) (coord2 c - coord2 a) = 0 := fun a b c hab hbc hac ↦
    det2_eq_zero_of_eq_or (parity_no_triangle
      (hadj a b hab) (hadj b c hbc) (hadj a c hac))
  have hDet0 : det2 vA vB = 0 := det2_grid_obstruction
    (fun p ↦ coord2 (p.1 • eStd 0 + p.2 • eStd 1)) k vA vB
    (fun i j ↦ by
      rw [show (i + k) • eStd 0 + j • eStd 1 = (i • eStd 0 + j • eStd 1) + k • eStd 0 by
        simp only [add_smul]; abel]
      exact hcoord2_per k hkv _ (eStd 0))
    (fun i j ↦ by
      rw [show i • eStd 0 + (j + k) • eStd 1 = (i • eStd 0 + j • eStd 1) + k • eStd 1 by
        simp only [add_smul]; abel]
      exact hcoord2_per k hkv _ (eStd 1))
    (fun i j ↦ by
      let u00 := i • eStd 0 + j • eStd 1
      let u10 := (i + 1) • eStd 0 + j • eStd 1
      let u11 := (i + 1) • eStd 0 + (j + 1) • eStd 1
      let u01 := i • eStd 0 + (j + 1) • eStd 1
      have h01 : u10 - u00 ∈ triDirs := Or.inl (by
        ext m; simp only [u10, u00, eStd]; fin_cases m <;> simp)
      have h12 : u11 - u10 ∈ triDirs := Or.inr (Or.inr (Or.inl (by
        ext m; simp only [u11, u10, eStd]; fin_cases m <;> simp)))
      have h02 : u11 - u00 ∈ triDirs := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
        ext m; simp only [u11, u00, eStd]; fin_cases m <;> simp)))))
      have h23 : u01 - u11 ∈ triDirs := Or.inr (Or.inl (by
        ext m; simp only [u01, u11, eStd]; fin_cases m <;> simp))
      have h03 : u01 - u00 ∈ triDirs := Or.inr (Or.inr (Or.inl (by
        ext m; simp only [u01, u00, eStd]; fin_cases m <;> simp)))
      have ha := htri u00 u10 u11 h01 h12 h02
      have hb := htri u00 u11 u01 h02 h23 h03
      change det2 (coord2 u00) (coord2 u10) + det2 (coord2 u10) (coord2 u11) +
        det2 (coord2 u11) (coord2 u01) + det2 (coord2 u01) (coord2 u00) = 0
      rw [← det2_sub_add_det2_sub (coord2 u00) (coord2 u10) (coord2 u11) (coord2 u01)]
      rw [ha, hb]; ring)
  exact hWdet (hvAB ▸ hDet0)

/-! ### Example 3.12(iii) (`\label{example: more}` (iii)): Nearest `n`-neighbor lattice `ℤᵈₙ` -/

/-- The `ℓ¹` norm of a vector in `ℤᵈ`. -/
@[expose] def l1Vec {d : ℕ} (v : Fin d → ℤ) : ℕ := ∑ i : Fin d, (v i).natAbs

private lemma l1Vec_neg {d : ℕ} (v : Fin d → ℤ) : l1Vec (-v) = l1Vec v := by
  simp [l1Vec, Pi.neg_apply, Int.natAbs_neg]

private lemma l1Vec_sub_comm {d : ℕ} (a b : Fin d → ℤ) : l1Vec (a - b) = l1Vec (b - a) := by
  rw [← l1Vec_neg (a - b), neg_sub]

/-- The Euclidean symmetric multigraph with nearest `n`-neighbor edges `ℤᵈₙ`. -/
@[expose] def nearestNeighborMultigraph (d n : ℕ) : SymMultigraph.{0, 0} where
  V := Fin d → ℤ
  E := {p : (Fin d → ℤ) × (Fin d → ℤ) // 0 < l1Vec (p.1 - p.2) ∧ l1Vec (p.1 - p.2) ≤ n}
  o p := p.1.1; t p := p.1.2
  inv p := ⟨(p.1.2, p.1.1), by rw [l1Vec_sub_comm]; exact p.2⟩
  inv_inv _ := Subtype.ext (Prod.ext rfl rfl); o_inv _ := rfl; t_inv _ := rfl

/-- Translation action of `Multiplicative (Fin d → ℤ)` on `nearestNeighborMultigraph d n`. -/
@[expose] def nearestNeighborAction (d n : ℕ) :
    Multiplicative (Fin d → ℤ) →* (nearestNeighborMultigraph d n).Aut where
  toFun g :=
    { equivV :=
        { toFun := fun (v : Fin d → ℤ) ↦ toAdd g + v
          invFun := fun (v : Fin d → ℤ) ↦ -toAdd g + v
          left_inv := fun (v : Fin d → ℤ) ↦ neg_add_cancel_left _ v
          right_inv := fun (v : Fin d → ℤ) ↦ add_neg_cancel_left _ v }
      equivE :=
        { toFun p := ⟨(toAdd g + p.1.1, toAdd g + p.1.2), by
            simpa [add_sub_add_left_eq_sub] using p.2⟩
          invFun p := ⟨(-toAdd g + p.1.1, -toAdd g + p.1.2), by
            simpa [add_sub_add_left_eq_sub] using p.2⟩
          left_inv p := Subtype.ext (Prod.ext (neg_add_cancel_left _ _) (neg_add_cancel_left _ _))
          right_inv p := Subtype.ext (Prod.ext (add_neg_cancel_left _ _)
            (add_neg_cancel_left _ _)) }
      map_o _ := rfl
      map_t _ := rfl
      map_inv _ := rfl }
  map_one' := Aut.ext (fun (x : Fin d → ℤ) ↦ zero_add x)
    (fun p ↦ Subtype.ext (Prod.ext (zero_add (p.1.1 : Fin d → ℤ)) (zero_add (p.1.2 : Fin d → ℤ))))
  map_mul' _ _ := Aut.ext (fun (x : Fin d → ℤ) ↦ add_assoc _ _ x)
    (fun p ↦ Subtype.ext (Prod.ext (add_assoc _ _ (p.1.1 : Fin d → ℤ))
      (add_assoc _ _ (p.1.2 : Fin d → ℤ))))

@[simp] theorem nearestNeighborAction_smul_V {d n : ℕ} (g : Multiplicative (Fin d → ℤ))
    (v : (nearestNeighborMultigraph d n).V) :
    nearestNeighborAction d n g • v =
      (show (nearestNeighborMultigraph d n).V from fun i ↦ toAdd g i + (v : Fin d → ℤ) i) := rfl

@[simp] theorem nearestNeighborAction_smul_E_fst {d n : ℕ} (g : Multiplicative (Fin d → ℤ))
    (e : (nearestNeighborMultigraph d n).E) :
    ((nearestNeighborAction d n g • e : (nearestNeighborMultigraph d n).E).1).1 =
      toAdd g + (e.1.1 : Fin d → ℤ) := rfl

@[simp] theorem nearestNeighborAction_smul_E_snd {d n : ℕ} (g : Multiplicative (Fin d → ℤ))
    (e : (nearestNeighborMultigraph d n).E) :
    ((nearestNeighborAction d n g • e : (nearestNeighborMultigraph d n).E).1).2 =
      toAdd g + (e.1.2 : Fin d → ℤ) := rfl

/-- The nearest-`n`-neighbor lattice `ℤᵈₙ` (`d > 0`, `n > 0`) is connected. -/
theorem nearestNeighbor_isConnected {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    (nearestNeighborMultigraph d n).IsConnected := by
  refine ⟨⟨(0 : Fin d → ℤ)⟩, fun a b ↦ ?_⟩
  have hWalk : ∀ {x y : (euclideanMultigraph d).V}, (euclideanMultigraph d).Path x y →
      Nonempty ((nearestNeighborMultigraph d n).Path x y) := by
    intro x y p; induction p with
    | nil => exact ⟨.nil⟩
    | @cons u v _ e ho ht _ ih =>
        have ho' : e.1.1 = u := ho
        have ht' : e.1.2 = v := ht
        let u' : Fin d → ℤ := u
        let v' : Fin d → ℤ := v
        have h1 : l1Vec (u' - v') = 1 := by
          change ∑ i : Fin d, ((u : Fin d → ℤ) i - (v : Fin d → ℤ) i).natAbs = 1
          rw [← ho', ← ht']; exact e.2
        obtain ⟨q⟩ := ih
        have hstep : (nearestNeighborMultigraph d n).Path u v :=
          .cons (X := nearestNeighborMultigraph d n)
            ⟨(u', v'), by change 0 < l1Vec (u' - v'); omega,
              by change l1Vec (u' - v') ≤ n; omega⟩ rfl rfl .nil
        exact ⟨hstep.append q⟩
  exact hWalk ((euclideanCrystalLattice d hd).isConnected.2 a b).some

/-- The quotient of `nearestNeighborMultigraph d n` by `ℤᵈ` is a crystal. -/
theorem nearestNeighbor_quotient_isCrystal {d n : ℕ} :
    ((nearestNeighborMultigraph d n).quotient (nearestNeighborAction d n)).IsCrystal := by
  refine ⟨fun e₀ he₀ ↦ ?_, ?_, ?_⟩
  · obtain ⟨e, rfl⟩ := Quotient.mk_surjective e₀
    obtain ⟨g, hg⟩ := ((nearestNeighborMultigraph d n).quotientProj_mapE_eq_iff
      (nearestNeighborAction d n)).mp he₀
    have hg' : nearestNeighborAction d n g • e = (nearestNeighborMultigraph d n).inv e := hg
    have h1 : toAdd g + e.1.1 = e.1.2 := by
      have h := congrArg (fun p : (nearestNeighborMultigraph d n).E ↦ p.1.1) hg'
      rwa [nearestNeighborAction_smul_E_fst] at h
    have h2 : toAdd g + e.1.2 = e.1.1 := by
      have h := congrArg (fun p : (nearestNeighborMultigraph d n).E ↦ p.1.2) hg'
      rwa [nearestNeighborAction_smul_E_snd] at h
    have h2ab : (2 : ℤ) • (e.1.1 - e.1.2) = 0 := by
      ext i; have hi1 := congrFun h1 i; have hi2 := congrFun h2 i
      change toAdd g i + e.1.1 i = e.1.2 i at hi1
      change toAdd g i + e.1.2 i = e.1.1 i at hi2
      change (2 : ℤ) * (e.1.1 i - e.1.2 i) = 0; omega
    have hab0 : e.1.1 - e.1.2 = 0 := (smul_eq_zero.mp h2ab).resolve_left (by decide)
    have hz : l1Vec (e.1.1 - e.1.2) = 0 := by rw [hab0]; simp [l1Vec]
    have hpos : 0 < l1Vec (e.1.1 - e.1.2) := e.2.1
    omega
  · exact Finite.of_surjective (fun _ : Unit ↦
        ((nearestNeighborMultigraph d n).quotientProj (nearestNeighborAction d n)).mapV
          (0 : Fin d → ℤ))
      fun v ↦ by
        obtain ⟨x, rfl⟩ := Quotient.mk_surjective v
        let x' : Fin d → ℤ := x
        refine ⟨(), ((nearestNeighborMultigraph d n).quotientProj_mapV_eq_iff
          (nearestNeighborAction d n)).mpr ⟨ofAdd (-x'), ?_⟩⟩
        let v0 : (nearestNeighborMultigraph d n).V := (0 : Fin d → ℤ)
        let xV : (nearestNeighborMultigraph d n).V := x'
        change nearestNeighborAction d n (ofAdd (-x')) • xV = v0
        rw [nearestNeighborAction_smul_V, toAdd_ofAdd]
        exact funext fun i ↦ neg_add_cancel (x' i)
  · let B : Set (Fin d → ℤ) := {v : Fin d → ℤ | l1Vec v ≤ n}
    let fB : ↥B → (Fin d → Fin (2 * n + 1)) := fun v i ↦
      ⟨((v.1 i) + n).toNat, by
        have hv := Finset.single_le_sum (f := fun j ↦ (v.1 j).natAbs)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        have hvle : (v.1 i).natAbs ≤ n := hv.trans v.2
        omega⟩
    have hfB_inj : Function.Injective fB := fun v₁ v₂ h ↦ Subtype.ext <| funext fun i ↦ by
      have hv1 := (Finset.single_le_sum (f := fun j ↦ (v₁.1 j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans v₁.2
      have hv2 := (Finset.single_le_sum (f := fun j ↦ (v₂.1 j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans v₂.2
      have hi := congrArg Fin.val (congrFun h i)
      dsimp only [fB] at hi
      omega
    have _ : Finite ↥B := Finite.of_injective fB hfB_inj
    let edgeDiff : ((nearestNeighborMultigraph d n).quotient (nearestNeighborAction d n)).E → ↥B :=
      fun e₀ ↦
        let e : (nearestNeighborMultigraph d n).E := Quotient.out e₀
        ⟨e.1.2 - e.1.1, by
          change l1Vec (e.1.2 - e.1.1) ≤ n
          rw [l1Vec_sub_comm]; exact e.2.2⟩
    refine Finite.of_injective edgeDiff fun e₁ e₂ h ↦ ?_
    let e1 : (nearestNeighborMultigraph d n).E := Quotient.out e₁
    let e2 : (nearestNeighborMultigraph d n).E := Quotient.out e₂
    have hdiff : e1.1.2 - e1.1.1 = e2.1.2 - e2.1.1 := congrArg Subtype.val h
    rw [← Quotient.out_eq e₁, ← Quotient.out_eq e₂]
    refine ((nearestNeighborMultigraph d n).quotientProj_mapE_eq_iff
      (nearestNeighborAction d n)).mpr ⟨ofAdd (e1.1.1 - e2.1.1),
        Subtype.ext (Prod.ext ?_ ?_)⟩
    · have hf := nearestNeighborAction_smul_E_fst (ofAdd (e1.1.1 - e2.1.1)) e2
      rw [toAdd_ofAdd] at hf; simpa using hf
    · have hs := nearestNeighborAction_smul_E_snd (ofAdd (e1.1.1 - e2.1.1)) e2
      rw [toAdd_ofAdd] at hs
      rw [hs]; ext i; have hi := congrFun hdiff i
      change e1.1.2 i - e1.1.1 i = e2.1.2 i - e2.1.1 i at hi
      change (e1.1.1 i - e2.1.1 i) + e2.1.2 i = e1.1.2 i
      omega

/-- The Euclidean crystal lattice with nearest `n`-neighbor edges `ℤᵈₙ`. -/
@[expose] def nearestNeighborCrystalLattice (d n : ℕ) (hd : 0 < d) (hn : 0 < n) :
    CrystalLattice.{0, 0, 0} (Multiplicative (Fin d → ℤ)) where
  toSymMultigraph := nearestNeighborMultigraph d n
  action := nearestNeighborAction d n
  isConnected := nearestNeighbor_isConnected hd hn
  isFree g x h := by
    let xV : (nearestNeighborMultigraph d n).V := x
    change nearestNeighborAction d n g • xV = xV at h
    rw [nearestNeighborAction_smul_V] at h
    apply toAdd.injective; ext i
    have hi := congrFun h i
    change toAdd g i + (x : Fin d → ℤ) i = (x : Fin d → ℤ) i at hi
    change toAdd g i = 0; omega
  rank_pos := by
    change 0 < (euclideanCrystalLattice d hd).dim
    rw [dim_euclideanCrystalLattice]; exact hd
  quotient_isCrystal := nearestNeighbor_quotient_isCrystal

@[simp] theorem nearestNeighborCrystalLattice_toSymMultigraph (d n : ℕ) (hd : 0 < d) (hn : 0 < n) :
    (nearestNeighborCrystalLattice d n hd hn).toSymMultigraph =
      nearestNeighborMultigraph d n := rfl

@[simp] theorem nearestNeighborCrystalLattice_action (d n : ℕ) (hd : 0 < d) (hn : 0 < n) :
    (nearestNeighborCrystalLattice d n hd hn).action = nearestNeighborAction d n := rfl

@[simp] theorem dim_nearestNeighborCrystalLattice (d n : ℕ) (hd : 0 < d) (hn : 0 < n) :
    (nearestNeighborCrystalLattice d n hd hn).dim = d := by
  change (euclideanCrystalLattice d hd).dim = d
  exact dim_euclideanCrystalLattice d hd

/-- For `1 < d` and `1 < n`, `ℤᵈₙ` is not essentially Euclidean. -/
theorem not_isEssentiallyEuclidean_nearestNeighbor (d n : ℕ) (hd : 1 < d) (hn : 1 < n) :
    ¬ (nearestNeighborCrystalLattice d n (by omega) (by omega)).IsEssentiallyEuclidean := by
  rintro ⟨C0, hEE⟩
  let L := nearestNeighborCrystalLattice d n (by omega) (by omega)
  let hdim : L.dim = d := dim_nearestNeighborCrystalLattice d n (by omega) (by omega)
  let eDim : Fin d ≃ Fin L.dim := (finCongr hdim).symm
  let eqV : Multiplicative (Fin d → ℤ) ≃* Multiplicative (Fin L.dim → ℤ) :=
    { toFun g := ofAdd fun i ↦ toAdd g (eDim.symm i)
      invFun g := ofAdd fun j ↦ toAdd g (eDim j)
      left_inv g := toAdd.injective (funext fun j ↦ by simp)
      right_inv g := toAdd.injective (funext fun i ↦ by simp)
      map_mul' _ _ := rfl }
  let bEq : Multiplicative (Fin d → ℤ) ≃* C0.subgrp := eqV.trans C0.basisEquiv
  let coordD : (Fin d → ℤ) → (Fin d → ℤ) := fun x j ↦
    C0.coord (x : L.toSymMultigraph.V) (eDim j)
  have hcoordD_per : ∀ (k : ℕ) (hkv : ∀ v : Fin d → ℤ, ofAdd (k • v) ∈ C0.subgrp)
      (x v : Fin d → ℤ),
      coordD (x + k • v) = coordD x + toAdd (bEq.symm ⟨ofAdd (k • v), hkv v⟩) := by
    intro k hkv x v
    let u : Fin L.dim → ℤ := toAdd (C0.basisEquiv.symm ⟨ofAdd (k • v), hkv v⟩)
    let xV : L.toSymMultigraph.V := x
    let gV : L.toSymMultigraph.V := L.action (C0.basisEquiv (ofAdd u)) • xV
    have h2 : (x + k • v : Fin d → ℤ) = gV := by
      have hg : toAdd (C0.basisEquiv (ofAdd u) : Multiplicative (Fin d → ℤ)) = k • v := by
        simp only [u, ofAdd_toAdd, MulEquiv.apply_symm_apply, toAdd_ofAdd]
      exact funext fun i ↦ by
        change (x + k • v) i = toAdd (C0.basisEquiv (ofAdd u) : Multiplicative (Fin d → ℤ)) i + x i
        rw [hg]; simp [add_comm]
    ext j
    change C0.coord (x + k • v : L.toSymMultigraph.V) (eDim j) = _
    rw [show (x + k • v : L.toSymMultigraph.V) = gV from h2]
    dsimp only [gV]
    rw [C0.coord_smul_basisEquiv]
    simp only [coordD, u, Pi.add_apply, add_comm]
    congr 1
  have hF : C0.subgrp.FiniteIndex := C0.finiteIndex
  have _ : Finite (Multiplicative (Fin d → ℤ) ⧸ C0.subgrp) :=
    Subgroup.finiteIndex_iff_finite_quotient.mp hF
  let k : ℕ := C0.subgrp.index
  have hkpos : 0 < k := C0.subgrp.index_pos
  have hkv : ∀ v : Fin d → ℤ, ofAdd (k • v) ∈ C0.subgrp := fun v ↦ by
    simpa only [← ofAdd_nsmul] using C0.subgrp.pow_index_mem (ofAdd v)
  let eStd : Fin d → (Fin d → ℤ) := fun i j ↦ if j = i then 1 else 0
  let W : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun r c ↦
    toAdd (bEq.symm ⟨ofAdd (k • eStd c), hkv (eStd c)⟩) r
  have hWdet : W.det ≠ 0 := basis_det_ne_zero C0.subgrp bEq k hkpos hkv
  have hMinor : ∃ c₁ c₂ r s : Fin d,
      W r c₁ * W s c₂ - W s c₁ * W r c₂ ≠ 0 := by
    by_contra hAll; push Not at hAll
    let r0 : Fin d := ⟨0, by omega⟩
    let r1 : Fin d := ⟨1, by omega⟩
    have hr01 : r0 ≠ r1 := fun h ↦ by have := congrArg Fin.val h; simp [r0, r1] at this
    have hZ0 : ∀ c₁ c₂ : Fin d, W r0 c₁ * W r1 c₂ = W r1 c₁ * W r0 c₂ := fun c₁ c₂ ↦
      sub_eq_zero.mp (hAll c₁ c₂ r0 r1)
    by_cases hRow0 : ∀ c : Fin d, W r0 c = 0
    · exact hWdet (Matrix.det_eq_zero_of_row_eq_zero r0 hRow0)
    · push Not at hRow0; obtain ⟨c₀, hc₀⟩ := hRow0
      let w : Fin d → ℤ := fun i ↦ if i = r0 then -W r1 c₀ else if i = r1 then W r0 c₀ else 0
      have hw0 : (fun i ↦ (w i : ℚ)) ≠ 0 := fun h ↦ hc₀ <| by
        have h1 := congrFun h r1
        simp only [w, hr01.symm, ↓reduceIte, Pi.zero_apply, Int.cast_eq_zero] at h1
        exact h1
      have hwW : (Wᵀ.map (algebraMap ℤ ℚ)) *ᵥ (fun i ↦ (w i : ℚ)) = 0 := by
        ext c; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
          eq_intCast, Pi.zero_apply]
        have hsum : ∑ x : Fin d, (W x c : ℚ) * (w x : ℚ) =
            (W r0 c : ℚ) * (-W r1 c₀ : ℚ) + (W r1 c : ℚ) * (W r0 c₀ : ℚ) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0),
            ← Finset.add_sum_erase (Finset.univ.erase r0) _
              (Finset.mem_erase.mpr ⟨hr01.symm, Finset.mem_univ r1⟩)]
          have hz : ∑ x ∈ (Finset.univ.erase r0).erase r1, (W x c : ℚ) * (w x : ℚ) = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              have hx1 := Finset.ne_of_mem_erase hx
              have hx0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
              simp [w, hx0, hx1]
          rw [hz, add_zero]
          simp [w, hr01.symm]
        rw [hsum]
        have hz0 := congrArg (algebraMap ℤ ℚ) (hZ0 c₀ c)
        simp only [eq_intCast, map_mul] at hz0
        linarith
      have hdetQ : (Wᵀ.map (algebraMap ℤ ℚ)).det = 0 :=
        Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hw0, hwW⟩
      change (RingHom.mapMatrix (algebraMap ℤ ℚ) Wᵀ).det = 0 at hdetQ
      rw [← RingHom.map_det, Matrix.det_transpose] at hdetQ
      exact hWdet (Int.cast_eq_zero.mp hdetQ)
  obtain ⟨c₁, c₂, r, s, hMinor⟩ := hMinor
  have hc12 : c₁ ≠ c₂ := fun h ↦ hMinor (by subst h; ring)
  let proj2 : (Fin d → ℤ) → (Fin 2 → ℤ) := fun u i ↦ if i = 0 then u r else u s
  let vA : Fin 2 → ℤ := proj2 (fun i ↦ toAdd (bEq.symm ⟨ofAdd (k • eStd c₁), hkv _⟩) i)
  let vB : Fin 2 → ℤ := proj2 (fun i ↦ toAdd (bEq.symm ⟨ofAdd (k • eStd c₂), hkv _⟩) i)
  have hvAB : det2 vA vB = W r c₁ * W s c₂ - W s c₁ * W r c₂ := by
    dsimp only [det2, proj2, W, Matrix.of_apply, vA, vB]; simp
  have hadj : ∀ a b : Fin d → ℤ, 0 < l1Vec (a - b) → l1Vec (a - b) ≤ n →
      ∑ j : Fin d, (coordD a j - coordD b j).natAbs ≤ 1 := fun a b h1 h2 ↦ by
    have hle : C0.blockMultigraph.edist (C0.coord a) (C0.coord b) ≤ 1 :=
      C0.blockMultigraph.edist_o_t_le_one ⟨(C0.coord a, C0.coord b), ⟨(a, b), h1, h2⟩, rfl, rfl⟩
    rw [hEE, edist_euclideanMultigraph] at hle
    have hsum : ∑ j : Fin d, (coordD a j - coordD b j).natAbs =
        ∑ i : Fin L.dim, (C0.coord a i - C0.coord b i).natAbs :=
      Equiv.sum_comp eDim (fun i ↦ (C0.coord a i - C0.coord b i).natAbs)
    rw [hsum]; exact_mod_cast hle
  have htri : ∀ a b c : Fin d → ℤ,
      0 < l1Vec (a - b) → l1Vec (a - b) ≤ n →
      0 < l1Vec (b - c) → l1Vec (b - c) ≤ n →
      0 < l1Vec (a - c) → l1Vec (a - c) ≤ n →
      det2 (proj2 (coordD b) - proj2 (coordD a))
        (proj2 (coordD c) - proj2 (coordD a)) = 0 := fun a b c hab1 hab2 hbc1 hbc2 hac1 hac2 ↦ by
    have hpar := parity_no_triangle (hadj a b hab1 hab2) (hadj b c hbc1 hbc2) (hadj a c hac1 hac2)
    rcases hpar with h | h | h
    · rw [h, sub_self]; simp [det2]
    · rw [h]; simp [det2]; ring
    · rw [h, sub_self]; simp [det2]
  have hl1_e1 : l1Vec (eStd c₁) = 1 := by
    simp only [l1Vec, eStd]
    rw [Finset.sum_eq_single c₁ (fun j _ hj ↦ by simp [hj])
      (fun hm ↦ absurd (Finset.mem_univ c₁) hm)]
    simp
  have hl1_e2 : l1Vec (eStd c₂) = 1 := by
    simp only [l1Vec, eStd]
    rw [Finset.sum_eq_single c₂ (fun j _ hj ↦ by simp [hj])
      (fun hm ↦ absurd (Finset.mem_univ c₂) hm)]
    simp
  have hl1_e12 : l1Vec (eStd c₁ + eStd c₂) = 2 := by
    let g : Fin d → ℕ := fun j ↦ ((if j = c₁ then (1 : ℤ) else 0) +
      (if j = c₂ then 1 else 0)).natAbs
    change ∑ j : Fin d, g j = 2
    have h1 := (Finset.add_sum_erase Finset.univ g (Finset.mem_univ c₁)).symm
    have h2 := (Finset.add_sum_erase (Finset.univ.erase c₁) g
      (Finset.mem_erase.mpr ⟨hc12.symm, Finset.mem_univ c₂⟩)).symm
    have hz : ∑ j ∈ (Finset.univ.erase c₁).erase c₂, g j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [g, Finset.ne_of_mem_erase hj, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)]
    rw [h1, h2, hz]
    simp [g, hc12, hc12.symm]
  have hproj2_add : ∀ a b : Fin d → ℤ, proj2 (a + b) = proj2 a + proj2 b := fun a b ↦ by
    ext i; fin_cases i <;> simp [proj2]
  have hDet0 : det2 vA vB = 0 := det2_grid_obstruction
    (fun p ↦ proj2 (coordD (p.1 • eStd c₁ + p.2 • eStd c₂))) k vA vB
    (fun i j ↦ by
      rw [show (i + k) • eStd c₁ + j • eStd c₂ = (i • eStd c₁ + j • eStd c₂) + k • eStd c₁ by
        simp only [add_smul]; abel, hcoordD_per k hkv _ (eStd c₁), hproj2_add])
    (fun i j ↦ by
      rw [show i • eStd c₁ + (j + k) • eStd c₂ = (i • eStd c₁ + j • eStd c₂) + k • eStd c₂ by
        simp only [add_smul]; abel, hcoordD_per k hkv _ (eStd c₂), hproj2_add])
    (fun i j ↦ by
      let u00 := i • eStd c₁ + j • eStd c₂
      let u10 := (i + 1) • eStd c₁ + j • eStd c₂
      let u11 := (i + 1) • eStd c₁ + (j + 1) • eStd c₂
      let u01 := i • eStd c₁ + (j + 1) • eStd c₂
      have d01 : u00 - u10 = -eStd c₁ := by ext m; simp [u00, u10]; ring
      have d12 : u10 - u11 = -eStd c₂ := by ext m; simp [u10, u11]; ring
      have d02 : u00 - u11 = -(eStd c₁ + eStd c₂) := by ext m; simp [u00, u11]; ring
      have d23 : u11 - u01 = eStd c₁ := by ext m; simp [u11, u01]; ring
      have d03 : u00 - u01 = -eStd c₂ := by ext m; simp [u00, u01]; ring
      have ha := htri u00 u10 u11
        (by rw [d01, l1Vec_neg, hl1_e1]; omega) (by rw [d01, l1Vec_neg, hl1_e1]; omega)
        (by rw [d12, l1Vec_neg, hl1_e2]; omega) (by rw [d12, l1Vec_neg, hl1_e2]; omega)
        (by rw [d02, l1Vec_neg, hl1_e12]; omega) (by rw [d02, l1Vec_neg, hl1_e12]; omega)
      have hb := htri u00 u11 u01
        (by rw [d02, l1Vec_neg, hl1_e12]; omega) (by rw [d02, l1Vec_neg, hl1_e12]; omega)
        (by rw [d23, hl1_e1]; omega) (by rw [d23, hl1_e1]; omega)
        (by rw [d03, l1Vec_neg, hl1_e2]; omega) (by rw [d03, l1Vec_neg, hl1_e2]; omega)
      change det2 (proj2 (coordD u00)) (proj2 (coordD u10)) +
        det2 (proj2 (coordD u10)) (proj2 (coordD u11)) +
        det2 (proj2 (coordD u11)) (proj2 (coordD u01)) +
        det2 (proj2 (coordD u01)) (proj2 (coordD u00)) = 0
      rw [← det2_sub_add_det2_sub (proj2 (coordD u00)) (proj2 (coordD u10))
        (proj2 (coordD u11)) (proj2 (coordD u01))]
      rw [ha, hb]; ring)
  exact hMinor (hvAB ▸ hDet0)

end Papers.arxiv_2208_14917
