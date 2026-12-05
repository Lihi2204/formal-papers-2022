module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Austrin, Petteri Kaski, and Kaie Kubjas,
   "Tensor Network Complexity of Multilinear Maps", toc-v018a016, DOI:
   https://doi.org/10.4086/toc.2022.v018a016. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v018a016.MatMulCore

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectator-Mode Lifting Definitions for Fast Matrix Multiplication

Spectator-mode lifted matrix multiplication maps (`matMulSpecMap`), realizations
(`matMulSpecRealization`), zero-padded realizations (`paddedMatMulOfSpec`), and power-bracketing
helper (`exists_pow_bracket`) supporting Lemmas 5.4 and 5.5 of Section 5.2.
-/

public section

namespace Papers.toc_v018a016

/-! ### Spectator-mode lifting for Lemmas 5.4 and 5.5 -/

/-- Index type family for spectator-lifted matrix multiplication of shape
`(p^k * c^ta) × (q^k * c^tb)` by `(q^k * c^tb) × (m^k * c^tc)`. -/
@[expose] def matMulSpecInModes (k ta tb tc : ℕ) (s : Fin 2) : Type :=
  match s with
  | ⟨0, _⟩ => (Fin 2 × ULift.{0} (Fin k)) ⊕ (Fin ta ⊕ Fin tb)
  | ⟨_ + 1, _⟩ => (Fin 2 × ULift.{0} (Fin k)) ⊕ (Fin tb ⊕ Fin tc)

/-- Output modes for spectator-lifted matrix multiplication. -/
@[expose] def matMulSpecOutModes (k ta tc : ℕ) : Type :=
  (Fin 2 × ULift.{0} (Fin k)) ⊕ (Fin ta ⊕ Fin tc)

/-- Input index sets for `matMulSpecMap`. -/
@[expose] def matMulSpecInIdx (p q m c k ta tb tc : ℕ) (s : Fin 2) :
    matMulSpecInModes k ta tb tc s → Type :=
  match s with
  | ⟨0, _⟩ => fun e =>
      match e with
      | .inl (idx, _) => matMulInIdx p q m 0 idx
      | .inr _ => Fin c
  | ⟨_ + 1, _⟩ => fun e =>
      match e with
      | .inl (idx, _) => matMulInIdx p q m 1 idx
      | .inr _ => Fin c

/-- Output index sets for `matMulSpecMap`. -/
@[expose] def matMulSpecOutIdx (p m c k ta tc : ℕ) :
    matMulSpecOutModes k ta tc → Type
  | .inl (idx, _) => matMulOutIdx p m idx
  | .inr _ => Fin c

/-- Finiteness of input modes for `matMulSpecMap`. -/
scoped instance instFintypeMatMulSpecInModes (k ta tb tc : ℕ) :
    ∀ s : Fin 2, Fintype (matMulSpecInModes k ta tb tc s)
  | ⟨0, _⟩ => inferInstanceAs (Fintype ((Fin 2 × ULift (Fin k)) ⊕ (Fin ta ⊕ Fin tb)))
  | ⟨_ + 1, _⟩ => inferInstanceAs (Fintype ((Fin 2 × ULift (Fin k)) ⊕ (Fin tb ⊕ Fin tc)))

/-- Decidable equality on input modes for `matMulSpecMap`. -/
scoped instance instDecEqMatMulSpecInModes (k ta tb tc : ℕ) :
    ∀ s : Fin 2, DecidableEq (matMulSpecInModes k ta tb tc s)
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq ((Fin 2 × ULift (Fin k)) ⊕ (Fin ta ⊕ Fin tb)))
  | ⟨_ + 1, _⟩ => inferInstanceAs (DecidableEq ((Fin 2 × ULift (Fin k)) ⊕ (Fin tb ⊕ Fin tc)))

theorem nonemptyMatMulSpecInModes (k ta tb tc : ℕ) (hk : 0 < k) :
    ∀ s : Fin 2, Nonempty (matMulSpecInModes k ta tb tc s)
  | ⟨0, _⟩ => ⟨.inl (0, ⟨⟨0, hk⟩⟩)⟩
  | ⟨_ + 1, _⟩ => ⟨.inl (0, ⟨⟨0, hk⟩⟩)⟩

/-- Finiteness of output modes for `matMulSpecMap`. -/
scoped instance instFintypeMatMulSpecOutModes (k ta tc : ℕ) :
    Fintype (matMulSpecOutModes k ta tc) :=
  inferInstanceAs (Fintype ((Fin 2 × ULift (Fin k)) ⊕ (Fin ta ⊕ Fin tc)))

/-- Decidable equality on output modes for `matMulSpecMap`. -/
scoped instance instDecEqMatMulSpecOutModes (k ta tc : ℕ) :
    DecidableEq (matMulSpecOutModes k ta tc) :=
  inferInstanceAs (DecidableEq ((Fin 2 × ULift (Fin k)) ⊕ (Fin ta ⊕ Fin tc)))

/-- Finiteness of input index sets for `matMulSpecMap`. -/
scoped instance instFintypeMatMulSpecInIdx (p q m c k ta tb tc : ℕ) :
    ∀ s e, Fintype (matMulSpecInIdx p q m c k ta tb tc s e)
  | ⟨0, _⟩, .inl (idx, _) => instFintypeMatMulInIdx p q m 0 idx
  | ⟨0, _⟩, .inr _ => inferInstanceAs (Fintype (Fin c))
  | ⟨_ + 1, _⟩, .inl (idx, _) => instFintypeMatMulInIdx p q m 1 idx
  | ⟨_ + 1, _⟩, .inr _ => inferInstanceAs (Fintype (Fin c))

/-- Decidable equality on input index sets for `matMulSpecMap`. -/
scoped instance instDecEqMatMulSpecInIdx (p q m c k ta tb tc : ℕ) :
    ∀ s e, DecidableEq (matMulSpecInIdx p q m c k ta tb tc s e)
  | ⟨0, _⟩, .inl (idx, _) => instDecEqMatMulInIdx p q m 0 idx
  | ⟨0, _⟩, .inr _ => inferInstanceAs (DecidableEq (Fin c))
  | ⟨_ + 1, _⟩, .inl (idx, _) => instDecEqMatMulInIdx p q m 1 idx
  | ⟨_ + 1, _⟩, .inr _ => inferInstanceAs (DecidableEq (Fin c))

theorem nonemptyMatMulSpecInIdx (p q m c k ta tb tc : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hm : 0 < m) (hc : 0 < c) :
    ∀ s e, Nonempty (matMulSpecInIdx p q m c k ta tb tc s e)
  | ⟨0, _⟩, .inl (idx, _) => nonemptyMatMulInIdx p q m hp hq hm 0 idx
  | ⟨0, _⟩, .inr _ => ⟨⟨0, hc⟩⟩
  | ⟨_ + 1, _⟩, .inl (idx, _) => nonemptyMatMulInIdx p q m hp hq hm 1 idx
  | ⟨_ + 1, _⟩, .inr _ => ⟨⟨0, hc⟩⟩

/-- Finiteness of output index sets for `matMulSpecMap`. -/
scoped instance instFintypeMatMulSpecOutIdx (p m c k ta tc : ℕ) :
    ∀ e, Fintype (matMulSpecOutIdx p m c k ta tc e)
  | .inl (idx, _) => instFintypeMatMulOutIdx p m idx
  | .inr _ => inferInstanceAs (Fintype (Fin c))

/-- Decidable equality on output index sets for `matMulSpecMap`. -/
scoped instance instDecEqMatMulSpecOutIdx (p m c k ta tc : ℕ) :
    ∀ e, DecidableEq (matMulSpecOutIdx p m c k ta tc e)
  | .inl (idx, _) => instDecEqMatMulOutIdx p m idx
  | .inr _ => inferInstanceAs (DecidableEq (Fin c))

theorem nonemptyMatMulSpecOutIdx (p m c k ta tc : ℕ) (hp : 0 < p) (hm : 0 < m) (hc : 0 < c) :
    ∀ e, Nonempty (matMulSpecOutIdx p m c k ta tc e)
  | .inl (idx, _) => nonemptyMatMulOutIdx p m hp hm idx
  | .inr _ => ⟨⟨0, hc⟩⟩

/-- Spectator-lifted matrix multiplication map `⟨p^k c^ta, q^k c^tb, m^k c^tc⟩`. -/
@[expose] noncomputable def matMulSpecMap (F : Type*) [CommSemiring F]
    (p q m c k ta tb tc : ℕ) (hp : 0 < p) (hq : 0 < q) (hm : 0 < m) (hc : 0 < c) (hk : 0 < k) :
    SocketedMap.{0} F :=
  let Ak := (matMulMap F p q m hp hq hm).kronPow k hk
  @SocketedMap.ofHatTensor F _ 2 (by omega)
    (matMulSpecInModes k ta tb tc) (instFintypeMatMulSpecInModes k ta tb tc)
    (instDecEqMatMulSpecInModes k ta tb tc) (nonemptyMatMulSpecInModes k ta tb tc hk)
    (matMulSpecOutModes k ta tc) (instFintypeMatMulSpecOutModes k ta tc)
    (instDecEqMatMulSpecOutModes k ta tc)
    (matMulSpecInIdx p q m c k ta tb tc) (instFintypeMatMulSpecInIdx p q m c k ta tb tc)
    (instDecEqMatMulSpecInIdx p q m c k ta tb tc)
    (nonemptyMatMulSpecInIdx p q m c k ta tb tc hp hq hm hc)
    (matMulSpecOutIdx p m c k ta tc) (instFintypeMatMulSpecOutIdx p m c k ta tc)
    (instDecEqMatMulSpecOutIdx p m c k ta tc)
    (nonemptyMatMulSpecOutIdx p m c k ta tc hp hm hc)
    fun j j' => by
      classical
      let jCore : ∀ s : Fin 2, Position (Ak.inModes s) (Ak.inIdx s) := fun s e =>
        match s with
        | ⟨0, _⟩ => j (0 : Fin 2) (.inl e)
        | ⟨1, _⟩ => j (1 : Fin 2) (.inl e)
      let j'Core : Position Ak.outModes Ak.outIdx := fun e => j' (.inl e)
      exact
        if (∀ a : Fin ta, (j (0 : Fin 2) (.inr (.inl a)) : Fin c) = (j' (.inr (.inl a)) : Fin c)) ∧
           (∀ b : Fin tb,
             (j (0 : Fin 2) (.inr (.inr b)) : Fin c) = (j (1 : Fin 2) (.inr (.inl b)) : Fin c)) ∧
           (∀ e : Fin tc, (j (1 : Fin 2) (.inr (.inr e)) : Fin c) = (j' (.inr (.inr e)) : Fin c))
        then Ak.hatTensor (Ak.combinePos jCore j'Core)
        else 0

/-- Fine-grained tensor of `matMulSpecMap`. -/
theorem hatTensor_matMulSpecMap {F : Type*} [CommSemiring F]
    {p q m c k ta tb tc : ℕ} (hp : 0 < p) (hq : 0 < q) (hm : 0 < m) (hc : 0 < c) (hk : 0 < k)
    (j : ∀ s : Fin 2, Position (matMulSpecInModes k ta tb tc s)
      (matMulSpecInIdx p q m c k ta tb tc s))
    (j' : Position (matMulSpecOutModes k ta tc) (matMulSpecOutIdx p m c k ta tc)) :
    let Aspec := matMulSpecMap F p q m c k ta tb tc hp hq hm hc hk
    let Ak := (matMulMap F p q m hp hq hm).kronPow k hk
    Aspec.hatTensor (Aspec.combinePos j j') =
      (by
        classical
        exact
          if (∀ a : Fin ta,
                (j (0 : Fin 2) (.inr (.inl a)) : Fin c) = (j' (.inr (.inl a)) : Fin c)) ∧
             (∀ b : Fin tb,
                (j (0 : Fin 2) (.inr (.inr b)) : Fin c) =
                  (j (1 : Fin 2) (.inr (.inl b)) : Fin c)) ∧
             (∀ e : Fin tc,
                (j (1 : Fin 2) (.inr (.inr e)) : Fin c) = (j' (.inr (.inr e)) : Fin c))
          then Ak.hatTensor (Ak.combinePos
            (fun s e => match s with
              | ⟨0, _⟩ => j (0 : Fin 2) (.inl e)
              | ⟨1, _⟩ => j (1 : Fin 2) (.inl e))
            (fun e => j' (.inl e)))
          else 0) := by
  let _ := nonemptyMatMulSpecInModes k ta tb tc hk
  let _ := nonemptyMatMulSpecInIdx p q m c k ta tb tc hp hq hm hc
  let _ := nonemptyMatMulSpecOutIdx p m c k ta tc hp hm hc
  exact SocketedMap.hatTensor_ofHatTensor _ j j'

/-- Core realization of `matMulSpecMap` obtained by adding `ta + tb + tc` `I_c` identity-matrix
vertices to any realization `Rk` of `(matMulMap F p q m).kronPow k hk` (§5.2, diagrams (5.7) and
(5.8)). -/
@[expose] noncomputable def matMulSpecRealization {F : Type*} [CommSemiring F]
    {p q m c k ta tb tc : ℕ} (hp : 0 < p) (hq : 0 < q) (hm : 0 < m) (hc : 0 < c) (hk : 0 < k)
    (Rk : Realization ((matMulMap F p q m hp hq hm).kronPow k hk)) :
    Realization (matMulSpecMap F p q m c k ta tb tc hp hq hm hc hk) :=
  let Aspec := matMulSpecMap F p q m c k ta tb tc hp hq hm hc hk
  let _ := Rk.core.fintypeV
  let _ := Rk.core.decEqV
  let _ := Rk.core.fintypeE
  let _ := Rk.core.decEqE
  let core : HyperTensorNetwork.{0} F :=
    { V := Rk.core.V ⊕ (Fin ta ⊕ Fin tb ⊕ Fin tc)
      E := Rk.core.E ⊕ ((Fin ta ⊕ Fin tb ⊕ Fin tc) × Bool)
      fintypeV := inferInstance
      decEqV := inferInstance
      fintypeE := inferInstance
      decEqE := inferInstance
      inc := fun v e =>
        match v, e with
        | .inl u, .inl e₀ => Rk.core.inc u e₀
        | .inr w, .inr (w', _) => w = w'
        | _, _ => False
      decInc := fun v e => by
        cases v <;> cases e
        · exact Rk.core.decInc _ _
        · exact inferInstanceAs (Decidable False)
        · exact inferInstanceAs (Decidable False)
        · exact inferInstanceAs (Decidable (_ = _))
      boundary := fun e =>
        match e with
        | .inl e₀ => Rk.core.boundary e₀
        | .inr _ => True
      decBoundary := fun e => by
        cases e
        · exact Rk.core.decBoundary _
        · exact inferInstanceAs (Decidable True)
      nondeg := fun e => by
        cases e with
        | inl e₀ => let ⟨u, hu⟩ := Rk.core.nondeg e₀; exact ⟨.inl u, hu⟩
        | inr p => exact ⟨.inr p.1, rfl⟩
      idx := fun e => match e with | .inl e₀ => Rk.core.idx e₀ | .inr _ => Fin c
      fintypeIdx := fun e =>
        match e with | .inl e₀ => Rk.core.fintypeIdx e₀ | .inr _ => inferInstance
      decEqIdx := fun e => match e with | .inl e₀ => Rk.core.decEqIdx e₀ | .inr _ => inferInstance
      nonemptyIdx := fun e => match e with | .inl e₀ => Rk.core.nonemptyIdx e₀ | .inr _ => ⟨⟨0, hc⟩⟩
      tensor := fun v x => by
        classical
        exact match v with
        | .inl u => Rk.core.tensor u fun e => x ⟨.inl e.1, e.2⟩
        | .inr w => if x ⟨.inr (w, false), rfl⟩ = x ⟨.inr (w, true), rfl⟩ then 1 else 0 }
  let bEquiv : core.BoundaryMode ≃ Aspec.AllModes :=
    { toFun := fun ⟨e, he⟩ =>
        match e with
        | .inl e₀ =>
          match Rk.boundaryEquiv ⟨e₀, he⟩ with
          | .inl ⟨⟨0, _⟩, m₀⟩ => .inl ⟨(0 : Fin 2), .inl m₀⟩
          | .inl ⟨⟨_ + 1, _⟩, m₀⟩ => .inl ⟨(1 : Fin 2), .inl m₀⟩
          | .inr m₀ => .inr (.inl m₀)
        | .inr (.inl a, false) => .inl ⟨(0 : Fin 2), .inr (.inl a)⟩
        | .inr (.inl a, true) => .inr (.inr (.inl a))
        | .inr (.inr (.inl b), false) => .inl ⟨(0 : Fin 2), .inr (.inr b)⟩
        | .inr (.inr (.inl b), true) => .inl ⟨(1 : Fin 2), .inr (.inl b)⟩
        | .inr (.inr (.inr e'), false) => .inl ⟨(1 : Fin 2), .inr (.inr e')⟩
        | .inr (.inr (.inr e'), true) => .inr (.inr (.inr e'))
      invFun := fun a =>
        match a with
        | .inl ⟨⟨0, _⟩, .inl m₀⟩ =>
          let b := Rk.boundaryEquiv.symm (.inl ⟨(0 : Fin 2), m₀⟩); ⟨.inl b.1, b.2⟩
        | .inl ⟨⟨0, _⟩, .inr (.inl a)⟩ => ⟨.inr (.inl a, false), True.intro⟩
        | .inl ⟨⟨0, _⟩, .inr (.inr b)⟩ => ⟨.inr (.inr (.inl b), false), True.intro⟩
        | .inl ⟨⟨_ + 1, _⟩, .inl m₀⟩ =>
          let b := Rk.boundaryEquiv.symm (.inl ⟨(1 : Fin 2), m₀⟩); ⟨.inl b.1, b.2⟩
        | .inl ⟨⟨_ + 1, _⟩, .inr (.inl b)⟩ => ⟨.inr (.inr (.inl b), true), True.intro⟩
        | .inl ⟨⟨_ + 1, _⟩, .inr (.inr e')⟩ => ⟨.inr (.inr (.inr e'), false), True.intro⟩
        | .inr (.inl m₀) =>
          let b := Rk.boundaryEquiv.symm (.inr m₀); ⟨.inl b.1, b.2⟩
        | .inr (.inr (.inl a)) => ⟨.inr (.inl a, true), True.intro⟩
        | .inr (.inr (.inr e')) => ⟨.inr (.inr (.inr e'), true), True.intro⟩
      left_inv := fun ⟨e, he⟩ => by
        cases e with
        | inl e₀ =>
          dsimp only
          cases h : Rk.boundaryEquiv ⟨e₀, he⟩ with
          | inl q' =>
            rcases q' with ⟨⟨sv, hlt⟩, m₀⟩
            match sv, hlt with
            | 0, _ =>
              have hsym : Rk.boundaryEquiv.symm (.inl ⟨(0 : Fin 2), m₀⟩) = ⟨e₀, he⟩ := by
                have h' : Rk.boundaryEquiv ⟨e₀, he⟩ = .inl ⟨(0 : Fin 2), m₀⟩ := h
                rw [← h', Equiv.symm_apply_apply]
              exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val hsym))
            | 1, _ =>
              have hsym : Rk.boundaryEquiv.symm (.inl ⟨(1 : Fin 2), m₀⟩) = ⟨e₀, he⟩ := by
                have h' : Rk.boundaryEquiv ⟨e₀, he⟩ = .inl ⟨(1 : Fin 2), m₀⟩ := h
                rw [← h', Equiv.symm_apply_apply]
              exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val hsym))
          | inr m₀ =>
            have hsym : Rk.boundaryEquiv.symm (.inr m₀) = ⟨e₀, he⟩ := by
              rw [← h, Equiv.symm_apply_apply]
            exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val hsym))
        | inr p =>
          rcases p with ⟨w, fl⟩
          rcases w with a | b | e' <;> cases fl <;> rfl
      right_inv := fun a => by
        cases a with
        | inl q' =>
          rcases q' with ⟨⟨sv, hlt⟩, m'⟩
          match sv, hlt with
          | 0, _ =>
            cases m' with
            | inl m₀ =>
              dsimp only
              have h := Rk.boundaryEquiv.apply_symm_apply (.inl ⟨(0 : Fin 2), m₀⟩)
              rw [h]; rfl
            | inr sp => rcases sp with a | b <;> rfl
          | 1, _ =>
            cases m' with
            | inl m₀ =>
              dsimp only
              have h := Rk.boundaryEquiv.apply_symm_apply (.inl ⟨(1 : Fin 2), m₀⟩)
              rw [h]; rfl
            | inr sp => rcases sp with b | e' <;> rfl
        | inr m' =>
          cases m' with
          | inl m₀ =>
            dsimp only
            have h := Rk.boundaryEquiv.apply_symm_apply (.inr m₀)
            rw [h]
          | inr sp => rcases sp with a | e' <;> rfl }
  let iEquiv : ∀ e : core.BoundaryMode, core.idx e.1 ≃ Aspec.allIdx (bEquiv e) := fun ⟨e, he⟩ =>
    match e with
    | .inl e₀ =>
      (Rk.idxEquiv ⟨e₀, he⟩).trans (Equiv.cast (by
        dsimp only [bEquiv, Equiv.coe_fn_mk]
        cases h : Rk.boundaryEquiv ⟨e₀, he⟩ with
        | inl q' =>
          rcases q' with ⟨⟨sv, hlt⟩, m₀⟩
          cases sv with
          | zero => rfl
          | succ sv' =>
            cases sv' with
            | zero => rfl
            | succ sv'' => exact absurd (show sv'' + 2 < 2 from hlt) (by omega)
        | inr m₀ => rfl))
    | .inr (w, fl) =>
      Equiv.cast (by rcases w with a | b | e' <;> cases fl <;> rfl)
  { core := core
    boundaryEquiv := bEquiv
    idxEquiv := iEquiv
    value_eq := fun x => by
      classical
      let Ak := (matMulMap F p q m hp hq hm).kronPow k hk
      let xCore : Position Ak.AllModes Ak.allIdx := fun e =>
        match e with
        | .inl ⟨⟨0, _⟩, m₀⟩ => x (.inl ⟨(0 : Fin 2), .inl m₀⟩)
        | .inl ⟨⟨1, _⟩, m₀⟩ => x (.inl ⟨(1 : Fin 2), .inl m₀⟩)
        | .inr m₀ => x (.inr (.inl m₀))
      rw [core.value_eq_sum_prod]
      let eInt : Position Rk.core.InternalMode (fun e => Rk.core.idx e.1) ≃
          Position core.InternalMode (fun e => core.idx e.1) :=
        { toFun := fun g e => match e with
            | ⟨.inl e₀, he⟩ => g ⟨e₀, he⟩
            | ⟨.inr _, he⟩ => False.elim (he True.intro)
          invFun := fun g e => g ⟨.inl e.1, e.2⟩
          left_inv := fun _ => rfl
          right_inv := fun g => funext fun ⟨e, he⟩ => by
            cases e with | inl _ => rfl | inr _ => exact False.elim (he True.intro) }
      let _ := core.fintypeE
      let _ := core.decEqE
      let _ := core.decBoundary
      let _ := core.fintypeIdx
      let _ := Rk.core.fintypeE
      let _ := Rk.core.decEqE
      let _ := Rk.core.decBoundary
      let _ := Rk.core.fintypeIdx
      rw [← Fintype.sum_equiv eInt _ _ fun _ => rfl]
      have hbd_inl : ∀ (e₀ : Rk.core.BoundaryMode),
          (iEquiv ⟨.inl e₀.1, e₀.2⟩).symm (x (bEquiv ⟨.inl e₀.1, e₀.2⟩)) =
            (Rk.idxEquiv e₀).symm (xCore (Rk.boundaryEquiv e₀)) := by
        intro ⟨e₀, he₀⟩
        dsimp only [iEquiv, bEquiv, Equiv.coe_fn_mk, Equiv.symm_trans_apply]
        congr 1
        apply eq_of_heq
        refine (cast_heq _ _).trans ?_
        generalize Rk.boundaryEquiv ⟨e₀, he₀⟩ = y
        cases y with
        | inl q' =>
          rcases q' with ⟨⟨sv, hlt⟩, m₀⟩
          cases sv with
          | zero => rfl
          | succ sv' =>
            cases sv' with
            | zero => rfl
            | succ sv'' => exact absurd (show sv'' + 2 < 2 from hlt) (by omega)
        | inr m₀ => rfl
      have hterm : ∀ g : Position Rk.core.InternalMode (fun e => Rk.core.idx e.1),
          (∏ v : core.V, core.tensor v
            (fun e => core.combinePos
              (fun b => (iEquiv b).symm (x (bEquiv b))) (eInt g) e.1)) =
          (∏ u : Rk.core.V, Rk.core.tensor u
            (fun e => Rk.core.combinePos
              (fun b => (Rk.idxEquiv b).symm (xCore (Rk.boundaryEquiv b))) g e.1)) *
          (if (∀ a : Fin ta,
                (x (.inl ⟨(0 : Fin 2), .inr (.inl a)⟩) : Fin c) = x (.inr (.inr (.inl a)))) ∧
              (∀ b : Fin tb,
                (x (.inl ⟨(0 : Fin 2), .inr (.inr b)⟩) : Fin c) =
                  x (.inl ⟨(1 : Fin 2), .inr (.inl b)⟩)) ∧
              (∀ e' : Fin tc,
                (x (.inl ⟨(1 : Fin 2), .inr (.inr e')⟩) : Fin c) = x (.inr (.inr (.inr e'))))
           then 1 else 0) := by
        intro g
        change (∏ v : Rk.core.V ⊕ (Fin ta ⊕ Fin tb ⊕ Fin tc), _) = _
        rw [Fintype.prod_sum_type]
        congr 1
        · refine Finset.prod_congr rfl fun u _ => ?_
          dsimp only [core]
          congr 1; funext ⟨e₀, he₀⟩
          by_cases hbd : Rk.core.boundary e₀
          · rw [core.combinePos_of_boundary _ _ (e := .inl e₀) hbd,
              Rk.core.combinePos_of_boundary _ _ hbd]
            exact hbd_inl ⟨e₀, hbd⟩
          · rw [core.combinePos_of_not_boundary _ _ (e := .inl e₀) hbd,
              Rk.core.combinePos_of_not_boundary _ _ hbd]; rfl
        · have hid_val : ∀ w : Fin ta ⊕ Fin tb ⊕ Fin tc,
              core.tensor (.inr w)
                (fun e => core.combinePos
                  (fun b => (iEquiv b).symm (x (bEquiv b))) (eInt g) e.1) =
              match w with
              | .inl a => if (x (.inl ⟨(0 : Fin 2), .inr (.inl a)⟩) : Fin c) =
                    x (.inr (.inr (.inl a))) then 1 else 0
              | .inr (.inl b) => if (x (.inl ⟨(0 : Fin 2), .inr (.inr b)⟩) : Fin c) =
                    x (.inl ⟨(1 : Fin 2), .inr (.inl b)⟩) then 1 else 0
              | .inr (.inr e') => if (x (.inl ⟨(1 : Fin 2), .inr (.inr e')⟩) : Fin c) =
                    x (.inr (.inr (.inr e'))) then 1 else 0 := fun w => by
            have hF : (core.combinePos (fun b => (iEquiv b).symm (x (bEquiv b))) (eInt g)
                (.inr (w, false)) : Fin c) =
                (iEquiv ⟨.inr (w, false), True.intro⟩).symm
                  (x (bEquiv ⟨.inr (w, false), True.intro⟩)) :=
              core.combinePos_of_boundary _ _ (e := .inr (w, false)) True.intro
            have hT : (core.combinePos (fun b => (iEquiv b).symm (x (bEquiv b))) (eInt g)
                (.inr (w, true)) : Fin c) =
                (iEquiv ⟨.inr (w, true), True.intro⟩).symm
                  (x (bEquiv ⟨.inr (w, true), True.intro⟩)) :=
              core.combinePos_of_boundary _ _ (e := .inr (w, true)) True.intro
            change (if (core.combinePos (fun b => (iEquiv b).symm (x (bEquiv b))) (eInt g)
                  (.inr (w, false)) : Fin c) =
                (core.combinePos (fun b => (iEquiv b).symm (x (bEquiv b))) (eInt g)
                  (.inr (w, true)) : Fin c) then (1 : F) else 0) = _
            rw [hF, hT]
            rcases w with a | b | e' <;> exact if_congr Iff.rfl rfl rfl
          have hprod_w : (∏ w : Fin ta ⊕ Fin tb ⊕ Fin tc,
              core.tensor (.inr w)
                (fun e => core.combinePos
                  (fun b => (iEquiv b).symm (x (bEquiv b))) (eInt g) e.1)) =
              (∏ a : Fin ta, if (x (.inl ⟨(0 : Fin 2), .inr (.inl a)⟩) : Fin c) =
                  x (.inr (.inr (.inl a))) then (1 : F) else 0) *
              ((∏ b : Fin tb, if (x (.inl ⟨(0 : Fin 2), .inr (.inr b)⟩) : Fin c) =
                  x (.inl ⟨(1 : Fin 2), .inr (.inl b)⟩) then (1 : F) else 0) *
               (∏ e' : Fin tc, if (x (.inl ⟨(1 : Fin 2), .inr (.inr e')⟩) : Fin c) =
                  x (.inr (.inr (.inr e'))) then (1 : F) else 0)) := by
            rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
            congr 1
            · exact Finset.prod_congr rfl fun a _ => hid_val (.inl a)
            · congr 1
              · exact Finset.prod_congr rfl fun b _ => hid_val (.inr (.inl b))
              · exact Finset.prod_congr rfl fun e' _ => hid_val (.inr (.inr e'))
          rw [hprod_w]
          by_cases hcnd :
              (∀ a : Fin ta,
                (x (.inl ⟨(0 : Fin 2), .inr (.inl a)⟩) : Fin c) = x (.inr (.inr (.inl a)))) ∧
              (∀ b : Fin tb,
                (x (.inl ⟨(0 : Fin 2), .inr (.inr b)⟩) : Fin c) =
                  x (.inl ⟨(1 : Fin 2), .inr (.inl b)⟩)) ∧
              (∀ e' : Fin tc,
                (x (.inl ⟨(1 : Fin 2), .inr (.inr e')⟩) : Fin c) = x (.inr (.inr (.inr e'))))
          · rcases hcnd with ⟨ha, hb, hc'⟩
            have h1 : (∏ a : Fin ta, if (x (.inl ⟨(0 : Fin 2), .inr (.inl a)⟩) : Fin c) =
                x (.inr (.inr (.inl a))) then (1 : F) else 0) = 1 :=
              Finset.prod_eq_one fun a _ => ite_eq_left_iff.mpr fun h => absurd (ha a) h
            have h2 : (∏ b : Fin tb, if (x (.inl ⟨(0 : Fin 2), .inr (.inr b)⟩) : Fin c) =
                x (.inl ⟨(1 : Fin 2), .inr (.inl b)⟩) then (1 : F) else 0) = 1 :=
              Finset.prod_eq_one fun b _ => ite_eq_left_iff.mpr fun h => absurd (hb b) h
            have h3 : (∏ e' : Fin tc, if (x (.inl ⟨(1 : Fin 2), .inr (.inr e')⟩) : Fin c) =
                x (.inr (.inr (.inr e'))) then (1 : F) else 0) = 1 :=
              Finset.prod_eq_one fun e' _ => ite_eq_left_iff.mpr fun h => absurd (hc' e') h
            rw [h1, h2, h3, mul_one, mul_one]
            exact (ite_eq_left_iff.mpr fun h => absurd ⟨ha, hb, hc'⟩ h).symm
          · simp only [hcnd, ↓reduceIte]
            by_cases ha : ∀ a : Fin ta,
                (x (.inl ⟨(0 : Fin 2), .inr (.inl a)⟩) : Fin c) = x (.inr (.inr (.inl a)))
            · by_cases hb : ∀ b : Fin tb,
                  (x (.inl ⟨(0 : Fin 2), .inr (.inr b)⟩) : Fin c) =
                    x (.inl ⟨(1 : Fin 2), .inr (.inl b)⟩)
              · have hnc : ∃ e' : Fin tc,
                    (x (.inl ⟨(1 : Fin 2), .inr (.inr e')⟩) : Fin c) ≠
                      x (.inr (.inr (.inr e'))) := by
                  by_contra hall; push Not at hall; exact hcnd ⟨ha, hb, hall⟩
                rcases hnc with ⟨e', he'⟩
                have hz : (∏ e'' : Fin tc, if (x (.inl ⟨(1 : Fin 2), .inr (.inr e'')⟩) : Fin c) =
                    x (.inr (.inr (.inr e''))) then (1 : F) else 0) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ e') (by simp [he'])
                rw [hz, mul_zero, mul_zero]
              · push Not at hb; rcases hb with ⟨b, hb⟩
                have hz : (∏ b' : Fin tb, if (x (.inl ⟨(0 : Fin 2), .inr (.inr b')⟩) : Fin c) =
                    x (.inl ⟨(1 : Fin 2), .inr (.inl b')⟩) then (1 : F) else 0) = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb])
                rw [hz, zero_mul, mul_zero]
            · push Not at ha; rcases ha with ⟨a, ha⟩
              have hz : (∏ a' : Fin ta, if (x (.inl ⟨(0 : Fin 2), .inr (.inl a')⟩) : Fin c) =
                  x (.inr (.inr (.inl a'))) then (1 : F) else 0) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])
              rw [hz, zero_mul]
      have hsum_eq : (∑ g : Position Rk.core.InternalMode (fun e => Rk.core.idx e.1),
          ∏ v : core.V, core.tensor v
            (fun e => core.combinePos
              (fun b => (iEquiv b).symm (x (bEquiv b))) (eInt g) e.1)) =
          Rk.core.value (fun b => (Rk.idxEquiv b).symm (xCore (Rk.boundaryEquiv b))) *
          (if (∀ a : Fin ta,
                (x (.inl ⟨(0 : Fin 2), .inr (.inl a)⟩) : Fin c) = x (.inr (.inr (.inl a)))) ∧
              (∀ b : Fin tb,
                (x (.inl ⟨(0 : Fin 2), .inr (.inr b)⟩) : Fin c) =
                  x (.inl ⟨(1 : Fin 2), .inr (.inl b)⟩)) ∧
              (∀ e' : Fin tc,
                (x (.inl ⟨(1 : Fin 2), .inr (.inr e')⟩) : Fin c) = x (.inr (.inr (.inr e'))))
           then 1 else 0) := by
        rw [Rk.core.value_eq_sum_prod, Finset.sum_mul]
        exact Finset.sum_congr rfl fun g _ => hterm g
      rw [hsum_eq, Rk.value_eq xCore]
      let j : ∀ s : Fin 2, Position (matMulSpecInModes k ta tb tc s)
          (matMulSpecInIdx p q m c k ta tb tc s) := fun s e => x (.inl ⟨s, e⟩)
      let j' : Position (matMulSpecOutModes k ta tc) (matMulSpecOutIdx p m c k ta tc) :=
        fun e => x (.inr e)
      have hx : x = Aspec.combinePos j j' := by
        funext e; cases e with | inl q' => rfl | inr mo => rfl
      rw [hx, hatTensor_matMulSpecMap hp hq hm hc hk j j']
      have hxCore_eq : xCore = Ak.combinePos
          (fun s e => match s with
            | ⟨0, _⟩ => j (0 : Fin 2) (.inl e) | ⟨1, _⟩ => j (1 : Fin 2) (.inl e))
          (fun e => j' (.inl e)) := by
        funext e
        cases e with
        | inl q' => rcases q' with ⟨⟨sv, hlt⟩, m₀⟩; match sv, hlt with | 0, _ => rfl | 1, _ => rfl
        | inr mo => rfl
      rw [hxCore_eq]
      by_cases hcnd :
          (∀ a : Fin ta,
            (j (0 : Fin 2) (.inr (.inl a)) : Fin c) = (j' (.inr (.inl a)) : Fin c)) ∧
          (∀ b : Fin tb,
            (j (0 : Fin 2) (.inr (.inr b)) : Fin c) = (j (1 : Fin 2) (.inr (.inl b)) : Fin c)) ∧
          (∀ e' : Fin tc,
            (j (1 : Fin 2) (.inr (.inr e')) : Fin c) = (j' (.inr (.inr e')) : Fin c))
      · trans (Ak.hatTensor (Ak.combinePos
            (fun s e => match s with
              | ⟨0, _⟩ => j (0 : Fin 2) (.inl e) | ⟨1, _⟩ => j (1 : Fin 2) (.inl e))
            (fun e => j' (.inl e))) * 1)
        · congr 1
          exact ite_eq_left_iff.mpr fun h => absurd hcnd h
        · rw [mul_one]
          exact (ite_eq_left_iff.mpr fun h => absurd hcnd h).symm
      · trans (Ak.hatTensor (Ak.combinePos
            (fun s e => match s with
              | ⟨0, _⟩ => j (0 : Fin 2) (.inl e) | ⟨1, _⟩ => j (1 : Fin 2) (.inl e))
            (fun e => j' (.inl e))) * 0)
        · congr 1
          exact ite_eq_right_iff.mpr fun h => absurd h hcnd
        · rw [mul_zero]
          exact (ite_eq_right_iff.mpr fun h => absurd h hcnd).symm }


/-- Zero-padding `matMulMap F n₁ n₂ n₃` into `matMulSpecMap F p q m c k ta tb tc` whenever
`n₁ ≤ p^k * c^ta`, `n₂ ≤ q^k * c^tb`, and `n₃ ≤ m^k * c^tc`. -/
@[expose] noncomputable def paddedMatMulOfSpec {F : Type*} [CommSemiring F]
    {p q m c k ta tb tc n₁ n₂ n₃ : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hm : 0 < m) (hc : 0 < c) (hk : 0 < k)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃)
    (h1 : n₁ ≤ p ^ k * c ^ ta) (h2 : n₂ ≤ q ^ k * c ^ tb) (h3 : n₃ ≤ m ^ k * c ^ tc)
    (R : Realization (matMulSpecMap F p q m c k ta tb tc hp hq hm hc hk)) :
    PaddedRealization (matMulMap F n₁ n₂ n₃ hn₁ hn₂ hn₃) :=
  let e1 : Fin n₁ ↪ ((ULift.{0} (Fin k) → Fin p) × (Fin ta → Fin c)) :=
    embedFinOfLeCard (by simp [h1])
  let e2 : Fin n₂ ↪ ((ULift.{0} (Fin k) → Fin q) × (Fin tb → Fin c)) :=
    embedFinOfLeCard (by simp [h2])
  let e3 : Fin n₃ ↪ ((ULift.{0} (Fin k) → Fin m) × (Fin tc → Fin c)) :=
    embedFinOfLeCard (by simp [h3])
  { padded := matMulSpecMap F p q m c k ta tb tc hp hq hm hc hk
    arity_eq := rfl
    real := R
    inEmbed := fun s =>
      match s with
      | ⟨0, _⟩ =>
        ⟨fun pos e => match e with
            | .inl (⟨0, _⟩, t) => (e1 (pos (0 : Fin 2))).1 t
            | .inl (⟨_ + 1, _⟩, t) => (e2 (pos (1 : Fin 2))).1 t
            | .inr (.inl a) => (e1 (pos (0 : Fin 2))).2 a
            | .inr (.inr b) => (e2 (pos (1 : Fin 2))).2 b,
         fun pos₁ pos₂ h => by
          funext (idx : Fin 2); fin_cases idx
          · exact e1.injective (Prod.ext (funext fun t => congrFun h (.inl ((0 : Fin 2), t)))
              (funext fun a => congrFun h (.inr (.inl a))))
          · exact e2.injective (Prod.ext (funext fun t => congrFun h (.inl ((1 : Fin 2), t)))
              (funext fun b => congrFun h (.inr (.inr b))))⟩
      | ⟨_ + 1, _⟩ =>
        ⟨fun pos e => match e with
            | .inl (⟨0, _⟩, t) => (e2 (pos (0 : Fin 2))).1 t
            | .inl (⟨_ + 1, _⟩, t) => (e3 (pos (1 : Fin 2))).1 t
            | .inr (.inl b) => (e2 (pos (0 : Fin 2))).2 b
            | .inr (.inr e') => (e3 (pos (1 : Fin 2))).2 e',
         fun pos₁ pos₂ h => by
          funext (idx : Fin 2); fin_cases idx
          · exact e2.injective (Prod.ext (funext fun t => congrFun h (.inl ((0 : Fin 2), t)))
              (funext fun b => congrFun h (.inr (.inl b))))
          · exact e3.injective (Prod.ext (funext fun t => congrFun h (.inl ((1 : Fin 2), t)))
              (funext fun e' => congrFun h (.inr (.inr e'))))⟩
    outEmbed :=
      ⟨fun pos e => match e with
          | .inl (⟨0, _⟩, t) => (e1 (pos (0 : Fin 2))).1 t
          | .inl (⟨_ + 1, _⟩, t) => (e3 (pos (1 : Fin 2))).1 t
          | .inr (.inl a) => (e1 (pos (0 : Fin 2))).2 a
          | .inr (.inr e') => (e3 (pos (1 : Fin 2))).2 e',
       fun pos₁ pos₂ h => by
        funext (idx : Fin 2); fin_cases idx
        · exact e1.injective (Prod.ext (funext fun t => congrFun h (.inl ((0 : Fin 2), t)))
            (funext fun a => congrFun h (.inr (.inl a))))
        · exact e3.injective (Prod.ext (funext fun t => congrFun h (.inl ((1 : Fin 2), t)))
            (funext fun e' => congrFun h (.inr (.inr e'))))⟩
    hatTensor_eq := fun j j' => by
      classical
      let Aspec := matMulSpecMap F p q m c k ta tb tc hp hq hm hc hk
      let Ak := (matMulMap F p q m hp hq hm).kronPow k hk
      let j00 : Fin n₁ := j (0 : Fin 2) (0 : Fin 2)
      let j01 : Fin n₂ := j (0 : Fin 2) (1 : Fin 2)
      let j10 : Fin n₂ := j (1 : Fin 2) (0 : Fin 2)
      let j11 : Fin n₃ := j (1 : Fin 2) (1 : Fin 2)
      let j'0 : Fin n₁ := j' (0 : Fin 2)
      let j'1 : Fin n₃ := j' (1 : Fin 2)
      let jSpec : ∀ s : Fin 2, Position (matMulSpecInModes k ta tb tc s)
          (matMulSpecInIdx p q m c k ta tb tc s) := fun s e =>
        match s with
        | ⟨0, _⟩ => match e with
            | .inl (⟨0, _⟩, t) => (e1 j00).1 t
            | .inl (⟨_ + 1, _⟩, t) => (e2 j01).1 t
            | .inr (.inl a) => (e1 j00).2 a
            | .inr (.inr b) => (e2 j01).2 b
        | ⟨_ + 1, _⟩ => match e with
            | .inl (⟨0, _⟩, t) => (e2 j10).1 t
            | .inl (⟨_ + 1, _⟩, t) => (e3 j11).1 t
            | .inr (.inl b) => (e2 j10).2 b
            | .inr (.inr e') => (e3 j11).2 e'
      let j'Spec : Position (matMulSpecOutModes k ta tc)
          (matMulSpecOutIdx p m c k ta tc) := fun e =>
        match e with
        | .inl (⟨0, _⟩, t) => (e1 j'0).1 t
        | .inl (⟨_ + 1, _⟩, t) => (e3 j'1).1 t
        | .inr (.inl a) => (e1 j'0).2 a
        | .inr (.inr e') => (e3 j'1).2 e'
      have hLHS : Aspec.hatTensor (Aspec.combinePos jSpec j'Spec) =
          if (∀ a : Fin ta, (e1 j00).2 a = (e1 j'0).2 a) ∧
             (∀ b : Fin tb, (e2 j01).2 b = (e2 j10).2 b) ∧
             (∀ e' : Fin tc, (e3 j11).2 e' = (e3 j'1).2 e')
          then ∏ t : Fin k, (if (e1 j00).1 ⟨t⟩ = (e1 j'0).1 ⟨t⟩ ∧
              (e2 j01).1 ⟨t⟩ = (e2 j10).1 ⟨t⟩ ∧
              (e3 j11).1 ⟨t⟩ = (e3 j'1).1 ⟨t⟩ then (1 : F) else 0)
          else 0 := by
        rw [hatTensor_matMulSpecMap hp hq hm hc hk jSpec j'Spec]
        by_cases hsp :
            (∀ a : Fin ta, (e1 j00).2 a = (e1 j'0).2 a) ∧
            (∀ b : Fin tb, (e2 j01).2 b = (e2 j10).2 b) ∧
            (∀ e' : Fin tc, (e3 j11).2 e' = (e3 j'1).2 e')
        · trans (Ak.hatTensor (Ak.combinePos
              (fun s e => match s with
                | ⟨0, _⟩ => jSpec (0 : Fin 2) (.inl e)
                | ⟨1, _⟩ => jSpec (1 : Fin 2) (.inl e))
              (fun e => j'Spec (.inl e))))
          · exact ite_eq_left_iff.mpr fun h => absurd hsp h
          · rw [SocketedMap.hatTensor_kronPow]
            refine (Finset.prod_congr rfl fun t _ => ?_).trans
              (ite_eq_left_iff.mpr fun h => absurd hsp h).symm
            let jt : ∀ s : Fin 2, Position (Fin 2) (matMulInIdx p q m s) := fun s idx =>
              match s, idx with
              | ⟨0, _⟩, ⟨0, _⟩ => (e1 j00).1 ⟨t⟩
              | ⟨0, _⟩, ⟨_ + 1, _⟩ => (e2 j01).1 ⟨t⟩
              | ⟨_ + 1, _⟩, ⟨0, _⟩ => (e2 j10).1 ⟨t⟩
              | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => (e3 j11).1 ⟨t⟩
            let jt' : Position (Fin 2) (matMulOutIdx p m) := fun idx =>
              match idx with
              | ⟨0, _⟩ => (e1 j'0).1 ⟨t⟩
              | ⟨_ + 1, _⟩ => (e3 j'1).1 ⟨t⟩
            refine (congrArg (matMulMap F p q m hp hq hm).hatTensor (show _ =
                (matMulMap F p q m hp hq hm).combinePos jt jt' from funext fun e => by
              cases e with
              | inl q' =>
                rcases q' with ⟨⟨sv, hlt⟩, ⟨iv, ilt⟩⟩
                cases sv with
                | zero =>
                  cases iv with
                  | zero => rfl
                  | succ iv' =>
                    cases iv' with
                    | zero => rfl
                    | succ iv'' => exact absurd (show iv'' + 2 < 2 from ilt) (by omega)
                | succ sv' =>
                  cases sv' with
                  | zero =>
                    cases iv with
                    | zero => rfl
                    | succ iv' =>
                      cases iv' with
                      | zero => rfl
                      | succ iv'' => exact absurd (show iv'' + 2 < 2 from ilt) (by omega)
                  | succ sv'' => exact absurd (show sv'' + 2 < 2 from hlt) (by omega)
              | inr mo =>
                rcases mo with ⟨iv, ilt⟩
                cases iv with
                | zero => rfl
                | succ iv' =>
                  cases iv' with
                  | zero => rfl
                  | succ iv'' => exact absurd (show iv'' + 2 < 2 from ilt) (by omega))).trans ?_
            rw [hatTensor_matMulMap hp hq hm jt jt']
            exact if_congr Iff.rfl rfl rfl
        · trans (0 : F)
          · exact ite_eq_right_iff.mpr fun h => absurd h hsp
          · exact (ite_eq_right_iff.mpr fun h => absurd h hsp).symm
      have hRHS : (matMulMap F n₁ n₂ n₃ hn₁ hn₂ hn₃).hatTensor
          ((matMulMap F n₁ n₂ n₃ hn₁ hn₂ hn₃).combinePos j j') =
          if j00 = j'0 ∧ j01 = j10 ∧ j11 = j'1 then 1 else 0 := by
        rw [hatTensor_matMulMap hn₁ hn₂ hn₃ j j']
        exact if_congr Iff.rfl rfl rfl
      have harg : Aspec.hatTensor (Aspec.combinePos jSpec j'Spec) =
          (matMulMap F n₁ n₂ n₃ hn₁ hn₂ hn₃).hatTensor
            ((matMulMap F n₁ n₂ n₃ hn₁ hn₂ hn₃).combinePos j j') := by
        rw [hLHS, hRHS]
        by_cases hcond : j00 = j'0 ∧ j01 = j10 ∧ j11 = j'1
        · rcases hcond with ⟨h1', h2', h3'⟩
          simp [h1', h2', h3']
        · simp only [hcond, ↓reduceIte]
          split_ifs with hsp
          · rcases hsp with ⟨hsa, hsb, hsc⟩
            have hex : ∃ t : Fin k, ¬ ((e1 j00).1 ⟨t⟩ = (e1 j'0).1 ⟨t⟩ ∧
                (e2 j01).1 ⟨t⟩ = (e2 j10).1 ⟨t⟩ ∧
                (e3 j11).1 ⟨t⟩ = (e3 j'1).1 ⟨t⟩) := by
              by_contra hall
              push Not at hall
              apply hcond
              exact ⟨e1.injective (Prod.ext (funext fun ⟨t⟩ => (hall t).1) (funext hsa)),
                e2.injective (Prod.ext (funext fun ⟨t⟩ => (hall t).2.1) (funext hsb)),
                e3.injective (Prod.ext (funext fun ⟨t⟩ => (hall t).2.2) (funext hsc))⟩
            rcases hex with ⟨t, ht⟩
            exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp only [ht, ↓reduceIte])
          · rfl
      exact (congrArg Aspec.hatTensor (funext fun e => by
        cases e with
        | inl q' =>
          rcases q' with ⟨⟨sv, hlt⟩, m'⟩
          match sv, hlt with
          | 0, _ =>
            cases m' with
            | inl p => rcases p with ⟨idx, t⟩; fin_cases idx <;> rfl
            | inr sp => rcases sp with a | b <;> rfl
          | 1, _ =>
            cases m' with
            | inl p => rcases p with ⟨idx, t⟩; fin_cases idx <;> rfl
            | inr sp => rcases sp with b | e' <;> rfl
        | inr mo =>
          cases mo with
          | inl p => rcases p with ⟨idx, t⟩; fin_cases idx <;> rfl
          | inr sp => rcases sp with a | e' <;> rfl)).trans harg }

/-! ### Helper: choosing minimal `k ≥ 1` with `n ≤ c ^ k < c * n` -/

/-- For `c ≥ 2` and `n ≥ 1`, pick `k = max 1 (Nat.clog c n)` so `n ≤ c ^ k` and `c ^ (k - 1) ≤ n`.
-/
theorem exists_pow_bracket {c : ℕ} (hc : 2 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n ≤ c ^ k ∧ c ^ (k - 1) ≤ n ∧
      (k : ℝ) ≤ Real.log (n : ℝ) / Real.log (c : ℝ) + 1 := by
  have hc1 : 1 < c := by omega
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hlogc : 0 < Real.log (c : ℝ) := Real.log_pos (by exact_mod_cast hc)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  let k : ℕ := max 1 (Nat.ceil (Real.log (n : ℝ) / Real.log (c : ℝ)))
  refine ⟨k, le_max_left 1 _, ?_, ?_, ?_⟩
  · have hge : Real.log (n : ℝ) / Real.log (c : ℝ) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have hmul : Real.log (n : ℝ) ≤ (k : ℝ) * Real.log (c : ℝ) :=
      (div_le_iff₀ hlogc).mp hge
    have hpow : (n : ℝ) ≤ (c : ℝ) ^ k := by
      rw [← Real.rpow_natCast (c : ℝ) k]
      calc (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp ((k : ℝ) * Real.log (c : ℝ)) := Real.exp_le_exp.mpr hmul
        _ = (c : ℝ) ^ (k : ℝ) := by rw [Real.rpow_def_of_pos hc0]; ring_nf
    exact_mod_cast hpow
  · by_cases h1 : k = 1
    · rw [h1]; simp [hn]
    · have hk_eq : k = Nat.ceil (Real.log (n : ℝ) / Real.log (c : ℝ)) := by
        simp only [k]; omega
      have hlt : ((k - 1 : ℕ) : ℝ) < Real.log (n : ℝ) / Real.log (c : ℝ) := by
        have hk_pos : 0 < k := by omega
        have := Nat.lt_ceil.mp (by omega : k - 1 < Nat.ceil (Real.log (n : ℝ) / Real.log (c : ℝ)))
        exact this
      have hmul : ((k - 1 : ℕ) : ℝ) * Real.log (c : ℝ) ≤ Real.log (n : ℝ) :=
        ((lt_div_iff₀ hlogc).mp hlt).le
      have hpow : (c : ℝ) ^ (k - 1) ≤ (n : ℝ) := by
        rw [← Real.rpow_natCast (c : ℝ) (k - 1)]
        calc (c : ℝ) ^ ((k - 1 : ℕ) : ℝ) = Real.exp (((k - 1 : ℕ) : ℝ) * Real.log (c : ℝ)) := by
              rw [Real.rpow_def_of_pos hc0]; ring_nf
          _ ≤ Real.exp (Real.log (n : ℝ)) := Real.exp_le_exp.mpr hmul
          _ = (n : ℝ) := Real.exp_log (by linarith)
      exact_mod_cast hpow
  · by_cases h0 : Nat.ceil (Real.log (n : ℝ) / Real.log (c : ℝ)) = 0
    · have hk1 : k = 1 := by simp [k, h0]
      rw [hk1]; push_cast; linarith [div_nonneg hlogn hlogc.le]
    · have hk_eq : k = Nat.ceil (Real.log (n : ℝ) / Real.log (c : ℝ)) := by
        simp only [k]; omega
      rw [hk_eq]
      exact (Nat.ceil_lt_add_one (div_nonneg hlogn hlogc.le)).le


end Papers.toc_v018a016
