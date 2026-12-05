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

public import Papers.toc_v018a016.MatMulSpecDefs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Construction for the Kruskal Operator (§5.7)

This module constructs the lifted Kruskal map `kruskalLiftMap` and its exact tensor-network
realization `kruskalLiftRealization` built from any realization of `matMulSpecMap`, handling both
even `ℓ = 2h` and odd `ℓ = 2h - 1` (via a constant-`1` dummy core vertex when `ℓ < 2h`).
-/

public section

namespace Papers.toc_v018a016

open scoped BigOperators HyperTensorNetwork SocketedMap
open Cslib.Circuits.Frontier.Carving

/-! ### Mode indexing and role decomposition for lifted Kruskal maps -/

/-- Inner-dimension mode index type for `matMulSpecMap` (`k` core inner modes + `tb` spectator
modes). -/
abbrev KruskalInnerMode (k tb : ℕ) : Type := ULift.{0} (Fin k) ⊕ Fin tb

/-- Index type for each inner-dimension mode of `matMulSpecMap`. -/
@[expose] def kruskalInnerIdx (b c k tb : ℕ) : KruskalInnerMode k tb → Type
  | .inl _ => Fin b
  | .inr _ => Fin c

/-- Finiteness of index sets for `KruskalInnerMode k tb`. -/
scoped instance instFintypeKruskalInnerIdx (b c k tb : ℕ) :
    ∀ e, Fintype (kruskalInnerIdx b c k tb e)
  | .inl _ => inferInstanceAs (Fintype (Fin b))
  | .inr _ => inferInstanceAs (Fintype (Fin c))

/-- Decidable equality on index sets for `KruskalInnerMode k tb`. -/
scoped instance instDecEqKruskalInnerIdx (b c k tb : ℕ) :
    ∀ e, DecidableEq (kruskalInnerIdx b c k tb e)
  | .inl _ => inferInstanceAs (DecidableEq (Fin b))
  | .inr _ => inferInstanceAs (DecidableEq (Fin c))

/-- Nonemptiness of `kruskalInnerIdx`. -/
theorem nonemptyKruskalInnerIdx (b c k tb : ℕ) (hb : 0 < b) (hc : 0 < c) :
    ∀ e, Nonempty (kruskalInnerIdx b c k tb e)
  | .inl _ => ⟨⟨0, hb⟩⟩
  | .inr _ => ⟨⟨0, hc⟩⟩

/-- Canonical bijection `(Fin h × Fin q) ≃ (ULift (Fin k) ⊕ Fin ta)` when `h * q = k + ta`. -/
@[expose] def kruskalRowEquiv {h q k ta : ℕ} (hRow : h * q = k + ta) :
    (Fin h × Fin q) ≃ (ULift.{0} (Fin k) ⊕ Fin ta) :=
  finProdFinEquiv.trans
    ((Fin.castOrderIso hRow).toEquiv.trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr Equiv.ulift.symm (Equiv.refl _))))

/-- Assign input socket `s : Fin ℓ` to one of the `2 * h` slots `Fin h ⊕ Fin h` where
`h = (ℓ + 1) / 2`. -/
@[expose] def kruskalSlot (ℓ : ℕ) (s : Fin ℓ) : Fin ((ℓ + 1) / 2) ⊕ Fin ((ℓ + 1) / 2) :=
  if hs : s.1 < (ℓ + 1) / 2 then .inl ⟨s.1, hs⟩
  else .inr ⟨s.1 - (ℓ + 1) / 2, by omega⟩

theorem kruskalSlot_of_lt {ℓ : ℕ} {s : Fin ℓ} (hs : s.1 < (ℓ + 1) / 2) :
    kruskalSlot ℓ s = .inl ⟨s.1, hs⟩ := dite_eq_left hs

theorem kruskalSlot_of_ge {ℓ : ℕ} {s : Fin ℓ} (hs : ¬ s.1 < (ℓ + 1) / 2) :
    kruskalSlot ℓ s = .inr ⟨s.1 - (ℓ + 1) / 2, by omega⟩ := dite_eq_right hs

/-- `kruskalSlot ℓ` is injective. -/
theorem kruskalSlot_injective (ℓ : ℕ) : Function.Injective (kruskalSlot ℓ) := by
  intro s₁ s₂ hEq
  dsimp only [kruskalSlot] at hEq
  by_cases h1 : s₁.1 < (ℓ + 1) / 2 <;> by_cases h2 : s₂.1 < (ℓ + 1) / 2
  · rw [dite_eq_left h1, dite_eq_left h2] at hEq
    have hv := congrArg Fin.val (Sum.inl.inj hEq)
    exact Fin.ext hv
  · rw [dite_eq_left h1, dite_eq_right h2] at hEq; cases hEq
  · rw [dite_eq_right h1, dite_eq_left h2] at hEq; cases hEq
  · rw [dite_eq_right h1, dite_eq_right h2] at hEq
    have hv := congrArg Fin.val (Sum.inr.inj hEq)
    dsimp only at hv
    exact Fin.ext (by omega)

/-- Input mode index types for `kruskalLiftMap`. -/
@[expose] def kruskalLiftInIdx (b c q k tb : ℕ) : Fin q ⊕ KruskalInnerMode k tb → Type
  | .inl _ => Fin c
  | .inr e => kruskalInnerIdx b c k tb e

/-- Finiteness of input index sets for `kruskalLiftMap`. -/
scoped instance instFintypeKruskalLiftInIdx (b c q k tb : ℕ) :
    ∀ e, Fintype (kruskalLiftInIdx b c q k tb e)
  | .inl _ => inferInstanceAs (Fintype (Fin c))
  | .inr e => instFintypeKruskalInnerIdx b c k tb e

/-- Decidable equality on input index sets for `kruskalLiftMap`. -/
scoped instance instDecEqKruskalLiftInIdx (b c q k tb : ℕ) :
    ∀ e, DecidableEq (kruskalLiftInIdx b c q k tb e)
  | .inl _ => inferInstanceAs (DecidableEq (Fin c))
  | .inr e => instDecEqKruskalInnerIdx b c k tb e

/-- Nonemptiness of `kruskalLiftInIdx`. -/
theorem nonemptyKruskalLiftInIdx (b c q k tb : ℕ) (hb : 0 < b) (hc : 0 < c) :
    ∀ e, Nonempty (kruskalLiftInIdx b c q k tb e)
  | .inl _ => ⟨⟨0, hc⟩⟩
  | .inr e => nonemptyKruskalInnerIdx b c k tb hb hc e

/-- Lifted `ℓ`-linear Kruskal map over base dimensions `(c^q, b^k * c^tb)` with `2 * ⌈ℓ/2⌉`
output blocks (where the last block is unused when `ℓ` is odd). -/
@[expose] noncomputable def kruskalLiftMap (F : Type*) [CommSemiring F]
    (ℓ c b q k tb : ℕ) (hℓ : 0 < ℓ) (hc : 0 < c) (hb : 0 < b) (hq : 0 < q) :
    SocketedMap.{0} F :=
  @SocketedMap.ofHatTensor F _ ℓ hℓ
    (fun _ => Fin q ⊕ KruskalInnerMode k tb) inferInstance inferInstance
    (fun _ => ⟨.inl ⟨0, hq⟩⟩)
    ((Fin ((ℓ + 1) / 2) ⊕ Fin ((ℓ + 1) / 2)) × Fin q) inferInstance inferInstance
    (fun _ => kruskalLiftInIdx b c q k tb)
    (fun _ => instFintypeKruskalLiftInIdx b c q k tb)
    (fun _ => instDecEqKruskalLiftInIdx b c q k tb)
    (fun _ => nonemptyKruskalLiftInIdx b c q k tb hb hc)
    (fun _ => Fin c) inferInstance inferInstance (fun _ => ⟨⟨0, hc⟩⟩)
    fun j j' => by
      classical
      exact
        if (∀ s : Fin ℓ, ∀ i : Fin q, j s (.inl i) = j' (kruskalSlot ℓ s, i)) ∧
            (∀ s : Fin ℓ, ∀ e : KruskalInnerMode k tb,
              j s (.inr e) = j ⟨0, hℓ⟩ (.inr e))
        then 1 else 0

/-- Fine-grained tensor of `kruskalLiftMap`. -/
theorem hatTensor_kruskalLiftMap {F : Type*} [CommSemiring F]
    {ℓ c b q k tb : ℕ} (hℓ : 0 < ℓ) (hc : 0 < c) (hb : 0 < b) (hq : 0 < q)
    (j : ∀ _ : Fin ℓ, Position (Fin q ⊕ KruskalInnerMode k tb) (kruskalLiftInIdx b c q k tb))
    (j' : Position ((Fin ((ℓ + 1) / 2) ⊕ Fin ((ℓ + 1) / 2)) × Fin q) (fun _ => Fin c)) :
    (kruskalLiftMap F ℓ c b q k tb hℓ hc hb hq).hatTensor
        ((kruskalLiftMap F ℓ c b q k tb hℓ hc hb hq).combinePos j j') =
      by
        classical
        exact
          if (∀ s : Fin ℓ, ∀ i : Fin q, j s (.inl i) = j' (kruskalSlot ℓ s, i)) ∧
              (∀ s : Fin ℓ, ∀ e : KruskalInnerMode k tb,
                j s (.inr e) = j ⟨0, hℓ⟩ (.inr e))
          then 1 else 0 := by
  let _ : Nonempty (Fin q ⊕ KruskalInnerMode k tb) := ⟨.inl ⟨0, hq⟩⟩
  let _ := instFintypeKruskalLiftInIdx b c q k tb
  let _ := instDecEqKruskalLiftInIdx b c q k tb
  let _ := nonemptyKruskalLiftInIdx b c q k tb hb hc
  let _ : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  exact SocketedMap.hatTensor_ofHatTensor _ j j'

/-- Helper mapping a mode of `matMulSpecMap F c b c c k ta tb ta` to its Kruskal role. -/
@[expose] def matMulSpecModeToKruskal {F : Type*} [CommSemiring F]
    {h q c b k ta tb : ℕ} (hc : 0 < c) (hb : 0 < b) (hk : 0 < k) (hRow : h * q = k + ta)
    (a : (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk).AllModes) :
    ((Fin h × Fin q) ⊕ KruskalInnerMode k tb) ⊕
      (((Fin h × Fin q) ⊕ KruskalInnerMode k tb) ⊕ ((Fin h ⊕ Fin h) × Fin q)) :=
  let eR := (kruskalRowEquiv hRow).symm
  match a with
  | .inl ⟨⟨0, _⟩, .inl (⟨0, _⟩, t)⟩ => .inl (.inl (eR (.inl t)))
  | .inl ⟨⟨0, _⟩, .inl (⟨_ + 1, _⟩, t)⟩ => .inl (.inr (.inl t))
  | .inl ⟨⟨0, _⟩, .inr (.inl idx)⟩ => .inl (.inl (eR (.inr idx)))
  | .inl ⟨⟨0, _⟩, .inr (.inr idx)⟩ => .inl (.inr (.inr idx))
  | .inl ⟨⟨_ + 1, _⟩, .inl (⟨0, _⟩, t)⟩ => .inr (.inl (.inr (.inl t)))
  | .inl ⟨⟨_ + 1, _⟩, .inl (⟨_ + 1, _⟩, t)⟩ => .inr (.inl (.inl (eR (.inl t))))
  | .inl ⟨⟨_ + 1, _⟩, .inr (.inl idx)⟩ => .inr (.inl (.inr (.inr idx)))
  | .inl ⟨⟨_ + 1, _⟩, .inr (.inr idx)⟩ => .inr (.inl (.inl (eR (.inr idx))))
  | .inr (.inl (⟨0, _⟩, t)) => .inr (.inr (.inl (eR (.inl t)).1, (eR (.inl t)).2))
  | .inr (.inl (⟨_ + 1, _⟩, t)) => .inr (.inr (.inr (eR (.inl t)).1, (eR (.inl t)).2))
  | .inr (.inr (.inl idx)) => .inr (.inr (.inl (eR (.inr idx)).1, (eR (.inr idx)).2))
  | .inr (.inr (.inr idx)) => .inr (.inr (.inr (eR (.inr idx)).1, (eR (.inr idx)).2))

/-- Inverse map from Kruskal role back to `(matMulSpecMap F c b c c k ta tb ta).AllModes`. -/
@[expose] def kruskalToMatMulSpecMode {F : Type*} [CommSemiring F]
    {h q c b k ta tb : ℕ} (hc : 0 < c) (hb : 0 < b) (hk : 0 < k) (hRow : h * q = k + ta) :
    ((Fin h × Fin q) ⊕ KruskalInnerMode k tb) ⊕
      (((Fin h × Fin q) ⊕ KruskalInnerMode k tb) ⊕ ((Fin h ⊕ Fin h) × Fin q)) →
      (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk).AllModes
  | .inl (.inl p) =>
      match kruskalRowEquiv hRow p with
      | .inl t => .inl ⟨(0 : Fin 2), .inl ((0 : Fin 2), t)⟩
      | .inr idx => .inl ⟨(0 : Fin 2), .inr (.inl idx)⟩
  | .inl (.inr (.inl t)) => .inl ⟨(0 : Fin 2), .inl ((1 : Fin 2), t)⟩
  | .inl (.inr (.inr idx)) => .inl ⟨(0 : Fin 2), .inr (.inr idx)⟩
  | .inr (.inl (.inl p)) =>
      match kruskalRowEquiv hRow p with
      | .inl t => .inl ⟨(1 : Fin 2), .inl ((1 : Fin 2), t)⟩
      | .inr idx => .inl ⟨(1 : Fin 2), .inr (.inr idx)⟩
  | .inr (.inl (.inr (.inl t))) => .inl ⟨(1 : Fin 2), .inl ((0 : Fin 2), t)⟩
  | .inr (.inl (.inr (.inr idx))) => .inl ⟨(1 : Fin 2), .inr (.inl idx)⟩
  | .inr (.inr (.inl s, i)) =>
      match kruskalRowEquiv hRow (s, i) with
      | .inl t => .inr (.inl ((0 : Fin 2), t))
      | .inr idx => .inr (.inr (.inl idx))
  | .inr (.inr (.inr s, i)) =>
      match kruskalRowEquiv hRow (s, i) with
      | .inl t => .inr (.inl ((1 : Fin 2), t))
      | .inr idx => .inr (.inr (.inr idx))

/-- Equivalence between `matMulSpecMap.AllModes` and the Kruskal role decomposition. -/
@[expose] def matMulSpecKruskalEquiv {F : Type*} [CommSemiring F]
    {h q c b k ta tb : ℕ} (hc : 0 < c) (hb : 0 < b) (hk : 0 < k) (hRow : h * q = k + ta) :
    (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk).AllModes ≃
      (((Fin h × Fin q) ⊕ KruskalInnerMode k tb) ⊕
        (((Fin h × Fin q) ⊕ KruskalInnerMode k tb) ⊕ ((Fin h ⊕ Fin h) × Fin q))) where
  toFun := matMulSpecModeToKruskal hc hb hk hRow
  invFun := kruskalToMatMulSpecMode hc hb hk hRow
  left_inv a := by
    cases a with
    | inl p =>
      rcases p with ⟨⟨sv, hlt⟩, m⟩
      cases sv with
      | zero =>
        cases m with
        | inl q' =>
          rcases q' with ⟨idx, t⟩
          fin_cases idx
          · dsimp only [matMulSpecModeToKruskal, kruskalToMatMulSpecMode]
            rw [Equiv.apply_symm_apply]; rfl
          · rfl
        | inr q' =>
          cases q' with
          | inl a =>
            dsimp only [matMulSpecModeToKruskal, kruskalToMatMulSpecMode]
            rw [Equiv.apply_symm_apply]; rfl
          | inr _ => rfl
      | succ sv' =>
        cases sv' with
        | zero =>
          cases m with
          | inl q' =>
            rcases q' with ⟨idx, t⟩
            fin_cases idx
            · rfl
            · dsimp only [matMulSpecModeToKruskal, kruskalToMatMulSpecMode]
              rw [Equiv.apply_symm_apply]; rfl
          | inr q' =>
            cases q' with
            | inl _ => rfl
            | inr a =>
              dsimp only [matMulSpecModeToKruskal, kruskalToMatMulSpecMode]
              rw [Equiv.apply_symm_apply]; rfl
        | succ sv'' => exact absurd (show sv'' + 2 < 2 from hlt) (by omega)
    | inr m =>
      cases m with
      | inl q' =>
        rcases q' with ⟨idx, t⟩
        fin_cases idx
        · dsimp only [matMulSpecModeToKruskal, kruskalToMatMulSpecMode]
          rw [Prod.mk.eta, Equiv.apply_symm_apply]; rfl
        · dsimp only [matMulSpecModeToKruskal, kruskalToMatMulSpecMode]
          rw [Prod.mk.eta, Equiv.apply_symm_apply]; rfl
      | inr q' =>
        cases q' with
        | inl a =>
          dsimp only [matMulSpecModeToKruskal, kruskalToMatMulSpecMode]
          rw [Prod.mk.eta, Equiv.apply_symm_apply]
        | inr a =>
          dsimp only [matMulSpecModeToKruskal, kruskalToMatMulSpecMode]
          rw [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv y := by
    rcases y with (p | e) | ((p | e) | ⟨slot, i⟩)
    · dsimp only [kruskalToMatMulSpecMode]
      cases hEq : kruskalRowEquiv hRow p <;>
        (dsimp only [matMulSpecModeToKruskal]; rw [← hEq, Equiv.symm_apply_apply])
    · cases e <;> rfl
    · dsimp only [kruskalToMatMulSpecMode]
      cases hEq : kruskalRowEquiv hRow p <;>
        (dsimp only [matMulSpecModeToKruskal]; rw [← hEq, Equiv.symm_apply_apply])
    · cases e <;> rfl
    · cases slot with
      | inl s =>
        dsimp only [kruskalToMatMulSpecMode]
        cases hEq : kruskalRowEquiv hRow (s, i) <;>
          (dsimp only [matMulSpecModeToKruskal]; rw [← hEq, Equiv.symm_apply_apply])
      | inr s =>
        dsimp only [kruskalToMatMulSpecMode]
        cases hEq : kruskalRowEquiv hRow (s, i) <;>
          (dsimp only [matMulSpecModeToKruskal]; rw [← hEq, Equiv.symm_apply_apply])

theorem isInputMode_zero_of_matMulSpecKruskal {F : Type*} [CommSemiring F]
    {h q c b k ta tb : ℕ} (hc : 0 < c) (hb : 0 < b) (hk : 0 < k) (hRow : h * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (b₀ : Rmm.core.BoundaryMode) (p : Fin h × Fin q) (hbe : Rmm.boundaryEquiv b₀ =
      (matMulSpecKruskalEquiv (F := F) hc hb hk hRow).symm (.inl (.inl p))) :
    Rmm.isInputMode (0 : Fin 2) b₀.1 := by
  dsimp only [matMulSpecKruskalEquiv, Equiv.coe_fn_symm_mk, kruskalToMatMulSpecMode] at hbe
  cases hEq : kruskalRowEquiv hRow p with
  | inl t => rw [hEq] at hbe; exact ⟨b₀.2, .inl ((0 : Fin 2), t), hbe⟩
  | inr a => rw [hEq] at hbe; exact ⟨b₀.2, .inr (.inl a), hbe⟩

theorem isInputMode_one_of_matMulSpecKruskal {F : Type*} [CommSemiring F]
    {h q c b k ta tb : ℕ} (hc : 0 < c) (hb : 0 < b) (hk : 0 < k) (hRow : h * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (b₀ : Rmm.core.BoundaryMode) (p : Fin h × Fin q) (hbe : Rmm.boundaryEquiv b₀ =
      (matMulSpecKruskalEquiv (F := F) hc hb hk hRow).symm (.inr (.inl (.inl p)))) :
    Rmm.isInputMode (1 : Fin 2) b₀.1 := by
  dsimp only [matMulSpecKruskalEquiv, Equiv.coe_fn_symm_mk, kruskalToMatMulSpecMode] at hbe
  cases hEq : kruskalRowEquiv hRow p with
  | inl t => rw [hEq] at hbe; exact ⟨b₀.2, .inl ((1 : Fin 2), t), hbe⟩
  | inr a => rw [hEq] at hbe; exact ⟨b₀.2, .inr (.inr a), hbe⟩

theorem isOutputMode_of_matMulSpecKruskal {F : Type*} [CommSemiring F]
    {h q c b k ta tb : ℕ} (hc : 0 < c) (hb : 0 < b) (hk : 0 < k) (hRow : h * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (b₀ : Rmm.core.BoundaryMode) (p : (Fin h ⊕ Fin h) × Fin q) (hbe : Rmm.boundaryEquiv b₀ =
      (matMulSpecKruskalEquiv (F := F) hc hb hk hRow).symm (.inr (.inr p))) :
    Rmm.isOutputMode b₀.1 := by
  rcases p with ⟨slot, i⟩
  cases slot with
  | inl s =>
    dsimp only [matMulSpecKruskalEquiv, Equiv.coe_fn_symm_mk, kruskalToMatMulSpecMode] at hbe
    cases hEq : kruskalRowEquiv hRow (s, i) with
    | inl t => rw [hEq] at hbe; exact ⟨b₀.2, .inl ((0 : Fin 2), t), hbe⟩
    | inr a => rw [hEq] at hbe; exact ⟨b₀.2, .inr (.inl a), hbe⟩
  | inr s =>
    dsimp only [matMulSpecKruskalEquiv, Equiv.coe_fn_symm_mk, kruskalToMatMulSpecMode] at hbe
    cases hEq : kruskalRowEquiv hRow (s, i) with
    | inl t => rw [hEq] at hbe; exact ⟨b₀.2, .inl ((1 : Fin 2), t), hbe⟩
    | inr a => rw [hEq] at hbe; exact ⟨b₀.2, .inr (.inr a), hbe⟩

/-- Index type attached to each Kruskal role in `matMulSpecKruskalEquiv`. -/
@[expose] def kruskalRoleIdx {h q : ℕ} (b c k tb : ℕ) :
    ((Fin h × Fin q) ⊕ KruskalInnerMode k tb) ⊕
      (((Fin h × Fin q) ⊕ KruskalInnerMode k tb) ⊕ ((Fin h ⊕ Fin h) × Fin q)) → Type
  | .inl (.inl _) => Fin c
  | .inl (.inr m) => kruskalInnerIdx b c k tb m
  | .inr (.inl (.inl _)) => Fin c
  | .inr (.inl (.inr m)) => kruskalInnerIdx b c k tb m
  | .inr (.inr _) => Fin c

@[simp] theorem kruskalRoleIdx_inl_inl {h q : ℕ} (b c k tb : ℕ) (p : Fin h × Fin q) :
    kruskalRoleIdx (h := h) (q := q) b c k tb (.inl (.inl p)) = Fin c := rfl

@[simp] theorem kruskalRoleIdx_inr_inl_inl {h q : ℕ} (b c k tb : ℕ) (p : Fin h × Fin q) :
    kruskalRoleIdx (h := h) (q := q) b c k tb (.inr (.inl (.inl p))) = Fin c := rfl

@[simp] theorem kruskalRoleIdx_inl_inr {h q : ℕ} (b c k tb : ℕ) (m : KruskalInnerMode k tb) :
    kruskalRoleIdx (h := h) (q := q) b c k tb (.inl (.inr m)) = kruskalInnerIdx b c k tb m := rfl

@[simp] theorem kruskalRoleIdx_inr_inl_inr {h q : ℕ} (b c k tb : ℕ) (m : KruskalInnerMode k tb) :
    kruskalRoleIdx (h := h) (q := q) b c k tb (.inr (.inl (.inr m))) =
      kruskalInnerIdx b c k tb m := rfl

/-- Index-type helper for boundary modes of `kruskalLiftCore`. -/
theorem kruskalLift_allIdx_eq {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hc : 0 < c) (hb : 0 < b) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (a : (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk).AllModes) :
    (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk).allIdx a =
      kruskalRoleIdx b c k tb (matMulSpecKruskalEquiv (F := F) hc hb hk hRow a) := by
  cases a with
  | inl p =>
    rcases p with ⟨⟨sv, hlt⟩, m⟩
    cases sv with
    | zero =>
      cases m with
      | inl q' => rcases q' with ⟨idx, t⟩; fin_cases idx <;> rfl
      | inr q' => cases q' <;> rfl
    | succ sv' =>
      cases sv' with
      | zero =>
        cases m with
        | inl q' => rcases q' with ⟨idx, t⟩; fin_cases idx <;> rfl
        | inr q' => cases q' <;> rfl
      | succ sv'' => exact absurd (show sv'' + 2 < 2 from hlt) (by omega)
  | inr m =>
    cases m with
    | inl q' => rcases q' with ⟨idx, t⟩; fin_cases idx <;> rfl
    | inr q' => cases q' <;> rfl

/-- Boundary mode of `Rmm.core` corresponding to left inner mode `m`. -/
@[expose] noncomputable def kruskalInnerMode0 {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hc : 0 < c) (hb : 0 < b) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (m : KruskalInnerMode k tb) : Rmm.core.BoundaryMode :=
  Rmm.boundaryEquiv.symm ((matMulSpecKruskalEquiv (F := F) hc hb hk hRow).symm (.inl (.inr m)))

theorem boundaryEquiv_kruskalInnerMode0 {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hc : 0 < c) (hb : 0 < b) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (m : KruskalInnerMode k tb) :
    Rmm.boundaryEquiv (kruskalInnerMode0 hc hb hk hRow Rmm m) =
      (matMulSpecKruskalEquiv (F := F) hc hb hk hRow).symm (.inl (.inr m)) :=
  Equiv.apply_symm_apply _ _

/-- Boundary mode of `Rmm.core` corresponding to right inner mode `m`. -/
@[expose] noncomputable def kruskalInnerMode1 {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hc : 0 < c) (hb : 0 < b) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (m : KruskalInnerMode k tb) : Rmm.core.BoundaryMode :=
  Rmm.boundaryEquiv.symm
    ((matMulSpecKruskalEquiv (F := F) hc hb hk hRow).symm (.inr (.inl (.inr m))))

theorem boundaryEquiv_kruskalInnerMode1 {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hc : 0 < c) (hb : 0 < b) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (m : KruskalInnerMode k tb) :
    Rmm.boundaryEquiv (kruskalInnerMode1 hc hb hk hRow Rmm m) =
      (matMulSpecKruskalEquiv (F := F) hc hb hk hRow).symm (.inr (.inl (.inr m))) :=
  Equiv.apply_symm_apply _ _

/-- Boundary mode of `Rmm.core` corresponding to the last column block (used when `ℓ` is odd). -/
@[expose] noncomputable def kruskalColLastMode {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hℓ : 0 < ℓ) (hc : 0 < c) (hb : 0 < b) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (i : Fin q) : Rmm.core.BoundaryMode :=
  Rmm.boundaryEquiv.symm
    ((matMulSpecKruskalEquiv (F := F) hc hb hk hRow).symm
      (.inr (.inl (.inl (⟨(ℓ + 1) / 2 - 1, by omega⟩, i)))))

theorem boundaryEquiv_kruskalColLastMode {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hℓ : 0 < ℓ) (hc : 0 < c) (hb : 0 < b) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (i : Fin q) :
    Rmm.boundaryEquiv (kruskalColLastMode hℓ hc hb hk hRow Rmm i) =
      (matMulSpecKruskalEquiv (F := F) hc hb hk hRow).symm
        (.inr (.inl (.inl (⟨(ℓ + 1) / 2 - 1, by omega⟩, i)))) :=
  Equiv.apply_symm_apply _ _

/-- Shared inner boundary mode of `Rmm.core` attached to socket `s` and inner mode `m`. -/
@[expose] noncomputable def kruskalSharedInnerMode {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hc : 0 < c) (hb : 0 < b) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (s : Fin ℓ) (m : KruskalInnerMode k tb) : Rmm.core.BoundaryMode :=
  if s.1 < (ℓ + 1) / 2 then kruskalInnerMode0 hc hb hk hRow Rmm m
  else kruskalInnerMode1 hc hb hk hRow Rmm m

theorem kruskalSharedInnerMode_of_lt {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hc : 0 < c) (hb : 0 < b) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    {s : Fin ℓ} (hs : s.1 < (ℓ + 1) / 2) (m : KruskalInnerMode k tb) :
    kruskalSharedInnerMode hc hb hk hRow Rmm s m = kruskalInnerMode0 hc hb hk hRow Rmm m :=
  ite_eq_left hs

theorem kruskalSharedInnerMode_of_ge {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hc : 0 < c) (hb : 0 < b) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    {s : Fin ℓ} (hs : ¬ s.1 < (ℓ + 1) / 2) (m : KruskalInnerMode k tb) :
    kruskalSharedInnerMode hc hb hk hRow Rmm s m = kruskalInnerMode1 hc hb hk hRow Rmm m :=
  ite_eq_right hs

/-- Index equivalence between `kruskalSharedInnerMode` and `kruskalInnerIdx`. -/
@[expose] noncomputable def kruskalSharedInnerIdxEquiv {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hc : 0 < c) (hb : 0 < b) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (s : Fin ℓ) (m : KruskalInnerMode k tb) :
    Rmm.core.idx (kruskalSharedInnerMode hc hb hk hRow Rmm s m).1 ≃
      kruskalInnerIdx b c k tb m :=
  (Rmm.idxEquiv (kruskalSharedInnerMode hc hb hk hRow Rmm s m)).trans
    (Equiv.cast (by
      dsimp only [kruskalSharedInnerMode]; split_ifs
      · rw [boundaryEquiv_kruskalInnerMode0]; cases m <;> rfl
      · rw [boundaryEquiv_kruskalInnerMode1]; cases m <;> rfl))

private lemma kruskalSharedInnerIdxEquiv_of_lt {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hc : 0 < c) (hb : 0 < b) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (s : Fin ℓ) (m : KruskalInnerMode k tb) (hs : s.1 < (ℓ + 1) / 2)
    (v : Rmm.core.idx (kruskalSharedInnerMode hc hb hk hRow Rmm s m).1)
    (v0 : Rmm.core.idx (kruskalInnerMode0 hc hb hk hRow Rmm m).1) (hv : HEq v v0) :
    kruskalSharedInnerIdxEquiv hc hb hk hRow Rmm s m v =
      ((Rmm.idxEquiv (kruskalInnerMode0 hc hb hk hRow Rmm m)).trans
        (Equiv.cast (by rw [boundaryEquiv_kruskalInnerMode0]; cases m <;> rfl))) v0 := by
  have hmode : kruskalSharedInnerMode hc hb hk hRow Rmm s m =
      kruskalInnerMode0 hc hb hk hRow Rmm m := ite_eq_left hs
  have h1 : HEq (Rmm.idxEquiv (kruskalSharedInnerMode hc hb hk hRow Rmm s m) v)
      (Rmm.idxEquiv (kruskalInnerMode0 hc hb hk hRow Rmm m) v0) := by
    generalize kruskalSharedInnerMode hc hb hk hRow Rmm s m = b' at v hv hmode ⊢
    subst hmode; cases eq_of_heq hv; exact HEq.rfl
  exact eq_of_heq ((cast_heq _ _).trans (h1.trans (cast_heq _ _).symm))

private lemma kruskalSharedInnerIdxEquiv_of_ge {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hc : 0 < c) (hb : 0 < b) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (s : Fin ℓ) (m : KruskalInnerMode k tb) (hs : ¬ s.1 < (ℓ + 1) / 2)
    (v : Rmm.core.idx (kruskalSharedInnerMode hc hb hk hRow Rmm s m).1)
    (v1 : Rmm.core.idx (kruskalInnerMode1 hc hb hk hRow Rmm m).1) (hv : HEq v v1) :
    kruskalSharedInnerIdxEquiv hc hb hk hRow Rmm s m v =
      ((Rmm.idxEquiv (kruskalInnerMode1 hc hb hk hRow Rmm m)).trans
        (Equiv.cast (by rw [boundaryEquiv_kruskalInnerMode1]; cases m <;> rfl))) v1 := by
  have hmode : kruskalSharedInnerMode hc hb hk hRow Rmm s m =
      kruskalInnerMode1 hc hb hk hRow Rmm m := ite_eq_right hs
  have h1 : HEq (Rmm.idxEquiv (kruskalSharedInnerMode hc hb hk hRow Rmm s m) v)
      (Rmm.idxEquiv (kruskalInnerMode1 hc hb hk hRow Rmm m) v1) := by
    generalize kruskalSharedInnerMode hc hb hk hRow Rmm s m = b' at v hv hmode ⊢
    subst hmode; cases eq_of_heq hv; exact HEq.rfl
  exact eq_of_heq ((cast_heq _ _).trans (h1.trans (cast_heq _ _).symm))

/-- Kronecker-delta weight for the identity vertices in `kruskalLiftCore`. -/
@[expose] noncomputable def kruskalIdWeight {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hc : 0 < c) (hb : 0 < b) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (s : Fin ℓ) (m : KruskalInnerMode k tb)
    (xShared : Rmm.core.idx (kruskalSharedInnerMode hc hb hk hRow Rmm s m).1)
    (xPriv : kruskalInnerIdx b c k tb m) : F := by
  classical
  exact if kruskalSharedInnerIdxEquiv hc hb hk hRow Rmm s m xShared = xPriv then 1 else 0

theorem kruskalIdWeight_of_eq {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hc : 0 < c) (hb : 0 < b) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (s : Fin ℓ) (m : KruskalInnerMode k tb)
    {xShared : Rmm.core.idx (kruskalSharedInnerMode hc hb hk hRow Rmm s m).1}
    {xPriv : kruskalInnerIdx b c k tb m}
    (h : kruskalSharedInnerIdxEquiv hc hb hk hRow Rmm s m xShared = xPriv) :
    kruskalIdWeight hc hb hk hRow Rmm s m xShared xPriv = 1 := by
  unfold kruskalIdWeight; exact ite_eq_left h

theorem kruskalIdWeight_of_ne {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hc : 0 < c) (hb : 0 < b) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk))
    (s : Fin ℓ) (m : KruskalInnerMode k tb)
    {xShared : Rmm.core.idx (kruskalSharedInnerMode hc hb hk hRow Rmm s m).1}
    {xPriv : kruskalInnerIdx b c k tb m}
    (h : kruskalSharedInnerIdxEquiv hc hb hk hRow Rmm s m xShared ≠ xPriv) :
    kruskalIdWeight hc hb hk hRow Rmm s m xShared xPriv = 0 := by
  unfold kruskalIdWeight; exact ite_eq_right h

/-- Core network of `kruskalLiftRealization`, built from any `Rmm : Realization (matMulSpecMap ...)`
by adding `ℓ * (k + tb)` identity vertices connecting each private inner mode `inr (s, m)` to the
shared inner mode, plus a constant-`1` dummy vertex when `ℓ < 2 * ⌈ℓ/2⌉`. -/
@[expose] noncomputable def kruskalLiftCore {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hℓ : 0 < ℓ) (hc : 0 < c) (hb : 0 < b) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk)) :
    HyperTensorNetwork.{0} F :=
  let h : ℕ := (ℓ + 1) / 2
  let eK := matMulSpecKruskalEquiv (F := F) hc hb hk hRow
  let _ := Rmm.core.fintypeV
  let _ := Rmm.core.decEqV
  let _ := Rmm.core.fintypeE
  let _ := Rmm.core.decEqE
  { V := (Rmm.core.V ⊕ (Fin ℓ × KruskalInnerMode k tb)) ⊕ PLift (ℓ < 2 * h)
    E := Rmm.core.E ⊕ (Fin ℓ × KruskalInnerMode k tb)
    fintypeV := inferInstance
    decEqV := inferInstance
    fintypeE := inferInstance
    decEqE := inferInstance
    inc := fun v e =>
      match v, e with
      | .inl (.inl u), .inl e₀ => Rmm.core.inc u e₀
      | .inl (.inr (s, m)), .inl e₀ =>
          e₀ = (kruskalSharedInnerMode hc hb hk hRow Rmm s m).1
      | .inl (.inr p), .inr p' => p = p'
      | .inr _, .inl e₀ =>
          (∃ i : Fin q, e₀ = (kruskalColLastMode hℓ hc hb hk hRow Rmm i).1) ∨
            (∃ m : KruskalInnerMode k tb, e₀ = (kruskalInnerMode1 hc hb hk hRow Rmm m).1)
      | _, _ => False
    decInc := fun v e =>
      match v, e with
      | .inl (.inl u), .inl e₀ => Rmm.core.decInc u e₀
      | .inl (.inl _), .inr _ => inferInstanceAs (Decidable False)
      | .inl (.inr (s, m)), .inl e₀ => by classical exact inferInstance
      | .inl (.inr p), .inr p' => inferInstanceAs (Decidable (p = p'))
      | .inr _, .inl e₀ => by classical exact inferInstance
      | .inr _, .inr _ => inferInstanceAs (Decidable False)
    boundary := fun e =>
      match e with
      | .inr _ => True
      | .inl e₀ =>
          ∃ hbd : Rmm.core.boundary e₀,
            match eK (Rmm.boundaryEquiv ⟨e₀, hbd⟩) with
            | .inl (.inl _) => True
            | .inl (.inr _) => False
            | .inr (.inl (.inl (s, _))) => h + s.1 < ℓ
            | .inr (.inl (.inr _)) => False
            | .inr (.inr _) => True
    decBoundary := fun e => by classical exact inferInstance
    nondeg := fun e => by
      cases e with
      | inl e₀ =>
        obtain ⟨u, hu⟩ := Rmm.core.nondeg e₀
        exact ⟨.inl (.inl u), hu⟩
      | inr p => exact ⟨.inl (.inr p), rfl⟩
    idx := fun e =>
      match e with
      | .inl e₀ => Rmm.core.idx e₀
      | .inr (_, m) => kruskalInnerIdx b c k tb m
    fintypeIdx := fun e =>
      match e with
      | .inl e₀ => Rmm.core.fintypeIdx e₀
      | .inr (_, m) => instFintypeKruskalInnerIdx b c k tb m
    decEqIdx := fun e =>
      match e with
      | .inl e₀ => Rmm.core.decEqIdx e₀
      | .inr (_, m) => instDecEqKruskalInnerIdx b c k tb m
    nonemptyIdx := fun e =>
      match e with
      | .inl e₀ => Rmm.core.nonemptyIdx e₀
      | .inr (_, m) => nonemptyKruskalInnerIdx b c k tb hb hc m
    tensor := fun v x =>
      match v with
      | .inl (.inl u) => Rmm.core.tensor u (fun ⟨e₀, he₀⟩ => x ⟨.inl e₀, he₀⟩)
      | .inl (.inr (s, m)) =>
          kruskalIdWeight hc hb hk hRow Rmm s m
            (x ⟨.inl (kruskalSharedInnerMode hc hb hk hRow Rmm s m).1, rfl⟩)
            (x ⟨.inr (s, m), rfl⟩)
      | .inr _ => 1 }

/-- Exact realization of `kruskalLiftMap` lifted from any `Realization` of `matMulSpecMap`. -/
@[expose] noncomputable def kruskalLiftRealization {F : Type*} [CommSemiring F]
    {ℓ c b q k ta tb : ℕ} (hℓ : 0 < ℓ) (hc : 0 < c) (hb : 0 < b) (hq : 0 < q) (hk : 0 < k)
    (hRow : (ℓ + 1) / 2 * q = k + ta)
    (Rmm : Realization (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk)) :
    Realization (kruskalLiftMap F ℓ c b q k tb hℓ hc hb hq) :=
  let h : ℕ := (ℓ + 1) / 2
  let eK := matMulSpecKruskalEquiv (F := F) hc hb hk hRow
  let core := kruskalLiftCore hℓ hc hb hk hRow Rmm
  let A := kruskalLiftMap F ℓ c b q k tb hℓ hc hb hq
  let toMode :
      (r : ((Fin ((ℓ + 1) / 2) × Fin q) ⊕ KruskalInnerMode k tb) ⊕
        (((Fin ((ℓ + 1) / 2) × Fin q) ⊕ KruskalInnerMode k tb) ⊕
          ((Fin ((ℓ + 1) / 2) ⊕ Fin ((ℓ + 1) / 2)) × Fin q))) →
      (match r with
        | .inl (.inl _) => True
        | .inl (.inr _) => False
        | .inr (.inl (.inl (s, _))) => (ℓ + 1) / 2 + s.1 < ℓ
        | .inr (.inl (.inr _)) => False
        | .inr (.inr _) => True) → A.AllModes
    | .inl (.inl (s, i)), _ => .inl ⟨⟨s.1, show s.1 < ℓ by omega⟩, .inl i⟩
    | .inl (.inr _), hF => False.elim hF
    | .inr (.inl (.inl (s, i))), hs => .inl ⟨⟨(ℓ + 1) / 2 + s.1, hs⟩, .inl i⟩
    | .inr (.inl (.inr _)), hF => False.elim hF
    | .inr (.inr p), _ => .inr p
  let bEquiv : core.BoundaryMode ≃ A.AllModes :=
    let toF : core.BoundaryMode → A.AllModes := fun ⟨e, he⟩ =>
      match e, he with
      | .inr (s, m), _ => .inl ⟨s, .inr m⟩
      | .inl e₀, he =>
          toMode (matMulSpecKruskalEquiv hc hb hk hRow (Rmm.boundaryEquiv ⟨e₀, he.choose⟩))
            he.choose_spec
    let invF : A.AllModes → core.BoundaryMode := fun a =>
      match a with
      | .inl ⟨s, .inr m⟩ => ⟨.inr (s, m), True.intro⟩
      | .inl ⟨s, .inl i⟩ =>
          if hs : s.1 < h then
            let b₀ := Rmm.boundaryEquiv.symm (eK.symm (.inl (.inl (⟨s.1, hs⟩, i))))
            ⟨.inl b₀.1, ⟨b₀.2, by simp [b₀, eK]⟩⟩
          else
            let hs_lt : s.1 < ℓ := s.2
            let b₀ := Rmm.boundaryEquiv.symm
              (eK.symm (.inr (.inl (.inl (⟨s.1 - h, by omega⟩, i)))))
            ⟨.inl b₀.1, ⟨b₀.2, by simp [b₀, eK]; omega⟩⟩
      | .inr p =>
          let b₀ := Rmm.boundaryEquiv.symm (eK.symm (.inr (.inr p)))
          ⟨.inl b₀.1, ⟨b₀.2, by simp [b₀, eK]⟩⟩
    { toFun := toF
      invFun := invF
      left_inv := fun ⟨e, he⟩ => by
        cases e with
        | inr sm => rfl
        | inl e₀ =>
          rcases he with ⟨hbd, hspec⟩
          apply Subtype.ext
          have hleft : ∀ (r : _) (hr : _)
              (hEq : matMulSpecKruskalEquiv (F := F) hc hb hk hRow
                (Rmm.boundaryEquiv ⟨e₀, hbd⟩) = r), (invF (toMode r hr)).1 = .inl e₀ := by
            intro r hr hEq
            rcases r with (⟨s, i⟩ | m) | ((⟨s, i⟩ | m) | p)
            · dsimp only [toMode, invF]; rw [dite_eq_left s.2]
              dsimp only; rw [← hEq, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
            · exact False.elim hr
            · dsimp only [toMode, invF]
              rw [dite_eq_right (by dsimp only [h]; omega : ¬ (ℓ + 1) / 2 + s.1 < h)]
              have hsub : (⟨(ℓ + 1) / 2 + s.1 - h, by dsimp only [h]; omega⟩ : Fin h) = s :=
                Fin.ext (by dsimp [h]; omega)
              dsimp only; rw [hsub, ← hEq, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
            · exact False.elim hr
            · dsimp only [toMode, invF]; rw [← hEq, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact hleft _ hspec rfl
      right_inv := fun a => by
        have hright : ∀ (r₁ r₂ : _) (hr₁ : _) (hr₂ : _), r₁ = r₂ →
            toMode r₁ hr₁ = toMode r₂ hr₂ := by
          intro r₁ r₂ hr₁ hr₂ hEq; subst hEq; rfl
        cases a with
        | inr p =>
          dsimp only [toF, invF]
          exact hright _ (.inr (.inr p)) _ True.intro (by simp [eK])
        | inl q' =>
          rcases q' with ⟨s, m⟩
          cases m with
          | inr m => rfl
          | inl i =>
            dsimp only [toF, invF]
            have hs_lt : s.1 < ℓ := s.2
            by_cases hs : s.1 < h
            · rw [dite_eq_left hs]
              dsimp only
              exact hright _ (.inl (.inl (⟨s.1, hs⟩, i))) _ True.intro (by simp [eK])
            · rw [dite_eq_right hs]
              dsimp only
              have hsub_lt : s.1 - h < (ℓ + 1) / 2 := by dsimp only [h] at *; omega
              have hadd_lt : (ℓ + 1) / 2 + (s.1 - h) < ℓ := by dsimp only [h] at *; omega
              refine (hright _ (.inr (.inl (.inl (⟨s.1 - h, hsub_lt⟩, i)))) _ hadd_lt
                (by simp [eK])).trans ?_
              dsimp only [toMode]
              congr 1; apply Sigma.ext (Fin.ext (by dsimp [h] at *; omega)); exact HEq.rfl }
  let iEquiv : ∀ b : core.BoundaryMode, core.idx b.1 ≃ A.allIdx (bEquiv b) := fun ⟨e, he⟩ =>
    match e, he with
    | .inr (_, _), _ => Equiv.refl _
    | .inl e₀, he =>
        let hbd : Rmm.core.boundary e₀ := he.choose
        let hspec := he.choose_spec
        (Rmm.idxEquiv ⟨e₀, hbd⟩).trans (Equiv.cast (by
          rw [kruskalLift_allIdx_eq hc hb hk hRow (Rmm.boundaryEquiv ⟨e₀, hbd⟩)]
          have hidx : ∀ (r : _) (hr : _), kruskalRoleIdx b c k tb r = A.allIdx (toMode r hr) := by
            intro r hr
            rcases r with (⟨s, i⟩ | m) | ((⟨s, i⟩ | m) | p)
            · rfl
            · exact False.elim hr
            · rfl
            · exact False.elim hr
            · rfl
          exact hidx _ hspec))
  { core := core
    boundaryEquiv := bEquiv
    idxEquiv := iEquiv
    value_eq := fun x => by
      classical
      have hdite_pos : ∀ {P : Prop} {d : Decidable P} {α : Type} {t : P → α} {e : ¬P → α}
          (hP : P), @dite α P d t e = t hP := by
        intro P d α t e hP; cases d with | isTrue _ => rfl | isFalse hf => exact absurd hP hf
      have hdite_neg : ∀ {P : Prop} {d : Decidable P} {α : Type} {t : P → α} {e : ¬P → α}
          (hP : ¬P), @dite α P d t e = e hP := by
        intro P d α t e hP; cases d with | isTrue ht => exact absurd ht hP | isFalse _ => rfl
      have hite_pos : ∀ {P : Prop} {d : Decidable P} {a b : F}
          (hP : P), @ite F P d a b = a := by
        intro P d a b hP; cases d with | isTrue _ => rfl | isFalse hf => exact absurd hP hf
      have hite_neg : ∀ {P : Prop} {d : Decidable P} {a b : F}
          (hP : ¬P), @ite F P d a b = b := by
        intro P d a b hP; cases d with | isTrue ht => exact absurd ht hP | isFalse _ => rfl
      let innerMode0 := kruskalInnerMode0 hc hb hk hRow Rmm
      let innerMode1 := kruskalInnerMode1 hc hb hk hRow Rmm
      let colLastMode := kruskalColLastMode hℓ hc hb hk hRow Rmm
      let bPos : Position core.BoundaryMode (fun e => core.idx e.1) :=
        fun b => (iEquiv b).symm (x (bEquiv b))
      let mkRoleVal
          (y0 y1 : Position (KruskalInnerMode k tb) (kruskalInnerIdx b c k tb))
          (yLast : Fin q → Fin c) :
          (r : ((Fin h × Fin q) ⊕ KruskalInnerMode k tb) ⊕
            (((Fin h × Fin q) ⊕ KruskalInnerMode k tb) ⊕ ((Fin h ⊕ Fin h) × Fin q))) →
          kruskalRoleIdx b c k tb r
        | .inl (.inl (s, i)) => (x (.inl ⟨⟨s.1, show s.1 < ℓ by omega⟩, .inl i⟩) : Fin c)
        | .inl (.inr m) => y0 m
        | .inr (.inl (.inl (s, i))) =>
            if hs : h + s.1 < ℓ then (x (.inl ⟨⟨h + s.1, hs⟩, .inl i⟩) : Fin c)
            else yLast i
        | .inr (.inl (.inr m)) => y1 m
        | .inr (.inr p) => (x (.inr p) : Fin c)
      let mkSpecPos
          (y0 y1 : Position (KruskalInnerMode k tb) (kruskalInnerIdx b c k tb))
          (yLast : Fin q → Fin c) :
          Position (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk).AllModes
            (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk).allIdx := fun a =>
        cast (kruskalLift_allIdx_eq hc hb hk hRow a).symm (mkRoleVal y0 y1 yLast (eK a))
      let IntTuple :=
        Position Rmm.core.InternalMode (fun e => Rmm.core.idx e.1) ×
        Position (KruskalInnerMode k tb) (kruskalInnerIdx b c k tb) ×
        Position (KruskalInnerMode k tb) (kruskalInnerIdx b c k tb) ×
        (PLift (ℓ < 2 * h) → Fin q → Fin c)
      let φIn0 (m : KruskalInnerMode k tb) :
          Rmm.core.idx (innerMode0 m).1 ≃ kruskalInnerIdx b c k tb m :=
        (Rmm.idxEquiv (innerMode0 m)).trans (Equiv.cast (by
          dsimp only [innerMode0, kruskalInnerMode0]
          rw [Equiv.apply_symm_apply]
          cases m <;> rfl))
      let φIn1 (m : KruskalInnerMode k tb) :
          Rmm.core.idx (innerMode1 m).1 ≃ kruskalInnerIdx b c k tb m :=
        (Rmm.idxEquiv (innerMode1 m)).trans (Equiv.cast (by
          dsimp only [innerMode1, kruskalInnerMode1]
          rw [Equiv.apply_symm_apply]
          cases m <;> rfl))
      let φLast (i : Fin q) : Rmm.core.idx (colLastMode i).1 ≃ Fin c :=
        (Rmm.idxEquiv (colLastMode i)).trans (Equiv.cast (by
          have hEq := kruskalLift_allIdx_eq hc hb hk hRow
            (eK.symm (.inr (.inl (.inl (⟨h - 1, by omega⟩, i)))))
          simp only [colLastMode, kruskalColLastMode, eK, Equiv.apply_symm_apply] at hEq ⊢
          exact hEq))
      let eInt : IntTuple ≃ Position core.InternalMode (fun e => core.idx e.1) :=
        { toFun := fun ⟨g, y0, y1, yL⟩ ⟨e, he⟩ =>
            match e, he with
            | .inr _, he => False.elim (he True.intro)
            | .inl e₀, he =>
                if hbd : Rmm.core.boundary e₀ then
                  let a := Rmm.boundaryEquiv ⟨e₀, hbd⟩
                  (Rmm.idxEquiv ⟨e₀, hbd⟩).symm (mkSpecPos y0 y1
                    (fun i => if hodd : ℓ < 2 * h then yL ⟨hodd⟩ i else ⟨0, hc⟩) a)
                else g ⟨e₀, hbd⟩
          invFun := fun z =>
            (fun ⟨e₀, hnb⟩ => z ⟨.inl e₀, fun ⟨hbd, _⟩ => hnb hbd⟩,
             fun m => φIn0 m (z ⟨.inl (innerMode0 m).1, by
               rintro ⟨hbd, hspec⟩
               have : eK (Rmm.boundaryEquiv ⟨(innerMode0 m).1, hbd⟩) = .inl (.inr m) := by
                 simp [innerMode0, kruskalInnerMode0, eK]
               rw [this] at hspec; exact hspec⟩),
             fun m => φIn1 m (z ⟨.inl (innerMode1 m).1, by
               rintro ⟨hbd, hspec⟩
               have : eK (Rmm.boundaryEquiv ⟨(innerMode1 m).1, hbd⟩) = .inr (.inl (.inr m)) := by
                 simp [innerMode1, kruskalInnerMode1, eK]
               rw [this] at hspec; exact hspec⟩),
             fun ⟨hodd⟩ i => φLast i (z ⟨.inl (colLastMode i).1, by
               rintro ⟨hbd, hspec⟩
               have : eK (Rmm.boundaryEquiv ⟨(colLastMode i).1, hbd⟩) =
                   .inr (.inl (.inl (⟨h - 1, by omega⟩, i))) := by
                 simp [colLastMode, kruskalColLastMode, eK, h]
               rw [this] at hspec; dsimp only at hspec; omega⟩))
          left_inv := fun ⟨g, y0, y1, yL⟩ => by
            refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
            · funext ⟨e₀, hnb⟩
              dsimp only
              exact hdite_neg hnb
            · funext m
              have hbd0 : Rmm.core.boundary (innerMode0 m).1 := (innerMode0 m).2
              refine Eq.trans (congrArg (φIn0 m) (hdite_pos hbd0)) ?_
              dsimp only [φIn0]
              have happ : (Rmm.idxEquiv (innerMode0 m))
                  ((Rmm.idxEquiv ⟨(innerMode0 m).1, hbd0⟩).symm
                    (mkSpecPos y0 y1
                      (fun i => if hodd : ℓ < 2 * h then yL ⟨hodd⟩ i else ⟨0, hc⟩)
                      (Rmm.boundaryEquiv ⟨(innerMode0 m).1, hbd0⟩))) =
                  mkSpecPos y0 y1
                    (fun i => if hodd : ℓ < 2 * h then yL ⟨hodd⟩ i else ⟨0, hc⟩)
                    (Rmm.boundaryEquiv (innerMode0 m)) :=
                Equiv.apply_symm_apply (Rmm.idxEquiv (innerMode0 m)) _
              rw [Equiv.trans_apply, happ]
              apply eq_of_heq
              dsimp only [Equiv.cast_apply, mkSpecPos]
              refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
              have hr : eK (Rmm.boundaryEquiv (innerMode0 m)) = .inl (.inr m) := by
                simp [innerMode0, kruskalInnerMode0, eK]
              rw [hr]; exact HEq.rfl
            · funext m
              have hbd1 : Rmm.core.boundary (innerMode1 m).1 := (innerMode1 m).2
              refine Eq.trans (congrArg (φIn1 m) (hdite_pos hbd1)) ?_
              dsimp only [φIn1]
              have happ : (Rmm.idxEquiv (innerMode1 m))
                  ((Rmm.idxEquiv ⟨(innerMode1 m).1, hbd1⟩).symm
                    (mkSpecPos y0 y1
                      (fun i => if hodd : ℓ < 2 * h then yL ⟨hodd⟩ i else ⟨0, hc⟩)
                      (Rmm.boundaryEquiv ⟨(innerMode1 m).1, hbd1⟩))) =
                  mkSpecPos y0 y1
                    (fun i => if hodd : ℓ < 2 * h then yL ⟨hodd⟩ i else ⟨0, hc⟩)
                    (Rmm.boundaryEquiv (innerMode1 m)) :=
                Equiv.apply_symm_apply (Rmm.idxEquiv (innerMode1 m)) _
              rw [Equiv.trans_apply, happ]
              apply eq_of_heq
              dsimp only [Equiv.cast_apply, mkSpecPos]
              refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
              have hr : eK (Rmm.boundaryEquiv (innerMode1 m)) = .inr (.inl (.inr m)) := by
                simp [innerMode1, kruskalInnerMode1, eK]
              rw [hr]; exact HEq.rfl
            · funext ⟨hodd⟩ i
              have hbdL : Rmm.core.boundary (colLastMode i).1 := (colLastMode i).2
              refine Eq.trans (congrArg (φLast i) (hdite_pos hbdL)) ?_
              dsimp only [φLast]
              have happ : (Rmm.idxEquiv (colLastMode i))
                  ((Rmm.idxEquiv ⟨(colLastMode i).1, hbdL⟩).symm
                    (mkSpecPos y0 y1
                      (fun j => if hodd' : ℓ < 2 * h then yL ⟨hodd'⟩ j else ⟨0, hc⟩)
                      (Rmm.boundaryEquiv ⟨(colLastMode i).1, hbdL⟩))) =
                  mkSpecPos y0 y1
                    (fun j => if hodd' : ℓ < 2 * h then yL ⟨hodd'⟩ j else ⟨0, hc⟩)
                    (Rmm.boundaryEquiv (colLastMode i)) :=
                Equiv.apply_symm_apply (Rmm.idxEquiv (colLastMode i)) _
              rw [Equiv.trans_apply, happ]
              apply eq_of_heq
              dsimp only [Equiv.cast_apply, mkSpecPos]
              refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
              have hr : eK (Rmm.boundaryEquiv (colLastMode i)) =
                  .inr (.inl (.inl (⟨h - 1, by dsimp only [h]; omega⟩, i))) := by
                simp [colLastMode, kruskalColLastMode, eK, h]
              rw [hr]
              dsimp only [mkRoleVal]
              have hneg : ¬ h + (h - 1) < ℓ := by dsimp only [h] at *; omega
              exact heq_of_eq ((hdite_neg (α := Fin c) hneg).trans (hdite_pos (α := Fin c) hodd))
          right_inv := fun z => by
            funext ⟨e, he⟩
            cases e with
            | inr _ => exact False.elim (he True.intro)
            | inl e₀ =>
              dsimp only
              by_cases hbd : Rmm.core.boundary e₀
              · refine Eq.trans (hdite_pos hbd) ?_
                generalize hval : eK (Rmm.boundaryEquiv ⟨e₀, hbd⟩) = r
                rcases r with (⟨s, i⟩ | m) | ((⟨s, i⟩ | m) | p)
                · exfalso; exact he ⟨hbd, by rw [hval]; trivial⟩
                · have h1 : Rmm.boundaryEquiv ⟨e₀, hbd⟩ = eK.symm (.inl (.inr m)) := by
                    rw [← hval, Equiv.symm_apply_apply]
                  have heqB : (⟨e₀, hbd⟩ : Rmm.core.BoundaryMode) = innerMode0 m :=
                    (Rmm.boundaryEquiv.eq_symm_apply).mpr h1
                  have heqE : e₀ = (innerMode0 m).1 := congrArg Subtype.val heqB
                  subst heqE
                  apply (Rmm.idxEquiv ⟨(innerMode0 m).1, hbd⟩).injective
                  rw [Equiv.apply_symm_apply]
                  apply eq_of_heq
                  dsimp only [mkSpecPos]
                  refine (cast_heq _ _).trans ?_
                  rw [hval]
                  dsimp only [mkRoleVal, φIn0, Equiv.trans_apply, Equiv.cast_apply]
                  exact cast_heq _ _
                · have hnot : ¬ h + s.1 < ℓ := fun hs => he ⟨hbd, by rw [hval]; exact hs⟩
                  have hodd : ℓ < 2 * h := by dsimp only [h] at *; omega
                  have hh1 : h - 1 < h := by dsimp only [h]; omega
                  have hs_last : s = ⟨h - 1, hh1⟩ := Fin.ext (by dsimp [h] at *; omega)
                  subst hs_last
                  have h1 : Rmm.boundaryEquiv ⟨e₀, hbd⟩ =
                      eK.symm (.inr (.inl (.inl (⟨h - 1, hh1⟩, i)))) := by
                    rw [← hval, Equiv.symm_apply_apply]
                  have heqB : (⟨e₀, hbd⟩ : Rmm.core.BoundaryMode) = colLastMode i :=
                    (Rmm.boundaryEquiv.eq_symm_apply).mpr h1
                  have heqE : e₀ = (colLastMode i).1 := congrArg Subtype.val heqB
                  subst heqE
                  apply (Rmm.idxEquiv ⟨(colLastMode i).1, hbd⟩).injective
                  rw [Equiv.apply_symm_apply]
                  apply eq_of_heq
                  dsimp only [mkSpecPos]
                  refine (cast_heq _ _).trans ?_
                  rw [hval]
                  dsimp only [mkRoleVal]
                  refine (heq_of_eq ((hdite_neg (α := Fin c) hnot).trans
                    (hdite_pos (α := Fin c) hodd))).trans ?_
                  dsimp only [φLast, Equiv.trans_apply, Equiv.cast_apply]
                  exact cast_heq _ _
                · have h1 : Rmm.boundaryEquiv ⟨e₀, hbd⟩ = eK.symm (.inr (.inl (.inr m))) := by
                    rw [← hval, Equiv.symm_apply_apply]
                  have heqB : (⟨e₀, hbd⟩ : Rmm.core.BoundaryMode) = innerMode1 m :=
                    (Rmm.boundaryEquiv.eq_symm_apply).mpr h1
                  have heqE : e₀ = (innerMode1 m).1 := congrArg Subtype.val heqB
                  subst heqE
                  apply (Rmm.idxEquiv ⟨(innerMode1 m).1, hbd⟩).injective
                  rw [Equiv.apply_symm_apply]
                  apply eq_of_heq
                  dsimp only [mkSpecPos]
                  refine (cast_heq _ _).trans ?_
                  rw [hval]
                  dsimp only [mkRoleVal, φIn1, Equiv.trans_apply, Equiv.cast_apply]
                  exact cast_heq _ _
                · exfalso; exact he ⟨hbd, by rw [hval]; trivial⟩
              · exact hdite_neg hbd }
      let _ := core.fintypeE
      let _ := core.decEqE
      let _ := core.decBoundary
      let _ := core.fintypeIdx
      let _ := Rmm.core.fintypeE
      let _ := Rmm.core.decEqE
      let _ := Rmm.core.decBoundary
      let _ := Rmm.core.fintypeIdx
      rw [core.value_eq_sum_prod, ← Fintype.sum_equiv eInt _ _ fun _ => rfl]
      have hterm : ∀ (g : Position Rmm.core.InternalMode (fun e => Rmm.core.idx e.1))
          (y0 y1 : Position (KruskalInnerMode k tb) (kruskalInnerIdx b c k tb))
          (yL : PLift (ℓ < 2 * h) → Fin q → Fin c),
          (∏ v : core.V, core.tensor v (fun e => core.combinePos bPos (eInt (g, y0, y1, yL)) e.1)) =
          (∏ u : Rmm.core.V, Rmm.core.tensor u
            (fun e => Rmm.core.combinePos
              (fun b₀ => (Rmm.idxEquiv b₀).symm
                (mkSpecPos y0 y1 (fun i => if hodd : ℓ < 2 * h then yL ⟨hodd⟩ i else ⟨0, hc⟩)
                  (Rmm.boundaryEquiv b₀))) g e.1)) *
          (if (∀ (s : Fin ℓ) (m : KruskalInnerMode k tb),
                (if s.1 < h then y0 m else y1 m) =
                  (x (.inl ⟨s, .inr m⟩) : kruskalInnerIdx b c k tb m))
           then 1 else 0) := by
        intro g y0 y1 yL
        let pos := core.combinePos bPos (eInt (g, y0, y1, yL))
        let yLast : Fin q → Fin c := fun i => if hodd : ℓ < 2 * h then yL ⟨hodd⟩ i else ⟨0, hc⟩
        change (∏ v : (Rmm.core.V ⊕ (Fin ℓ × KruskalInnerMode k tb)) ⊕ PLift (ℓ < 2 * h),
          core.tensor v (fun e => pos e.1)) = _
        rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
        have hdummy : (∏ v : PLift (ℓ < 2 * h), core.tensor (.inr v) (fun e => pos e.1)) = 1 :=
          Finset.prod_eq_one fun _ _ => rfl
        rw [hdummy, mul_one]
        congr 1
        · refine Finset.prod_congr rfl fun u _ => ?_
          dsimp only [core, kruskalLiftCore]
          congr 1; funext ⟨e₀, he₀⟩
          by_cases hbd0 : Rmm.core.boundary e₀
          · rw [Rmm.core.combinePos_of_boundary _ g (e := e₀) hbd0]
            by_cases hbdC : core.boundary (.inl e₀)
            · rw [show pos (.inl e₀) = bPos ⟨.inl e₀, hbdC⟩ from
                core.combinePos_of_boundary bPos _ (e := .inl e₀) hbdC]
              change ((Rmm.idxEquiv ⟨e₀, hbd0⟩).trans (Equiv.cast _)).symm
                (x (bEquiv ⟨.inl e₀, hbdC⟩)) = _
              rw [Equiv.symm_trans_apply]
              apply congrArg (Rmm.idxEquiv ⟨e₀, hbd0⟩).symm
              dsimp only [Equiv.cast_symm, Equiv.cast_apply, mkSpecPos]
              apply eq_of_heq
              refine HEq.trans (cast_heq _ _) (HEq.trans ?_ (cast_heq _ _).symm)
              have hspec := hbdC.choose_spec
              have hval_heq : ∀ (r : _) (hr : _),
                  HEq (x (toMode r hr)) (mkRoleVal y0 y1 yLast r) := by
                intro r hr
                rcases r with (⟨s, i⟩ | m) | ((⟨s, i⟩ | m) | p)
                · exact HEq.rfl
                · exact False.elim hr
                · have hs : h + s.1 < ℓ := hr
                  have hres : (if hs' : h + s.1 < ℓ then
                      (x (.inl ⟨⟨h + s.1, hs'⟩, .inl i⟩) : Fin c) else yLast i) =
                      (x (.inl ⟨⟨h + s.1, hs⟩, .inl i⟩) : Fin c) := hdite_pos hs
                  dsimp only [toMode, mkRoleVal]
                  exact heq_of_eq hres.symm
                · exact False.elim hr
                · exact HEq.rfl
              exact hval_heq _ hspec
            · rw [show pos (.inl e₀) = eInt (g, y0, y1, yL) ⟨.inl e₀, hbdC⟩ from
                core.combinePos_of_not_boundary bPos _ (e := .inl e₀) hbdC]
              dsimp only [eInt, Equiv.coe_fn_mk]
              exact hdite_pos hbd0
          · have hnbC : ¬ core.boundary (.inl e₀) := fun ⟨hbd, _⟩ => hbd0 hbd
            rw [Rmm.core.combinePos_of_not_boundary _ g (e := e₀) hbd0,
              show pos (.inl e₀) = eInt (g, y0, y1, yL) ⟨.inl e₀, hnbC⟩ from
                core.combinePos_of_not_boundary bPos _ (e := .inl e₀) hnbC]
            dsimp only [eInt, Equiv.coe_fn_mk]
            exact hdite_neg hbd0
        · have hid_val : ∀ p : Fin ℓ × KruskalInnerMode k tb,
              core.tensor (.inl (.inr p)) (fun e => pos e.1) =
              if (if p.1.1 < h then y0 p.2 else y1 p.2) =
                  (x (.inl ⟨p.1, .inr p.2⟩) : kruskalInnerIdx b c k tb p.2)
              then 1 else 0 := fun ⟨s, m⟩ => by
            have hpriv : (pos (.inr (s, m)) : kruskalInnerIdx b c k tb m) =
                (x (.inl ⟨s, .inr m⟩) : kruskalInnerIdx b c k tb m) := by
              rw [show pos (.inr (s, m)) = bPos ⟨.inr (s, m), True.intro⟩ from
                core.combinePos_of_boundary bPos _ (e := .inr (s, m)) True.intro]
              rfl
            have hshared_eq :
                kruskalSharedInnerIdxEquiv hc hb hk hRow Rmm s m
                  (pos (.inl (kruskalSharedInnerMode hc hb hk hRow Rmm s m).1)) =
                if s.1 < h then y0 m else y1 m := by
              by_cases hs : s.1 < h
              · have hnb0 : ¬ core.boundary (.inl (innerMode0 m).1) := fun ⟨hbd, hsp⟩ => by
                  have : eK (Rmm.boundaryEquiv ⟨(innerMode0 m).1, hbd⟩) = .inl (.inr m) := by
                    simp [innerMode0, kruskalInnerMode0, eK]
                  rw [this] at hsp; exact hsp
                have hsh : φIn0 m (pos (.inl (innerMode0 m).1)) = y0 m := by
                  rw [show pos (.inl (innerMode0 m).1) =
                      eInt (g, y0, y1, yL) ⟨.inl (innerMode0 m).1, hnb0⟩ from
                    core.combinePos_of_not_boundary bPos _ (e := .inl (innerMode0 m).1) hnb0]
                  exact congrFun (congrArg (fun p => p.2.1) (eInt.left_inv (g, y0, y1, yL))) m
                rw [ite_eq_left hs, ← hsh]
                exact kruskalSharedInnerIdxEquiv_of_lt hc hb hk hRow Rmm s m hs _ _
                  ((fun {u v : Rmm.core.BoundaryMode} (huv : u = v) =>
                    (by subst huv; exact HEq.rfl : HEq (pos (.inl u.1)) (pos (.inl v.1))))
                    (ite_eq_left hs))
              · have hnb1 : ¬ core.boundary (.inl (innerMode1 m).1) := fun ⟨hbd, hsp⟩ => by
                  have : eK (Rmm.boundaryEquiv ⟨(innerMode1 m).1, hbd⟩) = .inr (.inl (.inr m)) := by
                    simp [innerMode1, kruskalInnerMode1, eK]
                  rw [this] at hsp; exact hsp
                have hsh : φIn1 m (pos (.inl (innerMode1 m).1)) = y1 m := by
                  rw [show pos (.inl (innerMode1 m).1) =
                      eInt (g, y0, y1, yL) ⟨.inl (innerMode1 m).1, hnb1⟩ from
                    core.combinePos_of_not_boundary bPos _ (e := .inl (innerMode1 m).1) hnb1]
                  exact congrFun (congrArg (fun p => p.2.2.1) (eInt.left_inv (g, y0, y1, yL))) m
                rw [ite_eq_right hs, ← hsh]
                exact kruskalSharedInnerIdxEquiv_of_ge hc hb hk hRow Rmm s m hs _ _
                  ((fun {u v : Rmm.core.BoundaryMode} (huv : u = v) =>
                    (by subst huv; exact HEq.rfl : HEq (pos (.inl u.1)) (pos (.inl v.1))))
                    (ite_eq_right hs))
            change kruskalIdWeight hc hb hk hRow Rmm s m
              (pos (.inl (kruskalSharedInnerMode hc hb hk hRow Rmm s m).1)) (pos (.inr (s, m))) = _
            dsimp only [kruskalIdWeight]; rw [hshared_eq, hpriv]
            by_cases heq : (if s.1 < h then y0 m else y1 m) =
                (x (.inl ⟨s, .inr m⟩) : kruskalInnerIdx b c k tb m) <;> simp [heq]
          rw [Finset.prod_congr rfl fun p _ => hid_val p]
          by_cases hall : ∀ (s : Fin ℓ) (m : KruskalInnerMode k tb),
              (if s.1 < h then y0 m else y1 m) =
                (x (.inl ⟨s, .inr m⟩) : kruskalInnerIdx b c k tb m)
          · rw [ite_eq_left hall]
            exact Finset.prod_eq_one fun ⟨s, m⟩ _ => by rw [hall s m]; exact ite_eq_left rfl
          · rw [ite_eq_right hall]; push Not at hall; rcases hall with ⟨s, m, hne⟩
            exact Finset.prod_eq_zero (Finset.mem_univ (s, m)) (ite_eq_right hne)
      dsimp only [IntTuple]
      simp only [Fintype.sum_prod_type]
      have hcollapse :
          (∑ g : Position Rmm.core.InternalMode (fun e => Rmm.core.idx e.1),
            ∑ y0 : Position (KruskalInnerMode k tb) (kruskalInnerIdx b c k tb),
              ∑ y1 : Position (KruskalInnerMode k tb) (kruskalInnerIdx b c k tb),
                ∑ yL : PLift (ℓ < 2 * h) → Fin q → Fin c,
                  ∏ v : core.V, core.tensor v
                    (fun e => core.combinePos bPos (eInt (g, y0, y1, yL)) e.1)) =
          ∑ y0 : Position (KruskalInnerMode k tb) (kruskalInnerIdx b c k tb),
            ∑ y1 : Position (KruskalInnerMode k tb) (kruskalInnerIdx b c k tb),
              ∑ yL : PLift (ℓ < 2 * h) → Fin q → Fin c,
                (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk).hatTensor
                  (mkSpecPos y0 y1 (fun i => if hodd : ℓ < 2 * h then yL ⟨hodd⟩ i else ⟨0, hc⟩)) *
                (if (∀ (s : Fin ℓ) (m : KruskalInnerMode k tb),
                    (if s.1 < h then y0 m else y1 m) =
                      (x (.inl ⟨s, .inr m⟩) : kruskalInnerIdx b c k tb m))
                 then 1 else 0) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y0 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y1 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun yL _ => ?_
        rw [Finset.sum_congr rfl fun g _ => hterm g y0 y1 yL, ← Finset.sum_mul,
          ← Rmm.core.value_eq_sum_prod, Rmm.value_eq]
      rw [hcollapse]
      have hspec_hat : ∀ (y0 y1 : Position (KruskalInnerMode k tb) (kruskalInnerIdx b c k tb))
          (yLast : Fin q → Fin c),
          (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk).hatTensor
            (mkSpecPos y0 y1 yLast) =
          if (∀ s : Fin ℓ, ∀ i : Fin q,
                (x (.inl ⟨s, .inl i⟩) : Fin c) = (x (.inr (kruskalSlot ℓ s, i)) : Fin c)) ∧
             (ℓ < 2 * h → ∀ i : Fin q,
                yLast i = (x (.inr (.inr ⟨h - 1, by omega⟩, i)) : Fin c)) ∧
             y0 = y1
          then 1 else 0 := by
        intro y0 y1 yLast
        let jS : ∀ s : Fin 2, Position (matMulSpecInModes k ta tb ta s)
            (matMulSpecInIdx c b c c k ta tb ta s) :=
          fun s m => mkSpecPos y0 y1 yLast (.inl ⟨s, m⟩)
        let j'S : Position (matMulSpecOutModes k ta ta) (matMulSpecOutIdx c c c k ta ta) :=
          fun m => mkSpecPos y0 y1 yLast (.inr m)
        have hcomb : mkSpecPos y0 y1 yLast =
            (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk).combinePos jS j'S := by
          funext a; cases a with | inl _ => rfl | inr _ => rfl
        rw [hcomb, hatTensor_matMulSpecMap hc hb hc hc hk jS j'S]
        have hmkSpec : ∀ (a : (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk).AllModes)
            (r : ((Fin h × Fin q) ⊕ KruskalInnerMode k tb) ⊕
              (((Fin h × Fin q) ⊕ KruskalInnerMode k tb) ⊕ ((Fin h ⊕ Fin h) × Fin q))),
            eK a = r → HEq (mkSpecPos y0 y1 yLast a) (mkRoleVal y0 y1 yLast r) :=
          fun a r hr => (cast_heq _ _).trans (by rw [hr])
        have h0_eq : ∀ p : Fin h × Fin q,
            (match kruskalRowEquiv hRow p with
              | .inl t => (jS (0 : Fin 2) (.inl ((0 : Fin 2), t)) : Fin c) =
                  (j'S (.inl ((0 : Fin 2), t)) : Fin c)
              | .inr a => (jS (0 : Fin 2) (.inr (.inl a)) : Fin c) =
                  (j'S (.inr (.inl a)) : Fin c)) ↔
            (x (.inl ⟨⟨p.1.1, show p.1.1 < ℓ by have := p.1.2; dsimp only [h] at *; omega⟩,
                .inl p.2⟩) : Fin c) =
              (x (.inr (.inl p.1, p.2)) : Fin c) := by
          intro ⟨s, i⟩
          have hs_lt : s.1 < ℓ := by have := s.2; dsimp only [h] at *; omega
          cases hEq : kruskalRowEquiv hRow (s, i) with
          | inl t =>
            have hsym : (kruskalRowEquiv hRow).symm (.inl t) = (s, i) := by
              rw [← hEq, Equiv.symm_apply_apply]
            have h1 : (jS (0 : Fin 2) (.inl ((0 : Fin 2), t)) : Fin c) =
                (x (.inl ⟨⟨s.1, hs_lt⟩, .inl i⟩) : Fin c) :=
              eq_of_heq (hmkSpec (.inl ⟨(0 : Fin 2), .inl ((0 : Fin 2), t)⟩) (.inl (.inl (s, i)))
                (by change Sum.inl (Sum.inl ((kruskalRowEquiv hRow).symm (.inl t))) = _; rw [hsym]))
            have h2 : (j'S (.inl ((0 : Fin 2), t)) : Fin c) = (x (.inr (.inl s, i)) : Fin c) :=
              eq_of_heq (hmkSpec (.inr (.inl ((0 : Fin 2), t))) (.inr (.inr (.inl s, i))) (by
                simp only [eK, matMulSpecKruskalEquiv, Equiv.coe_fn_mk, matMulSpecModeToKruskal,
                  hsym]))
            dsimp only; rw [h1, h2]; exact Iff.rfl
          | inr a =>
            have hsym : (kruskalRowEquiv hRow).symm (.inr a) = (s, i) := by
              rw [← hEq, Equiv.symm_apply_apply]
            have h1 : (jS (0 : Fin 2) (.inr (.inl a)) : Fin c) =
                (x (.inl ⟨⟨s.1, hs_lt⟩, .inl i⟩) : Fin c) :=
              eq_of_heq (hmkSpec (.inl ⟨(0 : Fin 2), .inr (.inl a)⟩) (.inl (.inl (s, i)))
                (by change Sum.inl (Sum.inl ((kruskalRowEquiv hRow).symm (.inr a))) = _; rw [hsym]))
            have h2 : (j'S (.inr (.inl a)) : Fin c) = (x (.inr (.inl s, i)) : Fin c) :=
              eq_of_heq (hmkSpec (.inr (.inr (.inl a))) (.inr (.inr (.inl s, i))) (by
                simp only [eK, matMulSpecKruskalEquiv, Equiv.coe_fn_mk, matMulSpecModeToKruskal,
                  hsym]))
            dsimp only; rw [h1, h2]; exact Iff.rfl
        have h1_eq : ∀ p : Fin h × Fin q,
            (match kruskalRowEquiv hRow p with
              | .inl t => (jS (1 : Fin 2) (.inl ((1 : Fin 2), t)) : Fin c) =
                  (j'S (.inl ((1 : Fin 2), t)) : Fin c)
              | .inr a => (jS (1 : Fin 2) (.inr (.inr a)) : Fin c) =
                  (j'S (.inr (.inr a)) : Fin c)) ↔
            (if hs : h + p.1.1 < ℓ then (x (.inl ⟨⟨h + p.1.1, hs⟩, .inl p.2⟩) : Fin c)
             else yLast p.2) = (x (.inr (.inr p.1, p.2)) : Fin c) := by
          intro ⟨s, i⟩
          cases hEq : kruskalRowEquiv hRow (s, i) with
          | inl t =>
            have hsym : (kruskalRowEquiv hRow).symm (.inl t) = (s, i) := by
              rw [← hEq, Equiv.symm_apply_apply]
            have h1 : (jS (1 : Fin 2) (.inl ((1 : Fin 2), t)) : Fin c) =
                (if hs : h + s.1 < ℓ then (x (.inl ⟨⟨h + s.1, hs⟩, .inl i⟩) : Fin c)
                 else yLast i) :=
              eq_of_heq (hmkSpec (.inl ⟨(1 : Fin 2), .inl ((1 : Fin 2), t)⟩)
                (.inr (.inl (.inl (s, i)))) (by
                  change Sum.inr (Sum.inl (Sum.inl ((kruskalRowEquiv hRow).symm (.inl t)))) = _
                  rw [hsym]))
            have h2 : (j'S (.inl ((1 : Fin 2), t)) : Fin c) = (x (.inr (.inr s, i)) : Fin c) :=
              eq_of_heq (hmkSpec (.inr (.inl ((1 : Fin 2), t))) (.inr (.inr (.inr s, i))) (by
                simp only [eK, matMulSpecKruskalEquiv, Equiv.coe_fn_mk, matMulSpecModeToKruskal,
                  hsym]))
            dsimp only; rw [h1, h2]; exact Iff.rfl
          | inr a =>
            have hsym : (kruskalRowEquiv hRow).symm (.inr a) = (s, i) := by
              rw [← hEq, Equiv.symm_apply_apply]
            have h1 : (jS (1 : Fin 2) (.inr (.inr a)) : Fin c) =
                (if hs : h + s.1 < ℓ then (x (.inl ⟨⟨h + s.1, hs⟩, .inl i⟩) : Fin c)
                 else yLast i) :=
              eq_of_heq (hmkSpec (.inl ⟨(1 : Fin 2), .inr (.inr a)⟩)
                (.inr (.inl (.inl (s, i)))) (by
                  change Sum.inr (Sum.inl (Sum.inl ((kruskalRowEquiv hRow).symm (.inr a)))) = _
                  rw [hsym]))
            have h2 : (j'S (.inr (.inr a)) : Fin c) = (x (.inr (.inr s, i)) : Fin c) :=
              eq_of_heq (hmkSpec (.inr (.inr (.inr a))) (.inr (.inr (.inr s, i))) (by
                simp only [eK, matMulSpecKruskalEquiv, Equiv.coe_fn_mk, matMulSpecModeToKruskal,
                  hsym]))
            dsimp only; rw [h1, h2]; exact Iff.rfl
        have hin_eq : ∀ m : KruskalInnerMode k tb,
            (match m with
              | .inl t => (jS (0 : Fin 2) (.inl ((1 : Fin 2), t)) : Fin b) =
                  (jS (1 : Fin 2) (.inl ((0 : Fin 2), t)) : Fin b)
              | .inr a => (jS (0 : Fin 2) (.inr (.inr a)) : Fin c) =
                  (jS (1 : Fin 2) (.inr (.inl a)) : Fin c)) ↔ y0 m = y1 m := by
          intro m
          cases m with
          | inl t =>
            have h1 : (jS (0 : Fin 2) (.inl ((1 : Fin 2), t)) : Fin b) = y0 (.inl t) :=
              eq_of_heq (hmkSpec (.inl ⟨(0 : Fin 2), .inl ((1 : Fin 2), t)⟩)
                (.inl (.inr (.inl t))) rfl)
            have h2 : (jS (1 : Fin 2) (.inl ((0 : Fin 2), t)) : Fin b) = y1 (.inl t) :=
              eq_of_heq (hmkSpec (.inl ⟨(1 : Fin 2), .inl ((0 : Fin 2), t)⟩)
                (.inr (.inl (.inr (.inl t)))) rfl)
            dsimp only; rw [h1, h2]; exact Iff.rfl
          | inr a =>
            have h1 : (jS (0 : Fin 2) (.inr (.inr a)) : Fin c) = y0 (.inr a) :=
              eq_of_heq (hmkSpec (.inl ⟨(0 : Fin 2), .inr (.inr a)⟩) (.inl (.inr (.inr a))) rfl)
            have h2 : (jS (1 : Fin 2) (.inr (.inl a)) : Fin c) = y1 (.inr a) :=
              eq_of_heq (hmkSpec (.inl ⟨(1 : Fin 2), .inr (.inl a)⟩)
                (.inr (.inl (.inr (.inr a)))) rfl)
            dsimp only; rw [h1, h2]; exact Iff.rfl
        let slicePos (t : Fin k) :
            Position (matMulMap F c b c hc hb hc).AllModes (matMulMap F c b c hc hb hc).allIdx :=
          fun e => match e with
          | .inl ⟨⟨0, _⟩, idx⟩ => jS (0 : Fin 2) (.inl (idx, ⟨t⟩))
          | .inl ⟨⟨1, _⟩, idx⟩ => jS (1 : Fin 2) (.inl (idx, ⟨t⟩))
          | .inl ⟨⟨sv + 2, hlt⟩, _⟩ => absurd (show sv + 2 < 2 from hlt) (by omega)
          | .inr idx => j'S (.inl (idx, ⟨t⟩))
        have hkron_eq :
            ∀ (jCore : ∀ s : Fin ((matMulMap F c b c hc hb hc).kronPow k hk).arity,
                Position (((matMulMap F c b c hc hb hc).kronPow k hk).inModes s)
                  (((matMulMap F c b c hc hb hc).kronPow k hk).inIdx s)),
              (∀ e, jCore (0 : Fin 2) e = jS (0 : Fin 2) (.inl e)) →
              (∀ e, jCore (1 : Fin 2) e = jS (1 : Fin 2) (.inl e)) →
              ((matMulMap F c b c hc hb hc).kronPow k hk).hatTensor
                (((matMulMap F c b c hc hb hc).kronPow k hk).combinePos jCore
                  (fun e => j'S (.inl e))) =
              ∏ t : Fin k, (matMulMap F c b c hc hb hc).hatTensor (slicePos t) := by
          intro jCore h0 h1
          rw [SocketedMap.hatTensor_kronPow]
          refine Finset.prod_congr rfl fun t _ => congrArg _ (funext fun e => ?_)
          cases e with
          | inl p =>
            rcases p with ⟨⟨sv, hlt⟩, idx⟩
            cases sv with | zero => exact h0 _ | succ sv' =>
              cases sv' with
              | zero => exact h1 _
              | succ sv'' => exact absurd (show sv'' + 2 < 2 from hlt) (by omega)
          | inr _ => exact SocketedMap.combinePos_inr _ _ _ _
        have hfactor_t : ∀ t : Fin k,
            (matMulMap F c b c hc hb hc).hatTensor (slicePos t) =
            if (jS (0 : Fin 2) (.inl ((0 : Fin 2), ⟨t⟩)) : Fin c) =
                  (j'S (.inl ((0 : Fin 2), ⟨t⟩)) : Fin c) ∧
               (jS (0 : Fin 2) (.inl ((1 : Fin 2), ⟨t⟩)) : Fin b) =
                  (jS (1 : Fin 2) (.inl ((0 : Fin 2), ⟨t⟩)) : Fin b) ∧
               (jS (1 : Fin 2) (.inl ((1 : Fin 2), ⟨t⟩)) : Fin c) =
                  (j'S (.inl ((1 : Fin 2), ⟨t⟩)) : Fin c)
            then 1 else 0 := fun t => by
          let jt : ∀ s : Fin 2, Position (Fin 2) (matMulInIdx c b c s) := fun s idx =>
            match s with
            | ⟨0, _⟩ => jS (0 : Fin 2) (.inl (idx, ⟨t⟩))
            | ⟨1, _⟩ => jS (1 : Fin 2) (.inl (idx, ⟨t⟩))
            | ⟨sv + 2, hlt⟩ => absurd (show sv + 2 < 2 from hlt) (by omega)
          let jt' : Position (Fin 2) (matMulOutIdx c c) := fun idx => j'S (.inl (idx, ⟨t⟩))
          have hpos : slicePos t = (matMulMap F c b c hc hb hc).combinePos jt jt' := by
            funext e
            cases e with
            | inl p =>
              rcases p with ⟨⟨sv, hlt⟩, idx⟩
              cases sv with | zero => rfl | succ sv' =>
                cases sv' with
                | zero => rfl
                | succ sv'' => exact absurd (show sv'' + 2 < 2 from hlt) (by omega)
            | inr _ => rfl
          rw [hpos]; refine (hatTensor_matMulMap hc hb hc jt jt').trans ?_
          change (if (jS (0 : Fin 2) (.inl ((0 : Fin 2), ⟨t⟩)) : Fin c) =
                (j'S (.inl ((0 : Fin 2), ⟨t⟩)) : Fin c) ∧
              (jS (0 : Fin 2) (.inl ((1 : Fin 2), ⟨t⟩)) : Fin b) =
                (jS (1 : Fin 2) (.inl ((0 : Fin 2), ⟨t⟩)) : Fin b) ∧
              (jS (1 : Fin 2) (.inl ((1 : Fin 2), ⟨t⟩)) : Fin c) =
                (j'S (.inl ((1 : Fin 2), ⟨t⟩)) : Fin c) then (1 : F) else 0) = _
          by_cases hcond : (jS (0 : Fin 2) (.inl ((0 : Fin 2), ⟨t⟩)) : Fin c) =
                (j'S (.inl ((0 : Fin 2), ⟨t⟩)) : Fin c) ∧
              (jS (0 : Fin 2) (.inl ((1 : Fin 2), ⟨t⟩)) : Fin b) =
                (jS (1 : Fin 2) (.inl ((0 : Fin 2), ⟨t⟩)) : Fin b) ∧
              (jS (1 : Fin 2) (.inl ((1 : Fin 2), ⟨t⟩)) : Fin c) =
                (j'S (.inl ((1 : Fin 2), ⟨t⟩)) : Fin c)
          · exact (hite_pos hcond).trans (hite_pos hcond).symm
          · exact (hite_neg hcond).trans (hite_neg hcond).symm
        have h0_all_of : ∀ (hrows : ∀ s : Fin ℓ, ∀ i : Fin q,
            (x (.inl ⟨s, .inl i⟩) : Fin c) = (x (.inr (kruskalSlot ℓ s, i)) : Fin c))
            (p : Fin h × Fin q),
            (x (.inl ⟨⟨p.1.1, show p.1.1 < ℓ by have hp1 : p.1.1 < (ℓ + 1) / 2 := p.1.2; omega⟩,
              .inl p.2⟩) : Fin c) = (x (.inr (.inl p.1, p.2)) : Fin c) := fun hrows ⟨s, i⟩ => by
          have hs1 : s.1 < (ℓ + 1) / 2 := s.2
          have h1 := hrows ⟨s.1, by omega⟩ i
          have hslot : kruskalSlot ℓ ⟨s.1, by omega⟩ = .inl s := hdite_pos (α := Fin h ⊕ Fin h) s.2
          rwa [hslot] at h1
        by_cases hgoal :
            (∀ s : Fin ℓ, ∀ i : Fin q,
              (x (.inl ⟨s, .inl i⟩) : Fin c) = (x (.inr (kruskalSlot ℓ s, i)) : Fin c)) ∧
            (ℓ < 2 * h → ∀ i : Fin q,
              yLast i = (x (.inr (.inr ⟨h - 1, by omega⟩, i)) : Fin c)) ∧
            y0 = y1
        · rcases hgoal with ⟨hrows, hlast, hy01⟩
          have h0_all := h0_all_of hrows
          have h1_all : ∀ p : Fin h × Fin q,
              (if hs : h + p.1.1 < ℓ then (x (.inl ⟨⟨h + p.1.1, hs⟩, .inl p.2⟩) : Fin c)
               else yLast p.2) = (x (.inr (.inr p.1, p.2)) : Fin c) := fun ⟨s, i⟩ => by
            dsimp only
            by_cases hs : h + s.1 < ℓ
            · refine (hdite_pos (α := Fin c) hs).trans ?_
              have h1 := hrows ⟨h + s.1, hs⟩ i
              have hslot : kruskalSlot ℓ ⟨h + s.1, hs⟩ = .inr s :=
                (hdite_neg (α := Fin h ⊕ Fin h) (by omega : ¬ h + s.1 < h)).trans
                  (congrArg Sum.inr (Fin.ext (by dsimp; omega)))
              rwa [hslot] at h1
            · refine (hdite_neg (α := Fin c) hs).trans ?_
              have hodd : ℓ < 2 * h := by omega
              have hslast : s = ⟨h - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hslast]; exact hlast hodd i
          have ha_all : ∀ a : Fin ta,
              (jS (0 : Fin 2) (.inr (.inl a)) : Fin c) = (j'S (.inr (.inl a)) : Fin c) := fun a =>
            by simpa [Equiv.apply_symm_apply] using
              (h0_eq ((kruskalRowEquiv hRow).symm (.inr a))).mpr (h0_all _)
          have hb_all : ∀ b' : Fin tb, (jS (0 : Fin 2) (.inr (.inr b')) : Fin c) =
              (jS (1 : Fin 2) (.inr (.inl b')) : Fin c) :=
            fun b' => (hin_eq (.inr b')).mpr (congrFun hy01 (.inr b'))
          have hc_all : ∀ e' : Fin ta,
              (jS (1 : Fin 2) (.inr (.inr e')) : Fin c) =
                (j'S (.inr (.inr e')) : Fin c) := fun e' =>
            by simpa [Equiv.apply_symm_apply] using
              (h1_eq ((kruskalRowEquiv hRow).symm (.inr e'))).mpr (h1_all _)
          rw [ite_eq_left_iff.mpr (fun h => absurd ⟨ha_all, hb_all, hc_all⟩ h),
            ite_eq_left_iff.mpr (fun h => absurd ⟨hrows, hlast, hy01⟩ h)]
          refine (hkron_eq _ (fun _ => rfl) (fun _ => rfl)).trans ?_
          refine Finset.prod_eq_one fun t _ => ?_
          rw [hfactor_t t]
          have ht0 := (h0_eq ((kruskalRowEquiv hRow).symm (.inl ⟨t⟩))).mpr (h0_all _)
          have ht1 := (h1_eq ((kruskalRowEquiv hRow).symm (.inl ⟨t⟩))).mpr (h1_all _)
          have htm := (hin_eq (.inl ⟨t⟩)).mpr (congrFun hy01 (.inl ⟨t⟩))
          simp only [Equiv.apply_symm_apply] at ht0 ht1
          exact hite_pos ⟨ht0, htm, ht1⟩
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hgoal)]
          split_ifs with hsp
          · refine (hkron_eq _ (fun _ => rfl) (fun _ => rfl)).trans ?_
            rcases hsp with ⟨ha_all, hb_all, hc_all⟩
            by_contra hne0
            apply hgoal
            have hkt : ∀ t : Fin k,
                (jS (0 : Fin 2) (.inl ((0 : Fin 2), ⟨t⟩)) : Fin c) =
                  (j'S (.inl ((0 : Fin 2), ⟨t⟩)) : Fin c) ∧
                (jS (0 : Fin 2) (.inl ((1 : Fin 2), ⟨t⟩)) : Fin b) =
                  (jS (1 : Fin 2) (.inl ((0 : Fin 2), ⟨t⟩)) : Fin b) ∧
                (jS (1 : Fin 2) (.inl ((1 : Fin 2), ⟨t⟩)) : Fin c) =
                  (j'S (.inl ((1 : Fin 2), ⟨t⟩)) : Fin c) := fun t => by
              by_contra hnt
              exact hne0 (Finset.prod_eq_zero (Finset.mem_univ t) (by rw [hfactor_t t]; simp [hnt]))
            have h0_all : ∀ p : Fin h × Fin q,
                (x (.inl ⟨⟨p.1.1, show p.1.1 < ℓ by have hp1 : p.1.1 < (ℓ + 1) / 2 := p.1.2; omega⟩,
                  .inl p.2⟩) : Fin c) = (x (.inr (.inl p.1, p.2)) : Fin c) := fun p => by
              apply (h0_eq p).mp
              cases hEq : kruskalRowEquiv hRow p with
              | inl t => exact (hkt t.down).1
              | inr a => exact ha_all a
            have h1_all : ∀ p : Fin h × Fin q,
                (if hs : h + p.1.1 < ℓ then (x (.inl ⟨⟨h + p.1.1, hs⟩, .inl p.2⟩) : Fin c)
                 else yLast p.2) = (x (.inr (.inr p.1, p.2)) : Fin c) := fun p => by
              apply (h1_eq p).mp
              cases hEq : kruskalRowEquiv hRow p with
              | inl t => exact (hkt t.down).2.2
              | inr a => exact hc_all a
            refine ⟨fun s i => ?_, fun hodd i => ?_, funext fun m => ?_⟩
            · by_cases hs : s.1 < h
              · exact (h0_all (⟨s.1, hs⟩, i)).trans
                  (congrArg (fun slot => (x (.inr (slot, i)) : Fin c)) (kruskalSlot_of_lt hs).symm)
              · have h1 := h1_all (⟨s.1 - h, by omega⟩, i)
                dsimp only at h1
                have hadd : h + (s.1 - h) < ℓ := by omega
                have h1' := (hdite_pos (α := Fin c) hadd).symm.trans h1
                have hseq : (⟨h + (s.1 - h), hadd⟩ : Fin ℓ) = s := Fin.ext (by dsimp; omega)
                exact ((congrArg (fun u : Fin ℓ => (x (.inl ⟨u, .inl i⟩) : Fin c))
                  hseq).symm.trans h1').trans
                  (congrArg (fun slot => (x (.inr (slot, i)) : Fin c))
                    (kruskalSlot_of_ge hs).symm)
            · exact (hdite_neg (α := Fin c) (by omega : ¬ h + (h - 1) < ℓ)).symm.trans
                (h1_all (⟨h - 1, by omega⟩, i))
            · cases m with
              | inl t => exact (hin_eq (.inl t)).mp (hkt t.down).2.1
              | inr b' => exact (hin_eq (.inr b')).mp (hb_all b')
          · rfl
      let y0Star : Position (KruskalInnerMode k tb) (kruskalInnerIdx b c k tb) :=
        fun m => x (.inl ⟨⟨0, hℓ⟩, .inr m⟩)
      let yLStar : PLift (ℓ < 2 * h) → Fin q → Fin c :=
        fun _ i => x (.inr (.inr ⟨h - 1, by omega⟩, i))
      have hfinal :
          (∑ y0 : Position (KruskalInnerMode k tb) (kruskalInnerIdx b c k tb),
            ∑ y1 : Position (KruskalInnerMode k tb) (kruskalInnerIdx b c k tb),
              ∑ yL : PLift (ℓ < 2 * h) → Fin q → Fin c,
                (matMulSpecMap F c b c c k ta tb ta hc hb hc hc hk).hatTensor
                  (mkSpecPos y0 y1 (fun i => if hodd : ℓ < 2 * h then yL ⟨hodd⟩ i else ⟨0, hc⟩)) *
                (if (∀ (s : Fin ℓ) (m : KruskalInnerMode k tb),
                    (if s.1 < h then y0 m else y1 m) =
                      (x (.inl ⟨s, .inr m⟩) : kruskalInnerIdx b c k tb m))
                 then 1 else 0)) =
          if (∀ s : Fin ℓ, ∀ i : Fin q,
                (x (.inl ⟨s, .inl i⟩) : Fin c) = (x (.inr (kruskalSlot ℓ s, i)) : Fin c)) ∧
             (∀ s : Fin ℓ, ∀ m : KruskalInnerMode k tb,
                (x (.inl ⟨s, .inr m⟩) : kruskalInnerIdx b c k tb m) =
                  (x (.inl ⟨⟨0, hℓ⟩, .inr m⟩) : kruskalInnerIdx b c k tb m))
          then 1 else 0 := by
        rw [Finset.sum_eq_single y0Star]
        · rw [Finset.sum_eq_single y0Star]
          · rw [Finset.sum_eq_single yLStar]
            · rw [hspec_hat]
              have hlast_ok : ℓ < 2 * h → ∀ i : Fin q,
                  (if hodd : ℓ < 2 * h then yLStar ⟨hodd⟩ i else ⟨0, hc⟩) =
                    (x (.inr (.inr ⟨h - 1, by omega⟩, i)) : Fin c) :=
                fun hodd i => dite_eq_left hodd
              have hsame : (∀ (s : Fin ℓ) (m : KruskalInnerMode k tb),
                  (if s.1 < h then y0Star m else y0Star m) =
                    (x (.inl ⟨s, .inr m⟩) : kruskalInnerIdx b c k tb m)) ↔
                  (∀ (s : Fin ℓ) (m : KruskalInnerMode k tb),
                    (x (.inl ⟨s, .inr m⟩) : kruskalInnerIdx b c k tb m) = y0Star m) := by
                simp only [ite_self]
                exact ⟨fun H s m => (H s m).symm, fun H s m => (H s m).symm⟩
              by_cases h1 : ∀ s : Fin ℓ, ∀ i : Fin q,
                  (x (.inl ⟨s, .inl i⟩) : Fin c) = (x (.inr (kruskalSlot ℓ s, i)) : Fin c)
              · by_cases h2 : ∀ (s : Fin ℓ) (m : KruskalInnerMode k tb),
                    (x (.inl ⟨s, .inr m⟩) : kruskalInnerIdx b c k tb m) = y0Star m
                · rw [hite_pos ⟨h1, hlast_ok, rfl⟩, hite_pos (hsame.mpr h2),
                    hite_pos ⟨h1, h2⟩, mul_one]
                · rw [hite_pos ⟨h1, hlast_ok, rfl⟩, hite_neg (mt hsame.mp h2),
                    hite_neg (fun h' => h2 h'.2), mul_zero]
              · rw [hite_neg (fun h' => h1 h'.1), zero_mul, hite_neg (fun h' => h1 h'.1)]
            · intro yL _ hne; rw [hspec_hat]
              rw [hite_neg (fun h' => hne (funext fun ⟨hodd⟩ => funext fun i => by
                have hi := h'.2.1 hodd i; rwa [hdite_pos hodd] at hi)), zero_mul]
            · exact fun h => False.elim (h (Finset.mem_univ _))
          · exact fun y1 _ hne => Finset.sum_eq_zero fun yL _ => by
              rw [hspec_hat, hite_neg (fun h' => hne h'.2.2.symm), zero_mul]
          · exact fun h => False.elim (h (Finset.mem_univ _))
        · exact fun y0 _ hne => Finset.sum_eq_zero fun y1 _ => Finset.sum_eq_zero fun yL _ => by
            rw [hite_neg (fun hall => hne (funext fun m => by
              have h0 := hall ⟨0, hℓ⟩ m
              have h0lt : (0 : ℕ) < h := by dsimp only [h]; omega
              rwa [ite_eq_left h0lt] at h0)), mul_zero]
        · exact fun h => False.elim (h (Finset.mem_univ _))
      rw [hfinal]
      let j : ∀ _ : Fin ℓ, Position (Fin q ⊕ KruskalInnerMode k tb) (kruskalLiftInIdx b c q k tb) :=
        fun s e => x (.inl ⟨s, e⟩)
      let j' : Position ((Fin h ⊕ Fin h) × Fin q) (fun _ => Fin c) := fun p => x (.inr p)
      have hx : x = A.combinePos j j' := funext fun e => by cases e <;> rfl
      have hhat := hatTensor_kruskalLiftMap (F := F) hℓ hc hb hq j j'
      rw [← hx] at hhat; rw [hhat]
      by_cases hcnd :
          (∀ s : Fin ℓ, ∀ i : Fin q,
            (x (.inl ⟨s, .inl i⟩) : Fin c) = (x (.inr (kruskalSlot ℓ s, i)) : Fin c)) ∧
          (∀ s : Fin ℓ, ∀ m : KruskalInnerMode k tb,
            (x (.inl ⟨s, .inr m⟩) : kruskalInnerIdx b c k tb m) =
              (x (.inl ⟨⟨0, hℓ⟩, .inr m⟩) : kruskalInnerIdx b c k tb m))
      · exact (hite_pos hcnd).trans (hite_pos hcnd).symm
      · exact (hite_neg hcnd).trans (hite_neg hcnd).symm }

end Papers.toc_v018a016
