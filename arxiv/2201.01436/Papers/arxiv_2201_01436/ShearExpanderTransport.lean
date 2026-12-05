module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Lueh Chang, "Deterministic metric
   $1$-median selection with very few queries", arXiv:2201.01436,
   https://arxiv.org/abs/2201.01436, DOI: https://doi.org/10.1016/j.tcs.2024.114720. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Expander.Power
public import CslibFrontier.Foundations.Combinatorics.Expander.ShearTranslation
public import Mathlib.Computability.Primrec.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computable Transport of Lazy Shear-Translation Expander Powers

Explicit `Fin (m * m)` and `Fin (16 ^ t)` transport and primitive-recursive arithmetic encoding of
the `t`-th graph power of `(Cslib.RotationMap.shearTranslation m).lazy`, together with quantitative
spectral expansion, degree, and threshold bounds for Theorem 6 of
Ching-Lueh Chang, *Deterministic metric $1$-median selection with very few queries*
(`arXiv:2201.01436`).

## Main definitions

* `Papers.arxiv_2201_01436.shearPowRotNat`, `Papers.arxiv_2201_01436.shearPowNeighborNat`:
  primitive-recursive natural-number rotation and neighbor maps on `[0, m^2) × [0, 16^t)`.
* `Papers.arxiv_2201_01436.shearExpander`, `Papers.arxiv_2201_01436.finShearExpander`:
  explicit `16 ^ t`-regular expander rotation maps on `ZMod m × ZMod m` and `Fin (m * m)`.
* `Papers.arxiv_2201_01436.expanderPower`, `Papers.arxiv_2201_01436.expanderCutoff`:
  walk length `t(ε)` and small-input cutoff `N_ε` for Theorem 6.

## Main results

* `Papers.arxiv_2201_01436.primrec_shearPowRotNat`: primitive recursiveness of `shearPowRotNat`.
* `Papers.arxiv_2201_01436.spectralExpansion_transportRotationMap`: invariance of spectral
  expansion under vertex and label equivalences.
* `Papers.arxiv_2201_01436.spectralExpansion_finShearExpander_le`: uniform spectral expansion,
  growth rate, degree, and cutoff bounds for `finShearExpander m (expanderPower ε)`.
-/

public section

namespace Papers.arxiv_2201_01436

open Finset
open scoped BigOperators

/-- Single step `(x, y) ↦ (x', y')` on `Fin m × Fin m` encoding the 16 darts (`a ∈ Fin 16`) of
`(Cslib.RotationMap.shearTranslation m).lazy` together with its paired return label `a' ∈ Fin 16`.
-/
def shearStepNat (m v a : ℕ) : ℕ × ℕ :=
  let x := v / m
  let y := v % m
  match a with
  | 0 => (((x + y) % m) * m + y, 1)
  | 1 => (((x + m - y) % m) * m + y, 0)
  | 2 => (x * m + ((y + x) % m), 3)
  | 3 => (x * m + ((y + m - x) % m), 2)
  | 4 => (((x + 1) % m) * m + y, 5)
  | 5 => (((x + m - 1) % m) * m + y, 4)
  | 6 => (x * m + ((y + 1) % m), 7)
  | 7 => (x * m + ((y + m - 1) % m), 6)
  | k => (x * m + y, k)

/-- Explicit bijection `Fin 16 ≃ (Fin 4 × Bool) ⊕ (Fin 4 × Bool)` matching `shearStepNat`. -/
def fin16EquivLazyLabel : Fin 16 ≃ (Fin 4 × Bool) ⊕ (Fin 4 × Bool) where
  toFun a :=
    if h : a.val < 8 then
      .inl (⟨a.val / 2, by omega⟩, a.val % 2 == 1)
    else
      .inr (⟨(a.val - 8) / 2, by omega⟩, (a.val - 8) % 2 == 1)
  invFun
    | .inl (k, b) => ⟨2 * k.val + if b then 1 else 0, by have := k.isLt; cases b <;> simp <;> omega⟩
    | .inr (k, b) =>
      ⟨8 + 2 * k.val + if b then 1 else 0, by have := k.isLt; cases b <;> simp <;> omega⟩
  left_inv a := by
    rcases a with ⟨v, hv⟩
    interval_cases v <;> decide +revert
  right_inv s := by
    rcases s with ⟨⟨k, hk⟩, _ | _⟩ | ⟨⟨k, hk⟩, _ | _⟩ <;> interval_cases k <;> decide +revert

/-- Explicit bijection `Fin (m * m) ≃ ZMod m × ZMod m` via `(v / m, v % m)` for `m ≥ 1`. -/
def finSqEquivZMod (m : ℕ) [NeZero m] : Fin (m * m) ≃ ZMod m × ZMod m where
  toFun v := (((v.val / m : ℕ) : ZMod m), ((v.val % m : ℕ) : ZMod m))
  invFun p := ⟨p.1.val * m + p.2.val, by
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have h1 : p.1.val + 1 ≤ m := ZMod.val_lt p.1
    have h2 : p.2.val < m := ZMod.val_lt p.2
    calc p.1.val * m + p.2.val < p.1.val * m + m := by omega
      _ = (p.1.val + 1) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m h1⟩
  left_inv v := by
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hx : v.val / m < m := (Nat.div_lt_iff_lt_mul hm).mpr v.isLt
    have hy : v.val % m < m := Nat.mod_lt v.val hm
    ext
    simp only [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy]
    have := Nat.div_add_mod v.val m
    nlinarith
  right_inv p := by
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have h2 : p.2.val < m := ZMod.val_lt p.2
    have hdiv : (p.1.val * m + p.2.val) / m = p.1.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt h2, zero_add]
    have hmod : (p.1.val * m + p.2.val) % m = p.2.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
    ext <;> simp [hdiv, hmod]

private lemma zmod_add_val {m x y : ℕ} [NeZero m] (hx : x < m) (hy : y < m) :
    (((x : ZMod m) + (y : ZMod m)).val) = (x + y) % m := by
  rw [ZMod.val_add, ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy]

private lemma zmod_sub_val {m x y : ℕ} (hy : y < m) :
    (((x : ZMod m) - (y : ZMod m)).val) = (x + m - y) % m := by
  have heq : (x : ZMod m) - (y : ZMod m) = ((x + m - y : ℕ) : ZMod m) := by
    have : y ≤ x + m := by omega
    rw [Nat.cast_sub this, Nat.cast_add, ZMod.natCast_self, add_zero]
  rw [heq, ZMod.val_natCast]

private lemma finSqEquivZMod_apply {m : ℕ} [NeZero m] (v : Fin (m * m)) :
    finSqEquivZMod m v = (((v.val / m : ℕ) : ZMod m), ((v.val % m : ℕ) : ZMod m)) := rfl

private lemma finSqEquivZMod_symm_val {m : ℕ} [NeZero m] (p : ZMod m × ZMod m) :
    ((finSqEquivZMod m).symm p).val = p.1.val * m + p.2.val := rfl

private lemma shearStepNat_eq_rot {m : ℕ} [NeZero m] (v : Fin (m * m)) (a : Fin 16) :
    let r := (Cslib.RotationMap.shearTranslation m).lazy.rot
      (finSqEquivZMod m v, fin16EquivLazyLabel a)
    shearStepNat m v.val a.val =
      (((finSqEquivZMod m).symm r.1).val, (fin16EquivLazyLabel.symm r.2).val) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hx : v.val / m < m := (Nat.div_lt_iff_lt_mul hm).mpr v.isLt
  have hy : v.val % m < m := Nat.mod_lt v.val hm
  have h1 : ((1 : ZMod m)).val = 1 % m := by rw [← Nat.cast_one, ZMod.val_natCast]
  have hsub1 : ∀ z < m, ((z : ZMod m) - (1 : ZMod m)).val = (z + m - 1) % m := fun z _ ↦ by
    have heq : (z : ZMod m) - (1 : ZMod m) = ((z + m - 1 : ℕ) : ZMod m) := by
      have : 1 ≤ z + m := by omega
      rw [Nat.cast_sub this, Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_one]
    rw [heq, ZMod.val_natCast]
  have hadd1 : ∀ z : ℕ, ((z : ZMod m) + (1 : ZMod m)).val = (z + 1) % m := fun z ↦ by
    rw [← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast]
  have hself : v.val / m * m + v.val % m = v.val := by
    have := Nat.div_add_mod v.val m; nlinarith
  rcases a with ⟨av, hav⟩
  have hst0 : ∀ k : Fin 4,
      ((Cslib.RotationMap.shearTranslation m).lazy.rot (finSqEquivZMod m v, .inl (k, false))) =
        (Cslib.RotationMap.shearTranslationMove m k (finSqEquivZMod m v), .inl (k, true)) :=
    fun _ ↦ rfl
  have hst1 : ∀ k : Fin 4,
      ((Cslib.RotationMap.shearTranslation m).lazy.rot (finSqEquivZMod m v, .inl (k, true))) =
        ((Cslib.RotationMap.shearTranslationMove m k).symm (finSqEquivZMod m v), .inl (k, false)) :=
    fun _ ↦ rfl
  have hlz : ∀ (k : Fin 4) (b : Bool),
      ((Cslib.RotationMap.shearTranslation m).lazy.rot (finSqEquivZMod m v, .inr (k, b))) =
        (finSqEquivZMod m v, .inr (k, b)) := fun _ _ ↦ rfl
  have hy_add : ((v.val / m : ZMod m) + (v.val : ZMod m)).val = (v.val / m + v.val % m) % m := by
    rw [← ZMod.natCast_mod v.val m, ← Nat.cast_add, ZMod.val_natCast]
  have hy_diff : ((v.val / m : ZMod m) - (v.val : ZMod m)).val =
      (v.val / m + m - v.val % m) % m := by
    rw [← ZMod.natCast_mod v.val m, zmod_sub_val hy]
  have hx_add : ((v.val : ZMod m) + (v.val / m : ZMod m)).val = (v.val % m + v.val / m) % m := by
    rw [← ZMod.natCast_mod v.val m, ← Nat.cast_add, ZMod.val_natCast]
  have hx_diff : ((v.val : ZMod m) - (v.val / m : ZMod m)).val =
      (v.val % m + m - v.val / m) % m := by
    rw [← ZMod.natCast_mod v.val m, zmod_sub_val hx]
  have hy_sub : ((v.val : ZMod m) - 1).val = (v.val % m + m - 1) % m := by
    rw [← ZMod.natCast_mod v.val m]; exact hsub1 _ hy
  interval_cases av
  · dsimp only; rw [show fin16EquivLazyLabel ⟨0, hav⟩ = .inl (0, false) by decide +revert, hst0,
      finSqEquivZMod_apply]
    simp [shearStepNat, Cslib.RotationMap.shearTranslationMove, Cslib.shearFst,
      finSqEquivZMod_symm_val, fin16EquivLazyLabel, hy_add]
  · dsimp only; rw [show fin16EquivLazyLabel ⟨1, hav⟩ = .inl (0, true) by decide +revert, hst1,
      finSqEquivZMod_apply]
    simp [shearStepNat, Cslib.RotationMap.shearTranslationMove, Cslib.shearFst,
      finSqEquivZMod_symm_val, fin16EquivLazyLabel, hy_diff]
  · dsimp only; rw [show fin16EquivLazyLabel ⟨2, hav⟩ = .inl (1, false) by decide +revert, hst0,
      finSqEquivZMod_apply]
    simp [shearStepNat, Cslib.RotationMap.shearTranslationMove, Cslib.shearSnd,
      finSqEquivZMod_symm_val, ZMod.val_natCast_of_lt hx, fin16EquivLazyLabel, hx_add]
  · dsimp only; rw [show fin16EquivLazyLabel ⟨3, hav⟩ = .inl (1, true) by decide +revert, hst1,
      finSqEquivZMod_apply]
    simp [shearStepNat, Cslib.RotationMap.shearTranslationMove, Cslib.shearSnd,
      finSqEquivZMod_symm_val, ZMod.val_natCast_of_lt hx, fin16EquivLazyLabel, hx_diff]
  · dsimp only; rw [show fin16EquivLazyLabel ⟨4, hav⟩ = .inl (2, false) by decide +revert, hst0,
      finSqEquivZMod_apply]
    simp [shearStepNat, Cslib.RotationMap.shearTranslationMove, finSqEquivZMod_symm_val,
      hadd1, fin16EquivLazyLabel]
  · dsimp only; rw [show fin16EquivLazyLabel ⟨5, hav⟩ = .inl (2, true) by decide +revert, hst1,
      finSqEquivZMod_apply]
    simp [shearStepNat, Cslib.RotationMap.shearTranslationMove, finSqEquivZMod_symm_val,
      ← sub_eq_add_neg, hsub1 _ hx, fin16EquivLazyLabel]
  · dsimp only; rw [show fin16EquivLazyLabel ⟨6, hav⟩ = .inl (3, false) by decide +revert, hst0,
      finSqEquivZMod_apply]
    simp [shearStepNat, Cslib.RotationMap.shearTranslationMove, finSqEquivZMod_symm_val,
      hadd1, ZMod.val_natCast_of_lt hx, fin16EquivLazyLabel]
  · dsimp only; rw [show fin16EquivLazyLabel ⟨7, hav⟩ = .inl (3, true) by decide +revert, hst1,
      finSqEquivZMod_apply]
    simp [shearStepNat, Cslib.RotationMap.shearTranslationMove, finSqEquivZMod_symm_val,
      ← sub_eq_add_neg, hy_sub, ZMod.val_natCast_of_lt hx, fin16EquivLazyLabel]
  all_goals
    dsimp only
    simp [shearStepNat, fin16EquivLazyLabel, hlz, hself]

/-- Walk rotation function on natural-number encodings `(v, j) ∈ [0, m^2) × [0, 16^t)` matching
`((Cslib.RotationMap.shearTranslation m).lazy.pow t).rot`. -/
def shearPowRotNat (m : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, p => p
  | t + 1, (v, j) =>
    let q := shearStepNat m v (j % 16)
    let r := shearPowRotNat m t (q.1, j / 16)
    (r.1, r.2 + 16 ^ t * q.2)

/-- Neighbor vertex on `ℕ` for `shearPowRotNat`. -/
@[expose]
def shearPowNeighborNat (m t v j : ℕ) : ℕ :=
  (shearPowRotNat m t (v, j)).1

/-- `shearPowRotNat` is primitive recursive in `(m, (v, j))` for every fixed walk length `t : ℕ`. -/
theorem primrec_shearPowRotNat (t : ℕ) :
    Primrec fun p : ℕ × (ℕ × ℕ) ↦ shearPowRotNat p.1 t p.2 := by
  have hstep : Primrec fun q : ℕ × (ℕ × ℕ) ↦ shearStepNat q.1 q.2.1 q.2.2 := by
    open Primrec in
    have hm : Primrec fun q : ℕ × (ℕ × ℕ) ↦ q.1 := fst
    have hv : Primrec fun q : ℕ × (ℕ × ℕ) ↦ q.2.1 := fst.comp snd
    have ha : Primrec fun q : ℕ × (ℕ × ℕ) ↦ q.2.2 := snd.comp snd
    have hx := nat_div.comp hv hm
    have hy := nat_mod.comp hv hm
    let mkCase (target : ℕ) (f : ℕ × (ℕ × ℕ) → ℕ × ℕ) (hf : Primrec f)
        (els : ℕ × (ℕ × ℕ) → ℕ × ℕ) (he : Primrec els) :
        Primrec fun q ↦ if q.2.2 = target then f q else els q :=
      Primrec.ite (Primrec.eq.comp ha (const target)) hf he
    have hdef := (nat_add.comp (nat_mul.comp hx hm) hy).pair ha
    have h7 := (nat_add.comp (nat_mul.comp hx hm)
      (nat_mod.comp (nat_sub.comp (nat_add.comp hy hm) (const 1)) hm)).pair (const 6)
    have h6 := (nat_add.comp (nat_mul.comp hx hm)
      (nat_mod.comp (nat_add.comp hy (const 1)) hm)).pair (const 7)
    have h5 := (nat_add.comp (nat_mul.comp
      (nat_mod.comp (nat_sub.comp (nat_add.comp hx hm) (const 1)) hm) hm) hy).pair (const 4)
    have h4 := (nat_add.comp (nat_mul.comp
      (nat_mod.comp (nat_add.comp hx (const 1)) hm) hm) hy).pair (const 5)
    have h3 := (nat_add.comp (nat_mul.comp hx hm)
      (nat_mod.comp (nat_sub.comp (nat_add.comp hy hm) hx) hm)).pair (const 2)
    have h2 := (nat_add.comp (nat_mul.comp hx hm)
      (nat_mod.comp (nat_add.comp hy hx) hm)).pair (const 3)
    have h1 := (nat_add.comp (nat_mul.comp
      (nat_mod.comp (nat_sub.comp (nat_add.comp hx hm) hy) hm) hm) hy).pair (const 0)
    have h0 := (nat_add.comp (nat_mul.comp
      (nat_mod.comp (nat_add.comp hx hy) hm) hm) hy).pair (const 1)
    refine (mkCase 0 _ h0 _ (mkCase 1 _ h1 _ (mkCase 2 _ h2 _ (mkCase 3 _ h3 _
      (mkCase 4 _ h4 _ (mkCase 5 _ h5 _ (mkCase 6 _ h6 _ (mkCase 7 _ h7 _ hdef)))))))).of_eq ?_
    rintro ⟨m, v, a⟩
    rcases a with _ | _ | _ | _ | _ | _ | _ | _ | a <;> rfl
  induction t with
  | zero => exact Primrec.snd
  | succ t ih =>
    open Primrec in
    have hm : Primrec fun p : ℕ × (ℕ × ℕ) ↦ p.1 := fst
    have hv : Primrec fun p : ℕ × (ℕ × ℕ) ↦ p.2.1 := fst.comp snd
    have hj : Primrec fun p : ℕ × (ℕ × ℕ) ↦ p.2.2 := snd.comp snd
    have hq := hstep.comp (hm.pair (hv.pair (nat_mod.comp hj (const 16))))
    have hr := ih.comp (hm.pair ((fst.comp hq).pair (nat_div.comp hj (const 16))))
    exact (fst.comp hr).pair
      (nat_add.comp (snd.comp hr) (nat_mul.comp (const (16 ^ t)) (snd.comp hq)))

/-- Explicit base-16 bijection `Fin (16 ^ t) ≃ (Fin t → (Fin 4 × Bool) ⊕ (Fin 4 × Bool))`. -/
def finPow16EquivLabel : (t : ℕ) → Fin (16 ^ t) ≃ (Fin t → (Fin 4 × Bool) ⊕ (Fin 4 × Bool))
  | 0 =>
    { toFun := fun _ i ↦ Fin.elim0 i
      invFun := fun _ ↦ ⟨0, by decide⟩
      left_inv := fun ⟨v, hv⟩ ↦ Fin.ext (by omega)
      right_inv := fun f ↦ funext fun i ↦ Fin.elim0 i }
  | t + 1 =>
    { toFun := fun j ↦ Fin.cons
        (fin16EquivLazyLabel ⟨j.val % 16, by omega⟩)
        (finPow16EquivLabel t ⟨j.val / 16, by rw [Nat.pow_succ'] at j; omega⟩)
      invFun := fun f ↦
        ⟨(fin16EquivLazyLabel.symm (f 0)).val + 16 * ((finPow16EquivLabel t).symm (Fin.tail f)).val,
          by
            have h0 := (fin16EquivLazyLabel.symm (f 0)).isLt
            have ht := ((finPow16EquivLabel t).symm (Fin.tail f)).isLt
            rw [Nat.pow_succ']
            omega⟩
      left_inv := fun j ↦ by
        apply Fin.ext
        simp only [Fin.cons_zero, Equiv.symm_apply_apply, Fin.tail_cons]
        omega
      right_inv := fun f ↦ by
        have h0 := (fin16EquivLazyLabel.symm (f 0)).isLt
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
        · intro k
          have hdiv : ((fin16EquivLazyLabel.symm (f 0)).val +
              16 * ((finPow16EquivLabel t).symm (Fin.tail f)).val) / 16 =
              ((finPow16EquivLabel t).symm (Fin.tail f)).val := by
            rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h0, Nat.zero_add]
          simp [hdiv, Fin.tail] }

private lemma finPow16EquivLabel_symm_snoc (t : ℕ)
    (g : Fin t → (Fin 4 × Bool) ⊕ (Fin 4 × Bool)) (last : (Fin 4 × Bool) ⊕ (Fin 4 × Bool)) :
    ((finPow16EquivLabel (t + 1)).symm (Fin.snoc g last)).val =
      ((finPow16EquivLabel t).symm g).val + 16 ^ t * (fin16EquivLazyLabel.symm last).val := by
  induction t with
  | zero =>
    simp [finPow16EquivLabel, Fin.snoc]
  | succ t ih =>
    let α := (Fin 4 × Bool) ⊕ (Fin 4 × Bool)
    have htail : Fin.tail (@Fin.snoc (t + 1) (fun _ ↦ α) g last) =
        @Fin.snoc t (fun _ ↦ α) (Fin.tail g) last := by
      ext i
      rcases i with ⟨iv, hiv⟩
      by_cases hlt : iv < t
      · have h1 : iv + 1 < t + 1 := Nat.succ_lt_succ hlt
        simp [Fin.tail, Fin.snoc, hlt, h1]
      · have heq : iv = t := by omega
        subst heq
        simp [Fin.tail, Fin.snoc]
    have hzero : (@Fin.snoc (t + 1) (fun _ ↦ α) g last) 0 = g 0 := by
      simp [Fin.snoc]
    change (fin16EquivLazyLabel.symm ((@Fin.snoc (t + 1) (fun _ ↦ α) g last) 0)).val +
        16 * ((finPow16EquivLabel (t + 1)).symm
          (Fin.tail (@Fin.snoc (t + 1) (fun _ ↦ α) g last))).val =
      ((fin16EquivLazyLabel.symm (g 0)).val +
        16 * ((finPow16EquivLabel t).symm (Fin.tail g)).val) +
        16 ^ (t + 1) * (fin16EquivLazyLabel.symm last).val
    rw [hzero, htail, ih (Fin.tail g), Nat.pow_succ']
    ring

/-- Explicit `t`-th power of the lazy shear-translation expander on `ZMod m × ZMod m`. -/
def shearExpander (m t : ℕ) :
    Cslib.RotationMap (ZMod m × ZMod m) (Fin t → (Fin 4 × Bool) ⊕ (Fin 4 × Bool)) :=
  ((Cslib.RotationMap.shearTranslation m).lazy).pow t

private lemma shearPowRotNat_eq_rot {m : ℕ} [NeZero m] :
    ∀ (t : ℕ) (v : Fin (m * m)) (j : Fin (16 ^ t)),
      let r := (shearExpander m t).rot (finSqEquivZMod m v, finPow16EquivLabel t j)
      shearPowRotNat m t (v.val, j.val) =
        (((finSqEquivZMod m).symm r.1).val, ((finPow16EquivLabel t).symm r.2).val)
  | 0, v, j => by
    simp [shearPowRotNat, shearExpander]
  | t + 1, v, j => by
    let a : Fin 16 := ⟨j.val % 16, by omega⟩
    let j' : Fin (16 ^ t) := ⟨j.val / 16, by
      have hj : j.val < 16 * 16 ^ t := by simpa [Nat.pow_succ'] using j.isLt
      omega⟩
    have hq := shearStepNat_eq_rot v a
    set qz := (Cslib.RotationMap.shearTranslation m).lazy.rot
      (finSqEquivZMod m v, fin16EquivLazyLabel a) with hqz
    have hih := shearPowRotNat_eq_rot t ((finSqEquivZMod m).symm qz.1) j'
    rw [Equiv.apply_symm_apply] at hih
    have hcons : finPow16EquivLabel (t + 1) j =
        Fin.cons (fin16EquivLazyLabel a) (finPow16EquivLabel t j') := rfl
    simp only [shearPowRotNat, show (j.val % 16) = a.val from rfl, hq,
      show (j.val / 16) = j'.val from rfl, hih, shearExpander, Cslib.RotationMap.rot_pow_succ,
      hcons, Fin.cons_zero, Fin.tail_cons, finPow16EquivLabel_symm_snoc, ← hqz]

/-- Transport any rotation map along vertex and label equivalences. -/
def transportRotationMap {V₁ V₂ L₁ L₂ : Type*} (eV : V₁ ≃ V₂) (eL : L₁ ≃ L₂)
    (G : Cslib.RotationMap V₂ L₂) : Cslib.RotationMap V₁ L₁ where
  rot p :=
    let r := G.rot (eV p.1, eL p.2)
    (eV.symm r.1, eL.symm r.2)
  rot_involutive p := by simp

/-- Transporting a rotation map along equivalences preserves `spectralExpansion`. -/
theorem spectralExpansion_transportRotationMap {V₁ V₂ L₁ L₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype L₁] [Fintype L₂]
    (eV : V₁ ≃ V₂) (eL : L₁ ≃ L₂) (G : Cslib.RotationMap V₂ L₂) :
    (transportRotationMap eV eL G).spectralExpansion = G.spectralExpansion := by
  let H := transportRotationMap eV eL G
  have hwalk : ∀ (g : V₂ → ℝ) (v : V₁), H.walk (g ∘ eV) v = G.walk g (eV v) := fun g v ↦ by
    simp only [Cslib.RotationMap.walk_apply, H, transportRotationMap, Cslib.RotationMap.neighbor,
      Function.comp_apply, Equiv.apply_symm_apply]
    simp only [Finset.expect_univ, Fintype.card_congr eL]
    congr 1
    exact eL.sum_comp fun w ↦ g (G.rot (eV v, w)).1
  have hexp : ∀ (g : V₂ → ℝ), (𝔼 v : V₁, g (eV v)) = 𝔼 u : V₂, g u := fun g ↦ by
    simp only [Finset.expect_univ, Fintype.card_congr eV]
    congr 1
    exact eV.sum_comp g
  refine le_antisymm ?_ ?_
  · refine Cslib.RotationMap.spectralExpansion_le G.spectralExpansion_nonneg fun f hf ↦ ?_
    let g : V₂ → ℝ := f ∘ eV.symm
    have hfg : f = g ∘ eV := funext fun v ↦ by simp [g]
    have hg0 : 𝔼 u : V₂, g u = 0 := by
      rw [← hexp g]
      simpa [g] using hf
    have hG := G.expect_walk_sq_le_spectralExpansion_sq_mul hg0
    rw [hfg]
    have hlhs : (𝔼 v : V₁, H.walk (g ∘ eV) v ^ 2) = 𝔼 u : V₂, G.walk g u ^ 2 := by
      simp_rw [hwalk]
      exact hexp fun u ↦ G.walk g u ^ 2
    have hrhs : (𝔼 v : V₁, (g ∘ eV) v ^ 2) = 𝔼 u : V₂, g u ^ 2 := hexp fun u ↦ g u ^ 2
    rw [hlhs, hrhs]
    exact hG
  · refine Cslib.RotationMap.spectralExpansion_le H.spectralExpansion_nonneg fun g hg ↦ ?_
    have hf0 : 𝔼 v : V₁, (g ∘ eV) v = 0 := (hexp g).trans hg
    have hH := H.expect_walk_sq_le_spectralExpansion_sq_mul hf0
    have hlhs : (𝔼 v : V₁, H.walk (g ∘ eV) v ^ 2) = 𝔼 u : V₂, G.walk g u ^ 2 := by
      simp_rw [hwalk]
      exact hexp fun u ↦ G.walk g u ^ 2
    have hrhs : (𝔼 v : V₁, (g ∘ eV) v ^ 2) = 𝔼 u : V₂, g u ^ 2 := hexp fun u ↦ g u ^ 2
    rwa [hlhs, hrhs] at hH

/-- Explicit `16 ^ t`-regular expander rotation map on `Fin (m * m)` (`m ≥ 1`). -/
def finShearExpander (m t : ℕ) [NeZero m] : Cslib.RotationMap (Fin (m * m)) (Fin (16 ^ t)) :=
  transportRotationMap (finSqEquivZMod m) (finPow16EquivLabel t) (shearExpander m t)

/-- The rotation map of `finShearExpander m t` coincides in `.val` with `shearPowRotNat m t`. -/
theorem val_rot_finShearExpander (m t : ℕ) [NeZero m] (v : Fin (m * m)) (j : Fin (16 ^ t)) :
    let r := (finShearExpander m t).rot (v, j)
    (r.1.val, r.2.val) = shearPowRotNat m t (v.val, j.val) :=
  (shearPowRotNat_eq_rot t v j).symm

/-- The neighbor of `v` along `j` in `finShearExpander m t` has `.val = shearPowNeighborNat`. -/
theorem val_neighbor_finShearExpander (m t : ℕ) [NeZero m] (v : Fin (m * m)) (j : Fin (16 ^ t)) :
    ((finShearExpander m t).neighbor v j).val = shearPowNeighborNat m t v.val j.val :=
  congrArg Prod.fst (val_rot_finShearExpander m t v j)

/-- Walk length parameter `t(ε) = ⌈8192 * (log 32 + 1 / (2 ε))⌉₊ + 1` for Theorem 6. -/
noncomputable def expanderPower (ε : ℝ) : ℕ :=
  ⌈8192 * (Real.log 32 + 1 / (2 * ε))⌉₊ + 1

/-- Small-`n` exact-search cutoff `N_ε = max 16 (⌈exp(1 / ε)⌉₊ + 1)` for Theorem 6. -/
noncomputable def expanderCutoff (ε : ℝ) : ℕ :=
  max 16 (⌈Real.exp (1 / ε)⌉₊ + 1)

/-- `expanderCutoff ε` is always at least `16`. -/
theorem sixteen_le_expanderCutoff (ε : ℝ) : 16 ≤ expanderCutoff ε :=
  le_max_left _ _

/-- `expanderCutoff ε` is always at least `⌈exp (1 / ε)⌉₊ + 1`. -/
theorem ceil_exp_add_one_le_expanderCutoff (ε : ℝ) :
    ⌈Real.exp (1 / ε)⌉₊ + 1 ≤ expanderCutoff ε :=
  le_max_right _ _

/-- Quantitative spectral, degree, and cutoff bounds for `finShearExpander m (expanderPower ε)`. -/
theorem spectralExpansion_finShearExpander_le {ε : ℝ} (hε : 0 < ε) :
    let t := expanderPower ε
    let γ : ℝ := (1 - 1 / 8192 : ℝ) ^ t
    1 ≤ t ∧
      4 ∣ 16 ^ t ∧
      0 < γ ∧
      γ ≤ 1 / 32 ∧
      Real.exp (1 / ε) ≤ 1 / (16 * γ ^ 2) ∧
      (∀ (m : ℕ) [NeZero m], (finShearExpander m t).spectralExpansion ≤ γ) ∧
      ((16 ^ t : ℕ) : ℝ) * (4 * (t : ℝ) + 8) ≤ Real.exp (230000 + 29000 / ε) ∧
      (expanderCutoff ε : ℝ) ≤ Real.exp (230000 + 29000 / ε) := by
  set t := expanderPower ε
  set γ : ℝ := (1 - 1 / 8192 : ℝ) ^ t
  have ht1 : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
  have hdiv4 : 4 ∣ 16 ^ t := by
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [hs, Nat.pow_succ']
    exact ⟨4 * 16 ^ s, by ring⟩
  have hγ_pos : 0 < γ := pow_pos (by norm_num) t
  have ht_lb : 8192 * (Real.log 32 + 1 / (2 * ε)) ≤ (t : ℝ) := by
    dsimp only [t, expanderPower]
    push_cast
    linarith [Nat.le_ceil (8192 * (Real.log 32 + 1 / (2 * ε)))]
  have hγ_exp : γ ≤ (1 / 32) * Real.exp (-(1 / (2 * ε))) := by
    calc γ ≤ (Real.exp (-1 / 8192)) ^ t :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-1 / 8192)]) t
      _ = Real.exp (-(t : ℝ) / 8192) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(Real.log 32 + 1 / (2 * ε))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (1 / 32) * Real.exp (-(1 / (2 * ε))) := by
          rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 32),
            one_div, one_div]
  have hexp_neg_le : Real.exp (-(1 / (2 * ε))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [show 0 < 1 / (2 * ε) by positivity])
  have hγ_le : γ ≤ 1 / 32 := hγ_exp.trans (by linarith)
  have hR : Real.exp (1 / ε) ≤ 1 / (16 * γ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : γ ^ 2 ≤ ((1 / 32) * Real.exp (-(1 / (2 * ε)))) ^ 2 :=
      pow_le_pow_left₀ hγ_pos.le hγ_exp 2
    have hprod : Real.exp (1 / ε) * (Real.exp (-(1 / (2 * ε)))) ^ 2 = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      convert Real.exp_zero using 2
      field_simp
      ring
    calc Real.exp (1 / ε) * (16 * γ ^ 2)
        ≤ Real.exp (1 / ε) * (16 * ((1 / 32) * Real.exp (-(1 / (2 * ε)))) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = (16 / 1024) * (Real.exp (1 / ε) * (Real.exp (-(1 / (2 * ε)))) ^ 2) := by ring
      _ = 16 / 1024 := by rw [hprod, mul_one]
      _ ≤ 1 := by norm_num
  have hspec : ∀ (m : ℕ) [NeZero m], (finShearExpander m t).spectralExpansion ≤ γ := by
    intro m _
    rw [finShearExpander, spectralExpansion_transportRotationMap, shearExpander]
    exact (((Cslib.RotationMap.shearTranslation m).lazy).spectralExpansion_pow_le t).trans
      (pow_le_pow_left₀
        ((Cslib.RotationMap.shearTranslation m).lazy).spectralExpansion_nonneg
        (Cslib.RotationMap.spectralExpansion_lazy_shearTranslation_le m) t)
  have he_gt : (2.7 : ℝ) < Real.exp 1 := calc
    (2.7 : ℝ) < (1 + 1 / 100 : ℝ) ^ 100 := by norm_num
    _ ≤ Real.exp (1 / 100) ^ 100 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 100)]) 100
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog32 : Real.log 32 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h4 : (32 : ℝ) ≤ (2.7 : ℝ) ^ 4 := by norm_num
    have he4 : (2.7 : ℝ) ^ 4 ≤ Real.exp 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) he_gt.le 4
    exact h4.trans he4
  have h16_exp : (16 : ℝ) ≤ Real.exp 3 := by
    have h3 : (16 : ℝ) ≤ (2.7 : ℝ) ^ 3 := by norm_num
    have he3 : (2.7 : ℝ) ^ 3 ≤ Real.exp 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) he_gt.le 3
    exact h3.trans he3
  have ht_ub : (t : ℝ) ≤ 32770 + 4096 / ε := by
    have harg_nn : 0 ≤ 8192 * (Real.log 32 + 1 / (2 * ε)) := by
      have : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
      positivity
    have hceil : (⌈8192 * (Real.log 32 + 1 / (2 * ε))⌉₊ : ℝ) ≤
        8192 * (Real.log 32 + 1 / (2 * ε)) + 1 :=
      (Nat.ceil_lt_add_one harg_nn).le
    have hdiv : 8192 * (1 / (2 * ε)) = 4096 / ε := by ring
    dsimp only [t, expanderPower]
    push_cast
    linarith
  have hdeg_bd : ((16 ^ t : ℕ) : ℝ) * (4 * (t : ℝ) + 8) ≤ Real.exp (230000 + 29000 / ε) := by
    have h1 : ((16 ^ t : ℕ) : ℝ) ≤ Real.exp (3 * (t : ℝ)) := by
      push_cast
      calc (16 : ℝ) ^ t ≤ (Real.exp 3) ^ t := pow_le_pow_left₀ (by norm_num) h16_exp t
        _ = Real.exp (3 * (t : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : 4 * (t : ℝ) + 8 ≤ Real.exp (4 * (t : ℝ) + 8) :=
      (by linarith : 4 * (t : ℝ) + 8 ≤ (4 * (t : ℝ) + 8) + 1).trans
        (Real.add_one_le_exp (4 * (t : ℝ) + 8))
    calc ((16 ^ t : ℕ) : ℝ) * (4 * (t : ℝ) + 8)
        ≤ Real.exp (3 * (t : ℝ)) * Real.exp (4 * (t : ℝ) + 8) :=
          mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (7 * (t : ℝ) + 8) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (230000 + 29000 / ε) :=
          Real.exp_le_exp.mpr (by linarith [show 0 < 1 / ε by positivity,
            show 4096 / ε = 4096 * (1 / ε) by ring, show 29000 / ε = 29000 * (1 / ε) by ring])
  have hcut_bd : (expanderCutoff ε : ℝ) ≤ Real.exp (230000 + 29000 / ε) := by
    dsimp only [expanderCutoff]
    rw [Nat.cast_max]
    refine max_le ?_ ?_
    · calc (16 : ℝ) ≤ Real.exp 3 := h16_exp
        _ ≤ Real.exp (230000 + 29000 / ε) :=
            Real.exp_le_exp.mpr (by linarith [show 0 < 29000 / ε by positivity])
    · push_cast
      have hc : (⌈Real.exp (1 / ε)⌉₊ : ℝ) ≤ Real.exp (1 / ε) + 1 :=
        (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
      have h1 : (1 : ℝ) ≤ Real.exp (1 / ε) :=
        Real.one_le_exp (by positivity)
      calc (⌈Real.exp (1 / ε)⌉₊ : ℝ) + 1 ≤ 3 * Real.exp (1 / ε) := by linarith
        _ ≤ Real.exp 3 * Real.exp (1 / ε) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = Real.exp (3 + 1 / ε) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (230000 + 29000 / ε) :=
            Real.exp_le_exp.mpr (by linarith [show 0 < 1 / ε by positivity,
              show 29000 / ε = 29000 * (1 / ε) by ring])
  exact ⟨ht1, hdiv4, hγ_pos, hγ_le, hR, hspec, hdeg_bd, hcut_bd⟩

end Papers.arxiv_2201_01436
