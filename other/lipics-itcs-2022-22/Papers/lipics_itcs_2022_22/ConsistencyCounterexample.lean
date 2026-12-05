module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Euiwoong Lee, and Madhur
   Tulsiani, "Separating the NP-Hardness of the Grothendieck Problem from the Little-Grothendieck
   Problem", lipics-itcs-2022-22, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.22. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_itcs_2022_22.ConsistencySubspace
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample to Literal Lemma 2.8 under Linear Smoothness `J ≥ C · T / ξ`

This module constructs an explicit family of valid smooth Label Cover instances based on the
2-transitive affine group `AGL(1, 𝔽_p)` showing that the literal linear smoothness hypothesis
`J ≥ C · T / ξ` in Lemma 2.8 of Bhattiprolu–Lee–Tulsiani (ITCS 2022) does not suffice: for EVERY
constant `C > 1` and EVERY hidden constant `K > 0`, there exists a valid instance with `opt ≤ ξ`
and `J ≥ C · T / ξ` together with a `±1`-valued Boolean function `f` whose exact orthogonal
projection `w = P f̂` onto the consistency subspace has `‖w_v‖_{ℓ_∞} > ξ^(1/14)` and
`‖w_v‖_{ℓ_2} ≤ ξ^(-1/28)` at EVERY vertex `v`, strictly exceeding `K · ξ^(1/14) · n`.

The sharp repair under `J ≥ 2 · T⁴ / ξ` is proved in `ConsistencySubspace.lean` (and Theorem 2.7
produces `T = D(ξ)` independent of `J`, so the main hardness theorem, Theorem 3.4, holds
unconditionally).

## Main results

* `Papers.lipics_itcs_2022_22.lemma_2_8_literal_counterexample`: unconditional refutation of
  literal Lemma 2.8 under `J ≥ C · T / ξ` for arbitrary `C > 1` and `K > 0`.
-/

public section

namespace Papers.lipics_itcs_2022_22

open Finset Real Cslib.BitString
open scoped BigOperators

/-! ### Elementary `AGL(1, 𝔽_p)` Affine Permutations and 2-Transitivity -/

private def affEval (p : ℕ) (hp : p.Prime) (g : Fin (p - 1) × Fin p) (x : Fin p) : Fin p :=
  ⟨((g.1.val + 1) * x.val + g.2.val) % p, Nat.mod_lt _ hp.pos⟩

private lemma zmod_isUnit_of_ne_zero {p : ℕ} (hp : p.Prime) {z : ZMod p} (hz : z ≠ 0) :
    IsUnit z := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpos : 0 < z.val := Nat.pos_of_ne_zero fun h => hz (by
    rw [← ZMod.natCast_zmod_val z, h, Nat.cast_zero])
  have hlt : z.val < p := ZMod.val_lt z
  have hcop : Nat.Coprime z.val p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpos hlt)).symm
  have hunit : IsUnit ((z.val : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime z.val p).mpr hcop
  rwa [ZMod.natCast_zmod_val] at hunit

private lemma affEval_cast {p : ℕ} (hp : p.Prime) (g : Fin (p - 1) × Fin p) (x : Fin p) :
    ((affEval p hp g x).val : ZMod p) =
      ((g.1.val + 1 : ℕ) : ZMod p) * (x.val : ZMod p) + (g.2.val : ZMod p) := by
  simp only [affEval]
  rw [ZMod.natCast_mod]
  push_cast
  rfl

private lemma fin_eq_of_zmod_eq {p : ℕ} (hp : p.Prime) {x y : Fin p}
    (h : (x.val : ZMod p) = (y.val : ZMod p)) : x = y := by
  have : NeZero p := ⟨hp.ne_zero⟩
  apply Fin.ext
  have hx := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt x.2, ZMod.val_natCast_of_lt y.2] at hx

private lemma affEval_bijective {p : ℕ} (hp : p.Prime) (g : Fin (p - 1) × Fin p) :
    Function.Bijective (affEval p hp g) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro x₁ x₂ heq
  have hcast : ((affEval p hp g x₁).val : ZMod p) = ((affEval p hp g x₂).val : ZMod p) :=
    congrArg (fun z : Fin p => (z.val : ZMod p)) heq
  rw [affEval_cast, affEval_cast] at hcast
  have hmul : ((g.1.val + 1 : ℕ) : ZMod p) * ((x₁.val : ZMod p) - (x₂.val : ZMod p)) = 0 := by
    linear_combination hcast
  have ha_ne : ((g.1.val + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have hval := congrArg ZMod.val h0
    have hlt : g.1.val + 1 < p := by have := g.1.2; have := hp.two_le; omega
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
    omega
  obtain ⟨u, hu⟩ := zmod_isUnit_of_ne_zero hp ha_ne
  rw [← hu] at hmul
  have hsub : (x₁.val : ZMod p) - (x₂.val : ZMod p) = 0 := by
    have := congrArg (fun t => (↑u⁻¹ : ZMod p) * t) hmul
    simpa [← mul_assoc] using this
  exact fin_eq_of_zmod_eq hp (sub_eq_zero.mp hsub)

private lemma card_affEval_eq {p : ℕ} (hp : p.Prime) (x y : Fin p) :
    (Finset.univ.filter fun g : Fin (p - 1) × Fin p => affEval p hp g x = y).card = p - 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let f : Fin (p - 1) → Fin (p - 1) × Fin p := fun a =>
    let bz : ZMod p := (y.val : ZMod p) - ((a.val + 1 : ℕ) : ZMod p) * (x.val : ZMod p)
    (a, ⟨bz.val, ZMod.val_lt bz⟩)
  have hset : (Finset.univ.filter fun g : Fin (p - 1) × Fin p => affEval p hp g x = y) =
      Finset.univ.image f := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro heq
      refine ⟨a, ?_⟩
      ext
      · rfl
      · dsimp only [f]
        have hcast : ((affEval p hp (a, b) x).val : ZMod p) = (y.val : ZMod p) :=
          congrArg (fun z : Fin p => (z.val : ZMod p)) heq
        rw [affEval_cast] at hcast
        have hb : (b.val : ZMod p) =
            (y.val : ZMod p) - ((a.val + 1 : ℕ) : ZMod p) * (x.val : ZMod p) := by
          linear_combination hcast
        rw [← hb, ZMod.val_natCast_of_lt b.2]
    · rintro ⟨a', hfa'⟩
      have ha' : a' = a := congrArg Prod.fst hfa'
      subst ha'
      have hb' : b = (f a').2 := (congrArg Prod.snd hfa').symm
      rw [hb']
      apply fin_eq_of_zmod_eq hp
      rw [affEval_cast]
      dsimp only [f]
      rw [ZMod.natCast_zmod_val]
      ring
  rw [hset, Finset.card_image_of_injective Finset.univ (fun a₁ a₂ h => congrArg Prod.fst h),
    Finset.card_univ, Fintype.card_fin]

private lemma card_affEval_pair {p : ℕ} (hp : p.Prime) {x₁ x₂ y₁ y₂ : Fin p}
    (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    (Finset.univ.filter fun g : Fin (p - 1) × Fin p =>
      affEval p hp g x₁ = y₁ ∧ affEval p hp g x₂ = y₂).card = 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hdx_ne : (x₁.val : ZMod p) - (x₂.val : ZMod p) ≠ 0 :=
    fun h => hx (fin_eq_of_zmod_eq hp (sub_eq_zero.mp h))
  have hdy_ne : (y₁.val : ZMod p) - (y₂.val : ZMod p) ≠ 0 :=
    fun h => hy (fin_eq_of_zmod_eq hp (sub_eq_zero.mp h))
  obtain ⟨ux, hux⟩ := zmod_isUnit_of_ne_zero hp hdx_ne
  let az : ZMod p := ((y₁.val : ZMod p) - (y₂.val : ZMod p)) * (↑ux⁻¹ : ZMod p)
  have haz_ne : az ≠ 0 := by
    intro h0
    have h1 := congrArg (fun t => t * (↑ux : ZMod p)) h0
    simp only [az, mul_assoc, Units.inv_mul, mul_one, zero_mul] at h1
    exact hdy_ne h1
  have haz_pos : 0 < az.val := Nat.pos_of_ne_zero fun h => haz_ne (by
    rw [← ZMod.natCast_zmod_val az, h, Nat.cast_zero])
  have haz_lt : az.val < p := ZMod.val_lt az
  let a₀ : Fin (p - 1) := ⟨az.val - 1, by omega⟩
  have ha₀_cast : ((a₀.val + 1 : ℕ) : ZMod p) = az := by
    have : a₀.val + 1 = az.val := by dsimp only [a₀]; omega
    rw [this, ZMod.natCast_zmod_val]
  let bz : ZMod p := (y₁.val : ZMod p) - az * (x₁.val : ZMod p)
  let b₀ : Fin p := ⟨bz.val, ZMod.val_lt bz⟩
  have hset : (Finset.univ.filter fun g : Fin (p - 1) × Fin p =>
      affEval p hp g x₁ = y₁ ∧ affEval p hp g x₂ = y₂) = {(a₀, b₀)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      have hc1 : ((a.val + 1 : ℕ) : ZMod p) * (x₁.val : ZMod p) + (b.val : ZMod p) =
          (y₁.val : ZMod p) := by rw [← affEval_cast hp (a, b) x₁, h1]
      have hc2 : ((a.val + 1 : ℕ) : ZMod p) * (x₂.val : ZMod p) + (b.val : ZMod p) =
          (y₂.val : ZMod p) := by rw [← affEval_cast hp (a, b) x₂, h2]
      have hmul : ((a.val + 1 : ℕ) : ZMod p) * (↑ux : ZMod p) =
          (y₁.val : ZMod p) - (y₂.val : ZMod p) := by rw [hux]; linear_combination hc1 - hc2
      have ha_eq : ((a.val + 1 : ℕ) : ZMod p) = az := by
        have := congrArg (fun t => t * (↑ux⁻¹ : ZMod p)) hmul
        simpa [az, mul_assoc] using this
      have ha_fin : a = a₀ := by
        apply Fin.ext
        have hval := congrArg ZMod.val ha_eq
        have hlt : a.val + 1 < p := by have := a.2; have := hp.two_le; omega
        rw [ZMod.val_natCast_of_lt hlt] at hval
        dsimp only [a₀]; omega
      have hb_eq : (b.val : ZMod p) = bz := by dsimp only [bz]; rw [← ha_eq]; linear_combination hc1
      have hb_fin : b = b₀ := by
        apply Fin.ext
        have hval := congrArg ZMod.val hb_eq
        rwa [ZMod.val_natCast_of_lt b.2] at hval
      exact ⟨ha_fin, hb_fin⟩
    · rintro ⟨rfl, rfl⟩
      constructor
      · apply fin_eq_of_zmod_eq hp
        rw [affEval_cast, ha₀_cast]; dsimp only [b₀]; rw [ZMod.natCast_zmod_val]; dsimp only [bz]
        ring
      · apply fin_eq_of_zmod_eq hp
        rw [affEval_cast, ha₀_cast]; dsimp only [b₀]; rw [ZMod.natCast_zmod_val]
        have hax : az * ((x₁.val : ZMod p) - (x₂.val : ZMod p)) =
            (y₁.val : ZMod p) - (y₂.val : ZMod p) := by
          dsimp only [az]; rw [← hux, mul_assoc, Units.inv_mul, mul_one]
        dsimp only [bz]; linear_combination -hax
  rw [hset, Finset.card_singleton]

private lemma card_fin_lt_T {p T : ℕ} (hTp : T < p) :
    (Finset.univ.filter fun y : Fin p => y.val < T).card = T := by
  let f : Fin T → Fin p := fun k => ⟨k.val, k.2.trans hTp⟩
  have hs : (Finset.univ.filter fun y : Fin p => y.val < T) = Finset.univ.image f := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hlt => ⟨⟨y.val, hlt⟩, Fin.ext rfl⟩, by rintro ⟨k, rfl⟩; exact k.2⟩
  have hinj : Function.Injective f := fun k₁ k₂ h => Fin.ext (congrArg (Fin.val (n := p)) h)
  rw [hs, Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]

private lemma list_map_sum_le {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ)
    (hB : ∀ x ∈ l, f x ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    have ha := hB a (List.mem_cons_self ..)
    have has := ih fun x hx => hB x (List.mem_cons_of_mem _ hx)
    omega

private lemma list_map_ite_sum {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P] (k : ℕ) :
    (l.map fun x => if P x then k else 0).sum = l.countP (fun x => decide (P x)) * k := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    by_cases hP : P a <;> simp [hP, Nat.add_mul, add_comm]

/-! ### The `AGL(1, 𝔽_p)` Smooth Label Cover Construction on `Fin (p + 1)` -/

private def fin0 (p : ℕ) : Fin (p + 1) := ⟨0, Nat.zero_lt_succ p⟩

private def fin1 (p : ℕ) (hp : 0 < p) : Fin (p + 1) := ⟨1, Nat.succ_lt_succ hp⟩

private def swap01 (p : ℕ) (hp : 0 < p) (i : Fin (p + 1)) : Fin (p + 1) :=
  if i.val = 0 then fin1 p hp
  else if i.val = 1 then fin0 p
  else i

private lemma swap01_involutive (p : ℕ) (hp : 0 < p) : Function.Involutive (swap01 p hp) := by
  intro i; ext; unfold swap01 fin0 fin1
  split_ifs with h0 h1 <;> simp_all

private lemma swap01_bijective (p : ℕ) (hp : 0 < p) : Function.Bijective (swap01 p hp) :=
  (swap01_involutive p hp).bijective

private def psi (p T : ℕ) (hp : p.Prime) (hT : 1 ≤ T) (g : Fin (p - 1) × Fin p)
    (j : Fin (p + 1)) : Fin (p + 1) :=
  Fin.cases (fin0 p)
    (fun x : Fin p =>
      let y : Fin p := affEval p hp g x
      if _hlt : y.val < T then fin1 p hp.pos
      else ⟨2 + (y.val - T), by have := y.2; omega⟩)
    j

private lemma psi_zero (p T : ℕ) (hp : p.Prime) (hT : 1 ≤ T) (g : Fin (p - 1) × Fin p) :
    psi p T hp hT g (0 : Fin (p + 1)) = fin0 p := rfl

private lemma psi_succ (p T : ℕ) (hp : p.Prime) (hT : 1 ≤ T) (g : Fin (p - 1) × Fin p)
    (x : Fin p) :
    psi p T hp hT g x.succ =
      if _hlt : (affEval p hp g x).val < T then fin1 p hp.pos
      else ⟨2 + ((affEval p hp g x).val - T), by have := (affEval p hp g x).2; omega⟩ := rfl

private lemma psi_eq_zero_iff {p T : ℕ} (hp : p.Prime) (hT : 1 ≤ T)
    (g : Fin (p - 1) × Fin p) (j : Fin (p + 1)) :
    psi p T hp hT g j = fin0 p ↔ j = 0 := by
  refine Fin.cases ?_ (fun x => ?_) j
  · simp [psi_zero]
  · simp only [psi_succ, Fin.succ_ne_zero, iff_false]
    split_ifs <;> intro h <;> exact absurd (congrArg Fin.val h) (by simp [fin0, fin1])

private lemma psi_eq_one_iff {p T : ℕ} (hp : p.Prime) (hT : 1 ≤ T)
    (g : Fin (p - 1) × Fin p) (j : Fin (p + 1)) :
    psi p T hp hT g j = fin1 p hp.pos ↔
      ∃ x : Fin p, j = x.succ ∧ (affEval p hp g x).val < T := by
  refine Fin.cases ?_ (fun x => ?_) j
  · constructor
    · intro h; rw [psi_zero] at h; exact absurd (congrArg Fin.val h) (by simp [fin0, fin1])
    · rintro ⟨x, h, _⟩; exact absurd h.symm (Fin.succ_ne_zero x)
  · rw [psi_succ]
    constructor
    · intro h
      split_ifs at h with hlt
      · exact ⟨x, rfl, hlt⟩
      · exact absurd (congrArg Fin.val h) (by simp [fin1]; omega)
    · rintro ⟨x', hx', hlt⟩
      have ex : x = x' := Fin.succ_injective _ hx'
      subst ex
      simp only [hlt, ↓reduceDIte]

private lemma psi_eq_ge_two_iff {p T : ℕ} (hp : p.Prime) (hT : 1 ≤ T)
    (g : Fin (p - 1) × Fin p) (j : Fin (p + 1)) {i : Fin (p + 1)} (hi : 2 ≤ i.val) :
    psi p T hp hT g j = i ↔
      ∃ x : Fin p, j = x.succ ∧
        T ≤ (affEval p hp g x).val ∧ 2 + ((affEval p hp g x).val - T) = i.val := by
  refine Fin.cases ?_ (fun x => ?_) j
  · constructor
    · intro h; rw [psi_zero] at h; have := congrArg Fin.val h; simp [fin0] at this; omega
    · rintro ⟨x, h, _⟩; exact absurd h.symm (Fin.succ_ne_zero x)
  · rw [psi_succ]
    constructor
    · intro h
      split_ifs at h with hlt
      · have := congrArg Fin.val h; simp [fin1] at this; omega
      · exact ⟨x, rfl, not_lt.mp hlt, congrArg Fin.val h⟩
    · rintro ⟨x', hx', hge, heq⟩
      have ex : x = x' := Fin.succ_injective _ hx'
      subst ex
      have hnot : ¬ (affEval p hp g x).val < T := not_lt.mpr hge
      simp only [hnot, ↓reduceDIte]
      exact Fin.ext heq

private lemma psi_fiber_card_le {p T : ℕ} (hp : p.Prime) (hT : 1 ≤ T) (hTp : T < p)
    (g : Fin (p - 1) × Fin p) (i : Fin (p + 1)) :
    (Finset.univ.filter fun j : Fin (p + 1) => psi p T hp hT g j = i).card ≤ T := by
  have hbij := affEval_bijective hp g
  by_cases hi0 : i = fin0 p
  · rw [hi0]
    have hset : (Finset.univ.filter fun j : Fin (p + 1) => psi p T hp hT g j = fin0 p) = {0} := by
      ext j; simp [psi_eq_zero_iff]
    rw [hset, Finset.card_singleton]; exact hT
  · by_cases hi1 : i = fin1 p hp.pos
    · rw [hi1]
      have hset : (Finset.univ.filter fun j : Fin (p + 1) => psi p T hp hT g j = fin1 p hp.pos) =
          (Finset.univ.filter fun x : Fin p => (affEval p hp g x).val < T).image Fin.succ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, psi_eq_one_iff]
        exact ⟨fun ⟨x, hx, hlt⟩ => ⟨x, hlt, hx.symm⟩, fun ⟨x, hlt, hx⟩ => ⟨x, hx.symm, hlt⟩⟩
      rw [hset, Finset.card_image_of_injective _ (Fin.succ_injective p)]
      have hmap : (Finset.univ.filter fun x : Fin p => (affEval p hp g x).val < T).card =
          (Finset.univ.filter fun y : Fin p => y.val < T).card :=
        Finset.card_bij (fun x _ => affEval p hp g x) (fun x hx => by simpa using hx)
          (fun x₁ _ x₂ _ h => hbij.1 h) (fun y hy => by
            obtain ⟨x, rfl⟩ := hbij.2 y; exact ⟨x, by simpa using hy, rfl⟩)
      rw [hmap, card_fin_lt_T hTp]
    · have hi2 : 2 ≤ i.val := by
        have h0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        have h1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
        omega
      have hle1 : (Finset.univ.filter fun j : Fin (p + 1) => psi p T hp hT g j = i).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro j₁ hj₁ j₂ hj₂
        rw [Finset.mem_filter] at hj₁ hj₂
        obtain ⟨x₁, rfl, hge₁, heq₁⟩ := (psi_eq_ge_two_iff hp hT g j₁ hi2).mp hj₁.2
        obtain ⟨x₂, rfl, hge₂, heq₂⟩ := (psi_eq_ge_two_iff hp hT g j₂ hi2).mp hj₂.2
        have hy : affEval p hp g x₁ = affEval p hp g x₂ := Fin.ext (by omega)
        rw [hbij.1 hy]
      exact hle1.trans hT

private lemma psi_col_iff {p T : ℕ} (hp : p.Prime) (hT : 1 ≤ T) (g : Fin (p - 1) × Fin p)
    {j₁ j₂ : Fin (p + 1)} (hne : j₁ ≠ j₂) :
    psi p T hp hT g j₁ = psi p T hp hT g j₂ ↔
      ∃ x₁ x₂ : Fin p, j₁ = x₁.succ ∧ j₂ = x₂.succ ∧
        x₁ ≠ x₂ ∧ (affEval p hp g x₁).val < T ∧ (affEval p hp g x₂).val < T := by
  have hbij := affEval_bijective hp g
  revert hne
  refine Fin.cases (fun hne => ?_) (fun x₁ => Fin.cases (fun hne => ?_) (fun x₂ hne => ?_) j₂) j₁
  · constructor
    · intro heq; rw [psi_zero] at heq
      exact absurd ((psi_eq_zero_iff hp hT g j₂).mp heq.symm).symm hne
    · rintro ⟨x₁, _, h, _⟩; exact absurd h.symm (Fin.succ_ne_zero x₁)
  · constructor
    · intro heq; rw [psi_zero] at heq
      exact absurd ((psi_eq_zero_iff hp hT g x₁.succ).mp heq) hne
    · rintro ⟨_, x₂, _, h, _⟩; exact absurd h.symm (Fin.succ_ne_zero x₂)
  · have hxne : x₁ ≠ x₂ := fun h => hne (congrArg Fin.succ h)
    have hyne : affEval p hp g x₁ ≠ affEval p hp g x₂ := fun h => hxne (hbij.1 h)
    rw [psi_succ, psi_succ]
    constructor
    · intro heq
      split_ifs at heq with h1 h2 h2
      · exact ⟨x₁, x₂, rfl, rfl, hxne, h1, h2⟩
      · exact absurd (congrArg Fin.val heq) (by simp [fin1]; omega)
      · exact absurd (congrArg Fin.val heq) (by simp [fin1]; omega)
      · have hval := congrArg Fin.val heq
        dsimp only at hval
        exact absurd (Fin.ext (by omega)) hyne
    · rintro ⟨x₁', x₂', h1', h2', _, h1, h2⟩
      have e1 : x₁ = x₁' := Fin.succ_injective _ h1'
      have e2 : x₂ = x₂' := Fin.succ_injective _ h2'
      subst e1; subst e2
      simp [h1, h2]

private lemma card_psi_col_le {p T : ℕ} (hp : p.Prime) (hT : 1 ≤ T) (hTp : T < p)
    {j₁ j₂ : Fin (p + 1)} (hne : j₁ ≠ j₂) :
    (Finset.univ.filter fun g : Fin (p - 1) × Fin p =>
      psi p T hp hT g j₁ = psi p T hp hT g j₂).card ≤ T * (T - 1) := by
  revert hne
  refine Fin.cases (fun hne => ?_) (fun x₁ => Fin.cases (fun hne => ?_) (fun x₂ hne => ?_) j₂) j₁
  · have hemp : (Finset.univ.filter fun g : Fin (p - 1) × Fin p =>
        psi p T hp hT g 0 = psi p T hp hT g j₂) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro g _ hcol
      obtain ⟨x₁, _, h, _⟩ := (psi_col_iff hp hT g hne).mp hcol
      exact absurd h.symm (Fin.succ_ne_zero x₁)
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  · have hemp : (Finset.univ.filter fun g : Fin (p - 1) × Fin p =>
        psi p T hp hT g x₁.succ = psi p T hp hT g 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro g _ hcol
      obtain ⟨_, x₂, _, h, _⟩ := (psi_col_iff hp hT g hne).mp hcol
      exact absurd h.symm (Fin.succ_ne_zero x₂)
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  · have hxne : x₁ ≠ x₂ := fun h => hne (congrArg Fin.succ h)
    let S : Finset (Fin p) := Finset.univ.filter fun y : Fin p => y.val < T
    have hmap : ∀ g ∈ (Finset.univ.filter fun g : Fin (p - 1) × Fin p =>
        psi p T hp hT g x₁.succ = psi p T hp hT g x₂.succ),
        (affEval p hp g x₁, affEval p hp g x₂) ∈ S.offDiag := by
      intro g hg
      rw [Finset.mem_filter] at hg
      obtain ⟨x₁', x₂', h1', h2', _, h1, h2⟩ := (psi_col_iff hp hT g hne).mp hg.2
      have e1 : x₁' = x₁ := (Fin.succ_injective _ h1').symm
      have e2 : x₂' = x₂ := (Fin.succ_injective _ h2').symm
      subst e1; subst e2
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩,
        fun h => hxne ((affEval_bijective hp g).1 h)⟩
    have hinj : Set.InjOn (fun g : Fin (p - 1) × Fin p =>
        (affEval p hp g x₁, affEval p hp g x₂))
        (Finset.univ.filter fun g : Fin (p - 1) × Fin p =>
          psi p T hp hT g x₁.succ = psi p T hp hT g x₂.succ) := by
      intro g₁ hg₁ g₂ hg₂ hpair
      have hyne : affEval p hp g₁ x₁ ≠ affEval p hp g₁ x₂ :=
        (Finset.mem_offDiag.mp (hmap g₁ hg₁)).2.2
      have hcard := card_affEval_pair hp hxne hyne
      have hg₁_mem : g₁ ∈ Finset.univ.filter (fun g =>
          affEval p hp g x₁ = affEval p hp g₁ x₁ ∧ affEval p hp g x₂ = affEval p hp g₁ x₂) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩
      have hg₂_mem : g₂ ∈ Finset.univ.filter (fun g =>
          affEval p hp g x₁ = affEval p hp g₁ x₁ ∧ affEval p hp g x₂ = affEval p hp g₁ x₂) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj hpair).1.symm,
          (Prod.mk.inj hpair).2.symm⟩
      exact Finset.card_le_one.mp hcard.le g₁ hg₁_mem g₂ hg₂_mem
    have hle := Finset.card_le_card_of_injOn _ hmap hinj
    rw [Finset.offDiag_card, card_fin_lt_T hTp] at hle
    have hsub : T * T - T = T * (T - 1) := by
      cases T with
      | zero => simp
      | succ k => simp [Nat.mul_succ, Nat.succ_mul]
    exact hle.trans_eq hsub

/-! ### Explicit `SmoothLabelCover` Instance and Properties -/

private def affPairs (p : ℕ) : List (Fin (p - 1) × Fin p) :=
  (List.finRange (p - 1)).flatMap fun a => (List.finRange p).map fun b => (a, b)

private lemma mem_affPairs {p : ℕ} (g : Fin (p - 1) × Fin p) : g ∈ affPairs p := by
  simp only [affPairs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨g.1, g.2, Prod.eta g⟩

private lemma nodup_affPairs (p : ℕ) : (affPairs p).Nodup := by
  rw [affPairs, List.nodup_flatMap]
  refine ⟨fun a _ => (List.nodup_finRange p).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  exact (List.nodup_finRange (p - 1)).pairwise_of_forall_ne fun a₁ _ a₂ _ hne =>
    List.disjoint_left.mpr fun g hg₁ hg₂ => by
      simp only [List.mem_map] at hg₁ hg₂
      rcases hg₁ with ⟨_, _, rfl⟩; rcases hg₂ with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm

private lemma length_affPairs (p : ℕ) : (affPairs p).length = (p - 1) * p := by
  simp [affPairs, List.length_flatMap, List.map_const', List.sum_replicate]

private lemma countP_affPairs {p : ℕ} (P : Fin (p - 1) × Fin p → Bool) :
    (affPairs p).countP P =
      (Finset.univ.filter fun g : Fin (p - 1) × Fin p => P g = true).card := by
  have h1 : ((affPairs p).filter P).toFinset =
      Finset.univ.filter fun g : Fin (p - 1) × Fin p => P g = true := by
    ext g; simp [mem_affPairs]
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((nodup_affPairs p).filter P), h1]

private abbrev CexEdge (p : ℕ) :=
  Cslib.PCP.Encoded.Edge ((Fin (p + 1) → Fin (p + 1)) × (Fin (p + 1) → Fin (p + 1)))

private def pairEdges (n p T : ℕ) (hp : p.Prime) (hT : 1 ≤ T) (u v : Fin n) : List (CexEdge p) :=
  if u = v then
    List.replicate (((p - 1) * p) ^ 2) ⟨u.val, u.val, (id, id)⟩
  else
    (affPairs p).flatMap fun g₁ => (affPairs p).map fun g₂ =>
      ⟨u.val, v.val, (psi p T hp hT g₁, swap01 p hp.pos ∘ psi p T hp hT g₂)⟩

private def cexGraph (n p T : ℕ) (hp : p.Prime) (hT : 1 ≤ T) :
    SmoothLabelCover (p + 1) (p + 1) where
  vertices := n
  edges := (List.finRange n).flatMap fun u => (List.finRange n).flatMap fun v =>
    pairEdges n p T hp hT u v

private lemma length_pairEdges (n p T : ℕ) (hp : p.Prime) (hT : 1 ≤ T) (u v : Fin n) :
    (pairEdges n p T hp hT u v).length = ((p - 1) * p) ^ 2 := by
  unfold pairEdges
  split_ifs
  · simp
  · simp [List.length_flatMap, List.map_const', List.sum_replicate, length_affPairs, sq]

private lemma mem_pairEdges_endpoints {n p T : ℕ} {hp : p.Prime} {hT : 1 ≤ T} {u v : Fin n}
    {e : CexEdge p} (he : e ∈ pairEdges n p T hp hT u v) : e.src = u.val ∧ e.dst = v.val := by
  unfold pairEdges at he
  split_ifs at he with huv
  · subst huv; simp only [List.mem_replicate] at he; rw [he.2]; exact ⟨rfl, rfl⟩
  · simp only [List.mem_flatMap, List.mem_map] at he
    rcases he with ⟨_, _, _, _, rfl⟩; exact ⟨rfl, rfl⟩

private lemma countP_cexGraph_eq {n p T : ℕ} (hp : p.Prime) (hT : 1 ≤ T) (P : CexEdge p → Bool) :
    (cexGraph n p T hp hT).edges.countP P =
      ∑ u : Fin n, ∑ v : Fin n, (pairEdges n p T hp hT u v).countP P := by
  simp only [cexGraph, List.countP_flatMap, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun u _ => ?_
  dsimp only [Function.comp_def]
  rw [List.countP_flatMap, ← Fin.sum_univ_def]
  rfl

private lemma cexGraph_isValid {n p T : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hT : 2 ≤ T) (hTp : T < p) :
    (cexGraph n p T hp (by omega)).IsValid (n * ((p - 1) * p) ^ 2) T
      ((p * (p - 1) : ℝ) / ((T * (T - 1) : ℕ) : ℝ)) := by
  classical
  set hT1 : 1 ≤ T := by omega
  set g := cexGraph n p T hp hT1
  set M := ((p - 1) * p) ^ 2
  have hp2 : 2 ≤ p := hp.two_le
  have hpm1_pos : 0 < p - 1 := by omega
  have hM_pos : 0 < M := by positivity
  have hlen : g.edges.length = n * (n * M) := by
    have h := countP_cexGraph_eq (n := n) hp hT1 (fun _ => true)
    simp only [List.countP_true, length_pairEdges, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at h
    simpa [M, mul_assoc] using h
  -- 1. WellFormed
  have hwf : g.WellFormed := by
    refine ⟨by dsimp only [g, cexGraph]; omega, ?_, ?_⟩
    · rw [hlen]; positivity
    · intro e he
      simp only [g, cexGraph, List.mem_flatMap, List.mem_finRange, true_and] at he
      rcases he with ⟨u, v, huv⟩
      have ⟨hs, hd⟩ := mem_pairEdges_endpoints huv
      exact ⟨hs ▸ u.2, hd ▸ v.2⟩
  -- 2. IsSelfLoopTrivial
  have hloop : g.IsSelfLoopTrivial := by
    intro e he hsd
    simp only [g, cexGraph, List.mem_flatMap, List.mem_finRange, true_and] at he
    rcases he with ⟨u, v, huv⟩
    have ⟨hs, hd⟩ := mem_pairEdges_endpoints huv
    have huv_eq : u = v := Fin.ext (hs.symm.trans (hsd.trans hd))
    subst huv_eq
    simp only [pairEdges, ↓reduceIte, List.mem_replicate] at huv
    rw [huv.2]
  -- 3. IsRegular (n * M)
  have hreg : g.IsRegular (n * M) := by
    refine ⟨by positivity, fun u => ⟨?_, ?_⟩⟩
    · let u₀ : Fin n := u
      have hu_val : u.val = u₀.val := rfl
      rw [countP_cexGraph_eq]
      rw [Finset.sum_eq_single_of_mem u₀ (Finset.mem_univ u₀)]
      · have h1 : ∀ v : Fin n,
            (pairEdges n p T hp hT1 u₀ v).countP (fun e => decide (e.src = u.val)) = M := by
          intro v
          rw [hu_val,
            List.countP_eq_length.mpr fun e he => decide_eq_true (mem_pairEdges_endpoints he).1,
            length_pairEdges]
        simp [h1]
      · intro u' _ hne
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [List.countP_eq_zero]
        intro e he
        have hs := (mem_pairEdges_endpoints he).1
        have : u'.val ≠ u.val := fun h => hne (Fin.ext h)
        simp [hs, this]
    · let u₀ : Fin n := u
      have hu_val : u.val = u₀.val := rfl
      rw [countP_cexGraph_eq, Finset.sum_comm]
      rw [Finset.sum_eq_single_of_mem u₀ (Finset.mem_univ u₀)]
      · have h1 : ∀ u' : Fin n,
            (pairEdges n p T hp hT1 u' u₀).countP (fun e => decide (e.dst = u.val)) = M := by
          intro u'
          rw [hu_val,
            List.countP_eq_length.mpr fun e he => decide_eq_true (mem_pairEdges_endpoints he).2,
            length_pairEdges]
        simp [h1]
      · intro v' _ hne
        refine Finset.sum_eq_zero fun u' _ => ?_
        rw [List.countP_eq_zero]
        intro e he
        have hd := (mem_pairEdges_endpoints he).2
        have : v'.val ≠ u.val := fun h => hne (Fin.ext h)
        simp [hd, this]
  -- 4. IsConnected
  have hconn : g.IsConnected := by
    intro u v
    have hne : pairEdges n p T hp hT1 u v ≠ [] := by
      intro h; have := length_pairEdges n p T hp hT1 u v; rw [h] at this; simp at this; omega
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
    refine Relation.ReflTransGen.single ⟨e, ?_, Or.inl (mem_pairEdges_endpoints he)⟩
    simp only [g, cexGraph, List.mem_flatMap, List.mem_finRange, true_and]
    exact ⟨u, v, he⟩
  -- 5. IsDToOne T
  have hDto1 : g.IsDToOne T := by
    intro e he i
    simp only [g, cexGraph, List.mem_flatMap, List.mem_finRange, true_and] at he
    rcases he with ⟨u, v, huv⟩
    unfold pairEdges at huv
    split_ifs at huv with heq
    · simp only [List.mem_replicate] at huv
      rw [huv.2]
      have h1 : (Finset.univ.filter fun j : Fin (p + 1) => j = i).card = 1 := by
        rw [Finset.filter_eq']; simp
      exact ⟨by simpa [h1] using hT1, by simpa [h1] using hT1⟩
    · simp only [List.mem_flatMap, List.mem_map] at huv
      rcases huv with ⟨g₁, _, g₂, _, rfl⟩
      refine ⟨psi_fiber_card_le hp hT1 hTp g₁ i, ?_⟩
      have hinv := swap01_involutive p hp.pos
      have heq' : (Finset.univ.filter fun j : Fin (p + 1) =>
          (swap01 p hp.pos ∘ psi p T hp hT1 g₂) j = i) =
          Finset.univ.filter fun j : Fin (p + 1) =>
            psi p T hp hT1 g₂ j = swap01 p hp.pos i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
        exact ⟨fun h => by rw [← h, hinv], fun h => by rw [h, hinv]⟩
      rw [heq']
      exact psi_fiber_card_le hp hT1 hTp g₂ (swap01 p hp.pos i)
  -- 6. IsSmooth J
  have hTT_pos : 0 < T * (T - 1) := Nat.mul_pos (by omega) (by omega)
  have hJ_pos : (0 : ℝ) < (p * (p - 1) : ℝ) / ((T * (T - 1) : ℕ) : ℝ) := by
    have h1 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hnum : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
    have hden : (0 : ℝ) < ((T * (T - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr hTT_pos
    exact div_pos hnum hden
  have hsmooth : g.IsSmooth ((p * (p - 1) : ℝ) / ((T * (T - 1) : ℕ) : ℝ)) := by
    refine ⟨hJ_pos, fun u j₁ j₂ hne => ?_⟩
    let u₀ : Fin n := u
    have hdiv_eq : ((n * M : ℕ) : ℝ) / ((p * (p - 1) : ℝ) / ((T * (T - 1) : ℕ) : ℝ)) =
        (n : ℝ) * ((p - 1 : ℕ) : ℝ) * (p : ℝ) * ((T * (T - 1) : ℕ) : ℝ) := by
      have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hpm1 : (p : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        linarith
      have hT0 : ((T * (T - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hTT_pos.ne'
      rw [Nat.cast_mul, show (M : ℝ) = (((p - 1 : ℕ) : ℝ) * (p : ℝ)) ^ 2 by
        dsimp only [M]; push_cast; rfl, hp1]
      field_simp [hp0, hpm1, hT0]
    have hbound_nat (c : ℕ) (hc : c ≤ n * ((p - 1) * p) * (T * (T - 1))) :
        (c : ℝ) ≤ ((n * M : ℕ) : ℝ) / ((p * (p - 1) : ℝ) / ((T * (T - 1) : ℕ) : ℝ)) := by
      rw [hdiv_eq]
      have hcast : ((n * ((p - 1) * p) * (T * (T - 1)) : ℕ) : ℝ) =
          (n : ℝ) * ((p - 1 : ℕ) : ℝ) * (p : ℝ) * ((T * (T - 1) : ℕ) : ℝ) := by
        push_cast; ring
      rw [← hcast]
      exact_mod_cast hc
    constructor
    · have hu_val : u.val = u₀.val := rfl
      rw [(hreg.2 u).1, countP_cexGraph_eq]
      refine hbound_nat _ ?_
      rw [Finset.sum_eq_single_of_mem u₀ (Finset.mem_univ u₀)]
      · have hperV (v : Fin n) :
            (pairEdges n p T hp hT1 u₀ v).countP
              (fun e => decide (e.src = u.val ∧ e.constraint.1 j₁ = e.constraint.1 j₂)) ≤
              ((p - 1) * p) * (T * (T - 1)) := by
          rw [hu_val]
          unfold pairEdges
          split_ifs with huv
          · rw [List.countP_eq_zero.mpr]
            · exact Nat.zero_le _
            · intro e he; simp only [List.mem_replicate] at he; rw [he.2]; simp [hne]
          · simp only [List.countP_flatMap, List.countP_map, Function.comp_def, true_and]
            have hinner (g₁ : Fin (p - 1) × Fin p) :
                (affPairs p).countP (fun _ =>
                  decide (psi p T hp hT1 g₁ j₁ = psi p T hp hT1 g₁ j₂)) =
                if psi p T hp hT1 g₁ j₁ = psi p T hp hT1 g₁ j₂ then (p - 1) * p else 0 := by
              by_cases hc : psi p T hp hT1 g₁ j₁ = psi p T hp hT1 g₁ j₂
              · simp [hc, length_affPairs]
              · simp [hc]
            simp_rw [hinner]
            rw [list_map_ite_sum, countP_affPairs]
            have hfilt : (Finset.univ.filter fun g : Fin (p - 1) × Fin p =>
                decide (psi p T hp hT1 g j₁ = psi p T hp hT1 g j₂) = true) =
                Finset.univ.filter fun g => psi p T hp hT1 g j₁ = psi p T hp hT1 g j₂ := by
              ext g; simp
            rw [hfilt, mul_comm]
            exact Nat.mul_le_mul_left _ (card_psi_col_le hp hT1 hTp hne)
        calc ∑ v : Fin n, (pairEdges n p T hp hT1 u₀ v).countP
              (fun e => decide (e.src = u.val ∧ e.constraint.1 j₁ = e.constraint.1 j₂))
            ≤ ∑ _v : Fin n, ((p - 1) * p) * (T * (T - 1)) := Finset.sum_le_sum fun v _ => hperV v
          _ = n * ((p - 1) * p) * (T * (T - 1)) := by simp [mul_assoc]
      · intro u' _ hne'
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [List.countP_eq_zero]
        intro e he
        have hs := (mem_pairEdges_endpoints he).1
        have : u'.val ≠ u.val := fun h => hne' (Fin.ext h)
        simp [hs, this]
    · have hu_val : u.val = u₀.val := rfl
      rw [(hreg.2 u).2, countP_cexGraph_eq, Finset.sum_comm]
      refine hbound_nat _ ?_
      rw [Finset.sum_eq_single_of_mem u₀ (Finset.mem_univ u₀)]
      · have hperU (u' : Fin n) :
            (pairEdges n p T hp hT1 u' u₀).countP
              (fun e => decide (e.dst = u.val ∧ e.constraint.2 j₁ = e.constraint.2 j₂)) ≤
              ((p - 1) * p) * (T * (T - 1)) := by
          rw [hu_val]
          unfold pairEdges
          split_ifs with huv
          · rw [List.countP_eq_zero.mpr]
            · exact Nat.zero_le _
            · intro e he; simp only [List.mem_replicate] at he; rw [he.2]; simp [hne]
          · simp only [List.countP_flatMap, List.countP_map, Function.comp_def, true_and]
            have hswap_inj : ∀ g₂,
                (swap01 p hp.pos (psi p T hp hT1 g₂ j₁) = swap01 p hp.pos (psi p T hp hT1 g₂ j₂)) ↔
                (psi p T hp hT1 g₂ j₁ = psi p T hp hT1 g₂ j₂) :=
              fun g₂ => (swap01_bijective p hp.pos).1.eq_iff
            have hinner : (affPairs p).countP (fun g₂ =>
                  decide (swap01 p hp.pos (psi p T hp hT1 g₂ j₁) =
                    swap01 p hp.pos (psi p T hp hT1 g₂ j₂))) ≤ T * (T - 1) := by
              rw [countP_affPairs]
              have hfilt : (Finset.univ.filter fun g₂ : Fin (p - 1) × Fin p =>
                  decide (swap01 p hp.pos (psi p T hp hT1 g₂ j₁) =
                    swap01 p hp.pos (psi p T hp hT1 g₂ j₂)) = true) =
                  Finset.univ.filter fun g₂ => psi p T hp hT1 g₂ j₁ = psi p T hp hT1 g₂ j₂ := by
                ext g₂; simp [hswap_inj]
              rw [hfilt]; exact card_psi_col_le hp hT1 hTp hne
            have hsum_le := list_map_sum_le (affPairs p) _ (T * (T - 1)) (fun _ _ => hinner)
            rwa [length_affPairs] at hsum_le
        calc ∑ u' : Fin n, (pairEdges n p T hp hT1 u' u₀).countP
              (fun e => decide (e.dst = u.val ∧ e.constraint.2 j₁ = e.constraint.2 j₂))
            ≤ ∑ _u' : Fin n, ((p - 1) * p) * (T * (T - 1)) := Finset.sum_le_sum fun u' _ => hperU u'
          _ = n * ((p - 1) * p) * (T * (T - 1)) := by simp [mul_assoc]
      · intro v' _ hne'
        refine Finset.sum_eq_zero fun u' _ => ?_
        rw [List.countP_eq_zero]
        intro e he
        have hd := (mem_pairEdges_endpoints he).2
        have : v'.val ≠ u.val := fun h => hne' (Fin.ext h)
        simp [hd, this]
  -- 7. HasWeakExpansion
  have hexp : g.HasWeakExpansion := by
    intro S
    have hcount : g.edges.countP
        (fun e => decide (e.src ∈ S.image Fin.val ∧ e.dst ∈ S.image Fin.val)) =
        S.card * S.card * M := by
      rw [countP_cexGraph_eq]
      have hterm (u v : Fin n) :
          (pairEdges n p T hp hT1 u v).countP
            (fun e => decide (e.src ∈ S.image Fin.val ∧ e.dst ∈ S.image Fin.val)) =
          if u ∈ S ∧ v ∈ S then M else 0 := by
        by_cases h : u ∈ S ∧ v ∈ S
        · simp only [h, and_self, ↓reduceIte]
          rw [List.countP_eq_length.mpr, length_pairEdges]
          intro e he
          have ⟨hs, hd⟩ := mem_pairEdges_endpoints he
          rw [decide_eq_true_eq]
          exact ⟨hs ▸ Finset.mem_image_of_mem _ h.1, hd ▸ Finset.mem_image_of_mem _ h.2⟩
        · simp only [h, ↓reduceIte]
          rw [List.countP_eq_zero]
          intro e he
          have ⟨hs, hd⟩ := mem_pairEdges_endpoints he
          rw [decide_eq_true_eq]
          rintro ⟨huS, hvS⟩
          obtain ⟨u', hu', hu'v⟩ := Finset.mem_image.mp huS
          obtain ⟨v', hv', hv'v⟩ := Finset.mem_image.mp hvS
          have eu : u = u' := Fin.ext (hs.symm.trans hu'v.symm)
          have ev : v = v' := Fin.ext (hd.symm.trans hv'v.symm)
          exact h ⟨eu ▸ hu', ev ▸ hv'⟩
      simp_rw [hterm]
      have hsum_ite (k : ℕ) : (∑ u : Fin n, if u ∈ S then k else 0) = S.card * k := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 1; congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl
      have hsplit : ∑ u : Fin n, ∑ v : Fin n, (if u ∈ S ∧ v ∈ S then M else 0) =
          ∑ u : Fin n, (if u ∈ S then S.card * M else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : u ∈ S
        · simp only [hu, true_and, ↓reduceIte, hsum_ite M]
        · simp [hu]
      rw [hsplit, hsum_ite (S.card * M), mul_assoc]
    rw [hcount, hlen]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hnn : 0 ≤ ((S.card : ℝ) / (n : ℝ)) ^ 2 * ((n * (n * M) : ℕ) : ℝ) := by positivity
    have hEq : ((S.card * S.card * M : ℕ) : ℝ) =
        ((S.card : ℝ) / (n : ℝ)) ^ 2 * ((n * (n * M) : ℕ) : ℝ) := by
      push_cast; field_simp [hn0]
    have hgoal : ((S.card : ℝ) / (g.vertices : ℝ)) ^ 2 / 2 * ((n * (n * M) : ℕ) : ℝ) ≤
        ((S.card * S.card * M : ℕ) : ℝ) := by
      change ((S.card : ℝ) / (n : ℝ)) ^ 2 / 2 * ((n * (n * M) : ℕ) : ℝ) ≤ _
      rw [hEq]; linarith
    exact hgoal
  exact ⟨hwf, hloop, hreg, hconn, hDto1, hsmooth, hexp⟩

private lemma cexGraph_opt_le {n p T : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hT : 2 ≤ T) (hTp : T < p) :
    (cexGraph n p T hp (by omega)).opt ≤ 1 / (n : ℝ) + (T : ℝ) / (p : ℝ) := by
  set hT1 : 1 ≤ T := by omega
  set g := cexGraph n p T hp hT1
  set M := ((p - 1) * p) ^ 2
  have hpm1_pos : 0 < p - 1 := by have := hp.two_le; omega
  have hM_nat : 0 < M := Nat.pow_pos (Nat.mul_pos hpm1_pos hp.pos) (n := 2)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlen : g.edges.length = n * (n * M) := by
    have h := countP_cexGraph_eq (n := n) hp hT1 (fun _ => true)
    simp only [List.countP_true, length_pairEdges, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at h
    simpa [M, mul_assoc] using h
  refine SmoothLabelCover.opt_le_of_forall g fun ℓ => ?_
  rw [SmoothLabelCover.satFrac_eq]
  rw [countP_cexGraph_eq]
  have hpair_le (u v : Fin n) :
      ((pairEdges n p T hp hT1 u v).countP (fun e =>
        if h : e.src < g.vertices ∧ e.dst < g.vertices then
          decide (e.constraint.1 (ℓ ⟨e.src, h.1⟩) = e.constraint.2 (ℓ ⟨e.dst, h.2⟩))
        else false) : ℝ) ≤
      if u = v then (M : ℝ) else ((T : ℝ) / (p : ℝ)) * (M : ℝ) := by
    by_cases huv : u = v
    · simp only [huv, ↓reduceIte]
      exact_mod_cast (List.countP_le_length.trans_eq (length_pairEdges n p T hp hT1 v v))
    · simp only [huv, ↓reduceIte]
      have hnat_bound : (pairEdges n p T hp hT1 u v).countP (fun e =>
          if h : e.src < g.vertices ∧ e.dst < g.vertices then
            decide (e.constraint.1 (ℓ ⟨e.src, h.1⟩) = e.constraint.2 (ℓ ⟨e.dst, h.2⟩))
          else false) ≤ T * (p - 1) * ((p - 1) * p) := by
        simp only [pairEdges, huv, ↓reduceIte, List.countP_flatMap, List.countP_map,
          Function.comp_def, g, cexGraph, u.2, v.2, and_self, ↓reduceDIte]
        set j₁ := ℓ u
        set j₂ := ℓ v
        have hinner (g₁ : Fin (p - 1) × Fin p) :
            (affPairs p).countP (fun g₂ =>
              decide (psi p T hp hT1 g₁ j₁ = swap01 p hp.pos (psi p T hp hT1 g₂ j₂))) ≤
            if j₂ = 0 then (if psi p T hp hT1 g₁ j₁ = fin1 p hp.pos then (p - 1) * p else 0)
            else T * (p - 1) := by
          by_cases hj2 : j₂ = 0
          · simp only [hj2, ↓reduceIte, psi_zero]
            have hsw : swap01 p hp.pos (fin0 p) = fin1 p hp.pos := by ext; simp [swap01, fin0, fin1]
            rw [hsw]
            by_cases hc : psi p T hp hT1 g₁ j₁ = fin1 p hp.pos
            · simp [hc, length_affPairs]
            · simp [hc]
          · simp only [hj2, ↓reduceIte, countP_affPairs]
            obtain ⟨x₂, hx₂⟩ := Fin.exists_succ_eq.mpr hj2
            rw [← hx₂]
            set c := psi p T hp hT1 g₁ j₁
            by_cases hc0 : c = fin0 p
            · rw [hc0]
              have hsub : (Finset.univ.filter fun g₂ : Fin (p - 1) × Fin p =>
                  decide (fin0 p = swap01 p hp.pos (psi p T hp hT1 g₂ x₂.succ)) = true) ⊆
                  (Finset.univ.filter fun y : Fin p => y.val < T).biUnion fun y =>
                    Finset.univ.filter fun g₂ : Fin (p - 1) × Fin p => affEval p hp g₂ x₂ = y := by
                intro g₂ hg₂
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hg₂
                have hpsi1 : psi p T hp hT1 g₂ x₂.succ = fin1 p hp.pos := by
                  have := congrArg (swap01 p hp.pos) hg₂
                  rw [swap01_involutive p hp.pos] at this
                  rw [← this]; ext; simp [swap01, fin0, fin1]
                obtain ⟨x₂', hx₂', hlt⟩ := (psi_eq_one_iff hp hT1 g₂ x₂.succ).mp hpsi1
                have ex₂ : x₂' = x₂ := (Fin.succ_injective _ hx₂').symm
                subst ex₂
                exact Finset.mem_biUnion.mpr ⟨affEval p hp g₂ x₂',
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
              refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
              simp_rw [card_affEval_eq hp x₂]
              rw [Finset.sum_const, smul_eq_mul, card_fin_lt_T hTp]
            · by_cases hc1 : c = fin1 p hp.pos
              · rw [hc1]
                have hemp : (Finset.univ.filter fun g₂ : Fin (p - 1) × Fin p =>
                    decide (fin1 p hp.pos = swap01 p hp.pos (psi p T hp hT1 g₂ x₂.succ)) = true) =
                    ∅ := by
                  rw [Finset.filter_eq_empty_iff]
                  intro g₂ _ heq
                  have h1 := of_decide_eq_true heq
                  have hpsi0 : psi p T hp hT1 g₂ x₂.succ = fin0 p := by
                    have := congrArg (swap01 p hp.pos) h1
                    rw [swap01_involutive p hp.pos] at this
                    rw [← this]; ext; simp [swap01, fin0, fin1]
                  exact absurd ((psi_eq_zero_iff hp hT1 g₂ x₂.succ).mp hpsi0) (Fin.succ_ne_zero x₂)
                rw [hemp, Finset.card_empty]; exact Nat.zero_le _
              · have hc2 : 2 ≤ c.val := by
                  have h0 : c.val ≠ 0 := fun h => hc0 (Fin.ext h)
                  have h1 : c.val ≠ 1 := fun h => hc1 (Fin.ext h)
                  omega
                have hsw_c : swap01 p hp.pos c = c := by
                  have h0 : c.val ≠ 0 := fun h => hc0 (Fin.ext h)
                  have h1 : c.val ≠ 1 := fun h => hc1 (Fin.ext h)
                  ext; simp [swap01, h0, h1]
                by_cases hcp : c.val - 2 + T < p
                · let y : Fin p := ⟨c.val - 2 + T, hcp⟩
                  have hsub : (Finset.univ.filter fun g₂ : Fin (p - 1) × Fin p =>
                      decide (c = swap01 p hp.pos (psi p T hp hT1 g₂ x₂.succ)) = true) ⊆
                      Finset.univ.filter fun g₂ : Fin (p - 1) × Fin p =>
                        affEval p hp g₂ x₂ = y := by
                    intro g₂ hg₂
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                      decide_eq_true_eq] at hg₂ ⊢
                    have hpsi : psi p T hp hT1 g₂ x₂.succ = c := by
                      have := congrArg (swap01 p hp.pos) hg₂
                      rw [swap01_involutive p hp.pos, hsw_c] at this
                      exact this.symm
                    obtain ⟨x₂', hx₂', hge, heq⟩ :=
                      (psi_eq_ge_two_iff hp hT1 g₂ x₂.succ hc2).mp hpsi
                    have ex₂ : x₂' = x₂ := (Fin.succ_injective _ hx₂').symm
                    subst ex₂
                    exact Fin.ext (by dsimp only [y]; omega)
                  refine (Finset.card_le_card hsub).trans ?_
                  rw [card_affEval_eq hp x₂ y]
                  exact Nat.le_mul_of_pos_left _ (by omega)
                · have hemp : (Finset.univ.filter fun g₂ : Fin (p - 1) × Fin p =>
                      decide (c = swap01 p hp.pos (psi p T hp hT1 g₂ x₂.succ)) = true) = ∅ := by
                    rw [Finset.filter_eq_empty_iff]
                    intro g₂ _ heq
                    have hpsi : psi p T hp hT1 g₂ x₂.succ = c := by
                      have := congrArg (swap01 p hp.pos) (of_decide_eq_true heq)
                      rw [swap01_involutive p hp.pos, hsw_c] at this
                      exact this.symm
                    obtain ⟨x₂', _, hge, heq'⟩ := (psi_eq_ge_two_iff hp hT1 g₂ x₂.succ hc2).mp hpsi
                    have := (affEval p hp g₂ x₂').2; omega
                  rw [hemp, Finset.card_empty]; exact Nat.zero_le _
        by_cases hj2 : j₂ = 0
        · have hle_sum : ((affPairs p).map fun g₁ =>
              (affPairs p).countP (fun g₂ =>
                decide (psi p T hp hT1 g₁ j₁ = swap01 p hp.pos (psi p T hp hT1 g₂ j₂)))).sum ≤
              ((affPairs p).map fun g₁ =>
                if psi p T hp hT1 g₁ j₁ = fin1 p hp.pos then (p - 1) * p else 0).sum := by
            have hmono : ∀ (l : List (Fin (p - 1) × Fin p)) (f₁ f₂ : Fin (p - 1) × Fin p → ℕ),
                (∀ x ∈ l, f₁ x ≤ f₂ x) → (l.map f₁).sum ≤ (l.map f₂).sum := by
              intro l f₁ f₂ h; induction l with
              | nil => simp
              | cons a as ih =>
                simp only [List.map_cons, List.sum_cons]
                exact Nat.add_le_add (h a (List.mem_cons_self ..))
                  (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
            exact hmono _ _ _ fun g₁ _ => by simpa [hj2] using hinner g₁
          rw [list_map_ite_sum, countP_affPairs] at hle_sum
          refine hle_sum.trans (Nat.mul_le_mul_right _ ?_)
          by_cases hj1 : j₁ = 0
          · rw [hj1]
            have hemp : (Finset.univ.filter fun g₁ : Fin (p - 1) × Fin p =>
                decide (psi p T hp hT1 g₁ 0 = fin1 p hp.pos) = true) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro g₁ _ h; rw [psi_zero] at h
              exact absurd (congrArg Fin.val (of_decide_eq_true h)) (by simp [fin0, fin1])
            rw [hemp, Finset.card_empty]; exact Nat.zero_le _
          · obtain ⟨x₁, hx₁⟩ := Fin.exists_succ_eq.mpr hj1
            rw [← hx₁]
            have hsub : (Finset.univ.filter fun g₁ : Fin (p - 1) × Fin p =>
                decide (psi p T hp hT1 g₁ x₁.succ = fin1 p hp.pos) = true) ⊆
                (Finset.univ.filter fun y : Fin p => y.val < T).biUnion fun y =>
                  Finset.univ.filter fun g₁ : Fin (p - 1) × Fin p => affEval p hp g₁ x₁ = y := by
              intro g₁ hg₁
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hg₁
              obtain ⟨x₁', hx₁', hlt⟩ := (psi_eq_one_iff hp hT1 g₁ x₁.succ).mp hg₁
              have ex₁ : x₁' = x₁ := (Fin.succ_injective _ hx₁').symm
              subst ex₁
              exact Finset.mem_biUnion.mpr ⟨affEval p hp g₁ x₁',
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
            refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
            simp_rw [card_affEval_eq hp x₁]
            rw [Finset.sum_const, smul_eq_mul, card_fin_lt_T hTp]
        · have hsum_le := list_map_sum_le (affPairs p) _ (T * (p - 1)) fun g₁ _ => by
            simpa [hj2] using hinner g₁
          rw [length_affPairs, mul_comm] at hsum_le
          exact hsum_le
      have hcast : ((T * (p - 1) * ((p - 1) * p) : ℕ) : ℝ) = ((T : ℝ) / (p : ℝ)) * (M : ℝ) := by
        have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        dsimp only [M]; push_cast; field_simp [hp0]
      rw [← hcast]
      exact_mod_cast hnat_bound
  have hsum : (∑ u : Fin n, ∑ v : Fin n,
      ((pairEdges n p T hp hT1 u v).countP (fun e =>
        if h : e.src < g.vertices ∧ e.dst < g.vertices then
          decide (e.constraint.1 (ℓ ⟨e.src, h.1⟩) = e.constraint.2 (ℓ ⟨e.dst, h.2⟩))
        else false) : ℝ)) ≤
      (n : ℝ) * (M : ℝ) + (n : ℝ) * (n : ℝ) * (((T : ℝ) / (p : ℝ)) * (M : ℝ)) := by
    calc ∑ u : Fin n, ∑ v : Fin n, ((pairEdges n p T hp hT1 u v).countP _ : ℝ)
        ≤ ∑ u : Fin n, ∑ v : Fin n, (if u = v then (M : ℝ) else ((T : ℝ) / (p : ℝ)) * (M : ℝ)) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpair_le u v
      _ ≤ ∑ u : Fin n, ((M : ℝ) + ∑ _v : Fin n, ((T : ℝ) / (p : ℝ)) * (M : ℝ)) := by
          refine Finset.sum_le_sum fun u _ => ?_
          calc ∑ v : Fin n, (if u = v then (M : ℝ) else ((T : ℝ) / (p : ℝ)) * (M : ℝ))
              ≤ ∑ v : Fin n, ((if u = v then (M : ℝ) else 0) + ((T : ℝ) / (p : ℝ)) * (M : ℝ)) :=
                Finset.sum_le_sum fun v _ => by
                  have hnn : 0 ≤ ((T : ℝ) / (p : ℝ)) * (M : ℝ) := by positivity
                  split_ifs <;> linarith
            _ = (M : ℝ) + ∑ _v : Fin n, ((T : ℝ) / (p : ℝ)) * (M : ℝ) := by
                rw [Finset.sum_add_distrib, Finset.sum_ite_eq]; simp
      _ = (n : ℝ) * (M : ℝ) + (n : ℝ) * (n : ℝ) * (((T : ℝ) / (p : ℝ)) * (M : ℝ)) := by
          simp; ring
  rw [hlen, Nat.cast_sum]
  simp_rw [Nat.cast_sum]
  have hden_pos : (0 : ℝ) < ((n * (n * M) : ℕ) : ℝ) := by positivity
  calc (∑ u : Fin n, ∑ v : Fin n, ((pairEdges n p T hp hT1 u v).countP _ : ℝ)) /
        ((n * (n * M) : ℕ) : ℝ)
      ≤ ((n : ℝ) * (M : ℝ) + (n : ℝ) * (n : ℝ) * (((T : ℝ) / (p : ℝ)) * (M : ℝ))) /
        ((n * (n * M) : ℕ) : ℝ) := div_le_div_of_nonneg_right hsum hden_pos.le
    _ = 1 / (n : ℝ) + (T : ℝ) / (p : ℝ) := by
        push_cast; field_simp [hn_pos.ne', hM_pos.ne']

/-! ### Exact Orthogonal Projection of the Dictator Function -/

private lemma cexGraph_consistencySubspace_sum_rel {n p T : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    (hT : 2 ≤ T) (hTp : T < p) {u : Fin n → Fin (p + 1) → ℝ}
    (hu : u ∈ consistencySubspace (cexGraph n p T hp (by omega))) :
    (p : ℝ) * (∑ v : Fin n, u v 0) = (T : ℝ) * (∑ v : Fin n, ∑ x : Fin p, u v x.succ) := by
  set hT1 : 1 ≤ T := by omega
  set g := cexGraph n p T hp hT1
  have hpair (v₁ v₂ : Fin n) (hne : v₁ ≠ v₂) :
      (p : ℝ) * u v₁ 0 = (T : ℝ) * ∑ x : Fin p, u v₂ x.succ := by
    let g₁₀ : Fin (p - 1) × Fin p := (⟨0, by have := hp.two_le; omega⟩, ⟨0, hp.pos⟩)
    have hcons (g₂ : Fin (p - 1) × Fin p) :
        u v₁ 0 =
          ∑ x ∈ Finset.univ.filter (fun x : Fin p => (affEval p hp g₂ x).val < T), u v₂ x.succ := by
      have he : (⟨v₁.val, v₂.val, (psi p T hp hT1 g₁₀, swap01 p hp.pos ∘ psi p T hp hT1 g₂)⟩ :
          CexEdge p) ∈ g.edges := by
        simp only [g, cexGraph, List.mem_flatMap, List.mem_finRange, true_and]
        refine ⟨v₁, v₂, ?_⟩
        simp only [pairEdges, hne, ↓reduceIte, List.mem_flatMap, List.mem_map]
        exact ⟨g₁₀, mem_affPairs g₁₀, g₂, mem_affPairs g₂, rfl⟩
      have hEq := hu _ he v₁.2 v₂.2 (fin0 p)
      have hL : (Finset.univ.filter fun j : Fin (p + 1) =>
          psi p T hp hT1 g₁₀ j = fin0 p) = {0} := by
        ext j; simp [psi_eq_zero_iff]
      have hR : (Finset.univ.filter fun j : Fin (p + 1) =>
          (swap01 p hp.pos ∘ psi p T hp hT1 g₂) j = fin0 p) =
          (Finset.univ.filter fun x : Fin p => (affEval p hp g₂ x).val < T).image Fin.succ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
          Finset.mem_image]
        have hsw : swap01 p hp.pos (psi p T hp hT1 g₂ j) = fin0 p ↔
            psi p T hp hT1 g₂ j = fin1 p hp.pos := by
          constructor
          · intro h
            have := congrArg (swap01 p hp.pos) h
            rw [swap01_involutive p hp.pos] at this
            rw [this]; ext; simp [swap01, fin0, fin1]
          · intro h; rw [h]; ext; simp [swap01, fin0, fin1]
        rw [hsw, psi_eq_one_iff]
        exact ⟨fun ⟨x, hx, hlt⟩ => ⟨x, hlt, hx.symm⟩, fun ⟨x, hlt, hx⟩ => ⟨x, hx.symm, hlt⟩⟩
      dsimp only at hEq
      rw [hL, hR, Finset.sum_singleton,
        Finset.sum_image (fun x₁ _ x₂ _ h => Fin.succ_injective p h)] at hEq
      exact hEq
    have hsum_eq : ∑ _g₂ : Fin (p - 1) × Fin p, u v₁ 0 =
        ∑ g₂ : Fin (p - 1) × Fin p,
          ∑ x : Fin p, if (affEval p hp g₂ x).val < T then u v₂ x.succ else 0 := by
      refine Finset.sum_congr rfl fun g₂ _ => ?_
      rw [hcons g₂, Finset.sum_filter]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_comm] at hsum_eq
    have hinner (x : Fin p) :
        ∑ g₂ : Fin (p - 1) × Fin p,
          (if (affEval p hp g₂ x).val < T then u v₂ x.succ else 0) =
        ((T * (p - 1) : ℕ) : ℝ) * u v₂ x.succ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard : (Finset.univ.filter fun g₂ : Fin (p - 1) × Fin p =>
          (affEval p hp g₂ x).val < T).card = T * (p - 1) := by
        have hbi : (Finset.univ.filter fun g₂ : Fin (p - 1) × Fin p =>
            (affEval p hp g₂ x).val < T) =
            (Finset.univ.filter fun y : Fin p => y.val < T).biUnion fun y =>
              Finset.univ.filter fun g₂ : Fin (p - 1) × Fin p => affEval p hp g₂ x = y := by
          ext g₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          exact ⟨fun h => ⟨affEval p hp g₂ x, h, rfl⟩, fun ⟨_, h, heq⟩ => heq ▸ h⟩
        rw [hbi, Finset.card_biUnion]
        · simp_rw [card_affEval_eq hp x]
          rw [Finset.sum_const, smul_eq_mul, card_fin_lt_T hTp]
        · intro y₁ _ y₂ _ hyne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro g₂ h1 h2; simp only [Finset.mem_filter] at h1 h2
          exact hyne (h1.2.symm.trans h2.2)
      rw [hcard]
    simp_rw [hinner, ← Finset.mul_sum] at hsum_eq
    have hpm1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := by
      have := hp.two_le; exact_mod_cast (show p - 1 ≠ 0 by omega)
    push_cast at hsum_eq
    exact mul_left_cancel₀ hpm1_ne (by linarith)
  have hoff : ∑ v₁ : Fin n, ∑ v₂ ∈ Finset.univ.erase v₁, (p : ℝ) * u v₁ 0 =
      ∑ v₁ : Fin n, ∑ v₂ ∈ Finset.univ.erase v₁, (T : ℝ) * ∑ x : Fin p, u v₂ x.succ :=
    Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ hv₂ =>
      hpair v₁ v₂ (Finset.mem_erase.mp hv₂).1.symm
  have hL : ∑ v₁ : Fin n, ∑ _v₂ ∈ Finset.univ.erase v₁, (p : ℝ) * u v₁ 0 =
      ((n - 1 : ℕ) : ℝ) * ((p : ℝ) * ∑ v₁ : Fin n, u v₁ 0) := by
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hR : ∑ v₁ : Fin n, ∑ v₂ ∈ Finset.univ.erase v₁, (T : ℝ) * ∑ x : Fin p, u v₂ x.succ =
      ((n - 1 : ℕ) : ℝ) * ((T : ℝ) * ∑ v₂ : Fin n, ∑ x : Fin p, u v₂ x.succ) := by
    have hswap : ∑ v₁ : Fin n, ∑ v₂ ∈ Finset.univ.erase v₁, (T : ℝ) * ∑ x : Fin p, u v₂ x.succ =
        ∑ v₂ : Fin n, ∑ _v₁ ∈ Finset.univ.erase v₂, (T : ℝ) * ∑ x : Fin p, u v₂ x.succ := by
      simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
    rw [hswap]
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hL, hR] at hoff
  have hnm1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - 1 ≠ 0 by omega)
  exact mul_left_cancel₀ hnm1 hoff

private lemma cexGraph_proj_dictator {n p T : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    (hT : 2 ≤ T) (hTp : T < p) :
    let g := cexGraph n p T hp (by omega)
    let f : Fin g.vertices → (Fin (p + 1) → Bool) → ℝ := fun _ x => signVal (x 0)
    let c₀ : ℝ := (T : ℝ) ^ 2 / ((T : ℝ) ^ 2 + (p : ℝ))
    let c₁ : ℝ := (T : ℝ) / ((T : ℝ) ^ 2 + (p : ℝ))
    let z : Fin g.vertices → Fin (p + 1) → ℝ := fun _ j => if j = 0 then c₀ else c₁
    consistencyProj g (concatF1 f) = z := by
  intro g f c₀ c₁ z
  set hT1 : 1 ≤ T := by omega
  have hden_pos : (0 : ℝ) < (T : ℝ) ^ 2 + (p : ℝ) := by positivity
  have hc0_eq : c₀ = (T : ℝ) * c₁ := by dsimp only [c₀, c₁]; ring
  -- 1. Show z ∈ consistencySubspace g
  have hz_mem : z ∈ consistencySubspace g := by
    intro e he hu hv i
    simp only [g, cexGraph, List.mem_flatMap, List.mem_finRange, true_and] at he
    rcases he with ⟨u, v, huv⟩
    unfold pairEdges at huv
    split_ifs at huv with heq
    · simp only [List.mem_replicate] at huv
      rcases huv with ⟨_, rfl⟩
      rfl
    · simp only [List.mem_flatMap, List.mem_map] at huv
      rcases huv with ⟨g₁, _, g₂, _, rfl⟩
      dsimp only
      have hpsi1_sum (g' : Fin (p - 1) × Fin p) :
          ∑ j ∈ Finset.univ.filter (fun j : Fin (p + 1) => psi p T hp hT1 g' j = fin1 p hp.pos),
            z u j = (T : ℝ) * c₁ := by
        have hset : (Finset.univ.filter fun j : Fin (p + 1) =>
            psi p T hp hT1 g' j = fin1 p hp.pos) =
            (Finset.univ.filter fun x : Fin p => (affEval p hp g' x).val < T).image Fin.succ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, psi_eq_one_iff]
          exact ⟨fun ⟨x, hx, hlt⟩ => ⟨x, hlt, hx.symm⟩, fun ⟨x, hlt, hx⟩ => ⟨x, hx.symm, hlt⟩⟩
        rw [hset, Finset.sum_image (fun x₁ _ x₂ _ h => Fin.succ_injective p h)]
        have hconst : ∀ x : Fin p, z u x.succ = c₁ := fun x => by simp [z]
        simp_rw [hconst, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hmap : (Finset.univ.filter fun x : Fin p => (affEval p hp g' x).val < T).card =
            (Finset.univ.filter fun y : Fin p => y.val < T).card :=
          Finset.card_bij (fun x _ => affEval p hp g' x) (fun x hx => by simpa using hx)
            (fun x₁ _ x₂ _ h => (affEval_bijective hp g').1 h) (fun y hy => by
              obtain ⟨x, rfl⟩ := (affEval_bijective hp g').2 y; exact ⟨x, by simpa using hy, rfl⟩)
        rw [hmap, card_fin_lt_T hTp]
      have hpsi0_sum (g' : Fin (p - 1) × Fin p) :
          ∑ j ∈ Finset.univ.filter (fun j : Fin (p + 1) => psi p T hp hT1 g' j = fin0 p),
            z u j = c₀ := by
        have hset : (Finset.univ.filter fun j : Fin (p + 1) =>
            psi p T hp hT1 g' j = fin0 p) = {0} := by
          ext j; simp [psi_eq_zero_iff]
        rw [hset, Finset.sum_singleton]; simp [z]
      have hz_eq : ∀ w₁ w₂ j, z w₁ j = z w₂ j := fun _ _ _ => rfl
      by_cases hi0 : i = fin0 p
      · rw [hi0]
        have hR : (Finset.univ.filter fun j : Fin (p + 1) =>
            (swap01 p hp.pos ∘ psi p T hp hT1 g₂) j = fin0 p) =
            Finset.univ.filter fun j : Fin (p + 1) => psi p T hp hT1 g₂ j = fin1 p hp.pos := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
          exact ⟨fun h => by
            have := congrArg (swap01 p hp.pos) h; rw [swap01_involutive p hp.pos] at this
            rw [this]; ext; simp [swap01, fin0, fin1],
            fun h => by rw [h]; ext; simp [swap01, fin0, fin1]⟩
        simp_rw [hz_eq _ u]
        rw [hR, hpsi0_sum g₁, hpsi1_sum g₂, hc0_eq]
      · by_cases hi1 : i = fin1 p hp.pos
        · rw [hi1]
          have hR : (Finset.univ.filter fun j : Fin (p + 1) =>
              (swap01 p hp.pos ∘ psi p T hp hT1 g₂) j = fin1 p hp.pos) =
              Finset.univ.filter fun j : Fin (p + 1) => psi p T hp hT1 g₂ j = fin0 p := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
            exact ⟨fun h => by
              have := congrArg (swap01 p hp.pos) h; rw [swap01_involutive p hp.pos] at this
              rw [this]; ext; simp [swap01, fin0, fin1],
              fun h => by rw [h]; ext; simp [swap01, fin0, fin1]⟩
          simp_rw [hz_eq _ u]
          rw [hR, hpsi1_sum g₁, hpsi0_sum g₂, hc0_eq]
        · have hi2 : 2 ≤ i.val := by
            have h0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
            have h1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
            omega
          have hsw_i : swap01 p hp.pos i = i := by
            have h0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
            have h1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
            ext; simp [swap01, h0, h1]
          have hR : (Finset.univ.filter fun j : Fin (p + 1) =>
              (swap01 p hp.pos ∘ psi p T hp hT1 g₂) j = i) =
              Finset.univ.filter fun j : Fin (p + 1) => psi p T hp hT1 g₂ j = i := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
            exact ⟨fun h => by
              have := congrArg (swap01 p hp.pos) h; rwa [swap01_involutive p hp.pos, hsw_i] at this,
              fun h => by rw [h, hsw_i]⟩
          rw [hR]
          have hsum_ge2 (g' : Fin (p - 1) × Fin p) (w : Fin g.vertices) :
              ∑ j ∈ Finset.univ.filter (fun j : Fin (p + 1) => psi p T hp hT1 g' j = i), z w j =
              if i.val - 2 + T < p then c₁ else 0 := by
            split_ifs with hlt
            · let y : Fin p := ⟨i.val - 2 + T, hlt⟩
              obtain ⟨x, hx⟩ := (affEval_bijective hp g').2 y
              have hset : (Finset.univ.filter fun j : Fin (p + 1) => psi p T hp hT1 g' j = i) =
                  {x.succ} := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  psi_eq_ge_two_iff hp hT1 g' j hi2]
                constructor
                · rintro ⟨x', rfl, hge, heq⟩
                  have hy' : affEval p hp g' x' = y := Fin.ext (by dsimp only [y]; omega)
                  rw [(affEval_bijective hp g').1 (hy'.trans hx.symm)]
                · rintro rfl
                  refine ⟨x, rfl, ?_, ?_⟩
                  · rw [hx]; dsimp only [y]; omega
                  · rw [hx]; dsimp only [y]; omega
              rw [hset, Finset.sum_singleton]; simp [z]
            · have hemp : (Finset.univ.filter fun j : Fin (p + 1) => psi p T hp hT1 g' j = i) =
                  ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro j _ h
                obtain ⟨x, _, hge, heq⟩ := (psi_eq_ge_two_iff hp hT1 g' j hi2).mp h
                have := (affEval p hp g' x).2; omega
              rw [hemp, Finset.sum_empty]
          rw [hsum_ge2 g₁ ⟨u.val, hu⟩, hsum_ge2 g₂ ⟨v.val, hv⟩]
  -- 2. Compute concatF1 f = e₀ at every vertex
  have hf1 (v : Fin g.vertices) (j : Fin (p + 1)) : concatF1 f v j = if j = 0 then 1 else 0 := by
    rw [concatF1_apply, linearFourier_apply]
    have hchi : f v = chi ℝ ({(0 : Fin (p + 1))} : Finset (Fin (p + 1))) := by
      funext x; simp [f, chi_singleton]
    rw [hchi, fourierCoeff_chi]
    by_cases hj : j = 0
    · simp [hj]
    · simp [hj, Ne.symm hj]
  -- 3. Orthogonality: (concatF1 f - z) ⊥ consistencySubspace g
  have horth : ∀ u ∈ consistencySubspace g, innerConcatHF1 (concatF1 f - z) u = 0 := by
    intro u hu
    have hrel : (p : ℝ) * (∑ v : Fin g.vertices, u v 0) =
        (T : ℝ) * (∑ v : Fin g.vertices, ∑ x : Fin p, u v x.succ) :=
      cexGraph_consistencySubspace_sum_rel hn hp hT hTp hu
    have : Nonempty (Fin g.vertices) := ⟨⟨0, by dsimp only [g, cexGraph]; omega⟩⟩
    rw [innerConcatHF1_eq_expect, Fintype.expect_eq_sum_div_card]
    refine div_eq_zero_iff.mpr (Or.inl ?_)
    have hsplit_v (v : Fin g.vertices) :
        innerHF1 ((concatF1 f - z) v) (u v) =
          (1 - c₀) * u v 0 - c₁ * ∑ x : Fin p, u v x.succ := by
      rw [innerHF1_eq_sum, Fin.sum_univ_succ]
      simp only [Pi.sub_apply, hf1, z, ↓reduceIte, Fin.succ_ne_zero, zero_sub, neg_mul,
        Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    simp_rw [hsplit_v, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcoeff : (1 - c₀) * (T : ℝ) = c₁ * (p : ℝ) := by
      dsimp only [c₀, c₁]; field_simp [hden_pos.ne']; ring
    have hT_ne : (T : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hT_ne
    calc (T : ℝ) * ((1 - c₀) * ∑ v : Fin g.vertices, u v 0 -
            c₁ * ∑ v : Fin g.vertices, ∑ x : Fin p, u v x.succ)
        = ((1 - c₀) * (T : ℝ)) * ∑ v : Fin g.vertices, u v 0 -
            c₁ * ((T : ℝ) * ∑ v : Fin g.vertices, ∑ x : Fin p, u v x.succ) := by ring
      _ = (c₁ * (p : ℝ)) * ∑ v : Fin g.vertices, u v 0 -
            c₁ * ((p : ℝ) * ∑ v : Fin g.vertices, u v 0) := by rw [hcoeff, ← hrel]
      _ = (T : ℝ) * 0 := by ring
  exact consistencyProj_unique (by dsimp only [g, cexGraph]; omega) hz_mem horth

/-! ### Main Counterexample Theorem (Refuting Literal Lemma 2.8) -/

/-- **Counterexample to Literal Lemma 2.8** (`paper.md`, Section 2.5):
Under the paper's literal linear smoothness requirement `J ≥ C · T / ξ` (for ANY constant `C > 1`
and ANY hidden constant `K > 0`), there exist `R, L, d, T > 0`, `J > 0`, `ξ ∈ (0, 1]`, a valid
smooth Label Cover instance `g : SmoothLabelCover R L` with `g.IsValid d T J`, `g.opt ≤ ξ`, and
`C · T / ξ ≤ J`, and a `±1`-valued Boolean function `f` whose projected linear Fourier vector
`w = consistencyProj g (concatF1 f)` has strictly more than `K · ξ^(1/14) · g.vertices` vertices
satisfying `‖w_v‖_{ℓ_∞} > ξ^(1/14)` and `‖w_v‖_{ℓ_2} ≤ ξ^(-1/28)` (in fact, EVERY vertex
satisfies both inequalities). -/
theorem lemma_2_8_literal_counterexample (C K : ℝ) (hC : 1 < C) (hK : 0 < K) :
    ∃ (R L d T : ℕ) (J ξ : ℝ) (g : SmoothLabelCover R L)
      (f : Fin g.vertices → (Fin R → Bool) → ℝ),
      0 < R ∧ 0 < T ∧ g.IsValid d T J ∧ 0 < ξ ∧ ξ ≤ 1 ∧ g.opt ≤ ξ ∧
      C * (T : ℝ) / ξ ≤ J ∧
      (∀ v x, f v x = 1 ∨ f v x = -1) ∧
      K * ξ ^ ((1 : ℝ) / 14) * (g.vertices : ℝ) <
        (#{v : Fin g.vertices |
          ξ ^ ((1 : ℝ) / 14) < ellPNorm ⊤ (consistencyProj g (concatF1 f) v) ∧
          ellPNorm 2 (consistencyProj g (concatF1 f) v) ≤ ξ ^ (-(1 : ℝ) / 28)} : ℝ) := by
  let A : ℕ := Nat.ceil (10 * C) + Nat.ceil (2 * K) + 10
  have hA_ge10 : 10 ≤ A := by omega
  have hA_C : 10 * C ≤ (A : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (10 * C) ≤ A by omega))
  have hA_K : 2 * K ≤ (A : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (2 * K) ≤ A by omega))
  have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
  let ξ : ℝ := (4 * (A : ℝ)) ^ (-(14 : ℝ))
  have h4A_ge1 : (1 : ℝ) ≤ 4 * (A : ℝ) := by
    have : (10 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge10
    linarith
  have hξ0 : 0 < ξ := Real.rpow_pos_of_pos (by positivity) _
  have hξ1 : ξ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h4A_ge1 (by norm_num)
  have hξ14 : ξ ^ ((1 : ℝ) / 14) = 1 / (4 * (A : ℝ)) := by
    dsimp only [ξ]
    rw [← Real.rpow_mul (by positivity)]
    have hexp : (-(14 : ℝ)) * ((1 : ℝ) / 14) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one, one_div]
  let T : ℕ := Nat.ceil (2 / ((A : ℝ) * ξ)) + 2
  have hT_ge2 : 2 ≤ T := by omega
  have hT_bound : 2 / ((A : ℝ) * ξ) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (2 / ((A : ℝ) * ξ)) ≤ T by omega))
  let n : ℕ := Nat.ceil (2 / ξ) + 2
  have hn_ge2 : 2 ≤ n := by omega
  have hn_bound : 2 / ξ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (2 / ξ) ≤ n by omega))
  have hm_ne : A * T ^ 2 ≠ 0 := by positivity
  obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul (A * T ^ 2) hm_ne
  have hTp : T < p := by nlinarith
  let g := cexGraph n p T hp (by omega)
  let d := n * ((p - 1) * p) ^ 2
  let J : ℝ := (p * (p - 1) : ℝ) / ((T * (T - 1) : ℕ) : ℝ)
  let f : Fin g.vertices → (Fin (p + 1) → Bool) → ℝ := fun _ x => signVal (x 0)
  refine ⟨p + 1, p + 1, d, T, J, ξ, g, f, by omega, by omega,
    cexGraph_isValid hn_ge2 hp hT_ge2 hTp, hξ0, hξ1, ?_, ?_, ?_, ?_⟩
  · -- g.opt ≤ ξ
    have hopt := cexGraph_opt_le hn_ge2 hp hT_ge2 hTp
    have h1n : 1 / (n : ℝ) ≤ ξ / 2 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
      have := (div_le_iff₀ hξ0).mp hn_bound
      linarith
    have hTp_le : (T : ℝ) / (p : ℝ) ≤ ξ / 2 := by
      have hp_gt : (A : ℝ) * (T : ℝ) ^ 2 < (p : ℝ) := by exact_mod_cast hmp
      have hAT : 2 ≤ (A : ℝ) * (T : ℝ) * ξ := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (A : ℝ) * ξ)).mp hT_bound
        linarith
      have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      rw [div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    linarith
  · -- C * T / ξ ≤ J
    have hp_gt : (A : ℝ) * (T : ℝ) ^ 2 < (p : ℝ) := by exact_mod_cast hmp
    have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
    have hJ_ge : (p : ℝ) ^ 2 / (T : ℝ) ^ 2 ≤ J := by
      dsimp only [J]
      have hTT : ((T * (T - 1) : ℕ) : ℝ) = (T : ℝ) * ((T : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one]
      have hT_ge2' : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_ge2
      rw [hTT, div_le_div_iff₀ (by positivity) (by nlinarith)]
      have hTp' : (T : ℝ) < (p : ℝ) := by exact_mod_cast hTp
      have hdiff : (p : ℝ) * ((p : ℝ) - 1) * (T : ℝ) ^ 2 -
          (p : ℝ) ^ 2 * ((T : ℝ) * ((T : ℝ) - 1)) = (p : ℝ) * (T : ℝ) * ((p : ℝ) - (T : ℝ)) := by
        ring
      have hpos : (0 : ℝ) < (p : ℝ) * (T : ℝ) * ((p : ℝ) - (T : ℝ)) :=
        mul_pos (mul_pos (Nat.cast_pos.mpr hp.pos) hT_pos) (sub_pos.mpr hTp')
      linarith
    have hp2_ge : (A : ℝ) ^ 2 * (T : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 / (T : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have hsq : ((A : ℝ) * (T : ℝ) ^ 2) ^ 2 ≤ (p : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hp_gt.le 2
      linarith
    have hAT : 2 / ξ ≤ (A : ℝ) * (T : ℝ) := by
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (A : ℝ) * ξ)).mp hT_bound
      rw [div_le_iff₀ hξ0]; linarith
    have hCT : C * (T : ℝ) / ξ ≤ (A : ℝ) ^ 2 * (T : ℝ) ^ 2 := by
      have h1 : (A : ℝ) * (2 / ξ) ≤ (A : ℝ) ^ 2 * (T : ℝ) := by
        have := mul_le_mul_of_nonneg_left hAT hA_pos.le
        linarith
      have h2 : C / ξ ≤ (A : ℝ) ^ 2 * (T : ℝ) := by
        have hC_le : C / ξ ≤ (A : ℝ) * (2 / ξ) := by
          rw [show (A : ℝ) * (2 / ξ) = (2 * (A : ℝ)) / ξ by ring]
          exact div_le_div_of_nonneg_right (by linarith) hξ0.le
        exact hC_le.trans h1
      have h3 := mul_le_mul_of_nonneg_right h2 hT_pos.le
      have hrew : C / ξ * (T : ℝ) = C * (T : ℝ) / ξ := by ring
      linarith
    exact hCT.trans (hp2_ge.trans hJ_ge)
  · -- ∀ v x, f v x = 1 ∨ f v x = -1
    intro _ x
    dsimp only [f, Cslib.BitString.signVal]
    cases x 0 <;> simp
  · -- Every vertex v lies in the influential set!
    have hproj := cexGraph_proj_dictator hn_ge2 hp hT_ge2 hTp
    set c₀ : ℝ := (T : ℝ) ^ 2 / ((T : ℝ) ^ 2 + (p : ℝ))
    set c₁ : ℝ := (T : ℝ) / ((T : ℝ) ^ 2 + (p : ℝ))
    set z : Fin g.vertices → Fin (p + 1) → ℝ := fun _ j => if j = 0 then c₀ else c₁
    have hproj_eq : consistencyProj g (concatF1 f) = z := hproj
    rw [hproj_eq]
    have hall : ∀ v : Fin g.vertices,
        ξ ^ ((1 : ℝ) / 14) < ellPNorm ⊤ (z v) ∧ ellPNorm 2 (z v) ≤ ξ ^ (-(1 : ℝ) / 28) := by
      intro v
      have hden_pos : (0 : ℝ) < (T : ℝ) ^ 2 + (p : ℝ) := by positivity
      constructor
      · have hp_le : (p : ℝ) ≤ 2 * (A : ℝ) * (T : ℝ) ^ 2 := by
          have : (p : ℝ) ≤ ((2 * (A * T ^ 2) : ℕ) : ℝ) := by exact_mod_cast hp2m
          push_cast at this; linarith
        have hc0_gt : 1 / (4 * (A : ℝ)) < c₀ := by
          dsimp only [c₀]
          rw [div_lt_div_iff₀ (by positivity) hden_pos]
          have : (10 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge10
          have hT2 : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
          nlinarith
        have hle_top : c₀ ≤ ellPNorm ⊤ (z v) := by
          rw [ellPNorm_top]
          have h0 : ‖z v 0‖ ≤ ‖z v‖ := norm_le_pi_norm (z v) 0
          have hc0_nn : 0 ≤ c₀ := by positivity
          simpa [z, Real.norm_eq_abs, abs_of_nonneg hc0_nn] using h0
        rw [hξ14]
        exact hc0_gt.trans_le hle_top
      · have hnorm2 : ellPNorm 2 (z v) ≤ 1 := by
          rw [ellPNorm_two]
          refine (Real.sqrt_le_sqrt (y := 1) ?_).trans_eq Real.sqrt_one
          rw [Fin.sum_univ_succ]
          simp only [z, ↓reduceIte, Fin.succ_ne_zero, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          have heq : c₀ ^ 2 + (p : ℝ) * c₁ ^ 2 = (T : ℝ) ^ 2 / ((T : ℝ) ^ 2 + (p : ℝ)) := by
            dsimp only [c₀, c₁]; field_simp [hden_pos.ne']
          rw [heq, div_le_one hden_pos]
          linarith [Nat.cast_nonneg (α := ℝ) p]
        exact hnorm2.trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hξ0 hξ1 (by norm_num))
    have hcard_eq : (#{v : Fin g.vertices |
        ξ ^ ((1 : ℝ) / 14) < ellPNorm ⊤ (z v) ∧ ellPNorm 2 (z v) ≤ ξ ^ (-(1 : ℝ) / 28)} : ℝ) =
        (g.vertices : ℝ) := by
      have hs : Finset.univ.filter (fun v : Fin g.vertices =>
          ξ ^ ((1 : ℝ) / 14) < ellPNorm ⊤ (z v) ∧ ellPNorm 2 (z v) ≤ ξ ^ (-(1 : ℝ) / 28)) =
          Finset.univ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hall v
      rw [hs, Finset.card_univ, Fintype.card_fin]
    rw [hcard_eq, hξ14]
    have hKlt : K * (1 / (4 * (A : ℝ))) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
    have hn_pos : (0 : ℝ) < (g.vertices : ℝ) := by dsimp only [g, cexGraph]; positivity
    nlinarith

end Papers.lipics_itcs_2022_22
