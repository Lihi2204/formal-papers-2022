module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ying Zhao, "Skew constacyclic codes over a class of finite commutative semisimple rings",
arXiv:2205.08964 (v1, 2022), https://arxiv.org/abs/2205.08964.
Original paper copyright (c) 2022 Ying Zhao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2205_08964.RingCodeHomomorphisms

import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Linear Code Optimality Bounds and Cap Inequality

Formalization of the maximum minimum Hamming distance `d_H(n, k, q)`, optimal linear code
predicate, and Singleton bound (`CodeoverF.tex`, lines 13–14) of Ying Zhao's *"Skew constacyclic
codes over a class of finite commutative semisimple rings"* (`arXiv:2205.08964v1`), together with
the sphere-packing optimality criterion, Plotkin `(u | u + v)` minimum distance lower bound, and
Bose's `PG(3, 3)` cap bound used to certify optimality in Section 5.

## Main declarations

- `Papers.arxiv_2205_08964.maxHammingMinDist`,
  `Papers.arxiv_2205_08964.maxHammingMinDist_def`: maximum minimum Hamming distance
  `d_H(n, k, q)` over all `[n, k]` linear codes over `F`.
- `Papers.arxiv_2205_08964.IsOptimalLinearCode`,
  `Papers.arxiv_2205_08964.isOptimalLinearCode_iff`,
  `Papers.arxiv_2205_08964.isOptimalLinearCode_iff_eq_maxHammingMinDist`: optimality of an
  `[n, k, d]` linear code over `F`.
- `Papers.arxiv_2205_08964.maxHammingMinDist_le_singleton`,
  `Papers.arxiv_2205_08964.maxHammingMinDist_le_sub_add_one`: Singleton bound
  `d_H(n, k, q) ≤ n - k + 1` (`CodeoverF.tex`, lines 13–14).
- `Papers.arxiv_2205_08964.isOptimalLinearCode_of_spherePacking`,
  `Papers.arxiv_2205_08964.hammingBallVolume_one`,
  `Papers.arxiv_2205_08964.hammingBallVolume_two`: sphere-packing optimality criterion for
  even-distance codes.
- `Papers.arxiv_2205_08964.le_hammingMinDist_plotkinSumCode`: Plotkin `(u | u + v)` minimum
  Hamming distance lower bound `min (2 * d(C₁)) (d(C₂)) ≤ d(plotkinSumCode C₁ C₂)`.
- `Papers.arxiv_2205_08964.not_exists_linearCode_zmod_three_12_8_4`: Bose's `PG(3, 3)` cap
  bound showing no `[12, 8, 4]` linear code exists over `ZMod 3`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_08964

open Finset Matrix TauCeti

/-! ### 1. Maximum minimum distance, Singleton bound, Sphere-Packing bound, and Plotkin distance -/

section OptimalityBounds

/-- The maximum minimum Hamming distance `d_H(n, k, q)` attainable among `k`-dimensional linear
codes of length `n` over a field `F`. -/
noncomputable def maxHammingMinDist (F : Type*) [Field F] [DecidableEq F] (n k : ℕ) : ℕ :=
  sSup {d : ℕ |
    ∃ C : LinearCode F (Fin n),
      Module.finrank F C = k ∧ (C : Set (Fin n → F)).hammingMinDist = d}

/-- Definitional unfolding of `maxHammingMinDist`. -/
theorem maxHammingMinDist_def (F : Type*) [Field F] [DecidableEq F] (n k : ℕ) :
    maxHammingMinDist F n k =
      sSup {d : ℕ |
        ∃ C : LinearCode F (Fin n),
          Module.finrank F C = k ∧ (C : Set (Fin n → F)).hammingMinDist = d} :=
  rfl

/-- A parameter triple `[n, k, d]` over `F` is optimal if some `k`-dimensional linear code of
length `n` attains minimum Hamming distance `d` and no `k`-dimensional linear code of length `n`
has strictly larger minimum Hamming distance. -/
def IsOptimalLinearCode (F : Type*) [Field F] [DecidableEq F] (n k d : ℕ) : Prop :=
  (∃ C : LinearCode F (Fin n),
    Module.finrank F C = k ∧ (C : Set (Fin n → F)).hammingMinDist = d) ∧
  ∀ D : LinearCode F (Fin n),
    Module.finrank F D = k → (D : Set (Fin n → F)).hammingMinDist ≤ d

/-- Unfolding `IsOptimalLinearCode`. -/
theorem isOptimalLinearCode_iff (F : Type*) [Field F] [DecidableEq F] (n k d : ℕ) :
    IsOptimalLinearCode F n k d ↔
      (∃ C : LinearCode F (Fin n),
        Module.finrank F C = k ∧ (C : Set (Fin n → F)).hammingMinDist = d) ∧
      ∀ D : LinearCode F (Fin n),
        Module.finrank F D = k → (D : Set (Fin n → F)).hammingMinDist ≤ d :=
  Iff.rfl

private theorem exists_linearCode_finrank_eq (F : Type*) [Field F] {n k : ℕ} (hk : k ≤ n) :
    ∃ C : LinearCode F (Fin n), Module.finrank F C = k := by
  let f : (Fin k → F) →ₗ[F] (Fin n → F) :=
    { toFun := fun v i ↦ if h : i.1 < k then v ⟨i.1, h⟩ else 0
      map_add' := fun u v ↦ funext fun i ↦ by
        by_cases h : i.1 < k <;> simp [h]
      map_smul' := fun a v ↦ funext fun i ↦ by
        by_cases h : i.1 < k <;> simp [h] }
  have hinj : Function.Injective f := by
    intro u v huv
    ext j
    have h := congrFun huv ⟨j.1, lt_of_lt_of_le j.2 hk⟩
    simpa [f, j.2] using h
  refine ⟨LinearMap.range f, ?_⟩
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]

/-- Singleton bound for `maxHammingMinDist`: for `k ≤ n`, `k + maxHammingMinDist F n k ≤ n + 1`. -/
theorem maxHammingMinDist_le_singleton (F : Type*) [Field F] [DecidableEq F] {n k : ℕ}
    (hk : k ≤ n) :
    k + maxHammingMinDist F n k ≤ n + 1 := by
  let S : Set ℕ := {d : ℕ |
    ∃ C : LinearCode F (Fin n),
      Module.finrank F C = k ∧ (C : Set (Fin n → F)).hammingMinDist = d}
  obtain ⟨C₀, hC₀⟩ := exists_linearCode_finrank_eq F hk
  have hne : S.Nonempty := ⟨(C₀ : Set (Fin n → F)).hammingMinDist, C₀, hC₀, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨n + 1 - k, ?_⟩
    rintro d ⟨C, rfl, rfl⟩
    by_cases hC : C = ⊥
    · simp [hC]
    · have hs := finrank_add_hammingMinDist_le_card_add_one hC
      rw [Fintype.card_fin] at hs
      omega
  have hmem : sSup S ∈ S := Nat.sSup_mem hne hbdd
  obtain ⟨C, hCk, hCd⟩ := hmem
  by_cases hC : C = ⊥
  · subst hC
    rw [finrank_bot] at hCk
    subst hCk
    have hd0 : maxHammingMinDist F n 0 = 0 := by
      rw [maxHammingMinDist_def, ← hCd]
      simp
    rw [hd0]
    omega
  · have hs := finrank_add_hammingMinDist_le_card_add_one hC
    rw [Fintype.card_fin, hCk, hCd] at hs
    exact hs

/-- Subtracted Singleton bound for `maxHammingMinDist`: for `k ≤ n`,
`maxHammingMinDist F n k ≤ n - k + 1`. -/
theorem maxHammingMinDist_le_sub_add_one (F : Type*) [Field F] [DecidableEq F] {n k : ℕ}
    (hk : k ≤ n) :
    maxHammingMinDist F n k ≤ n - k + 1 := by
  have hs := maxHammingMinDist_le_singleton F hk
  omega

/-- For `k ≤ n`, `IsOptimalLinearCode F n k d` holds if and only if `[n, k, d]` is realized by a
linear code and `d = maxHammingMinDist F n k`. -/
theorem isOptimalLinearCode_iff_eq_maxHammingMinDist (F : Type*) [Field F] [DecidableEq F]
    {n k : ℕ} (hk : k ≤ n) (d : ℕ) :
    IsOptimalLinearCode F n k d ↔
      (∃ C : LinearCode F (Fin n),
        Module.finrank F C = k ∧ (C : Set (Fin n → F)).hammingMinDist = d) ∧
      d = maxHammingMinDist F n k := by
  let S : Set ℕ := {m : ℕ |
    ∃ C : LinearCode F (Fin n),
      Module.finrank F C = k ∧ (C : Set (Fin n → F)).hammingMinDist = m}
  have hbdd : BddAbove S := by
    refine ⟨n + 1 - k, ?_⟩
    rintro m ⟨C, rfl, rfl⟩
    by_cases hC : C = ⊥
    · simp [hC]
    · have hs := finrank_add_hammingMinDist_le_card_add_one hC
      rw [Fintype.card_fin] at hs
      omega
  constructor
  · rintro ⟨hex, hub⟩
    refine ⟨hex, le_antisymm (le_csSup hbdd hex) ?_⟩
    exact csSup_le (let ⟨C, h1, h2⟩ := hex; ⟨d, C, h1, h2⟩)
      fun m ⟨D, hDk, hDm⟩ ↦ hDm ▸ hub D hDk
  · rintro ⟨hex, rfl⟩
    exact ⟨hex, fun D hDk ↦ le_csSup hbdd ⟨D, hDk, rfl⟩⟩

/-- Closed form for `hammingBallVolume q n 1`. -/
theorem hammingBallVolume_one (q n : ℕ) :
    hammingBallVolume q n 1 = 1 + n * (q - 1) := by
  simp [hammingBallVolume_succ, hammingBallVolume_zero_right, hammingSphereVolume_def]

/-- Closed form for `hammingBallVolume q n 2`. -/
theorem hammingBallVolume_two (q n : ℕ) :
    hammingBallVolume q n 2 = 1 + n * (q - 1) + (n * (n - 1) / 2) * (q - 1) ^ 2 := by
  simp [hammingBallVolume_succ, hammingBallVolume_zero_right, hammingSphereVolume_def,
    Nat.choose_two_right, add_assoc]

/-- **Sphere-packing optimality criterion**: over a finite field `F`, any `[n, k, 2 * r]` linear
code satisfying `|F| ^ (n - k) < hammingBallVolume |F| n r` is optimal. -/
theorem isOptimalLinearCode_of_spherePacking {F : Type*} [Field F] [DecidableEq F] [Finite F]
    {n k r : ℕ} (hk : k ≤ n) (C : LinearCode F (Fin n)) (hCk : Module.finrank F C = k)
    (hCd : (C : Set (Fin n → F)).hammingMinDist = 2 * r)
    (hsp : Nat.card F ^ (n - k) < hammingBallVolume (Nat.card F) n r) :
    IsOptimalLinearCode F n k (2 * r) := by
  let _ : Fintype F := Fintype.ofFinite F
  refine ⟨⟨C, hCk, hCd⟩, fun D hDk ↦ ?_⟩
  by_contra! hlt
  have h2r : 2 * r + 1 ≤ (D : Set (Fin n → F)).hammingMinDist := hlt
  have hspb := sphere_packing_bound (C := (D : Set (Fin n → F))) (t := r) (Or.inr h2r)
  have hcardD : Nat.card (D : Set (Fin n → F)) = Nat.card F ^ k := by
    change Nat.card ↥D = Nat.card F ^ k
    rw [Module.natCard_eq_pow_finrank (K := F), hDk]
  rw [hcardD, ← Nat.card_eq_fintype_card, Fintype.card_fin] at hspb
  have hpow : Nat.card F ^ n = Nat.card F ^ k * Nat.card F ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  have hspb' : Nat.card F ^ k * hammingBallVolume (Nat.card F) n r ≤
      Nat.card F ^ k * Nat.card F ^ (n - k) := by
    rwa [← hpow]
  have hpos : 0 < Nat.card F ^ k := pow_pos Nat.card_pos k
  have hle : hammingBallVolume (Nat.card F) n r ≤ Nat.card F ^ (n - k) :=
    Nat.le_of_mul_le_mul_left hspb' hpos
  exact Nat.not_lt_of_ge hle hsp

/-- **Plotkin minimum distance lower bound**: over any field `F`, for any linear code
`C₁ : LinearCode F (Fin n)` and nonzero linear code `C₂ : LinearCode F (Fin n)`, the minimum
Hamming distance of `plotkinSumCode C₁ C₂` is at least
`min (2 * hammingMinDist C₁) (hammingMinDist C₂)`. -/
theorem le_hammingMinDist_plotkinSumCode {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {C₁ : LinearCode F (Fin n)} {C₂ : LinearCode F (Fin n)} (hC₂ : C₂ ≠ ⊥) :
    min (2 * (C₁ : Set (Fin n → F)).hammingMinDist)
        ((C₂ : Set (Fin n → F)).hammingMinDist) ≤
      (plotkinSumCode C₁ C₂ : Set (Fin (2 * n) → F)).hammingMinDist := by
  have hne : (plotkinSumCode C₁ C₂ : LinearCode F (Fin (2 * n))) ≠ ⊥ := by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC₂
    have hmem : plotkinSumMap F n (0, v) ∈ plotkinSumCode C₁ C₂ := by
      rw [mem_plotkinSumCode_iff]
      refine ⟨0, C₁.zero_mem, v, hv, fun i ↦ ?_, fun i ↦ ?_⟩
      · simp [plotkinSumMap_apply]
      · simp [plotkinSumMap_apply]
    have hnz : plotkinSumMap F n (0, v) ≠ 0 := by
      intro h0
      apply hv0
      ext i
      have h1 := congrFun h0 (finProdFinEquiv (⟨1, by omega⟩, i))
      simpa [plotkinSumMap_apply] using h1
    intro h0
    have hmem0 : plotkinSumMap F n (0, v) ∈ (⊥ : LinearCode F (Fin (2 * n))) := h0 ▸ hmem
    exact hnz ((Submodule.mem_bot F).mp hmem0)
  have hE : (plotkinSumCode C₁ C₂).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  refine (Set.le_hammingMinDist_iff_hammingNorm hE).mpr fun y hy hy0 ↦ ?_
  change y ∈ plotkinSumCode C₁ C₂ at hy
  rw [mem_plotkinSumCode_iff] at hy
  obtain ⟨u, hu, v, hv, hy0_eq, hy1_eq⟩ := hy
  have hnorm_y : hammingNorm y = hammingNorm u + hammingNorm (u + v) := by
    have hprod :
        hammingNorm y = ∑ p : Fin 2 × Fin n, if y (finProdFinEquiv p) ≠ 0 then 1 else 0 := by
      rw [← Equiv.hammingNorm_comp finProdFinEquiv]
      simp [hammingNorm, Finset.card_filter]
    rw [hprod, Fintype.sum_prod_type, Fin.sum_univ_two]
    congr 1
    · simp only [hammingNorm, Finset.card_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hy0_eq i]
    · simp only [hammingNorm, Finset.card_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [hy1_eq i]
  by_cases hv0 : v = 0
  · have hu0 : u ≠ 0 := by
      intro h
      apply hy0
      ext idx
      obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
      fin_cases j
      · dsimp; rw [hy0_eq i, h]; rfl
      · dsimp; rw [hy1_eq i, h, hv0]; simp
    have h1 := Set.hammingMinDist_le_hammingNorm C₁.zero_mem hu hu0
    have h2 : hammingNorm (u + v) = hammingNorm u := by rw [hv0, add_zero]
    rw [hnorm_y, h2, ← two_mul]
    exact le_trans (min_le_left _ _) (Nat.mul_le_mul_left 2 h1)
  · have h2 := Set.hammingMinDist_le_hammingNorm C₂.zero_mem hv hv0
    have htri : hammingNorm v ≤ hammingNorm u + hammingNorm (u + v) := by
      calc
        hammingNorm v = hammingDist u (u + v) := by
          rw [hammingDist_eq_hammingNorm, neg_add_cancel_left]
        _ ≤ hammingDist u 0 + hammingDist 0 (u + v) := hammingDist_triangle u 0 (u + v)
        _ = hammingNorm u + hammingNorm (u + v) := by
          rw [hammingDist_zero_right, hammingDist_zero_left]
    rw [hnorm_y]
    exact le_trans (min_le_right _ _) (le_trans h2 htri)

end OptimalityBounds

/-! ### 2. Bose's `PG(3, 3)` cap bound (`¬ ∃ [12, 8, 4]_3`) -/

section CapBound

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  obtain ⟨v, hv⟩ := x
  have hv' : v < 3 := hv
  rcases v with _ | _ | _ | v
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma zmod3_two_eq_of_ne_zero (x y z : ZMod 3) (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ≠ 0) : x = y ∨ x = z ∨ y = z := by
  rcases zmod3_cases x with rfl | rfl | rfl <;>
    rcases zmod3_cases y with rfl | rfl | rfl <;>
    rcases zmod3_cases z with rfl | rfl | rfl <;>
    simp_all

private lemma linearIndependent_three_ne_zero {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {v₀ v₁ v₂ : V} (hli : LinearIndependent F ![v₀, v₁, v₂])
    (a b c : F) (hlin : a • v₀ + b • v₁ + c • v₂ = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hsum : ∑ i : Fin 3, ![a, b, c] i • ![v₀, v₁, v₂] i = 0 := by
    rw [Fin.sum_univ_three]
    exact hlin
  have h0 := Fintype.linearIndependent_iff.mp hli ![a, b, c] hsum
  exact ⟨h0 0, h0 1, h0 2⟩

private lemma linearIndependent_pair_of_triple {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {v₀ v₁ v₂ : V} (hli : LinearIndependent F ![v₀, v₁, v₂]) :
    LinearIndependent F ![v₀, v₁] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hlin : c 0 • v₀ + c 1 • v₁ + (0 : F) • v₂ = 0 := by
    rw [zero_smul, add_zero]
    simpa [Fin.sum_univ_two] using hc
  have h0 := linearIndependent_three_ne_zero hli (c 0) (c 1) 0 hlin
  intro i
  fin_cases i
  · exact h0.1
  · exact h0.2.1

private lemma not_zero_coord_three {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    {v₀ v₁ w : V} (hli : LinearIndependent (ZMod 3) ![v₀, v₁, w])
    {x y : ZMod 3} (hw : w = x • v₀ + y • v₁) : False := by
  have hlin : x • v₀ + y • v₁ + (-1 : ZMod 3) • w = 0 := by
    rw [hw]
    module
  have hdep := linearIndependent_three_ne_zero hli x y (-1) hlin
  exact one_ne_zero (neg_eq_zero.mp hdep.2.2)

/-- In any 3-dimensional `F_3`-vector space, no 5 vectors can have every 3 linearly
independent (a 2-plane over `F_3` admits no 5-arc). -/
private theorem not_linearIndependent_five_PG2 {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (hdim : Module.finrank (ZMod 3) V = 3) (v : Fin 5 → V)
    (h3 : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
      LinearIndependent (ZMod 3) ![v i, v j, v k]) : False := by
  have h012 : LinearIndependent (ZMod 3) ![v 0, v 1, v 2] :=
    h3 0 1 2 (by decide) (by decide) (by decide)
  have hcard : Fintype.card (Fin 3) = Module.finrank (ZMod 3) V := by
    rw [hdim, Fintype.card_fin]
  let b : Module.Basis (Fin 3) (ZMod 3) V := basisOfLinearIndependentOfCardEqFinrank h012 hcard
  have hv_eq : ∀ r : Fin 5,
      v r = b.repr (v r) 0 • v 0 + b.repr (v r) 1 • v 1 + b.repr (v r) 2 • v 2 := by
    intro r
    have hsb := b.sum_repr (v r)
    rw [Fin.sum_univ_three] at hsb
    simpa [b, coe_basisOfLinearIndependentOfCardEqFinrank, add_assoc] using hsb.symm
  let a : Fin 3 → ZMod 3 := fun j ↦ b.repr (v 3) j
  let c : Fin 3 → ZMod 3 := fun j ↦ b.repr (v 4) j
  have hv3 : v 3 = a 0 • v 0 + a 1 • v 1 + a 2 • v 2 := hv_eq 3
  have hv4 : v 4 = c 0 • v 0 + c 1 • v 1 + c 2 • v 2 := hv_eq 4
  have ha0 : a 0 ≠ 0 := fun h ↦ not_zero_coord_three
    (h3 1 2 3 (by decide) (by decide) (by decide)) (by simpa [h] using hv3)
  have ha1 : a 1 ≠ 0 := fun h ↦ not_zero_coord_three
    (h3 0 2 3 (by decide) (by decide) (by decide)) (by simpa [h] using hv3)
  have ha2 : a 2 ≠ 0 := fun h ↦ not_zero_coord_three
    (h3 0 1 3 (by decide) (by decide) (by decide)) (by simpa [h] using hv3)
  have hc0 : c 0 ≠ 0 := fun h ↦ not_zero_coord_three
    (h3 1 2 4 (by decide) (by decide) (by decide)) (by simpa [h] using hv4)
  have hc1 : c 1 ≠ 0 := fun h ↦ not_zero_coord_three
    (h3 0 2 4 (by decide) (by decide) (by decide)) (by simpa [h] using hv4)
  have hc2 : c 2 ≠ 0 := fun h ↦ not_zero_coord_three
    (h3 0 1 4 (by decide) (by decide) (by decide)) (by simpa [h] using hv4)
  let q : Fin 3 → ZMod 3 := fun j ↦ c j * (a j)⁻¹
  have htwo : q 0 = q 1 ∨ q 0 = q 2 ∨ q 1 = q 2 :=
    zmod3_two_eq_of_ne_zero (q 0) (q 1) (q 2)
      (mul_ne_zero hc0 (inv_ne_zero ha0))
      (mul_ne_zero hc1 (inv_ne_zero ha1))
      (mul_ne_zero hc2 (inv_ne_zero ha2))
  have hc_mul : ∀ j : Fin 3, c j = q j * a j := fun j ↦ by
    have haj : a j ≠ 0 := by fin_cases j <;> [exact ha0; exact ha1; exact ha2]
    simp only [q, mul_assoc, inv_mul_cancel₀ haj, mul_one]
  rcases htwo with h01 | h02 | h12
  · have hlin : (1 : ZMod 3) • v 4 + (-q 0) • v 3 + (q 0 * a 2 - c 2) • v 2 = 0 := by
      rw [hv4, hv3, hc_mul 0, hc_mul 1, h01]
      module
    have hdep := linearIndependent_three_ne_zero
      (h3 4 3 2 (by decide) (by decide) (by decide)) 1 (-q 0) (q 0 * a 2 - c 2) hlin
    exact one_ne_zero hdep.1
  · have hlin : (1 : ZMod 3) • v 4 + (-q 0) • v 3 + (q 0 * a 1 - c 1) • v 1 = 0 := by
      rw [hv4, hv3, hc_mul 0, hc_mul 2, ← h02]
      module
    have hdep := linearIndependent_three_ne_zero
      (h3 4 3 1 (by decide) (by decide) (by decide)) 1 (-q 0) (q 0 * a 1 - c 1) hlin
    exact one_ne_zero hdep.1
  · have hlin : (1 : ZMod 3) • v 4 + (-q 1) • v 3 + (q 1 * a 0 - c 0) • v 0 = 0 := by
      rw [hv4, hv3, hc_mul 1, hc_mul 2, ← h12]
      module
    have hdep := linearIndependent_three_ne_zero
      (h3 4 3 0 (by decide) (by decide) (by decide)) 1 (-q 1) (q 1 * a 0 - c 0) hlin
    exact one_ne_zero hdep.1

private def projLine (p : Fin 2 → ZMod 3) : Fin 2 → ZMod 3 :=
  if p 0 = 0 then (if p 1 = 0 then ![0, 0] else ![0, 1]) else (p 0)⁻¹ • p

private lemma projLine_zero_left {y : ZMod 3} (hy : y ≠ 0) :
    projLine ![0, y] = ![0, 1] := by
  simp [projLine, hy]

private lemma projLine_ne_zero_left {x y : ZMod 3} (hx : x ≠ 0) :
    projLine ![x, y] = ![1, x⁻¹ * y] := by
  ext i
  fin_cases i <;> simp [projLine, hx]

private lemma vec2_zero_iff (p : Fin 2 → ZMod 3) : p = 0 ↔ p 0 = 0 ∧ p 1 = 0 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption

private lemma projLine_eq_self_smul {p : Fin 2 → ZMod 3} (hp : p ≠ 0) :
    ∃ a : ZMod 3, a ≠ 0 ∧ p = a • projLine p := by
  have hp_eq : p = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
  by_cases h0 : p 0 = 0
  · have h1 : p 1 ≠ 0 := fun h ↦ hp ((vec2_zero_iff p).mpr ⟨h0, h⟩)
    refine ⟨p 1, h1, ?_⟩
    rw [hp_eq, h0, projLine_zero_left h1]
    ext i
    fin_cases i <;> simp
  · refine ⟨p 0, h0, ?_⟩
    rw [hp_eq, projLine_ne_zero_left h0]
    ext i
    fin_cases i <;> simp [h0]

private lemma projLine_smul {c : ZMod 3} (hc : c ≠ 0) (p : Fin 2 → ZMod 3) :
    projLine (c • p) = projLine p := by
  have hp_eq : p = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
  have hcp_eq : c • ![p 0, p 1] = ![c * p 0, c * p 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hp_eq, hcp_eq]
  by_cases h0 : p 0 = 0
  · by_cases h1 : p 1 = 0
    · simp [projLine, h0, h1]
    · rw [h0, mul_zero, projLine_zero_left (mul_ne_zero hc h1), projLine_zero_left h1]
  · rw [projLine_ne_zero_left (mul_ne_zero hc h0), projLine_ne_zero_left h0]
    ext i
    fin_cases i
    · rfl
    · dsimp
      rw [_root_.mul_inv_rev, mul_assoc (p 0)⁻¹, ← mul_assoc c⁻¹, inv_mul_cancel₀ hc, one_mul]

private lemma projLine_eq_iff {u v : Fin 2 → ZMod 3} (hu : u ≠ 0) (hv : v ≠ 0) :
    projLine u = projLine v ↔ ∃ c : ZMod 3, v = c • u := by
  constructor
  · intro heq
    obtain ⟨a, ha, hua⟩ := projLine_eq_self_smul hu
    obtain ⟨b, -, hvb⟩ := projLine_eq_self_smul hv
    refine ⟨b * a⁻¹, ?_⟩
    calc
      v = b • projLine v := hvb
      _ = b • projLine u := by rw [heq]
      _ = (b * a⁻¹) • (a • projLine u) := by
            rw [smul_smul, mul_assoc, inv_mul_cancel₀ ha, mul_one]
      _ = (b * a⁻¹) • u := by rw [← hua]
  · rintro ⟨c, rfl⟩
    have hc : c ≠ 0 := fun h ↦ hv (by simp [h])
    exact (projLine_smul hc u).symm

private lemma projLine_mem_lines {p : Fin 2 → ZMod 3} (hp : p ≠ 0) :
    projLine p ∈ ({![0, 1], ![1, 0], ![1, 1], ![1, 2]} : Finset (Fin 2 → ZMod 3)) := by
  have hp_eq : p = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
  have h1 : (1 : ZMod 3) ≠ 0 := by decide
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have h2inv : (2 : ZMod 3)⁻¹ = 2 := inv_eq_of_mul_eq_one_left (by decide)
  rcases zmod3_cases (p 0) with h0 | h0 | h0 <;>
    rcases zmod3_cases (p 1) with h1' | h1' | h1' <;>
    rw [hp_eq, h0, h1']
  · exact absurd ((vec2_zero_iff p).mpr ⟨h0, h1'⟩) hp
  · rw [projLine_zero_left h1]; simp
  · rw [projLine_zero_left h2]; simp
  · rw [projLine_ne_zero_left h1, inv_one, one_mul]; simp
  · rw [projLine_ne_zero_left h1, inv_one, one_mul]; simp
  · rw [projLine_ne_zero_left h1, inv_one, one_mul]; simp
  · rw [projLine_ne_zero_left h2, h2inv, mul_zero]; simp
  · rw [projLine_ne_zero_left h2, h2inv, mul_one]; simp
  · rw [projLine_ne_zero_left h2, h2inv, show (2 : ZMod 3) * 2 = 1 by decide]; simp

private def shiftFin2 (t : Fin 9) : Fin 11 := ⟨t.1 + 2, Nat.add_lt_add_right t.2 2⟩

private lemma shiftFin2_inj : Function.Injective shiftFin2 := by
  intro a b hab
  exact Fin.ext (Nat.add_right_cancel (Fin.ext_iff.mp hab))

private lemma zero_ne_shiftFin2 (t : Fin 9) : (0 : Fin 11) ≠ shiftFin2 t :=
  Fin.ne_of_lt (Nat.zero_lt_succ _)

private lemma one_ne_shiftFin2 (t : Fin 9) : (1 : Fin 11) ≠ shiftFin2 t :=
  Fin.ne_of_lt (Nat.succ_lt_succ (Nat.zero_lt_succ _))

/-- **Bose's cap bound in `PG(3, 3)`**: any 11 vectors in `(Fin 4 → ZMod 3)` contain 3 linearly
dependent vectors (equivalently, no cap in `PG(3, 3)` has size `≥ 11`, and in particular `12`). -/
private theorem not_linearIndependent_eleven_PG3 (h : Fin 11 → (Fin 4 → ZMod 3))
    (h3 : ∀ i j k : Fin 11, i ≠ j → i ≠ k → j ≠ k →
      LinearIndependent (ZMod 3) ![h i, h j, h k]) : False := by
  let W : Submodule (ZMod 3) (Fin 4 → ZMod 3) := Submodule.span (ZMod 3) (Set.range ![h 0, h 1])
  have h01 : LinearIndependent (ZMod 3) ![h 0, h 1] :=
    linearIndependent_pair_of_triple (h3 0 1 2 (by decide) (by decide) (by decide))
  have hW_dim : Module.finrank (ZMod 3) W = 2 := by
    rw [finrank_span_eq_card h01, Fintype.card_fin]
  have hQ_dim : Module.finrank (ZMod 3) ((Fin 4 → ZMod 3) ⧸ W) = 2 := by
    have hrn := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_pi, Fintype.card_fin, hW_dim] at hrn
    omega
  let bQ : Module.Basis (Fin 2) (ZMod 3) ((Fin 4 → ZMod 3) ⧸ W) :=
    Module.finBasisOfFinrankEq (ZMod 3) ((Fin 4 → ZMod 3) ⧸ W) hQ_dim
  let lines : Finset (Fin 2 → ZMod 3) := {![0, 1], ![1, 0], ![1, 1], ![1, 2]}
  have hlines_card : lines.card ≤ 4 := by
    calc lines.card
        ≤ ({![1, 0], ![1, 1], ![1, 2]} : Finset (Fin 2 → ZMod 3)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ ({![1, 1], ![1, 2]} : Finset (Fin 2 → ZMod 3)).card + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ ≤ ({![1, 2]} : Finset (Fin 2 → ZMod 3)).card + 1 + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ = 4 := by simp
  let f : Fin 9 → Fin 2 → ZMod 3 := fun t ↦ projLine (bQ.repr (W.mkQ (h (shiftFin2 t))))
  have h_mkQ_nz : ∀ t : Fin 9,
      ((bQ.repr (W.mkQ (h (shiftFin2 t)))) : Fin 2 → ZMod 3) ≠ 0 := by
    intro t h0
    have h0' : bQ.repr (W.mkQ (h (shiftFin2 t))) = 0 := DFunLike.coe_injective h0
    have hmk0 : W.mkQ (h (shiftFin2 t)) = 0 :=
      bQ.repr.injective (h0' ▸ (map_zero bQ.repr).symm)
    have hiW : h (shiftFin2 t) ∈ W := (Submodule.Quotient.mk_eq_zero W).mp hmk0
    rw [Submodule.mem_span_range_iff_exists_fun] at hiW
    obtain ⟨c, hc⟩ := hiW
    rw [Fin.sum_univ_two] at hc
    have hlin : c 0 • h 0 + c 1 • h 1 + (-1 : ZMod 3) • h (shiftFin2 t) = 0 := by
      change c 0 • ![h 0, h 1] 0 + c 1 • ![h 0, h 1] 1 + (-1 : ZMod 3) • h (shiftFin2 t) = 0
      rw [hc]
      module
    have hdep := linearIndependent_three_ne_zero
      (h3 0 1 (shiftFin2 t) (by decide) (zero_ne_shiftFin2 t) (one_ne_shiftFin2 t))
      (c 0) (c 1) (-1) hlin
    exact one_ne_zero (neg_eq_zero.mp hdep.2.2)
  have hf_mem : ∀ t ∈ (Finset.univ : Finset (Fin 9)), f t ∈ lines := fun t _ ↦
    projLine_mem_lines (h_mkQ_nz t)
  have hpig : ∃ l ∈ lines, 2 < (Finset.univ.filter fun t : Fin 9 ↦ f t = l).card := by
    by_contra! hle
    have hsum : (∑ l ∈ lines, (Finset.univ.filter fun t : Fin 9 ↦ f t = l).card) ≤
        ∑ _l ∈ lines, 2 := Finset.sum_le_sum fun l hl ↦ hle l hl
    rw [Finset.sum_card_fiberwise_eq_card_filter,
      Finset.filter_true_of_mem hf_mem, Finset.card_univ, Fintype.card_fin,
      Finset.sum_const, smul_eq_mul] at hsum
    have hmul : lines.card * 2 ≤ 4 * 2 := Nat.mul_le_mul_right 2 hlines_card
    omega
  obtain ⟨l, _, hl⟩ := hpig
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hl
  have hS3 : ∃ t₁ t₂ t₃ : Fin 9, t₁ ∈ S ∧ t₂ ∈ S ∧ t₃ ∈ S ∧ t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃ := by
    rw [Finset.card_eq_three] at hS_card
    obtain ⟨t₁, t₂, t₃, h12, h13, h23, rfl⟩ := hS_card
    exact ⟨t₁, t₂, t₃, by simp, by simp, by simp, h12, h13, h23⟩
  obtain ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, h12, h13, h23⟩ := hS3
  have hf_eq : ∀ t ∈ S, f t = l := fun t ht ↦ (Finset.mem_filter.mp (hS_sub ht)).2
  let i₁ : Fin 11 := shiftFin2 t₁
  let i₂ : Fin 11 := shiftFin2 t₂
  let i₃ : Fin 11 := shiftFin2 t₃
  have hrepr12 : ∃ c : ZMod 3,
      ((bQ.repr (W.mkQ (h i₂))) : Fin 2 → ZMod 3) =
        c • ((bQ.repr (W.mkQ (h i₁))) : Fin 2 → ZMod 3) :=
    (projLine_eq_iff (h_mkQ_nz t₁) (h_mkQ_nz t₂)).mp
      ((hf_eq t₁ ht₁).trans (hf_eq t₂ ht₂).symm)
  have hrepr13 : ∃ c : ZMod 3,
      ((bQ.repr (W.mkQ (h i₃))) : Fin 2 → ZMod 3) =
        c • ((bQ.repr (W.mkQ (h i₁))) : Fin 2 → ZMod 3) :=
    (projLine_eq_iff (h_mkQ_nz t₁) (h_mkQ_nz t₃)).mp
      ((hf_eq t₁ ht₁).trans (hf_eq t₃ ht₃).symm)
  obtain ⟨c₂, hc₂⟩ := hrepr12
  obtain ⟨c₃, hc₃⟩ := hrepr13
  let V : Submodule (ZMod 3) (Fin 4 → ZMod 3) :=
    Submodule.span (ZMod 3) (Set.range ![h 0, h 1, h i₁])
  have hV_dim : Module.finrank (ZMod 3) V = 3 := by
    rw [finrank_span_eq_card
      (h3 0 1 i₁ (by decide) (zero_ne_shiftFin2 t₁) (one_ne_shiftFin2 t₁)), Fintype.card_fin]
  have hW_le_V : W ≤ V := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨r, rfl⟩
    fin_cases r
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
  have mem_V_of_smul : ∀ y : Fin 4 → ZMod 3, ∀ c : ZMod 3,
      ((bQ.repr (W.mkQ y)) : Fin 2 → ZMod 3) =
        c • ((bQ.repr (W.mkQ (h i₁))) : Fin 2 → ZMod 3) → y ∈ V := by
    intro y c hyc
    have hyc' : bQ.repr (W.mkQ y) = c • bQ.repr (W.mkQ (h i₁)) := DFunLike.coe_injective hyc
    have hq : W.mkQ y = c • W.mkQ (h i₁) := bQ.repr.injective (by simpa using hyc')
    rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hq
    have hsub : y - c • h i₁ ∈ V := hW_le_V hq
    have hi₁V : c • h i₁ ∈ V := V.smul_mem c (Submodule.subset_span ⟨2, rfl⟩)
    simpa using V.add_mem hsub hi₁V
  let w : Fin 5 → V := ![
    ⟨h 0, Submodule.subset_span ⟨0, rfl⟩⟩,
    ⟨h 1, Submodule.subset_span ⟨1, rfl⟩⟩,
    ⟨h i₁, Submodule.subset_span ⟨2, rfl⟩⟩,
    ⟨h i₂, mem_V_of_smul (h i₂) c₂ hc₂⟩,
    ⟨h i₃, mem_V_of_smul (h i₃) c₃ hc₃⟩]
  let idx : Fin 5 → Fin 11 := ![(0 : Fin 11), 1, i₁, i₂, i₃]
  have h01_fin : (0 : Fin 11) ≠ 1 := by decide
  have hi12 : i₁ ≠ i₂ := shiftFin2_inj.ne h12
  have hi13 : i₁ ≠ i₃ := shiftFin2_inj.ne h13
  have hi23 : i₂ ≠ i₃ := shiftFin2_inj.ne h23
  have hidx : idx.Injective := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab h01_fin
    · exact absurd hab (zero_ne_shiftFin2 t₁)
    · exact absurd hab (zero_ne_shiftFin2 t₂)
    · exact absurd hab (zero_ne_shiftFin2 t₃)
    · exact absurd hab h01_fin.symm
    · rfl
    · exact absurd hab (one_ne_shiftFin2 t₁)
    · exact absurd hab (one_ne_shiftFin2 t₂)
    · exact absurd hab (one_ne_shiftFin2 t₃)
    · exact absurd hab.symm (zero_ne_shiftFin2 t₁)
    · exact absurd hab.symm (one_ne_shiftFin2 t₁)
    · rfl
    · exact absurd hab hi12
    · exact absurd hab hi13
    · exact absurd hab.symm (zero_ne_shiftFin2 t₂)
    · exact absurd hab.symm (one_ne_shiftFin2 t₂)
    · exact absurd hab.symm hi12
    · rfl
    · exact absurd hab hi23
    · exact absurd hab.symm (zero_ne_shiftFin2 t₃)
    · exact absurd hab.symm (one_ne_shiftFin2 t₃)
    · exact absurd hab.symm hi13
    · exact absurd hab.symm hi23
    · rfl
  refine not_linearIndependent_five_PG2 hV_dim w fun a b c hab hac hbc ↦ ?_
  have hli := h3 (idx a) (idx b) (idx c) (hidx.ne hab) (hidx.ne hac) (hidx.ne hbc)
  have hw_coe : ∀ r : Fin 5, (w r : Fin 4 → ZMod 3) = h (idx r) := fun r ↦ by
    fin_cases r <;> rfl
  have hfun : V.subtype ∘ ![w a, w b, w c] = ![h (idx a), h (idx b), h (idx c)] := by
    ext r x
    fin_cases r <;> simp [hw_coe]
  have hli' : LinearIndependent (ZMod 3) (V.subtype ∘ ![w a, w b, w c]) := by
    rw [hfun]
    exact hli
  exact hli'.of_comp V.subtype

private theorem linearIndependent_triple_of_linearIndepOn {F ι V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {f : ι → V} {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hli : LinearIndepOn F f {i, j, k}) :
    LinearIndependent F ![f i, f j, f k] := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let g : ι → F :=
    fun x ↦ if x = i then c 0 else if x = j then c 1 else if x = k then c 2 else 0
  let s : Finset ι := insert i (insert j {k})
  have hs_coe : (s : Set ι) = {i, j, k} := by
    ext x
    simp [s]
  have hsum_fin : ∑ x ∈ s, g x • f x = 0 := by
    rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
      Finset.sum_singleton]
    have hgi : g i = c 0 := by simp [g]
    have hgj : g j = c 1 := by simp [g, hij.symm]
    have hgk : g k = c 2 := by simp [g, hik.symm, hjk.symm]
    rw [hgi, hgj, hgk, ← add_assoc]
    simpa [Fin.sum_univ_three] using hc
  rw [linearIndepOn_iff'] at hli
  have hg := hli s g hs_coe.le hsum_fin
  intro r
  fin_cases r
  · simpa [g] using hg i (by simp [s])
  · simpa [g, hij.symm] using hg j (by simp [s])
  · simpa [g, hik.symm, hjk.symm] using hg k (by simp [s])

private def castFin11To12 (i : Fin 11) : Fin 12 := ⟨i.1, Nat.lt_succ_of_lt i.2⟩

private lemma castFin11To12_inj : Function.Injective castFin11To12 := by
  intro a b hab
  exact Fin.ext (congrArg (fun x : Fin 12 ↦ x.1) hab)

/-- No ternary `[12, 8, 4]` linear code exists over `ZMod 3` (Bose's `PG(3, 3)` cap bound). -/
theorem not_exists_linearCode_zmod_three_12_8_4 (D : LinearCode (ZMod 3) (Fin 12))
    (hDk : Module.finrank (ZMod 3) D = 8) :
    (D : Set (Fin 12 → ZMod 3)).hammingMinDist ≤ 3 := by
  by_contra! h4
  have h4' : 4 ≤ (D : Set (Fin 12 → ZMod 3)).hammingMinDist := h4
  have hD0 : D ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hDk
    omega
  obtain ⟨H, hH, _⟩ := LinearCode.exists_isParityCheckMatrix D
  have hH_dim : Fintype.card (Fin 12) - Module.finrank (ZMod 3) D = 4 := by
    rw [Fintype.card_fin]
    omega
  let e := finCongr hH_dim
  let H4 : Matrix (Fin 4) (Fin 12) (ZMod 3) := H.submatrix e.symm id
  have hH4 : D.IsParityCheckMatrix H4 := by
    rw [LinearCode.isParityCheckMatrix_iff_mem]
    intro x
    rw [(LinearCode.isParityCheckMatrix_iff_mem.mp hH) x]
    constructor
    · intro hx0
      ext i
      exact congrFun hx0 (e.symm i)
    · intro hx0
      ext i
      have h1 := congrFun hx0 (e i)
      dsimp only [H4, e] at h1
      simpa [Matrix.mulVec, dotProduct] using h1
  have hcol :=
    (LinearCode.le_hammingMinDist_iff_linearIndepOn_col hD0 hH4 (by decide)).mp h4'
  refine not_linearIndependent_eleven_PG3 (fun i : Fin 11 ↦ H4.col (castFin11To12 i)) ?_
  intro i j k hij hik hjk
  have hij' : castFin11To12 i ≠ castFin11To12 j := castFin11To12_inj.ne hij
  have hik' : castFin11To12 i ≠ castFin11To12 k := castFin11To12_inj.ne hik
  have hjk' : castFin11To12 j ≠ castFin11To12 k := castFin11To12_inj.ne hjk
  have hcard : ({castFin11To12 i, castFin11To12 j, castFin11To12 k} : Set (Fin 12)).ncard < 4 := by
    calc ({castFin11To12 i, castFin11To12 j, castFin11To12 k} : Set (Fin 12)).ncard
        ≤ ({castFin11To12 j, castFin11To12 k} : Set (Fin 12)).ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ ({castFin11To12 k} : Set (Fin 12)).ncard + 1 + 1 := by
          gcongr; exact Set.ncard_insert_le _ _
      _ < 4 := by simp
  exact linearIndependent_triple_of_linearIndepOn hij' hik' hjk' (hcol _ hcard)

end CapBound

end Papers.arxiv_2205_08964
