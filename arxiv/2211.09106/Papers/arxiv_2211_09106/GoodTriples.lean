module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinrui Jia, Ola Svensson, Weiqiang Yuan,
   "The Exact Bipartite Matching Polytope Has Exponential Extension Complexity",
   arXiv:2211.09106, https://arxiv.org/abs/2211.09106. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09106.GoodPermutations
public import Papers.arxiv_2211_09106.Partitions
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contributions of Good Triples (Section 4.5)

This module formalizes Section 4.5 (`subsec:good`, `parts/proof.tex:409-908`) of `arXiv:2211.09106`
unconditionally under standard Lean axioms:

* Lifting permutations of `C` (`Fin (4 * k + 3)`) into `Equiv.Perm (Fin (nParam k m))` while
  fixing all `A`-blocks and `B`-blocks.
* **Lemma `lem:not_both_good`** (`parts/proof.tex:457-761`): two triples on the same partition
  `T` whose sets `H, H'` satisfy the `L_B`-separation condition on two pairs in `H' \ H` cannot
  both be good for a rectangle disjoint from `1`-violation entries.
* **Good-triples fraction bound (`eqn:prob_good`)** (`parts/proof.tex:451`): for a family of good
  permutations from Lemma `lem:goodpermutations`, at most a `10 / k^2` fraction of triples
  associated with any ordered `(T, C)` are good.
* **Good-triples contribution bound (`eqn:good`)** (`parts/proof.tex:393`): the total contribution
  of good triples to `μ₃(R)` is at most `(20 / k^2) * μ_{4k+3}(R)`.

## Main definitions

* `Papers.arxiv_2211_09106.liftC`: lift a permutation `ρ : Equiv.Perm (Fin (4 * k + 3))` to
  `Equiv.Perm (Fin (nParam k m))` acting on `C` and fixing `A` and `B`.
* `Papers.arxiv_2211_09106.rearrangeC`: canonical rearrangement of `F = {0, …, 2k + 2}` placing
  a triple `t` into `H = {0, 1, 2}` and ordering `F \ t` by `σ_t` into `D₁ = {3, …, 2k + 2}`,
  fixing `D₂ = {2k + 3, …, 4k + 2}`.

## Main results

* `Papers.arxiv_2211_09106.lemma_not_both_good`: Lemma `lem:not_both_good`.
* `Papers.arxiv_2211_09106.prob_good_le`: Equation `eqn:prob_good` (`≤ 10 / k^2`).
* `Papers.arxiv_2211_09106.good_triples_bound`: Equation `eqn:good`
  (`≤ (20 / k^2) * μ_{4k+3}(R)`).
-/

public section

namespace Papers.arxiv_2211_09106

open Finset

/-- Lift a local permutation `ρ` on `C` (`Fin (4 * k + 3)`) to `Equiv.Perm (Fin (nParam k m))`,
fixing all `A`-blocks and `B`-blocks. -/
def liftC {k : ℕ} (hk : 0 < k) (m : ℕ) (ρ : Equiv.Perm (Fin (4 * k + 3))) :
    Equiv.Perm (Fin (nParam k m)) :=
  (slotEquiv hk m).symm.trans
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) ρ)).trans (slotEquiv hk m))

/-- Action of `liftC` on `SlotSum k m`. -/
theorem liftC_slot {k : ℕ} (hk : 0 < k) (m : ℕ) (ρ : Equiv.Perm (Fin (4 * k + 3)))
    (s : SlotSum k m) :
    liftC hk m ρ (slotEquiv hk m s) =
      slotEquiv hk m (match s with
        | .inl p => .inl p
        | .inr (.inl p) => .inr (.inl p)
        | .inr (.inr j) => .inr (.inr (ρ j))) := by
  rcases s with p | p | j <;> simp [liftC]

/-- Pullback of a local labeling `LC` along a permutation `ρ` on `C`:
`buildLabeling ((liftC ρ).trans τ) bitsA LC = buildLabeling τ bitsA (pullbackL ρ LC)`. -/
def pullbackL {n : ℕ} (ρ : Equiv.Perm (Fin n)) (LC : Labeling n) : Labeling n where
  u j := LC.u (ρ.symm j)
  v j := LC.v (ρ.symm j)

/-- Conjugating `buildLabeling` by `liftC hk m ρ` pulls `LC` back along `ρ`. -/
theorem buildLabeling_liftC {k : ℕ} (hk : 0 < k) {m : ℕ}
    (τ : Equiv.Perm (Fin (nParam k m))) (ρ : Equiv.Perm (Fin (4 * k + 3)))
    (bitsA : Fin m → Fin (4 * k) → Bool) (LC : Labeling (4 * k + 3)) :
    buildLabeling hk ((liftC hk m ρ).trans τ) bitsA LC =
      buildLabeling hk τ bitsA (pullbackL ρ LC) := by
  ext x
  · set s := (slotEquiv hk m).symm (τ.symm x)
    have hx : x = τ (slotEquiv hk m s) := by simp [s]
    rw [hx]
    let s' : SlotSum k m := match s with
      | .inl p => .inl p | .inr (.inl p) => .inr (.inl p)
      | .inr (.inr j) => .inr (.inr (ρ.symm j))
    have harg : ((liftC hk m ρ).trans τ) (slotEquiv hk m s') = τ (slotEquiv hk m s) := by
      rcases s with p | p | j <;> simp [s', liftC_slot]
    have h1 := buildLabeling_u_slot hk ((liftC hk m ρ).trans τ) bitsA LC s'
    have h2 := buildLabeling_u_slot hk τ bitsA (pullbackL ρ LC) s
    rw [harg] at h1
    rw [h1, h2]
    rcases s with ⟨i, j⟩ | ⟨i, j⟩ | j <;> rfl
  · set s := (slotEquiv hk m).symm (τ.symm x)
    have hx : x = τ (slotEquiv hk m s) := by simp [s]
    rw [hx]
    let s' : SlotSum k m := match s with
      | .inl p => .inl p | .inr (.inl p) => .inr (.inl p)
      | .inr (.inr j) => .inr (.inr (ρ.symm j))
    have harg : ((liftC hk m ρ).trans τ) (slotEquiv hk m s') = τ (slotEquiv hk m s) := by
      rcases s with p | p | j <;> simp [s', liftC_slot]
    have h1 := buildLabeling_v_slot hk ((liftC hk m ρ).trans τ) bitsA LC s'
    have h2 := buildLabeling_v_slot hk τ bitsA (pullbackL ρ LC) s
    rw [harg] at h1
    rw [h1, h2]
    rcases s with ⟨i, j⟩ | ⟨i, j⟩ | j <;> rfl

/-- `m4k3Local` is completely invariant under `liftC hk m ρ` for any `ρ : Equiv.Perm (Fin (4*k+3))`.
-/
theorem buildMatching_liftC_m4k3 {k : ℕ} (hk : 0 < k) {m : ℕ}
    (τ : Equiv.Perm (Fin (nParam k m))) (ρ : Equiv.Perm (Fin (4 * k + 3)))
    (πB : Fin m → Equiv.Perm (Fin (4 * k))) :
    buildMatching hk ((liftC hk m ρ).trans τ) πB (m4k3Local k) =
      buildMatching hk τ πB (m4k3Local k) := by
  refine PerfectMatching.ext (Equiv.ext fun x ↦ ?_) (funext fun x ↦ ?_)
  · set s := (slotEquiv hk m).symm (τ.symm x)
    have hx : x = τ (slotEquiv hk m s) := by simp [s]
    rw [hx]
    let s' : SlotSum k m := match s with
      | .inl p => .inl p | .inr (.inl p) => .inr (.inl p)
      | .inr (.inr j) => .inr (.inr (ρ.symm j))
    have harg : ((liftC hk m ρ).trans τ) (slotEquiv hk m s') = τ (slotEquiv hk m s) := by
      rcases s with p | p | j <;> simp [s', liftC_slot]
    have h1 := buildMatching_perm_slot hk ((liftC hk m ρ).trans τ) πB (m4k3Local k) s'
    have h2 := buildMatching_perm_slot hk τ πB (m4k3Local k) s
    rw [harg] at h1
    rw [h1, h2]
    rcases s with ⟨i, j⟩ | ⟨i, j⟩ | j <;> simp [s', liftC_slot]
  · set s := (slotEquiv hk m).symm (τ.symm x)
    have hx : x = τ (slotEquiv hk m s) := by simp [s]
    rw [hx]
    let s' : SlotSum k m := match s with
      | .inl p => .inl p | .inr (.inl p) => .inr (.inl p)
      | .inr (.inr j) => .inr (.inr (ρ.symm j))
    have harg : ((liftC hk m ρ).trans τ) (slotEquiv hk m s') = τ (slotEquiv hk m s) := by
      rcases s with p | p | j <;> simp [s', liftC_slot]
    have h1 := buildMatching_color_slot hk ((liftC hk m ρ).trans τ) πB (m4k3Local k) s'
    have h2 := buildMatching_color_slot hk τ πB (m4k3Local k) s
    rw [harg] at h1
    rw [h1, h2]
    rcases s with ⟨i, j⟩ | ⟨i, j⟩ | j <;> simp [s']

/-- **Lemma `lem:not_both_good` (`parts/proof.tex:457-761`)**:
let `R = (uM, vL)` be a rectangle disjoint from `1`-violation entries, and let `τ₁` and
`τ₂ = (liftC hk m ρ).trans τ₁` be two triples on the same partition `T` (`A`, `B`, and unordered
`C` identical). If `x₁, x₂ ∈ {ρ 0, ρ 1, ρ 2}` (i.e., two pairs in `H' \ H`) lie in `D`
(`3 ≤ x₁.val`, `3 ≤ x₂.val`) and satisfy `lbBit k (x₁ - 3) ≠ lbBit k (x₂ - 3)`
(i.e., `L_B(D)(v₁) ≠ L_B(D)(v₂)`), then `τ₁` and `τ₂` cannot both be good. -/
theorem lemma_not_both_good {k : ℕ} (hk : 0 < k) {m : ℕ}
    {uM : OddRedMatching (nParam k m) → Bool} {vL : ValidLabeling (nParam k m) → Bool}
    (hNo1 : ∀ M L, uM M = true → vL L = true → violationCount M.1 L.1 ≠ 1)
    {ε : ℝ} (hε : 0 < ε)
    (τ₁ : Equiv.Perm (Fin (nParam k m))) (ρ : Equiv.Perm (Fin (4 * k + 3)))
    {x₁ x₂ : Fin (4 * k + 3)}
    (hx₁_H' : (ρ.symm x₁).val < 3) (hx₂_H' : (ρ.symm x₂).val < 3)
    (hx₁_D : 3 ≤ x₁.val) (hx₂_D : 3 ≤ x₂.val)
    (hdiff : lbBit k ⟨x₁.val - 3, by omega⟩ ≠ lbBit k ⟨x₂.val - 3, by omega⟩)
    (hgood₁ : IsGood hk uM vL ε τ₁)
    (hgood₂ : IsGood hk uM vL ε ((liftC hk m ρ).trans τ₁)) : False := by
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  have hxne : x₁ ≠ x₂ := fun h ↦ by
    apply hdiff
    subst h
    rfl
  -- Step 1: Construct `L'₂` (in `τ₂`'s coordinates): `(1, 0)` on `H'`, `(1, 1)` on `D'`.
  let L'₂ : Labeling (4 * k + 3) :=
    { u := fun _ ↦ true
      v := fun j ↦ decide (3 ≤ j.val) }
  have hL'₂_cons : IsConsistentLocalL k L'₂ := by
    rw [isConsistentLocalL_iff]
    refine ⟨fun j ↦ ?_, fun r ↦ ?_⟩
    · simp [L'₂]
    · simp [L'₂]
  have hpL_pos : 0 < pL hk vL ((liftC hk m ρ).trans τ₁) L'₂
      (isOddParityValid_of_consistentLocalL hL'₂_cons) := by
    have hgt := ((isLGood_iff hk vL ε _).mp ((isGood_iff hk uM vL ε _).mp hgood₂).2 L'₂ hL'₂_cons).1
    have hinv_pos : (0 : ℝ) < 1 / (1 + ε) := one_div_pos.mpr h1ε
    nlinarith
  have hcardL_pos : 0 < (Finset.univ.filter fun bitsA : Fin m → Fin (4 * k) → Bool ↦
      vL ⟨buildLabeling hk ((liftC hk m ρ).trans τ₁) bitsA L'₂,
        buildLabeling_isOddParityValid hk _ bitsA
          (isOddParityValid_of_consistentLocalL hL'₂_cons)⟩ = true).card := by
    by_contra h0
    have h0' : (Finset.univ.filter fun bitsA : Fin m → Fin (4 * k) → Bool ↦
        vL ⟨buildLabeling hk ((liftC hk m ρ).trans τ₁) bitsA L'₂,
          buildLabeling_isOddParityValid hk _ bitsA
            (isOddParityValid_of_consistentLocalL hL'₂_cons)⟩ = true).card = 0 := by omega
    rw [pL_eq_card_div, h0'] at hpL_pos
    simp at hpL_pos
  rcases Finset.card_pos.mp hcardL_pos with ⟨bitsA, hbitsA⟩
  have hvL_true : vL ⟨buildLabeling hk ((liftC hk m ρ).trans τ₁) bitsA L'₂,
      buildLabeling_isOddParityValid hk _ bitsA
        (isOddParityValid_of_consistentLocalL hL'₂_cons)⟩ = true :=
    (Finset.mem_filter.mp hbitsA).2
  -- Step 2: Construct `M'₁` (in `τ₁`'s coordinates): swap `x₁ ↔ x₂` with blue, fix all else red.
  let M'₁ : PerfectMatching (4 * k + 3) :=
    { perm := Equiv.swap x₁ x₂
      color := fun x ↦ if x = x₁ ∨ x = x₂ then .blue else .red }
  have hM'₁_cons : IsConsistentLocalM k M'₁ := by
    rw [isConsistentLocalM_iff]
    refine ⟨fun j ↦ ?_, fun r ↦ ?_⟩
    · have hj1 : (⟨j.val, by omega⟩ : Fin (4 * k + 3)) ≠ x₁ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hj2 : (⟨j.val, by omega⟩ : Fin (4 * k + 3)) ≠ x₂ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      exact ⟨Equiv.swap_apply_of_ne_of_ne hj1 hj2, by simp [M'₁, hj1, hj2]⟩
    · let xr : Fin (4 * k + 3) := ⟨3 + r.val, by omega⟩
      by_cases h1 : xr = x₁
      · refine ⟨⟨x₂.val - 3, by omega⟩, ?_, ?_⟩
        · have hx₂_eq : (⟨3 + (x₂.val - 3), by omega⟩ : Fin (4 * k + 3)) = x₂ :=
            Fin.ext (by dsimp; omega)
          rw [hx₂_eq]
          change Equiv.swap x₁ x₂ xr = x₂
          rw [h1, Equiv.swap_apply_left]
        · have hr_eq : r = ⟨x₁.val - 3, by omega⟩ := by
            have := congrArg Fin.val h1; dsimp only [xr] at this; ext; dsimp; omega
          change (if xr = x₁ ∨ xr = x₂ then Color.blue else Color.red) = _
          simp only [h1, true_or, ↓reduceIte, lbColor_eq_ite, hr_eq, hdiff]
      · by_cases h2 : xr = x₂
        · refine ⟨⟨x₁.val - 3, by omega⟩, ?_, ?_⟩
          · have hx₁_eq : (⟨3 + (x₁.val - 3), by omega⟩ : Fin (4 * k + 3)) = x₁ :=
              Fin.ext (by dsimp; omega)
            rw [hx₁_eq]
            change Equiv.swap x₁ x₂ xr = x₁
            rw [h2, Equiv.swap_apply_right]
          · have hr_eq : r = ⟨x₂.val - 3, by omega⟩ := by
              have := congrArg Fin.val h2; dsimp only [xr] at this; ext; dsimp; omega
            change (if xr = x₁ ∨ xr = x₂ then Color.blue else Color.red) = _
            simp only [h2, or_true, ↓reduceIte, lbColor_eq_ite, hr_eq, Ne.symm hdiff]
        · refine ⟨r, ?_, ?_⟩
          · exact Equiv.swap_apply_of_ne_of_ne h1 h2
          · change (if xr = x₁ ∨ xr = x₂ then Color.blue else Color.red) = _
            simp [h1, h2, lbColor_eq_ite]
  have hpM_pos : 0 < pM hk uM τ₁ M'₁ (isOddRed_of_consistentLocalM hM'₁_cons) := by
    have hgt := ((isMGood_iff hk uM ε _).mp ((isGood_iff hk uM vL ε _).mp hgood₁).1 M'₁ hM'₁_cons).1
    have hinv_pos : (0 : ℝ) < 1 / (1 + ε) := one_div_pos.mpr h1ε
    nlinarith
  have hcardM_pos : 0 < (Finset.univ.filter fun πB : Fin m → Equiv.Perm (Fin (4 * k)) ↦
      uM ⟨buildMatching hk τ₁ πB M'₁, buildMatching_isOddRed hk τ₁ πB
        (isOddRed_of_consistentLocalM hM'₁_cons)⟩ = true).card := by
    by_contra h0
    have h0' : (Finset.univ.filter fun πB : Fin m → Equiv.Perm (Fin (4 * k)) ↦
        uM ⟨buildMatching hk τ₁ πB M'₁, buildMatching_isOddRed hk τ₁ πB
          (isOddRed_of_consistentLocalM hM'₁_cons)⟩ = true).card = 0 := by
      omega
    rw [pM_eq_card_div, h0'] at hpM_pos
    simp at hpM_pos
  rcases Finset.card_pos.mp hcardM_pos with ⟨πB, hπB⟩
  have huM_true : uM ⟨buildMatching hk τ₁ πB M'₁,
      buildMatching_isOddRed hk τ₁ πB (isOddRed_of_consistentLocalM hM'₁_cons)⟩ = true :=
    (Finset.mem_filter.mp hπB).2
  -- Step 3: Compute `violationCount M L = 1`!
  let M_fin : OddRedMatching (nParam k m) :=
    ⟨buildMatching hk τ₁ πB M'₁,
      buildMatching_isOddRed hk τ₁ πB (isOddRed_of_consistentLocalM hM'₁_cons)⟩
  let L_fin : ValidLabeling (nParam k m) :=
    ⟨buildLabeling hk ((liftC hk m ρ).trans τ₁) bitsA L'₂,
      buildLabeling_isOddParityValid hk _ bitsA
        (isOddParityValid_of_consistentLocalL hL'₂_cons)⟩
  have hviol_eq : violationCount M_fin.1 L_fin.1 = violationCount M'₁ (pullbackL ρ L'₂) := by
    change violationCount (buildMatching hk τ₁ πB M'₁)
      (buildLabeling hk ((liftC hk m ρ).trans τ₁) bitsA L'₂) = _
    rw [buildLabeling_liftC]
    exact violationCount_build hk τ₁ πB M'₁ bitsA (pullbackL ρ L'₂)
  have hviol_one : violationCount M'₁ (pullbackL ρ L'₂) = 1 := by
    -- Let `x₃` be the unique third element of `{ρ 0, ρ 1, ρ 2} \ {x₁, x₂}`
    have hfilt : (Finset.univ.filter fun x : Fin (4 * k + 3) ↦
        (pullbackL ρ L'₂).violates (M'₁.edge x)) =
        (Finset.univ.filter fun x : Fin (4 * k + 3) ↦ (ρ.symm x).val < 3) \ {x₁, x₂} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, Labeling.violates_iff,
        PerfectMatching.edge_v, PerfectMatching.edge_c, pullbackL, L'₂, M'₁]
      by_cases h1 : x = x₁
      · subst h1
        have hfalse : decide (3 ≤ (ρ.symm x₂).val) = false := by
          simp; omega
        simp [Equiv.swap_apply_left, hfalse]
      · by_cases h2 : x = x₂
        · subst h2
          have hfalse : decide (3 ≤ (ρ.symm x₁).val) = false := by
            simp; omega
          simp [Equiv.swap_apply_right, hfalse]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          simp only [h1, h2, or_self, ↓reduceIte, reduceCtorEq, and_false, false_or, and_true,
            not_false_eq_true, and_true]
          by_cases h3 : (ρ.symm x).val < 3
          · simp [h3, show ¬ (3 ≤ (ρ.symm x).val) by omega]
          · simp [h3, show 3 ≤ (ρ.symm x).val by omega]
    rw [violationCount_eq_card, hfilt]
    have hcard3 : (Finset.univ.filter fun x : Fin (4 * k + 3) ↦ (ρ.symm x).val < 3).card = 3 := by
      refine Eq.trans ?_ (Finset.card_range 3)
      refine Finset.card_bij (fun x _ ↦ (ρ.symm x).val) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      · intro a _ b _ h; exact ρ.symm.injective (Fin.ext h)
      · intro a ha
        have ha' : a < 3 := Finset.mem_range.mp ha
        refine ⟨ρ ⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp [ha']
        · simp
    have hsub : ({x₁, x₂} : Finset (Fin (4 * k + 3))) ⊆
        Finset.univ.filter fun x : Fin (4 * k + 3) ↦ (ρ.symm x).val < 3 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁_H'⟩
      · rw [Finset.mem_singleton.mp hx2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₂_H'⟩
    rw [Finset.card_sdiff_of_subset hsub, hcard3, Finset.card_pair hxne]
  exact hNo1 M_fin L_fin huM_true hvL_true (hviol_eq.trans hviol_one)

/-- Rearrangement of `F = Fin (2 * k + 3)` placing a triple `t` into `{0, 1, 2}` and ordering
`F \ t` via `σ : ({x // x ∉ t.1} ≃ Fin (2 * k))` into `{3, …, 2k + 2}` (`parts/proof.tex:425-427`).
-/
noncomputable def rearrangeF {k : ℕ} (t : Triple (2 * k + 3))
    (σ : { x : Fin (2 * k + 3) // x ∉ t.1 } ≃ Fin (2 * k)) :
    Equiv.Perm (Fin (2 * k + 3)) := by
  classical
  let eT : Fin 3 ≃ { x : Fin (2 * k + 3) // x ∈ t.1 } :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, t.2])).symm
  exact
    { toFun := fun j ↦
        if h : j.val < 3 then (eT ⟨j.val, h⟩).1
        else (σ.symm ⟨j.val - 3, by omega⟩).1
      invFun := fun x ↦
        if hx : x ∈ t.1 then ⟨(eT.symm ⟨x, hx⟩).val, by omega⟩
        else ⟨3 + (σ ⟨x, hx⟩).val, by omega⟩
      left_inv := fun j ↦ by
        by_cases h : j.val < 3
        · simp only [h, (eT ⟨j.val, h⟩).2, ↓reduceDIte]
          ext
          simp
        · simp only [h, (σ.symm ⟨j.val - 3, by omega⟩).2, ↓reduceDIte]
          ext
          simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
          omega
      right_inv := fun x ↦ by
        by_cases hx : x ∈ t.1
        · simp only [hx, (eT.symm ⟨x, hx⟩).isLt, ↓reduceDIte]
          simp
        · simp only [hx, show ¬ (3 + (σ ⟨x, hx⟩).val < 3) by omega, ↓reduceDIte]
          have hfin : (⟨3 + (σ ⟨x, hx⟩).val - 3, by omega⟩ : Fin (2 * k)) = σ ⟨x, hx⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfin]
          simp }

/-- Under `(rearrangeF t σ).symm`, an element `x` lies in `{0, 1, 2}` iff `x ∈ t.1`. -/
theorem rearrangeF_symm_lt_three_iff {k : ℕ} (t : Triple (2 * k + 3))
    (σ : { x : Fin (2 * k + 3) // x ∉ t.1 } ≃ Fin (2 * k)) (x : Fin (2 * k + 3)) :
    ((rearrangeF t σ).symm x).val < 3 ↔ x ∈ t.1 := by
  classical
  unfold rearrangeF
  simp only [Equiv.coe_fn_symm_mk]
  by_cases hx : x ∈ t.1
  · simp [hx]
  · simp [hx]

/-- Under `(rearrangeF t σ).symm`, any `x ∉ t.1` maps to `3 + (σ ⟨x, hx⟩).val`. -/
theorem rearrangeF_symm_notMem {k : ℕ} (t : Triple (2 * k + 3))
    (σ : { x : Fin (2 * k + 3) // x ∉ t.1 } ≃ Fin (2 * k))
    {x : Fin (2 * k + 3)} (hx : x ∉ t.1) :
    ((rearrangeF t σ).symm x).val = 3 + (σ ⟨x, hx⟩).val := by
  classical
  unfold rearrangeF
  simp [hx]

/-- Extend `rearrangeF t σ` on `F = {0, …, 2k + 2}` by the identity on `D₂ = {2k + 3, …, 4k + 2}`
to obtain a permutation `rearrangeC t σ` of `C = Fin (4 * k + 3)`. -/
noncomputable def rearrangeC {k : ℕ} (t : Triple (2 * k + 3))
    (σ : { x : Fin (2 * k + 3) // x ∉ t.1 } ≃ Fin (2 * k)) :
    Equiv.Perm (Fin (4 * k + 3)) where
  toFun j :=
    if h : j.val < 2 * k + 3 then ⟨(rearrangeF t σ ⟨j.val, h⟩).val, by omega⟩ else j
  invFun j :=
    if h : j.val < 2 * k + 3 then ⟨((rearrangeF t σ).symm ⟨j.val, h⟩).val, by omega⟩ else j
  left_inv j := by
    by_cases h : j.val < 2 * k + 3
    · simp only [h, (rearrangeF t σ ⟨j.val, h⟩).isLt, ↓reduceDIte]
      ext
      simp
    · simp [h]
  right_inv j := by
    by_cases h : j.val < 2 * k + 3
    · simp only [h, ((rearrangeF t σ).symm ⟨j.val, h⟩).isLt, ↓reduceDIte]
      ext
      simp
    · simp [h]

/-- `rearrangeC t σ` preserves the split `j.val < 2 * k + 3` (i.e. fixes `F` setwise and `D₂`
pointwise), so `l4k3Local k` is invariant under `pullbackL (rearrangeC t σ)`. -/
theorem pullbackL_rearrangeC_l4k3 {k : ℕ} (t : Triple (2 * k + 3))
    (σ : { x : Fin (2 * k + 3) // x ∉ t.1 } ≃ Fin (2 * k)) :
    pullbackL (rearrangeC t σ) (l4k3Local k) = l4k3Local k := by
  ext j
  · simp only [pullbackL, l4k3Local_u, rearrangeC, Equiv.coe_fn_symm_mk]
    by_cases h : j.val < 2 * k + 3
    · simp [h]
    · simp [h]
  · simp only [pullbackL, l4k3Local_v, rearrangeC, Equiv.coe_fn_symm_mk]
    by_cases h : j.val < 2 * k + 3
    · simp [h, show ¬ (2 * k + 3 ≤ ((rearrangeF t σ).symm ⟨j.val, h⟩).val) by omega,
        show ¬ (2 * k + 3 ≤ j.val) by omega]
    · simp [h, show 2 * k + 3 ≤ j.val by omega]

/-- `pM` at `m4k3Local` is unchanged under `liftC hk m (rearrangeC t σ)`. -/
theorem pM_rearrange_m4k3 {k : ℕ} (hk : 0 < k) {m : ℕ}
    (uM : OddRedMatching (nParam k m) → Bool) (τ : Equiv.Perm (Fin (nParam k m)))
    (t : Triple (2 * k + 3)) (σ : { x : Fin (2 * k + 3) // x ∉ t.1 } ≃ Fin (2 * k)) :
    pM hk uM ((liftC hk m (rearrangeC t σ)).trans τ) (m4k3Local k) (m4k3Local_isOddRed k) =
      pM hk uM τ (m4k3Local k) (m4k3Local_isOddRed k) := by
  simp only [pM_eq_card_div]
  congr 3
  ext πB
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have heq : (⟨buildMatching hk ((liftC hk m (rearrangeC t σ)).trans τ) πB (m4k3Local k),
      buildMatching_isOddRed hk _ πB (m4k3Local_isOddRed k)⟩ : OddRedMatching (nParam k m)) =
      ⟨buildMatching hk τ πB (m4k3Local k),
      buildMatching_isOddRed hk τ πB (m4k3Local_isOddRed k)⟩ :=
    Subtype.ext (buildMatching_liftC_m4k3 hk τ (rearrangeC t σ) πB)
  rw [heq]

/-- `pL` at `l4k3Local` is unchanged under `liftC hk m (rearrangeC t σ)`. -/
theorem pL_rearrange_l4k3 {k : ℕ} (hk : 0 < k) {m : ℕ}
    (vL : ValidLabeling (nParam k m) → Bool) (τ : Equiv.Perm (Fin (nParam k m)))
    (t : Triple (2 * k + 3)) (σ : { x : Fin (2 * k + 3) // x ∉ t.1 } ≃ Fin (2 * k)) :
    pL hk vL ((liftC hk m (rearrangeC t σ)).trans τ) (l4k3Local k) (l4k3Local_isOddParityValid k) =
      pL hk vL τ (l4k3Local k) (l4k3Local_isOddParityValid k) := by
  simp only [pL_eq_card_div]
  congr 3
  ext bitsA
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have heq : (⟨buildLabeling hk ((liftC hk m (rearrangeC t σ)).trans τ) bitsA (l4k3Local k),
      buildLabeling_isOddParityValid hk _ bitsA (l4k3Local_isOddParityValid k)⟩ :
      ValidLabeling (nParam k m)) =
      ⟨buildLabeling hk τ bitsA (l4k3Local k),
      buildLabeling_isOddParityValid hk τ bitsA (l4k3Local_isOddParityValid k)⟩ :=
    Subtype.ext ((buildLabeling_liftC hk τ (rearrangeC t σ) bitsA (l4k3Local k)).trans
      (by rw [pullbackL_rearrangeC_l4k3]))
  rw [heq]

/-- **Equation `eqn:prob_good` (`parts/proof.tex:451, 867-873`)**:
given a good permutation family `σ` (`IsGoodPermFamily k σ`) and a rectangle `(uM, vL)` disjoint
from `1`-violation entries, for any fixed `τ : Equiv.Perm (Fin (nParam k m))`, the fraction of
triples `t : Triple (2 * k + 3)` for which `(liftC hk m (rearrangeC t (σ t))).trans τ` is good
is at most `10 / k ^ 2`. -/
theorem prob_good_le {k : ℕ} (hk : 0 < k) {m : ℕ}
    {σ : (t : Triple (2 * k + 3)) → ({ x : Fin (2 * k + 3) // x ∉ t.1 } ≃ Fin (2 * k))}
    (hσ : IsGoodPermFamily k σ)
    {uM : OddRedMatching (nParam k m) → Bool} {vL : ValidLabeling (nParam k m) → Bool}
    (hNo1 : ∀ M L, uM M = true → vL L = true → violationCount M.1 L.1 ≠ 1)
    {ε : ℝ} (hε : 0 < ε) (τ : Equiv.Perm (Fin (nParam k m)))
    [DecidablePred (IsGood hk uM vL ε)] :
    let S := Finset.univ.filter fun t : Triple (2 * k + 3) ↦
      IsGood hk uM vL ε ((liftC hk m (rearrangeC t (σ t))).trans τ)
    (S.card : ℝ) / (Fintype.card (Triple (2 * k + 3)) : ℝ) ≤ 10 / ((k : ℝ) ^ 2) := by
  intro S
  -- First show `S.card < 10 * k` using `IsGoodPermFamily` and `lemma_not_both_good`!
  have hS_lt : S.card < 10 * k := by
    by_contra hge
    push Not at hge
    rcases hσ.exists_separated S hge with ⟨t, ht, t', ht', v₁, v₂, hv₁, hv₂, hlt₁, hge₂⟩
    have hgood₁ : IsGood hk uM vL ε ((liftC hk m (rearrangeC t (σ t))).trans τ) :=
      (Finset.mem_filter.mp ht).2
    have hgood₂ : IsGood hk uM vL ε ((liftC hk m (rearrangeC t' (σ t'))).trans τ) :=
      (Finset.mem_filter.mp ht').2
    -- Relate `τ₂ = (liftC hk m ρ).trans τ₁` via `ρ`
    let τ₁ := (liftC hk m (rearrangeC t (σ t))).trans τ
    let ρ : Equiv.Perm (Fin (4 * k + 3)) :=
      (rearrangeC t' (σ t')).trans (rearrangeC t (σ t)).symm
    have hτ₂_eq : (liftC hk m (rearrangeC t' (σ t'))).trans τ = (liftC hk m ρ).trans τ₁ := by
      ext x
      set s := (slotEquiv hk m).symm x
      have hx : x = slotEquiv hk m s := ((slotEquiv hk m).apply_symm_apply x).symm
      rw [hx]
      rcases s with p | p | j <;> simp [τ₁, ρ, liftC_slot]
    rw [hτ₂_eq] at hgood₂
    -- Locate `v₁, v₂` in `τ₁`'s local `C`-coordinates
    let x₁ : Fin (4 * k + 3) := (rearrangeC t (σ t)).symm ⟨v₁.val, by omega⟩
    let x₂ : Fin (4 * k + 3) := (rearrangeC t (σ t)).symm ⟨v₂.val, by omega⟩
    have hx₁_val : x₁.val = 3 + (σ t ⟨v₁, hv₁.2⟩).val := by
      simp only [x₁, rearrangeC, Equiv.coe_fn_symm_mk, v₁.isLt, ↓reduceDIte]
      exact rearrangeF_symm_notMem t (σ t) hv₁.2
    have hx₂_val : x₂.val = 3 + (σ t ⟨v₂, hv₂.2⟩).val := by
      simp only [x₂, rearrangeC, Equiv.coe_fn_symm_mk, v₂.isLt, ↓reduceDIte]
      exact rearrangeF_symm_notMem t (σ t) hv₂.2
    have hx₁_H' : (ρ.symm x₁).val < 3 := by
      have hsymm : ρ.symm x₁ = (rearrangeC t' (σ t')).symm ⟨v₁.val, by omega⟩ := by
        simp [ρ, x₁]
      rw [hsymm]
      simp only [rearrangeC, Equiv.coe_fn_symm_mk, v₁.isLt, ↓reduceDIte]
      exact (rearrangeF_symm_lt_three_iff t' (σ t') v₁).mpr hv₁.1
    have hx₂_H' : (ρ.symm x₂).val < 3 := by
      have hsymm : ρ.symm x₂ = (rearrangeC t' (σ t')).symm ⟨v₂.val, by omega⟩ := by
        simp [ρ, x₂]
      rw [hsymm]
      simp only [rearrangeC, Equiv.coe_fn_symm_mk, v₂.isLt, ↓reduceDIte]
      exact (rearrangeF_symm_lt_three_iff t' (σ t') v₂).mpr hv₂.1
    have hdiff : lbBit k ⟨x₁.val - 3, by omega⟩ ≠ lbBit k ⟨x₂.val - 3, by omega⟩ := by
      have hb₁ : lbBit k ⟨x₁.val - 3, by omega⟩ = true := by
        simp only [lbBit_eq_decide, decide_eq_true_eq]
        left; omega
      have hb₂ : lbBit k ⟨x₂.val - 3, by omega⟩ = false := by
        have hlt2k : (σ t ⟨v₂, hv₂.2⟩).val < 2 * k := (σ t ⟨v₂, hv₂.2⟩).isLt
        simp only [lbBit_eq_decide, decide_eq_false_iff_not]
        omega
      rw [hb₁, hb₂]
      decide
    exact lemma_not_both_good hk hNo1 hε τ₁ ρ hx₁_H' hx₂_H' (by omega) (by omega) hdiff
      hgood₁ hgood₂
  -- Now compare `Fintype.card (Triple (2 * k + 3)) = (2 * k + 3).choose 3 ≥ k ^ 3`!
  have hcardT : k ^ 3 ≤ Fintype.card (Triple (2 * k + 3)) := by
    have heq : Fintype.card (Triple (2 * k + 3)) = (2 * k + 3).choose 3 := by
      have h1 : Fintype.card (Triple (2 * k + 3)) =
          ((Finset.univ : Finset (Fin (2 * k + 3))).powersetCard 3).card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
            invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [heq]
    have h6 : (2 * k + 3).choose 3 * 6 = (2 * k + 3) * (2 * k + 2) * (2 * k + 1) := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose (2 * k + 3) 3
      simp only [Nat.factorial, Nat.descFactorial_succ, Nat.descFactorial_zero] at h1
      rw [show 2 * k + 3 - 2 = 2 * k + 1 by omega, show 2 * k + 3 - 1 = 2 * k + 2 by omega] at h1
      simp only [Nat.sub_zero, mul_one] at h1
      linarith
    have hge : 6 * k ^ 3 ≤ (2 * k + 3) * (2 * k + 2) * (2 * k + 1) := by nlinarith
    omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hcardT_pos : (0 : ℝ) < (Fintype.card (Triple (2 * k + 3)) : ℝ) :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (k : ℝ) ^ 3) (by exact_mod_cast hcardT)
  rw [div_le_div_iff₀ hcardT_pos (by positivity)]
  have hS_le : (S.card : ℝ) ≤ 10 * (k : ℝ) := by exact_mod_cast hS_lt.le
  have hT_ge : (k : ℝ) ^ 3 ≤ (Fintype.card (Triple (2 * k + 3)) : ℝ) := by
    exact_mod_cast hcardT
  nlinarith

/-- **Equation `eqn:good` (`parts/proof.tex:393, 411-453`)**:
for any `k ≥ goodPermK0`, `0 < ε < 1 / 3`, and rectangle `(uM, vL)` disjoint from `1`-violation
entries, the contribution of good triples to `μ₃(R)` is at most `(20 / k ^ 2) * μ_{4k+3}(R)`. -/
theorem good_triples_bound {k : ℕ} (hk : goodPermK0 ≤ k) (m : ℕ)
    {uM : OddRedMatching (nParam k m) → Bool} {vL : ValidLabeling (nParam k m) → Bool}
    (hNo1 : ∀ M L, uM M = true → vL L = true → violationCount M.1 L.1 ≠ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε3 : ε < 1 / 3) :
    have hk0 : 0 < k := Nat.lt_of_lt_of_le goodPermK0_pos hk
    ∀ [DecidablePred (IsGood hk0 uM vL ε)],
      (∑ τ : Equiv.Perm (Fin (nParam k m)),
        if IsGood hk0 uM vL ε τ then
          pM hk0 uM τ (m3Local k) (m3Local_isOddRed k) *
          pL hk0 vL τ (l3Local k) (l3Local_isOddParityValid k)
        else 0) / (Nat.factorial (nParam k m) : ℝ) ≤
        (20 / ((k : ℝ) ^ 2)) * rectProb (mu4k3 hk0 m) uM vL := by
  dsimp only
  intro _
  have hk0 : 0 < k := Nat.lt_of_lt_of_le goodPermK0_pos hk
  rcases lemma_goodpermutations hk with ⟨σ, hσ⟩
  let N_T : ℝ := (Fintype.card (Triple (2 * k + 3)) : ℝ)
  have hNT_pos : 0 < N_T := by
    have h1 : 0 < Fintype.card (Triple (2 * k + 3)) := by
      have : Fintype.card (Triple (2 * k + 3)) = (2 * k + 3).choose 3 := by
        have h2 : Fintype.card (Triple (2 * k + 3)) =
            ((Finset.univ : Finset (Fin (2 * k + 3))).powersetCard 3).card := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
              invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        rw [h2, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [this]
      exact Nat.choose_pos (by omega)
    dsimp only [N_T]
    exact_mod_cast h1
  let f (τ : Equiv.Perm (Fin (nParam k m))) : ℝ :=
    if IsGood hk0 uM vL ε τ then
      pM hk0 uM τ (m3Local k) (m3Local_isOddRed k) *
      pL hk0 vL τ (l3Local k) (l3Local_isOddParityValid k)
    else 0
  -- Step 1: Alternative viewpoint identity via `Equiv.sum_comp` (`parts/proof.tex:433-436`)
  have hshift : ∀ t : Triple (2 * k + 3),
      ∑ τ : Equiv.Perm (Fin (nParam k m)), f ((liftC hk0 m (rearrangeC t (σ t))).trans τ) =
      ∑ τ : Equiv.Perm (Fin (nParam k m)), f τ := by
    intro t
    let e : Equiv.Perm (Fin (nParam k m)) ≃ Equiv.Perm (Fin (nParam k m)) :=
      { toFun := fun τ ↦ (liftC hk0 m (rearrangeC t (σ t))).trans τ
        invFun := fun τ ↦ (liftC hk0 m (rearrangeC t (σ t))).symm.trans τ
        left_inv := fun τ ↦ by ext x; simp
        right_inv := fun τ ↦ by ext x; simp }
    exact Equiv.sum_comp e f
  have halt : ∑ τ : Equiv.Perm (Fin (nParam k m)), f τ =
      (∑ τ : Equiv.Perm (Fin (nParam k m)),
        ∑ t : Triple (2 * k + 3), f ((liftC hk0 m (rearrangeC t (σ t))).trans τ)) / N_T := by
    rw [Finset.sum_comm]
    simp_rw [hshift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [N_T] at hNT_pos ⊢
    exact (mul_div_cancel_left₀ _ hNT_pos.ne').symm
  -- Step 2: Pointwise upper bound on `(τ, t)` using goodness and invariance of `m4k3`, `l4k3`
  have h1ε_sq : (1 + ε) ^ 2 ≤ 2 := by nlinarith
  have hpoint : ∀ (τ : Equiv.Perm (Fin (nParam k m))) (t : Triple (2 * k + 3)),
      f ((liftC hk0 m (rearrangeC t (σ t))).trans τ) ≤
      2 * (pM hk0 uM τ (m4k3Local k) (m4k3Local_isOddRed k) *
           pL hk0 vL τ (l4k3Local k) (l4k3Local_isOddParityValid k)) *
      (if IsGood hk0 uM vL ε ((liftC hk0 m (rearrangeC t (σ t))).trans τ) then 1 else 0) := by
    intro τ t
    dsimp only [f]
    split_ifs with hg
    · have hM := ((isMGood_iff hk0 uM ε _).mp ((isGood_iff hk0 uM vL ε _).mp hg).1
        (m4k3Local k) (isConsistentLocalM_m4k3 k)).2.2
      have hL := ((isLGood_iff hk0 vL ε _).mp ((isGood_iff hk0 uM vL ε _).mp hg).2
        (l4k3Local k) (isConsistentLocalL_l4k3 k)).2.2
      rw [pM_rearrange_m4k3 hk0 uM τ t (σ t)] at hM
      rw [pL_rearrange_l4k3 hk0 vL τ t (σ t)] at hL
      have hL0 := (pL_bounds hk0 vL ((liftC hk0 m (rearrangeC t (σ t))).trans τ)
        (l3Local k) (l3Local_isOddParityValid k)).1
      have hM40 := (pM_bounds hk0 uM τ (m4k3Local k) (m4k3Local_isOddRed k)).1
      have hL40 := (pL_bounds hk0 vL τ (l4k3Local k) (l4k3Local_isOddParityValid k)).1
      rw [mul_one]
      have hprod : pM hk0 uM ((liftC hk0 m (rearrangeC t (σ t))).trans τ)
            (m3Local k) (m3Local_isOddRed k) *
          pL hk0 vL ((liftC hk0 m (rearrangeC t (σ t))).trans τ)
            (l3Local k) (l3Local_isOddParityValid k) ≤
          (1 + ε) ^ 2 * (pM hk0 uM τ (m4k3Local k) (m4k3Local_isOddRed k) *
            pL hk0 vL τ (l4k3Local k) (l4k3Local_isOddParityValid k)) := by
        calc _ ≤ ((1 + ε) * pM hk0 uM τ (m4k3Local k) (m4k3Local_isOddRed k)) *
                 ((1 + ε) * pL hk0 vL τ (l4k3Local k) (l4k3Local_isOddParityValid k)) :=
              mul_le_mul hM hL hL0 (by positivity)
          _ = _ := by ring
      calc _ ≤ (1 + ε) ^ 2 * (pM hk0 uM τ (m4k3Local k) (m4k3Local_isOddRed k) *
                pL hk0 vL τ (l4k3Local k) (l4k3Local_isOddParityValid k)) := hprod
        _ ≤ 2 * (pM hk0 uM τ (m4k3Local k) (m4k3Local_isOddRed k) *
                pL hk0 vL τ (l4k3Local k) (l4k3Local_isOddParityValid k)) :=
              mul_le_mul_of_nonneg_right h1ε_sq (mul_nonneg hM40 hL40)
    · simp
  -- Step 3: Sum over `t` and apply `prob_good_le` for each `τ`!
  have hinner : ∀ τ : Equiv.Perm (Fin (nParam k m)),
      (∑ t : Triple (2 * k + 3), f ((liftC hk0 m (rearrangeC t (σ t))).trans τ)) / N_T ≤
      (20 / ((k : ℝ) ^ 2)) *
        (pM hk0 uM τ (m4k3Local k) (m4k3Local_isOddRed k) *
         pL hk0 vL τ (l4k3Local k) (l4k3Local_isOddParityValid k)) := by
    intro τ
    have hsum_le : ∑ t : Triple (2 * k + 3), f ((liftC hk0 m (rearrangeC t (σ t))).trans τ) ≤
        2 * (pM hk0 uM τ (m4k3Local k) (m4k3Local_isOddRed k) *
             pL hk0 vL τ (l4k3Local k) (l4k3Local_isOddParityValid k)) *
        ((Finset.univ.filter fun t : Triple (2 * k + 3) ↦
          IsGood hk0 uM vL ε ((liftC hk0 m (rearrangeC t (σ t))).trans τ)).card : ℝ) := by
      calc ∑ t : Triple (2 * k + 3), f ((liftC hk0 m (rearrangeC t (σ t))).trans τ)
          ≤ ∑ t : Triple (2 * k + 3),
              2 * (pM hk0 uM τ (m4k3Local k) (m4k3Local_isOddRed k) *
                   pL hk0 vL τ (l4k3Local k) (l4k3Local_isOddParityValid k)) *
              (if IsGood hk0 uM vL ε ((liftC hk0 m (rearrangeC t (σ t))).trans τ) then 1
               else 0) :=
            Finset.sum_le_sum fun t _ ↦ hpoint τ t
        _ = 2 * (pM hk0 uM τ (m4k3Local k) (m4k3Local_isOddRed k) *
                 pL hk0 vL τ (l4k3Local k) (l4k3Local_isOddParityValid k)) *
            ∑ t : Triple (2 * k + 3),
              (if IsGood hk0 uM vL ε ((liftC hk0 m (rearrangeC t (σ t))).trans τ)
               then (1 : ℝ) else 0) := (Finset.mul_sum ..).symm
        _ = _ := by rw [Finset.sum_boole]
    have hprob := prob_good_le hk0 hσ hNo1 hε0 τ
    have hM40 := (pM_bounds hk0 uM τ (m4k3Local k) (m4k3Local_isOddRed k)).1
    have hL40 := (pL_bounds hk0 vL τ (l4k3Local k) (l4k3Local_isOddParityValid k)).1
    calc (∑ t : Triple (2 * k + 3), f ((liftC hk0 m (rearrangeC t (σ t))).trans τ)) / N_T
        ≤ (2 * (pM hk0 uM τ (m4k3Local k) (m4k3Local_isOddRed k) *
                pL hk0 vL τ (l4k3Local k) (l4k3Local_isOddParityValid k)) *
            ((Finset.univ.filter fun t : Triple (2 * k + 3) ↦
              IsGood hk0 uM vL ε ((liftC hk0 m (rearrangeC t (σ t))).trans τ)).card : ℝ)) /
            N_T :=
          div_le_div_of_nonneg_right hsum_le hNT_pos.le
      _ = 2 * (pM hk0 uM τ (m4k3Local k) (m4k3Local_isOddRed k) *
               pL hk0 vL τ (l4k3Local k) (l4k3Local_isOddParityValid k)) *
          (((Finset.univ.filter fun t : Triple (2 * k + 3) ↦
            IsGood hk0 uM vL ε ((liftC hk0 m (rearrangeC t (σ t))).trans τ)).card : ℝ) / N_T) := by
          ring
      _ ≤ 2 * (pM hk0 uM τ (m4k3Local k) (m4k3Local_isOddRed k) *
               pL hk0 vL τ (l4k3Local k) (l4k3Local_isOddParityValid k)) *
            (10 / ((k : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hprob (by positivity)
      _ = (20 / ((k : ℝ) ^ 2)) *
          (pM hk0 uM τ (m4k3Local k) (m4k3Local_isOddRed k) *
           pL hk0 vL τ (l4k3Local k) (l4k3Local_isOddParityValid k)) := by ring
  -- Step 4: Average over all `τ`!
  rw [rectProb_mu4k3_eq hk0 m uM vL]
  change (∑ τ : Equiv.Perm (Fin (nParam k m)), f τ) / (Nat.factorial (nParam k m) : ℝ) ≤ _
  rw [halt, Finset.sum_div]
  have hfac_pos : (0 : ℝ) < (Nat.factorial (nParam k m) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (nParam k m)
  calc (∑ τ : Equiv.Perm (Fin (nParam k m)),
          (∑ t : Triple (2 * k + 3), f ((liftC hk0 m (rearrangeC t (σ t))).trans τ)) / N_T) /
          (Nat.factorial (nParam k m) : ℝ)
      ≤ (∑ τ : Equiv.Perm (Fin (nParam k m)),
          (20 / ((k : ℝ) ^ 2)) *
            (pM hk0 uM τ (m4k3Local k) (m4k3Local_isOddRed k) *
             pL hk0 vL τ (l4k3Local k) (l4k3Local_isOddParityValid k))) /
          (Nat.factorial (nParam k m) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun τ _ ↦ hinner τ) hfac_pos.le
    _ = (20 / ((k : ℝ) ^ 2)) *
        ((∑ τ : Equiv.Perm (Fin (nParam k m)),
          pM hk0 uM τ (m4k3Local k) (m4k3Local_isOddRed k) *
          pL hk0 vL τ (l4k3Local k) (l4k3Local_isOddParityValid k)) /
          (Nat.factorial (nParam k m) : ℝ)) := by
        rw [← Finset.mul_sum, mul_div_assoc]

end Papers.arxiv_2211_09106
