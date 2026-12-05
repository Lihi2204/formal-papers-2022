module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Pittet, Bogdan Stankov, "Coulhon
   Saloff-Coste isoperimetric inequalities for finitely generated groups", arXiv:2211.03227,
   https://arxiv.org/abs/2211.03227. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03227.Defs
public import PaperLib.GroupTheory.Growth.Exponential

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Int.Interval

/-!
# Lamplighter Group Combinatorics, Growth, and Følner Bounds

Combinatorial infrastructure, exponential word-growth lower bound, and Følner box upper bound for
the classical lamplighter group `L := (ℤ/2ℤ) ≀ ℤ` (`Lamplighter`) equipped with the $8$-element
switch-walk-switch generating set `swsGenSet` ($S_{\mathrm{sws}}$).

## Main declarations

- `Papers.«arxiv-2211.03227».Lamplighter`: standard restricted wreath product
  `StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)`.
- `Papers.«arxiv-2211.03227».shiftElem`, `Papers.«arxiv-2211.03227».lampElem`,
  `Papers.«arxiv-2211.03227».swsGenSet`: canonical pure shift $+1$, lamp toggle at $0$, and the
  $8$-element switch-walk-switch generating set $S_{\mathrm{sws}}$.
- `Papers.«arxiv-2211.03227».isSymmetricGeneratingSet_swsGenSet`: `swsGenSet` is a symmetric
  generating set of `Lamplighter`.
- `Papers.«arxiv-2211.03227».two_pow_le_wordGrowth_swsGenSet`: exponential growth lower bound
  $2^n \le \gamma_{S_{\mathrm{sws}}}(n)$.
- `Papers.«arxiv-2211.03227».lamplighterBox`,
  `Papers.«arxiv-2211.03227».mem_lamplighterBox_iff`,
  `Papers.«arxiv-2211.03227».lamplighterBox_nonempty`,
  `Papers.«arxiv-2211.03227».card_lamplighterBox`,
  `Papers.«arxiv-2211.03227».card_innerBoundary_lamplighterBox_le`,
  `Papers.«arxiv-2211.03227».folnerFn_swsGenSet_le`: box Følner sets $\Omega_m$ of cardinality
  $m \cdot 2^m$ with inner boundary $|\partial_{S_{\mathrm{sws}}} \Omega_m| \le 2 \cdot 2^m$,
  yielding $\mathrm{F\o l}_{S_{\mathrm{sws}}}(n) \le 2 n \cdot 2^{2 n}$ for $1 \le n$.

## Source correspondence

- `main.tex` line 293, citing Stankov (`arXiv:2111.09158`) on
  the lamplighter group `(ℤ/2ℤ) ≀ ℤ` with the switch-walk-switch generating set.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2211_03227

section GeneratorsAndGrowth

/-- The classical lamplighter group $L := (\mathbb{Z}/2\mathbb{Z}) \wr \mathbb{Z}$. -/
abbrev Lamplighter :=
  StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)

/-- Pure shift element $t = (\mathbf{1}, 1) \in L$ advancing the lamplighter position by $+1$. -/
def shiftElem : Lamplighter :=
  SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))

/-- Definitional unfolding of `shiftElem`. -/
lemma shiftElem_def :
    shiftElem = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) := rfl

/-- Pure lamp-toggle element $a = (\delta_0, 0) \in L$ flipping the lamp at position $0$. -/
noncomputable def lampElem : Lamplighter :=
  RestrictedWreathProduct.single (1 : Multiplicative ℤ) (Multiplicative.ofAdd (1 : ZMod 2))

/-- Definitional unfolding of `lampElem`. -/
lemma lampElem_def :
    lampElem =
      RestrictedWreathProduct.single (1 : Multiplicative ℤ) (Multiplicative.ofAdd (1 : ZMod 2)) :=
  rfl

/-- The lamp toggle `lampElem` has order dividing `2`. -/
@[simp, grind =] lemma lampElem_sq : lampElem ^ 2 = 1 := by
  rw [lampElem_def, ← map_pow]
  exact (congrArg _ (by decide : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1)).trans (map_one _)

/-- The lamp toggle `lampElem` is its own inverse. -/
@[simp, grind =] lemma lampElem_inv : lampElem⁻¹ = lampElem := by
  rw [inv_eq_iff_mul_eq_one, ← sq, lampElem_sq]

/-- The $8$-element switch-walk-switch generating set $S_{\mathrm{sws}}$ of `Lamplighter`. -/
noncomputable def swsGenSet : Finset Lamplighter :=
  ({shiftElem, shiftElem⁻¹, lampElem * shiftElem, (lampElem * shiftElem)⁻¹,
    shiftElem * lampElem, (shiftElem * lampElem)⁻¹,
    lampElem * shiftElem * lampElem, (lampElem * shiftElem * lampElem)⁻¹} :
    Set Lamplighter).toFinite.toFinset

/-- Definitional unfolding of `swsGenSet`. -/
lemma swsGenSet_def :
    swsGenSet =
      ({shiftElem, shiftElem⁻¹, lampElem * shiftElem, (lampElem * shiftElem)⁻¹,
        shiftElem * lampElem, (shiftElem * lampElem)⁻¹,
        lampElem * shiftElem * lampElem, (lampElem * shiftElem * lampElem)⁻¹} :
        Set Lamplighter).toFinite.toFinset := rfl

/-- Underlying set of `swsGenSet`. -/
@[simp] lemma coe_swsGenSet :
    (swsGenSet : Set Lamplighter) =
      {shiftElem, shiftElem⁻¹, lampElem * shiftElem, (lampElem * shiftElem)⁻¹,
       shiftElem * lampElem, (shiftElem * lampElem)⁻¹,
       lampElem * shiftElem * lampElem, (lampElem * shiftElem * lampElem)⁻¹} := by
  rw [swsGenSet_def, Set.Finite.coe_toFinset]

/-- Membership characterization for `swsGenSet`. -/
@[simp, grind =] lemma mem_swsGenSet_iff {s : Lamplighter} :
    s ∈ swsGenSet ↔
      s = shiftElem ∨ s = shiftElem⁻¹ ∨ s = lampElem * shiftElem ∨
      s = (lampElem * shiftElem)⁻¹ ∨ s = shiftElem * lampElem ∨
      s = (shiftElem * lampElem)⁻¹ ∨ s = lampElem * shiftElem * lampElem ∨
      s = (lampElem * shiftElem * lampElem)⁻¹ := by
  rw [← Finset.mem_coe, coe_swsGenSet]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The switch-walk-switch generating set `swsGenSet` is a symmetric generating set of
`Lamplighter`. -/
theorem isSymmetricGeneratingSet_swsGenSet :
    Group.IsSymmetricGeneratingSet (swsGenSet : Set Lamplighter) := by
  refine ⟨?_, eq_top_iff.mpr fun w _ ↦ ?_⟩
  · ext s
    simp only [Set.mem_inv, Finset.mem_coe, mem_swsGenSet_iff]
    constructor
    · rintro (h | h | h | h | h | h | h | h) <;> rw [inv_eq_iff_eq_inv] at h <;> simp [h]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  · let H := Subgroup.closure (swsGenSet : Set Lamplighter)
    have hshift : shiftElem ∈ H := Subgroup.subset_closure (Finset.mem_coe.mpr (by simp))
    have hls : lampElem * shiftElem ∈ H := Subgroup.subset_closure (Finset.mem_coe.mpr (by simp))
    have hlamp : lampElem ∈ H := by
      have hmul : (lampElem * shiftElem) * shiftElem⁻¹ = lampElem := by group
      exact hmul ▸ H.mul_mem hls (H.inv_mem hshift)
    have hinr : ∀ γ : Multiplicative ℤ,
        (SemidirectProduct.inr γ : Lamplighter) ∈ H := fun γ ↦ by
      have hpow : shiftElem ^ Multiplicative.toAdd γ = SemidirectProduct.inr γ := by
        rw [shiftElem_def, ← map_zpow, ← ofAdd_zsmul, zsmul_one, Int.cast_id, ofAdd_toAdd]
      exact hpow ▸ H.zpow_mem hshift (Multiplicative.toAdd γ)
    have hsingle1 : ∀ i : Multiplicative ℤ,
        RestrictedWreathProduct.single i (Multiplicative.ofAdd (1 : ZMod 2)) ∈ H := fun i ↦ by
      have hconj := RestrictedWreathProduct.inr_conj_single
        (A := Multiplicative (ZMod 2)) (Γ := Multiplicative ℤ) (I := Multiplicative ℤ)
        i (1 : Multiplicative ℤ) (Multiplicative.ofAdd (1 : ZMod 2))
      rw [smul_eq_mul, mul_one, ← lampElem_def] at hconj
      rw [← hconj]
      exact H.mul_mem (H.mul_mem (hinr i) hlamp) (H.inv_mem (hinr i))
    have hsingle : ∀ (i : Multiplicative ℤ) (a : Multiplicative (ZMod 2)),
        RestrictedWreathProduct.single i a ∈ H := fun i a ↦ by
      have hzall : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases hzall (Multiplicative.toAdd a) with h0 | h1
      · have ha1 : a = 1 := Multiplicative.toAdd.injective h0
        rw [ha1, map_one]
        exact H.one_mem
      · have ha1 : a = Multiplicative.ofAdd (1 : ZMod 2) := Multiplicative.toAdd.injective h1
        rw [ha1]
        exact hsingle1 i
    have hinl : ∀ f : RestrictedBase (Multiplicative (ZMod 2)) (Multiplicative ℤ),
        (SemidirectProduct.inl f : Lamplighter) ∈ H := fun f ↦ by
      have hle :
          (⨆ i : Multiplicative ℤ,
            (RestrictedBase.single i :
              Multiplicative (ZMod 2) →*
                RestrictedBase (Multiplicative (ZMod 2)) (Multiplicative ℤ)).range) ≤
            H.comap SemidirectProduct.inl := iSup_le fun i _ ⟨a, ha⟩ ↦ by
        rw [← ha, Subgroup.mem_comap, ← MonoidHom.comp_apply, ← RestrictedWreathProduct.single_def]
        exact hsingle i a
      rw [RestrictedBase.iSup_range_single] at hle
      exact hle (Subgroup.mem_top f)
    rw [← SemidirectProduct.inl_left_mul_inr_right w]
    exact H.mul_mem (hinl w.left) (hinr w.right)

/-- Exponential word-growth lower bound $2^n \le \gamma_{S_{\mathrm{sws}}}(n)$ for
`Lamplighter`. -/
theorem two_pow_le_wordGrowth_swsGenSet (n : ℕ) : 2 ^ n ≤ Group.wordGrowth swsGenSet n := by
  classical
  have ha : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  have hfree : Monoid.IsFreeSubsemigroupPair (lampElem * shiftElem) shiftElem := by
    rw [lampElem_def, shiftElem_def]
    exact StandardRestrictedWreathProduct.isFreeSubsemigroupPair_single_mul_shift ha
  have hbase :
      2 ^ n ≤ Group.wordGrowth ({lampElem * shiftElem, shiftElem} : Finset Lamplighter) n :=
    Group.two_pow_le_wordGrowth_of_isUniformFreePair hfree.isUniformFreePair n
  have hsub : (({lampElem * shiftElem, shiftElem} : Finset Lamplighter) : Set Lamplighter) ⊆
      Group.symmUnit (swsGenSet : Set Lamplighter) ^ 1 := by
    rw [pow_one]
    intro x hx
    refine Group.subset_symmUnit _ ?_
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp
  have hmono := Group.wordGrowth_le_of_subset_symmUnit_pow hsub n
  rw [one_mul] at hmono
  exact hbase.trans hmono

end GeneratorsAndGrowth

section FolnerBoxes

/-- Box Følner set $\Omega_m \subseteq L$ consisting of elements with walker position in $[0, m)$
and all lit lamps supported in $[0, m)$. -/
def lamplighterBox (m : ℕ) : Finset Lamplighter :=
  let toFun : ((Fin m → Multiplicative (ZMod 2)) × Fin m) → Lamplighter := fun p ↦
    ⟨⟨fun i ↦ if h : 0 ≤ i.toAdd ∧ i.toAdd < (m : ℤ)
        then p.1 ⟨i.toAdd.toNat, by omega⟩ else 1, by
      rw [Subgroup.mem_restrictedPi]
      refine ((Finset.Ico (0 : ℤ) (m : ℤ)).finite_toSet.image
        Multiplicative.ofAdd).subset ?_
      intro i hi
      rw [Function.mem_mulSupport] at hi
      by_cases h : 0 ≤ i.toAdd ∧ i.toAdd < (m : ℤ)
      · exact ⟨i.toAdd, Finset.mem_Ico.mpr h, ofAdd_toAdd i⟩
      · exfalso; apply hi; split_ifs; rfl⟩,
     Multiplicative.ofAdd (p.2 : ℤ)⟩
  Finset.univ.map ⟨toFun, fun p₁ p₂ h ↦ by
    rcases p₁ with ⟨f₁, j₁⟩
    rcases p₂ with ⟨f₂, j₂⟩
    have hr : (j₁ : ℤ) = (j₂ : ℤ) :=
      Multiplicative.ofAdd.injective (congrArg SemidirectProduct.right h)
    have hj : j₁ = j₂ := Fin.ext (Int.ofNat.inj hr)
    subst hj
    have hl := congrArg SemidirectProduct.left h
    refine Prod.ext (funext fun k ↦ ?_) rfl
    have heval := congrFun (congrArg Subtype.val hl) (Multiplicative.ofAdd (k : ℤ))
    have hk : 0 ≤ (Multiplicative.ofAdd (k : ℤ)).toAdd ∧
        (Multiplicative.ofAdd (k : ℤ)).toAdd < (m : ℤ) := by
      simp [toAdd_ofAdd]
    simpa [toFun, hk, toAdd_ofAdd] using heval⟩

/-- Membership characterization for `lamplighterBox m`. -/
@[simp, grind =] lemma mem_lamplighterBox_iff {m : ℕ} {w : Lamplighter} :
    w ∈ lamplighterBox m ↔
      Multiplicative.toAdd w.right ∈ Set.Ico (0 : ℤ) m ∧
      ∀ i ∈ w.left.support, Multiplicative.toAdd i ∈ Set.Ico (0 : ℤ) m := by
  rw [lamplighterBox, Finset.mem_map]
  constructor
  · rintro ⟨⟨f, j⟩, -, rfl⟩
    refine ⟨?_, fun i hi ↦ ?_⟩
    · simp [toAdd_ofAdd, Set.mem_Ico]
    · rw [RestrictedBase.mem_support_iff] at hi
      by_contra hnot
      rw [Set.mem_Ico] at hnot
      apply hi
      change (if h : 0 ≤ i.toAdd ∧ i.toAdd < (m : ℤ)
        then f ⟨i.toAdd.toNat, by omega⟩ else 1) = 1
      split_ifs with h
      · exact absurd h hnot
      · rfl
  · rintro ⟨hr, hl⟩
    rw [Set.mem_Ico] at hr
    refine ⟨(fun k : Fin m ↦
      (w.left : Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd (k : ℤ)),
      ⟨w.right.toAdd.toNat, by omega⟩), Finset.mem_univ _, ?_⟩
    refine SemidirectProduct.ext (RestrictedBase.ext fun i ↦ ?_) ?_
    · change (if h : 0 ≤ i.toAdd ∧ i.toAdd < (m : ℤ)
        then (w.left : Multiplicative ℤ → Multiplicative (ZMod 2)) (Multiplicative.ofAdd
          ((⟨i.toAdd.toNat, by omega⟩ : Fin m) : ℤ))
        else 1) = (w.left : Multiplicative ℤ → Multiplicative (ZMod 2)) i
      split_ifs with hi
      · exact congrArg (w.left : Multiplicative ℤ → Multiplicative (ZMod 2))
          (Multiplicative.toAdd.injective (by rw [toAdd_ofAdd]; exact Int.toNat_of_nonneg hi.1))
      · by_contra hne
        have hmem := hl i (RestrictedBase.mem_support_iff.mpr (Ne.symm hne))
        rw [Set.mem_Ico] at hmem
        exact hi hmem
    · change Multiplicative.ofAdd ((w.right.toAdd.toNat : ℕ) : ℤ) = w.right
      apply Multiplicative.toAdd.injective
      rw [toAdd_ofAdd]
      omega

/-- Underlying set of `lamplighterBox m`. -/
lemma coe_lamplighterBox (m : ℕ) :
    (lamplighterBox m : Set Lamplighter) =
      {w : Lamplighter | Multiplicative.toAdd w.right ∈ Set.Ico (0 : ℤ) m ∧
        ∀ i ∈ w.left.support, Multiplicative.toAdd i ∈ Set.Ico (0 : ℤ) m} := by
  ext w
  simp [mem_lamplighterBox_iff]

/-- For `1 ≤ m`, `lamplighterBox m` contains `1` and hence is nonempty. -/
lemma lamplighterBox_nonempty {m : ℕ} (hm : 1 ≤ m) : (lamplighterBox m).Nonempty := by
  refine ⟨1, mem_lamplighterBox_iff.mpr ⟨?_, fun i hi ↦ ?_⟩⟩
  · rw [SemidirectProduct.one_right, toAdd_one, Set.mem_Ico]
    exact ⟨le_rfl, by omega⟩
  · simp at hi

/-- Cardinality of `lamplighterBox m` equals `m * 2 ^ m`. -/
lemma card_lamplighterBox (m : ℕ) : (lamplighterBox m).card = m * 2 ^ m := by
  rw [lamplighterBox, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin]
  have hcard : Fintype.card (Multiplicative (ZMod 2)) = 2 :=
    (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card 2)
  rw [hcard, mul_comm]

private lemma mem_support_mul_left {w₁ w₂ : Lamplighter} {i : Multiplicative ℤ}
    (hi : i ∈ (w₁ * w₂).left.support) :
    i ∈ w₁.left.support ∨ w₁.right⁻¹ • i ∈ w₂.left.support := by
  rw [RestrictedBase.mem_support_iff, RestrictedWreathProduct.mul_left_apply] at hi
  rw [RestrictedBase.mem_support_iff, RestrictedBase.mem_support_iff]
  by_contra! h
  exact hi (by rw [h.1, h.2, mul_one])

private lemma mem_support_inv_left {w : Lamplighter} {i : Multiplicative ℤ}
    (hi : i ∈ w⁻¹.left.support) :
    w.right • i ∈ w.left.support := by
  rw [RestrictedBase.mem_support_iff, RestrictedWreathProduct.inv_left_apply] at hi
  rw [RestrictedBase.mem_support_iff]
  intro h1
  exact hi (by rw [h1, inv_one])

private lemma swsGenSet_right_mem {s : Lamplighter} (hs : s ∈ swsGenSet) :
    Multiplicative.toAdd s.right = 1 ∨ Multiplicative.toAdd s.right = -1 := by
  rw [mem_swsGenSet_iff] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [shiftElem_def, lampElem_def, SemidirectProduct.mul_right, SemidirectProduct.inv_right,
      toAdd_inv, toAdd_ofAdd]

private lemma swsGenSet_left_support_mem {s : Lamplighter} (hs : s ∈ swsGenSet)
    {j : Multiplicative ℤ} (hj : j ∈ s.left.support) :
    Multiplicative.toAdd j = -1 ∨ Multiplicative.toAdd j = 0 ∨ Multiplicative.toAdd j = 1 := by
  have hlamp : ∀ k : Multiplicative ℤ, k ∈ lampElem.left.support → Multiplicative.toAdd k = 0 := by
    intro k hk
    rw [lampElem_def, RestrictedWreathProduct.left_single, RestrictedBase.mem_support_iff] at hk
    by_cases hk1 : k = 1
    · subst hk1; rfl
    · exact absurd (RestrictedBase.single_apply_of_ne hk1 _) hk
  have hshift : shiftElem.left.support = ∅ := by
    rw [shiftElem_def, SemidirectProduct.left_inr, RestrictedBase.support_one]
  have hls : ∀ k : Multiplicative ℤ,
      k ∈ (lampElem * shiftElem).left.support → Multiplicative.toAdd k = 0 := by
    intro k hk
    rcases mem_support_mul_left hk with hk1 | hk2
    · exact hlamp k hk1
    · rw [hshift] at hk2; exact absurd hk2 (Finset.notMem_empty _)
  have hsl : ∀ k : Multiplicative ℤ,
      k ∈ (shiftElem * lampElem).left.support → Multiplicative.toAdd k = 1 := by
    intro k hk
    rcases mem_support_mul_left hk with hk1 | hk2
    · rw [hshift] at hk1; exact absurd hk1 (Finset.notMem_empty _)
    · have hk2' := hlamp _ hk2
      have hsr : Multiplicative.toAdd shiftElem.right = 1 := by simp [shiftElem_def]
      rw [smul_eq_mul, toAdd_mul, toAdd_inv, hsr] at hk2'
      omega
  have hlsl : ∀ k : Multiplicative ℤ,
      k ∈ (lampElem * shiftElem * lampElem).left.support →
        Multiplicative.toAdd k = 0 ∨ Multiplicative.toAdd k = 1 := by
    intro k hk
    rcases mem_support_mul_left hk with hk1 | hk2
    · exact Or.inl (hls k hk1)
    · have hk2' := hlamp _ hk2
      have hsr : Multiplicative.toAdd (lampElem * shiftElem).right = 1 := by
        simp [lampElem_def, shiftElem_def, SemidirectProduct.mul_right]
      rw [smul_eq_mul, toAdd_mul, toAdd_inv, hsr] at hk2'
      exact Or.inr (by omega)
  rw [mem_swsGenSet_iff] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hshift] at hj; exact absurd hj (Finset.notMem_empty _)
  · have hj' := mem_support_inv_left hj
    rw [hshift] at hj'; exact absurd hj' (Finset.notMem_empty _)
  · exact Or.inr (Or.inl (hls j hj))
  · have hj' := hls _ (mem_support_inv_left hj)
    have hsr : Multiplicative.toAdd (lampElem * shiftElem).right = 1 := by
      simp [lampElem_def, shiftElem_def, SemidirectProduct.mul_right]
    rw [smul_eq_mul, toAdd_mul, hsr] at hj'
    exact Or.inl (by omega)
  · exact Or.inr (Or.inr (hsl j hj))
  · have hj' := hsl _ (mem_support_inv_left hj)
    have hsr : Multiplicative.toAdd (shiftElem * lampElem).right = 1 := by
      simp [lampElem_def, shiftElem_def, SemidirectProduct.mul_right]
    rw [smul_eq_mul, toAdd_mul, hsr] at hj'
    exact Or.inr (Or.inl (by omega))
  · rcases hlsl j hj with h0 | h1
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr h1)
  · have hj' := hlsl _ (mem_support_inv_left hj)
    have hsr : Multiplicative.toAdd (lampElem * shiftElem * lampElem).right = 1 := by
      simp [lampElem_def, shiftElem_def, SemidirectProduct.mul_right]
    rw [smul_eq_mul, toAdd_mul, hsr] at hj'
    rcases hj' with h0 | h1
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))

private lemma mul_mem_lamplighterBox_of_interior {m : ℕ} {w s : Lamplighter}
    (hw : w ∈ lamplighterBox m) (hs : s ∈ swsGenSet)
    (h1 : 1 ≤ Multiplicative.toAdd w.right)
    (h2 : Multiplicative.toAdd w.right ≤ (m : ℤ) - 2) :
    w * s ∈ lamplighterBox m := by
  rw [mem_lamplighterBox_iff] at hw ⊢
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [SemidirectProduct.mul_right, toAdd_mul, Set.mem_Ico]
    rcases swsGenSet_right_mem hs with hsr | hsr <;> omega
  · rw [Set.mem_Ico]
    rcases mem_support_mul_left hi with hiw | his
    · exact Set.mem_Ico.mp (hw.2 i hiw)
    · have his' := swsGenSet_left_support_mem hs his
      rw [smul_eq_mul, toAdd_mul, toAdd_inv] at his'
      rcases his' with h | h | h <;> omega

private def boxBase (m : ℕ) (f : Fin m → Multiplicative (ZMod 2)) :
    RestrictedBase (Multiplicative (ZMod 2)) (Multiplicative ℤ) :=
  ⟨fun i ↦ if h : 0 ≤ i.toAdd ∧ i.toAdd < (m : ℤ) then f ⟨i.toAdd.toNat, by omega⟩ else 1, by
    rw [Subgroup.mem_restrictedPi]
    refine ((Finset.Ico (0 : ℤ) (m : ℤ)).finite_toSet.image Multiplicative.ofAdd).subset ?_
    intro i hi
    rw [Function.mem_mulSupport] at hi
    by_cases h : 0 ≤ i.toAdd ∧ i.toAdd < (m : ℤ)
    · exact ⟨i.toAdd, Finset.mem_Ico.mpr h, ofAdd_toAdd i⟩
    · exfalso; apply hi; split_ifs; rfl⟩

/-- Inner boundary cardinality bound for `lamplighterBox m`: for `2 ≤ m`,
`|(innerBoundary swsGenSet (lamplighterBox m))| ≤ 2 * 2 ^ m`. -/
lemma card_innerBoundary_lamplighterBox_le {m : ℕ} (hm : 2 ≤ m) :
    (innerBoundary swsGenSet (lamplighterBox m)).card ≤ 2 * 2 ^ m := by
  classical
  let bdMap : (Fin m → Multiplicative (ZMod 2)) × ℤ → Lamplighter :=
    fun p ↦ ⟨boxBase m p.1, Multiplicative.ofAdd p.2⟩
  let bdCover : Finset Lamplighter :=
    ((Finset.univ : Finset (Fin m → Multiplicative (ZMod 2))) ×ˢ
      ({(0 : ℤ), (m : ℤ) - 1} : Finset ℤ)).image bdMap
  have hsub : innerBoundary swsGenSet (lamplighterBox m) ⊆ bdCover := by
    intro w hw
    rw [mem_innerBoundary_iff] at hw
    rcases hw with ⟨hw_box, s, hs, hws_not⟩
    have hnot_int : ¬ (1 ≤ Multiplicative.toAdd w.right ∧
        Multiplicative.toAdd w.right ≤ (m : ℤ) - 2) := fun ⟨h1, h2⟩ ↦
      hws_not (mul_mem_lamplighterBox_of_interior hw_box hs h1 h2)
    obtain ⟨hr, hl⟩ := mem_lamplighterBox_iff.mp hw_box
    rw [Set.mem_Ico] at hr
    have hr_bd : Multiplicative.toAdd w.right = 0 ∨
        Multiplicative.toAdd w.right = (m : ℤ) - 1 := by omega
    let f : Fin m → Multiplicative (ZMod 2) :=
      fun k ↦ (w.left : Multiplicative ℤ → _) (Multiplicative.ofAdd (k : ℤ))
    refine Finset.mem_image.mpr ⟨(f, Multiplicative.toAdd w.right),
      Finset.mem_product.mpr ⟨Finset.mem_univ f, ?_⟩, ?_⟩
    · rcases hr_bd with h0 | hm1
      · simp [h0]
      · simp [hm1]
    · refine SemidirectProduct.ext (RestrictedBase.ext fun i ↦ ?_) (ofAdd_toAdd w.right)
      dsimp [bdMap, boxBase]
      split_ifs with hi
      · dsimp [f]
        exact congrArg (w.left : Multiplicative ℤ → Multiplicative (ZMod 2))
          (Multiplicative.toAdd.injective (by rw [toAdd_ofAdd]; exact Int.toNat_of_nonneg hi.1))
      · by_contra hne
        have hmem := hl i (RestrictedBase.mem_support_iff.mpr (Ne.symm hne))
        rw [Set.mem_Ico] at hmem
        exact hi hmem
  have hcard_bd : bdCover.card ≤ 2 * 2 ^ m := by
    dsimp [bdCover]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have hcard_z2 : Fintype.card (Multiplicative (ZMod 2)) = 2 :=
      (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card 2)
    have htwo : ({(0 : ℤ), (m : ℤ) - 1} : Finset ℤ).card = 2 :=
      Finset.card_pair (by omega)
    rw [hcard_z2, htwo, mul_comm]
  exact (Finset.card_le_card hsub).trans hcard_bd

/-- Følner function upper bound for `(Lamplighter, swsGenSet)`: for every `1 ≤ n`,
$\mathrm{F\o l}_{S_{\mathrm{sws}}}(n) \le 2 n \cdot 2^{2 n}$. -/
theorem folnerFn_swsGenSet_le {n : ℕ} (hn : 1 ≤ n) :
    folnerFn swsGenSet n ≤ ((2 * n * 2 ^ (2 * n) : ℕ) : ℕ∞) := by
  classical
  let Ω := lamplighterBox (2 * n)
  have hΩ : Ω.Nonempty := lamplighterBox_nonempty (by omega)
  have hcard : Ω.card = 2 * n * 2 ^ (2 * n) := card_lamplighterBox (2 * n)
  have hbd : (innerBoundary swsGenSet Ω).card ≤ 2 * 2 ^ (2 * n) :=
    card_innerBoundary_lamplighterBox_le (by omega)
  have hle : (n : ℝ) * ((innerBoundary swsGenSet Ω).card : ℝ) ≤ (Ω.card : ℝ) := by
    have hbd_r : ((innerBoundary swsGenSet Ω).card : ℝ) ≤ ((2 * 2 ^ (2 * n) : ℕ) : ℝ) := by
      exact_mod_cast hbd
    calc (n : ℝ) * ((innerBoundary swsGenSet Ω).card : ℝ)
        ≤ (n : ℝ) * ((2 * 2 ^ (2 * n) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hbd_r (Nat.cast_nonneg n)
      _ = ((2 * n * 2 ^ (2 * n) : ℕ) : ℝ) := by
          push_cast; ring
      _ = (Ω.card : ℝ) := by exact_mod_cast hcard.symm
  simpa [hcard] using folnerFn_le_of_witness hΩ hle

end FolnerBoxes

end Papers.arxiv_2211_03227
