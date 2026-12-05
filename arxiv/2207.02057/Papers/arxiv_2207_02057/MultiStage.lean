module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Paul
   Youssef, "Online 2-stage Stable Matching", arXiv:2207.02057,
   https://arxiv.org/abs/2207.02057. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2207_02057.Defs
public import Papers.arxiv_2207_02057.Dominance
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Section 4.3 (Part 1): No Competitive Algorithm for 3-Stage Arrival (`3-A-SMP`, Theorem 3)

Formalizes **Theorem 3** (`main.tex:508-557`) and the quantitative **Remark** (`main.tex:558`) of
E. Bampis, B. Escoffier, and P. Youssef, *Online 2-stage Stable Matching* (`arXiv:2207.02057`):
via an explicit `n`-man cyclic adversarial construction (`m = n - 1 ≥ 2`) with 1, `n - 1`, and `n`
women across 3 stages, no deterministic online algorithm for `3-A-SMP` on `n ≥ 3` men is
`c`-competitive for any `c < n - 1`, and hence no deterministic online algorithm for `3-A-SMP` is
`c`-competitive for any constant `c : ℝ`.

(See `MultiStageDominance.lean` for Lemma 6 and Corollary 1 on `T-A-SMP`.)

## Main definitions

* `OnlineThreeStageArrivalAlg`: type-enforced deterministic online algorithm for `3-A-SMP`, where
  stage `t` sees only the standalone stage-`t` sub-instance `CompleteInstance m nₜ`.
* `OnlineThreeStageArrivalAlg.IsCompetitiveForMen`, `OnlineThreeStageArrivalAlg.IsCompetitive`:
  multiplicative `c`-competitiveness against all offline stable sequences.

## Main results

* `no_competitive_threeStage_fixed_n`: **Remark (`main.tex:558`)** — for every `n ≥ 3` and
  `c < n - 1`, no deterministic online algorithm on `n` men is `c`-competitive.
* `no_competitive_threeStage`: **Theorem 3 (`main.tex:508-510`)** — for every `c : ℝ`, there is no
  `c`-competitive deterministic online algorithm for `3-A-SMP`.
* `onlineThreeStageArrivalAlg_nonempty`: non-vacuity witness inhabiting
  `OnlineThreeStageArrivalAlg`.
-/

public section

namespace Papers.arxiv_2207_02057

open Cslib.Algorithms.Lean.StableMatching

/-! ### Type-enforced online model for `3-A-SMP` -/

/-- A deterministic online algorithm for `3-A-SMP` (`main.tex:252, 508-510`).
Causality is structurally enforced: `stage1` sees only `CompleteInstance m n₁`, `stage2` sees only
`CompleteInstance m n₂` (with zero access to stage-3 women), and `stage3` sees
`CompleteInstance m n₃`. -/
structure OnlineThreeStageArrivalAlg where
  /-- Stage-1 decision given only `(m, n₁)`. -/
  stage1 : ∀ {m n₁ : ℕ}, CompleteInstance m n₁ → PartialMatching m n₁
  /-- Stage-2 decision given `n₁ ≤ n₂` and `(m, n₂)`. -/
  stage2 : ∀ {m n₁ n₂ : ℕ}, n₁ ≤ n₂ → CompleteInstance m n₂ → PartialMatching m n₂
  /-- Stage-3 decision given `n₁ ≤ n₂ ≤ n₃` and `(m, n₃)`. -/
  stage3 : ∀ {m n₁ n₂ n₃ : ℕ}, n₁ ≤ n₂ → n₂ ≤ n₃ → CompleteInstance m n₃ → PartialMatching m n₃
  /-- Stage-1 output is stable. -/
  stage1_stable : ∀ {m n₁ : ℕ} (I₁ : CompleteInstance m n₁), I₁.IsStable (stage1 I₁)
  /-- Stage-2 output is stable. -/
  stage2_stable : ∀ {m n₁ n₂ : ℕ} (h₁₂ : n₁ ≤ n₂) (I₂ : CompleteInstance m n₂),
    I₂.IsStable (stage2 h₁₂ I₂)
  /-- Stage-3 output is stable. -/
  stage3_stable : ∀ {m n₁ n₂ n₃ : ℕ} (h₁₂ : n₁ ≤ n₂) (h₂₃ : n₂ ≤ n₃)
    (I₃ : CompleteInstance m n₃), I₃.IsStable (stage3 h₁₂ h₂₃ I₃)

namespace OnlineThreeStageArrivalAlg

/-- Total divorces `|M₁ \ M₂| + |M₂ \ M₃|` incurred by `alg` on `(I₃, n₁ ≤ n₂ ≤ n₃)`. -/
@[expose] def divorcesOn (alg : OnlineThreeStageArrivalAlg) {m n₁ n₂ n₃ : ℕ}
    (h₁₂ : n₁ ≤ n₂) (h₂₃ : n₂ ≤ n₃) (I₃ : CompleteInstance m n₃) : ℕ :=
  let I₂ := I₃.restrictWomen h₂₃
  let I₁ := I₂.restrictWomen h₁₂
  divorceCount (castWomen h₁₂ (alg.stage1 I₁)) (alg.stage2 h₁₂ I₂) +
    divorceCount (castWomen h₂₃ (alg.stage2 h₁₂ I₂)) (alg.stage3 h₁₂ h₂₃ I₃)

/-- `alg` is `c`-competitive on all `3-A-SMP` instances with `m` men (`main.tex:558`). -/
@[expose] def IsCompetitiveForMen (alg : OnlineThreeStageArrivalAlg) (m : ℕ) (c : ℝ) : Prop :=
  ∀ {n₁ n₂ n₃ : ℕ} (h₁₂ : n₁ ≤ n₂) (h₂₃ : n₂ ≤ n₃) (I₃ : CompleteInstance m n₃)
    (M₁ : PartialMatching m n₁) (M₂ : PartialMatching m n₂) (M₃ : PartialMatching m n₃),
    ((I₃.restrictWomen h₂₃).restrictWomen h₁₂).IsStable M₁ →
    (I₃.restrictWomen h₂₃).IsStable M₂ →
    I₃.IsStable M₃ →
    (alg.divorcesOn h₁₂ h₂₃ I₃ : ℝ) ≤
      c * ((divorceCount (castWomen h₁₂ M₁) M₂ + divorceCount (castWomen h₂₃ M₂) M₃ : ℕ) : ℝ)

/-- `alg` is `c`-competitive for `3-A-SMP` (`main.tex:509`). -/
@[expose] def IsCompetitive (alg : OnlineThreeStageArrivalAlg) (c : ℝ) : Prop :=
  ∀ m : ℕ, alg.IsCompetitiveForMen m c

end OnlineThreeStageArrivalAlg

/-! ### Cyclic `m × m` building block and 3-stage adversarial instances (`main.tex:514-556`) -/

/-- Cyclic permutation for man `i : Fin m`: rank `k` is woman `(i + k) mod m`
(`main.tex:523-526`). -/
private def cyclicMenPerm {m : ℕ} (hm : 0 < m) (i : Fin m) : Equiv.Perm (Fin m) where
  toFun k := ⟨(i.val + k.val) % m, Nat.mod_lt _ hm⟩
  invFun w := ⟨(w.val + m - i.val) % m, Nat.mod_lt _ hm⟩
  left_inv k := Fin.ext (by
    dsimp only
    have hk := k.isLt; have hi := i.isLt
    by_cases h : i.val + k.val < m
    · rw [Nat.mod_eq_of_lt h]
      have : i.val + k.val + m - i.val = k.val + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    · have hsub : (i.val + k.val) % m = i.val + k.val - m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub]
      have : i.val + k.val - m + m - i.val = k.val := by omega
      rw [this, Nat.mod_eq_of_lt hk])
  right_inv w := Fin.ext (by
    dsimp only
    have hw := w.isLt; have hi := i.isLt
    by_cases h : i.val ≤ w.val
    · have h1 : (w.val + m - i.val) % m = w.val - i.val := by
        have : w.val + m - i.val = (w.val - i.val) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have : i.val + (w.val - i.val) = w.val := by omega
      rw [this, Nat.mod_eq_of_lt hw]
    · have h1 : (w.val + m - i.val) % m = w.val + m - i.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have : i.val + (w.val + m - i.val) = w.val + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hw])

/-- Cyclic involution for woman `i : Fin m`: rank `0` is `u_{(i+1) mod m}`, rank `1` is `u_i`,
rank `k` is `u_{(i + 1 + m - k) mod m}` (`main.tex:523-526`). -/
private def cyclicWomenPerm {m : ℕ} (hm : 0 < m) (i : Fin m) : Equiv.Perm (Fin m) where
  toFun k := ⟨(i.val + 1 + m - k.val) % m, Nat.mod_lt _ hm⟩
  invFun u := ⟨(i.val + 1 + m - u.val) % m, Nat.mod_lt _ hm⟩
  left_inv k := Fin.ext (by
    dsimp only
    have hk := k.isLt; have hi := i.isLt
    by_cases h1 : i.val + 1 + m - k.val < m
    · rw [Nat.mod_eq_of_lt h1]
      have : i.val + 1 + m - (i.val + 1 + m - k.val) = k.val := by omega
      rw [this, Nat.mod_eq_of_lt hk]
    · by_cases h2 : i.val + 1 + m - k.val < 2 * m
      · have hmod : (i.val + 1 + m - k.val) % m = i.val + 1 - k.val := by
          have : i.val + 1 + m - k.val = (i.val + 1 - k.val) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have : i.val + 1 + m - (i.val + 1 - k.val) = k.val + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      · have hmod : (i.val + 1 + m - k.val) % m = 0 := by
          have : i.val + 1 + m - k.val = 2 * m := by omega
          rw [this]; exact Nat.mul_mod_left 2 m
        rw [hmod]
        have : i.val + 1 + m - 0 = 2 * m := by omega
        rw [this, Nat.mul_mod_left]
        omega)
  right_inv u := Fin.ext (by
    dsimp only
    have hu := u.isLt; have hi := i.isLt
    by_cases h1 : i.val + 1 + m - u.val < m
    · rw [Nat.mod_eq_of_lt h1]
      have : i.val + 1 + m - (i.val + 1 + m - u.val) = u.val := by omega
      rw [this, Nat.mod_eq_of_lt hu]
    · by_cases h2 : i.val + 1 + m - u.val < 2 * m
      · have hmod : (i.val + 1 + m - u.val) % m = i.val + 1 - u.val := by
          have : i.val + 1 + m - u.val = (i.val + 1 - u.val) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have : i.val + 1 + m - (i.val + 1 - u.val) = u.val + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
      · have hmod : (i.val + 1 + m - u.val) % m = 0 := by
          have : i.val + 1 + m - u.val = 2 * m := by omega
          rw [this]; exact Nat.mul_mod_left 2 m
        rw [hmod]
        have : i.val + 1 + m - 0 = 2 * m := by omega
        rw [this, Nat.mul_mod_left]
        omega)

private def nextCyclic {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩

private def prevCyclic {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm⟩

private theorem nextCyclic_prevCyclic {m : ℕ} (hm : 0 < m) (i : Fin m) :
    nextCyclic hm (prevCyclic hm i) = i := by
  refine Fin.ext ?_
  simp only [nextCyclic, prevCyclic]
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0]; simp only [Nat.zero_add]
    have hmod : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have : m - 1 + 1 = m := by omega
    rw [this, Nat.mod_self]
  · have hmod : (i.val + m - 1) % m = i.val - 1 := by
      have : i.val + m - 1 = (i.val - 1) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have : i.val - 1 + 1 = i.val := by omega
    rw [this, Nat.mod_eq_of_lt hi]

private theorem prevCyclic_nextCyclic {m : ℕ} (hm : 0 < m) (i : Fin m) :
    prevCyclic hm (nextCyclic hm i) = i := by
  refine Fin.ext ?_
  simp only [nextCyclic, prevCyclic]
  have hi := i.isLt
  by_cases hlast : i.val + 1 = m
  · rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have : i.val + 1 + m - 1 = i.val + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private theorem nextCyclic_ne_self {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    nextCyclic (by omega) i ≠ i := by
  intro h
  have hval := congrArg Fin.val h
  simp only [nextCyclic] at hval
  have hi := i.isLt
  by_cases hlast : i.val + 1 = m
  · rw [hlast, Nat.mod_self] at hval; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega

private theorem cyclicMenPerm_symm_self {m : ℕ} (hm : 0 < m) (i : Fin m) :
    ((cyclicMenPerm hm i).symm i).val = 0 := by
  simp only [cyclicMenPerm, Equiv.coe_fn_symm_mk]
  have : i.val + m - i.val = m := by omega
  rw [this, Nat.mod_self]

private theorem cyclicWomenPerm_symm_next {m : ℕ} (hm : 0 < m) (i : Fin m) :
    ((cyclicWomenPerm hm i).symm (nextCyclic hm i)).val = 0 := by
  simp only [cyclicWomenPerm, Equiv.coe_fn_symm_mk, nextCyclic]
  have hi := i.isLt
  by_cases hlast : i.val + 1 = m
  · rw [hlast, Nat.mod_self, Nat.sub_zero]
    have : m + m = 2 * m := by omega
    rw [this, Nat.mul_mod_left]
  · have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have : i.val + 1 + m - (i.val + 1) = m := by omega
    rw [this, Nat.mod_self]

private theorem cyclicWomenPerm_symm_self {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    ((cyclicWomenPerm (by omega) i).symm i).val = 1 := by
  simp only [cyclicWomenPerm, Equiv.coe_fn_symm_mk]
  have : i.val + 1 + m - i.val = 1 + m := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Extend a permutation `σ` on `Fin m` to `Fin (m + 1)` by placing `Fin.last m` last (rank `m`). -/
private def appendLastPerm {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun k := if hk : k.val < m then Fin.castSucc (σ ⟨k.val, hk⟩) else Fin.last m
  invFun x := if hx : x.val < m then Fin.castSucc (σ.symm ⟨x.val, hx⟩) else Fin.last m
  left_inv k := by
    by_cases hk : k.val < m
    · simp [hk]
    · have hkl : k = Fin.last m := Fin.ext (by have := k.isLt; simp; omega)
      simp [hkl]
  right_inv x := by
    by_cases hx : x.val < m
    · simp [hx]
    · have hxl : x = Fin.last m := Fin.ext (by have := x.isLt; simp; omega)
      simp [hxl]

/-- Extend `σ : Perm (Fin m)` (`m ≥ 1`) to `Perm (Fin (m + 1))` by placing `Fin.last m` at rank
`1` (second choice), keeping `σ 0` at rank `0` and `σ (k + 1)` at rank `k + 2` (`main.tex:550`). -/
private def insertLastAtOnePerm {m : ℕ} (hm : 0 < m) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) where
  toFun k :=
    if hk0 : k.val = 0 then Fin.castSucc (σ ⟨0, hm⟩)
    else if hk1 : k.val = 1 then Fin.last m
    else Fin.castSucc (σ ⟨k.val - 1, by omega⟩)
  invFun x :=
    if hx : x.val < m then
      let r := (σ.symm ⟨x.val, hx⟩).val
      if r = 0 then ⟨0, by omega⟩
      else ⟨r + 1, by omega⟩
    else ⟨1, by omega⟩
  left_inv k := by
    dsimp only
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta, Equiv.symm_apply_apply]
      exact Fin.ext (by simp [hk0])
    · by_cases hk1 : k.val = 1
      · simp only [hk1, ↓reduceDIte]
        exact Fin.ext (by simp [hk1])
      · simp only [hk0, hk1, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta,
          Equiv.symm_apply_apply]
        have hnz : k.val - 1 ≠ 0 := by omega
        simp only [hnz, ↓reduceIte]
        exact Fin.ext (by dsimp only; omega)
  right_inv x := by
    dsimp only
    by_cases hx : x.val < m
    · simp only [hx, ↓reduceDIte]
      by_cases hr : (σ.symm ⟨x.val, hx⟩).val = 0
      · simp only [hr, ↓reduceIte, ↓reduceDIte]
        have h0 : σ.symm ⟨x.val, hx⟩ = ⟨0, hm⟩ := Fin.ext hr
        have hEq := congrArg σ h0
        rw [σ.apply_symm_apply] at hEq
        exact Fin.ext (by simpa using congrArg Fin.val hEq.symm)
      · have hne0 : (σ.symm ⟨x.val, hx⟩).val + 1 ≠ 0 := by omega
        have hne1 : (σ.symm ⟨x.val, hx⟩).val + 1 ≠ 1 := by omega
        simp only [hr, ↓reduceIte, hne0, hne1, ↓reduceDIte, Nat.add_sub_cancel]
        exact Fin.ext (by simp)
    · have hxl : x = Fin.last m := Fin.ext (by have := x.isLt; simp; omega)
      simp [hxl]

/-- Shared stage-2 adversarial instance on `m + 1` men and `m` women (`main.tex:537`). -/
private def advStage2 {m : ℕ} (hm : 2 ≤ m) : CompleteInstance (m + 1) m where
  menPref u :=
    if hu : u.val < m then cyclicMenPerm (by omega) ⟨u.val, hu⟩
    else 1
  womenPref w := appendLastPerm (cyclicWomenPerm (by omega) w)

/-- Stage-3 Case-1 extension (`main.tex:545`): `w_m` ranks `u_m` first, all men rank `w_m` last. -/
private def advStage3Case1 {m : ℕ} (hm : 2 ≤ m) : CompleteInstance (m + 1) (m + 1) where
  menPref u := appendLastPerm ((advStage2 hm).menPref u)
  womenPref w :=
    if hw : w.val < m then (advStage2 hm).womenPref ⟨w.val, hw⟩
    else Equiv.swap ⟨0, by omega⟩ (Fin.last m)

/-- Stage-3 Case-2 extension (`main.tex:550`): `u_0..u_{m-1}` place `w_m` at rank `1`, `u_m` places
`w_m` last, and `w_m` ranks `u_0 > u_1 > … > u_m`. -/
private def advStage3Case2 {m : ℕ} (hm : 2 ≤ m) : CompleteInstance (m + 1) (m + 1) where
  menPref u :=
    if hu : u.val < m then insertLastAtOnePerm (by omega) (cyclicMenPerm (by omega) ⟨u.val, hu⟩)
    else appendLastPerm 1
  womenPref w :=
    if hw : w.val < m then (advStage2 hm).womenPref ⟨w.val, hw⟩
    else 1

/-- Helper: `CompleteInstance` equality from matching preference rankings. -/
private theorem restrictWomen_eq_of_rank_iff {m n₁ n₂ : ℕ} (I : CompleteInstance m n₂)
    (J : CompleteInstance m n₁) (h : n₁ ≤ n₂)
    (hM : ∀ u (w₁ w₂ : Fin n₁),
      I.menRank u (w₁.castLE h) < I.menRank u (w₂.castLE h) ↔ J.menRank u w₁ < J.menRank u w₂)
    (hW : ∀ w : Fin n₁, I.womenPref (w.castLE h) = J.womenPref w) :
    I.restrictWomen h = J := by
  have h1 : ∀ u (w₁ w₂ : Fin n₁),
      (I.restrictWomen h).menRank u w₁ < (I.restrictWomen h).menRank u w₂ ↔
        J.menRank u w₁ < J.menRank u w₂ := fun u w₁ w₂ =>
    (I.restrictWomen_menRank_lt_iff h u w₁ w₂).trans (hM u w₁ w₂)
  -- Two permutations on `Fin n₁` with identical `<`-order on `symm` are identical!
  have hperm_eq : ∀ u : Fin m, (I.restrictWomen h).menPref u = J.menPref u := by
    intro u
    have hinv : ∀ w : Fin n₁, (I.restrictWomen h).menRank u w = J.menRank u w := by
      intro w
      -- Rank of `w` equals the number of `w'` strictly preferred to `w`.
      have hcard_rank : ∀ (π : Equiv.Perm (Fin n₁)) (x : Fin n₁),
          (Finset.univ.filter fun y : Fin n₁ => π.symm y < π.symm x).card = (π.symm x).val := by
        intro π x
        have hbij : (Finset.univ.filter fun y : Fin n₁ => π.symm y < π.symm x).card =
            (Finset.univ : Finset (Fin (π.symm x).val)).card := by
          refine Finset.card_bij (fun y hy => ⟨(π.symm y).val, (Finset.mem_filter.1 hy).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun y₁ _ y₂ _ hEq => π.symm.injective (Fin.ext (by simpa using congrArg Fin.val hEq)))
            (fun k _ => ⟨π ⟨k.val, lt_trans k.isLt (π.symm x).isLt⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, by
                rw [π.symm_apply_apply]; exact Fin.lt_def.2 k.isLt⟩,
              Fin.ext (by simp)⟩)
        simpa using hbij
      change ((I.restrictWomen h).menPref u).symm w = (J.menPref u).symm w
      refine Fin.ext ?_
      rw [← hcard_rank ((I.restrictWomen h).menPref u) w, ← hcard_rank (J.menPref u) w]
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h1 u y w
    exact Equiv.symm_bijective.injective (Equiv.ext hinv)
  have hwperm_eq : ∀ w : Fin n₁, (I.restrictWomen h).womenPref w = J.womenPref w := by
    intro w
    refine Equiv.symm_bijective.injective (Equiv.ext fun u => ?_)
    change (I.restrictWomen h).womenRank w u = J.womenRank w u
    rw [I.restrictWomen_womenRank h w u]
    exact congrArg (fun π : Equiv.Perm (Fin m) => π.symm u) (hW w)
  exact CompleteInstance.ext (funext hperm_eq) (funext hwperm_eq)

private theorem advStage3Case1_restrictWomen {m : ℕ} (hm : 2 ≤ m) :
    (advStage3Case1 hm).restrictWomen (Nat.le_succ m) = advStage2 hm := by
  refine restrictWomen_eq_of_rank_iff _ _ _ (fun u w₁ w₂ => ?_) (fun w => ?_)
  · simp [advStage3Case1, advStage2, CompleteInstance.menRank_mk, appendLastPerm, w₁.isLt, w₂.isLt]
  · simp [advStage3Case1, w.isLt]

private theorem advStage3Case2_restrictWomen {m : ℕ} (hm : 2 ≤ m) :
    (advStage3Case2 hm).restrictWomen (Nat.le_succ m) = advStage2 hm := by
  refine restrictWomen_eq_of_rank_iff _ _ _ (fun u w₁ w₂ => ?_) (fun w => ?_)
  · by_cases hu : u.val < m
    · simp only [advStage3Case2, advStage2, hu, ↓reduceDIte, CompleteInstance.menRank_mk,
        insertLastAtOnePerm, Equiv.coe_fn_symm_mk, Fin.val_castLE, w₁.isLt, w₂.isLt, Fin.eta]
      by_cases h1 : ((cyclicMenPerm (by omega) ⟨u.val, hu⟩).symm w₁).val = 0 <;>
        by_cases h2 : ((cyclicMenPerm (by omega) ⟨u.val, hu⟩).symm w₂).val = 0
      · simp only [h1, h2, ↓reduceIte, Fin.lt_def]
      · simp only [h1, h2, ↓reduceIte, Fin.lt_def]; omega
      · simp only [h1, h2, ↓reduceIte, Fin.lt_def]; omega
      · simp only [h1, h2, ↓reduceIte, Fin.lt_def]; omega
    · simp [advStage3Case2, advStage2, hu, CompleteInstance.menRank_mk, appendLastPerm,
        w₁.isLt, w₂.isLt]
  · simp [advStage3Case2, w.isLt]

/-! ### Exact stable matchings of the adversarial stages -/

/-- `M₁ = {(u_1, w_0)}` on `(m + 1, 1)` (`main.tex:538`). -/
private def advM1 {m : ℕ} : PartialMatching (m + 1) 1 :=
  PartialMatching.ofInjOn
    (fun u => if u.val = 1 then some ⟨0, Nat.zero_lt_one⟩ else none)
    (fun u v _ hu hv => by
      by_cases h1 : u.val = 1 <;> by_cases h2 : v.val = 1
      · exact Fin.ext (h1.trans h2.symm)
      · simp [h2] at hv
      · simp [h1] at hu
      · simp [h1] at hu)

/-- `M^h_2 = {(u_i, w_i) | i < m}` on `(m + 1, m)` (`main.tex:533`). -/
private def advMh2 {m : ℕ} : PartialMatching (m + 1) m :=
  PartialMatching.ofInjOn
    (fun u => if hu : u.val < m then some ⟨u.val, hu⟩ else none)
    (fun u v _ hu hv => by
      by_cases h1 : u.val < m <;> by_cases h2 : v.val < m
      · simp only [h1, h2, ↓reduceDIte, Option.some.injEq] at hu hv
        exact Fin.ext (by simpa using congrArg Fin.val (hu.trans hv.symm))
      · simp [h2] at hv
      · simp [h1] at hu
      · simp [h1] at hu)

/-- `M^f_2 = {(u_{(i+1) mod m}, w_i) | i < m}` on `(m + 1, m)` (`main.tex:533`). -/
private def advMf2 {m : ℕ} (hm : 2 ≤ m) : PartialMatching (m + 1) m :=
  PartialMatching.ofInjOn
    (fun u => if hu : u.val < m then some (prevCyclic (by omega) ⟨u.val, hu⟩) else none)
    (fun u v _ hu hv => by
      by_cases h1 : u.val < m <;> by_cases h2 : v.val < m
      · simp only [h1, h2, ↓reduceDIte, Option.some.injEq] at hu hv
        have heq := congrArg (nextCyclic (by omega)) (hu.trans hv.symm)
        rw [nextCyclic_prevCyclic, nextCyclic_prevCyclic] at heq
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · simp [h2] at hv
      · simp [h1] at hu
      · simp [h1] at hu)

/-- `M^f_3 = M^f_2 ∪ {(u_m, w_m)}` on `(m + 1, m + 1)` (`main.tex:545`). -/
private def advMf3 {m : ℕ} (hm : 2 ≤ m) : PartialMatching (m + 1) (m + 1) :=
  PartialMatching.ofInjOn
    (fun u =>
      if hu : u.val < m then some (Fin.castSucc (prevCyclic (by omega) ⟨u.val, hu⟩))
      else some (Fin.last m))
    (fun u v _ hu hv => by
      by_cases h1 : u.val < m <;> by_cases h2 : v.val < m
      · simp only [h1, h2, ↓reduceDIte, Option.some.injEq] at hu hv
        have hprev : prevCyclic (by omega) ⟨u.val, h1⟩ = prevCyclic (by omega) ⟨v.val, h2⟩ :=
          Fin.ext (by simpa using congrArg Fin.val (hu.trans hv.symm))
        have heq := congrArg (nextCyclic (by omega)) hprev
        rw [nextCyclic_prevCyclic, nextCyclic_prevCyclic] at heq
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · simp only [h1, h2, ↓reduceDIte, Option.some.injEq] at hu hv
        have hval := congrArg Fin.val (hu.trans hv.symm)
        simp only [Fin.val_castSucc, Fin.val_last] at hval
        exact absurd hval (ne_of_lt (prevCyclic (by omega) ⟨u.val, h1⟩).isLt)
      · simp only [h1, h2, ↓reduceDIte, Option.some.injEq] at hu hv
        have hval := congrArg Fin.val (hv.trans hu.symm)
        simp only [Fin.val_castSucc, Fin.val_last] at hval
        exact absurd hval (ne_of_lt (prevCyclic (by omega) ⟨v.val, h2⟩).isLt)
      · have hu' : u.val = m := by have := u.isLt; omega
        have hv' : v.val = m := by have := v.isLt; omega
        exact Fin.ext (hu'.trans hv'.symm))

/-- `M^h_3 = {(u_i, w_i) | i ≤ m}` on `(m + 1, m + 1)` (`main.tex:556`). -/
private def advMh3 {m : ℕ} : PartialMatching (m + 1) (m + 1) :=
  PartialMatching.ofInjOn (fun u => some u) (fun _ _ _ hu hv => Option.some.inj (hu.trans hv.symm))

private theorem advM1_unique {m : ℕ} (hm : 2 ≤ m) {M₁ : PartialMatching (m + 1) 1}
    (hM₁ : ((advStage2 hm).restrictWomen (show 1 ≤ m by omega)).IsStable M₁) :
    M₁ = advM1 := by
  have h1_match : M₁ ⟨1, by omega⟩ = some ⟨0, Nat.zero_lt_one⟩ := by
    by_contra hne
    have hnone : M₁ ⟨1, by omega⟩ = none := by
      cases h : M₁ ⟨1, by omega⟩ with
      | none => rfl
      | some w => exact absurd (h.trans (congrArg some (Fin.ext (by omega)))) hne
    refine hM₁ ⟨1, by omega⟩ ⟨0, Nat.zero_lt_one⟩ ⟨hne, Or.inl hnone, ?_⟩
    cases hsym : M₁.symm ⟨0, Nat.zero_lt_one⟩ with
    | none => exact Or.inl rfl
    | some u' =>
      have hu'ne : u' ≠ ⟨1, by omega⟩ := fun heq => hne (M₁.eq_some_iff.1 (heq ▸ hsym))
      refine Or.inr ⟨u', rfl, ?_⟩
      rw [CompleteInstance.restrictWomen_womenRank, CompleteInstance.restrictWomen_womenRank]
      have h0eq : Fin.castLE (show 1 ≤ m by omega) ⟨0, Nat.zero_lt_one⟩ = ⟨0, by omega⟩ := rfl
      rw [h0eq]
      have hrank1 : ((advStage2 hm).womenRank ⟨0, by omega⟩ ⟨1, by omega⟩).val = 0 := by
        have h1lt : (1 : ℕ) < m := by omega
        have hnext : (⟨1, h1lt⟩ : Fin m) = nextCyclic (by omega) ⟨0, by omega⟩ := by
          refine Fin.ext ?_
          simp [nextCyclic, Nat.mod_eq_of_lt h1lt]
        simp only [advStage2, CompleteInstance.womenRank_mk, appendLastPerm, Equiv.coe_fn_symm_mk,
          h1lt, ↓reduceDIte, Fin.val_castSucc]
        rw [hnext, cyclicWomenPerm_symm_next]
      rw [Fin.lt_def, hrank1]
      have hnz : ((advStage2 hm).womenRank ⟨0, by omega⟩ u').val ≠ 0 := by
        intro hz
        have hEq : (advStage2 hm).womenRank ⟨0, by omega⟩ u' =
            (advStage2 hm).womenRank ⟨0, by omega⟩ ⟨1, by omega⟩ :=
          Fin.ext (hz.trans hrank1.symm)
        exact hu'ne ((advStage2 hm).womenRank_injective _ hEq)
      exact Nat.pos_of_ne_zero hnz
  refine PEquiv.ext fun u => ?_
  by_cases hu1 : u.val = 1
  · have hueq : u = ⟨1, by omega⟩ := Fin.ext hu1
    simp [advM1, hueq, h1_match]
  · simp only [advM1, PartialMatching.ofInjOn_apply, hu1, ↓reduceIte]
    cases h : M₁ u with
    | none => rfl
    | some w =>
      have hw : w = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      have hu_eq : u = ⟨1, by omega⟩ := M₁.inj (hw ▸ h) h1_match
      exact absurd (congrArg Fin.val hu_eq) hu1

private theorem isStable_advM1 {m : ℕ} (hm : 2 ≤ m) :
    ((advStage2 hm).restrictWomen (show 1 ≤ m by omega)).IsStable advM1 := by
  obtain ⟨M₁, hM₁⟩ := ((advStage2 hm).restrictWomen (show 1 ≤ m by omega)).exists_isStable
  rwa [← advM1_unique hm hM₁]

private theorem isStable_advMh2 {m : ℕ} (hm : 2 ≤ m) :
    (advStage2 hm).IsStable (advMh2 (m := m)) := by
  intro u w ⟨hne, hpu, hwu⟩
  by_cases hu : u.val < m
  · have hMu : advMh2 u = some ⟨u.val, hu⟩ := by simp [advMh2, hu]
    rcases hpu with hnone | ⟨w', hw', hlt⟩
    · simp [hMu] at hnone
    · have hw'eq : w' = ⟨u.val, hu⟩ := Option.some.inj (hw'.symm.trans hMu)
      rw [hw'eq, Fin.lt_def] at hlt
      have h0 : ((advStage2 hm).menRank u ⟨u.val, hu⟩).val = 0 := by
        simp only [advStage2, CompleteInstance.menRank_mk, hu, ↓reduceDIte]
        exact cyclicMenPerm_symm_self (by omega) ⟨u.val, hu⟩
      rw [h0] at hlt
      exact Nat.not_lt_zero _ hlt
  · have hMw : advMh2.symm w = some (Fin.castSucc w) :=
      advMh2.eq_some_iff.2 (by simp [advMh2, w.isLt])
    rw [hMw] at hwu
    rcases hwu with hnone | ⟨u', hu', hlt⟩
    · cases hnone
    · have hu'eq : u' = Fin.castSucc w := Option.some.inj hu'.symm
      rw [hu'eq, Fin.lt_def] at hlt
      have hul : ((advStage2 hm).womenRank w u).val = m := by
        simp [advStage2, CompleteInstance.womenRank_mk, appendLastPerm, hu]
      rw [hul] at hlt
      have hlt' : ((advStage2 hm).womenRank w (Fin.castSucc w)).val < m := by
        simp [advStage2, CompleteInstance.womenRank_mk, appendLastPerm, w.isLt]
      omega

private theorem isStable_advMf2 {m : ℕ} (hm : 2 ≤ m) :
    (advStage2 hm).IsStable (advMf2 hm) := by
  intro u w ⟨_, _, hwu⟩
  have hMw : (advMf2 hm).symm w = some (Fin.castSucc (nextCyclic (by omega) w)) := by
    refine (advMf2 hm).eq_some_iff.2 ?_
    simp only [advMf2, PartialMatching.ofInjOn_apply, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte,
      Fin.eta, prevCyclic_nextCyclic]
  rw [hMw] at hwu
  rcases hwu with hnone | ⟨u', hu', hlt⟩
  · cases hnone
  · have hu'eq : u' = Fin.castSucc (nextCyclic (by omega) w) := Option.some.inj hu'.symm
    rw [hu'eq, Fin.lt_def] at hlt
    have h0 : ((advStage2 hm).womenRank w (Fin.castSucc (nextCyclic (by omega) w))).val = 0 := by
      simp only [advStage2, CompleteInstance.womenRank_mk, appendLastPerm, Equiv.coe_fn_symm_mk,
        Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta]
      exact cyclicWomenPerm_symm_next (by omega) w
    rw [h0] at hlt
    exact Nat.not_lt_zero _ hlt

/-- **Key characterization (`main.tex:533, 537`)**: `advStage2 hm` has ONLY TWO stable matchings,
namely `advMh2` (men-optimal) and `advMf2 hm` (women-optimal). -/
private theorem advStage2_stable_cases {m : ℕ} (hm : 2 ≤ m)
    {M : PartialMatching (m + 1) m} (hM : (advStage2 hm).IsStable M) :
    M = advMh2 ∨ M = advMf2 hm := by
  -- Step 1: `Fin.last m` is unmatched in `M` (same matched men as `advMh2` by Rural Hospitals!).
  have hsame := (advStage2 hm).matchedMen_eq_of_isStable hM (isStable_advMh2 hm)
  have hlast_none : M (Fin.last m) = none := by
    have hEq := congrArg (Fin.last m ∈ ·) hsame
    rw [PartialMatching.mem_matchedProposers, PartialMatching.mem_matchedProposers] at hEq
    have hMh_last : advMh2 (Fin.last m) = none := by simp [advMh2]
    rw [hMh_last] at hEq
    exact Option.not_isSome_iff_eq_none.1 (by simp [hEq])
  -- Step 2: `advMh2` men-dominates `M` (every `u < m` gets rank 0, `last m` is unmatched in both).
  have hdom : MenDominates (advStage2 hm).toIncomplete advMh2 M := by
    intro u
    by_cases hu : u.val < m
    · have hMu : advMh2 u = some ⟨u.val, hu⟩ := by simp [advMh2, hu]
      rw [hMu, CompleteInstance.toIncomplete_propRank_some]
      have h0 : ((advStage2 hm).menRank u ⟨u.val, hu⟩).val = 0 := by
        simp only [advStage2, CompleteInstance.menRank_mk, hu, ↓reduceDIte]
        exact cyclicMenPerm_symm_self (by omega) ⟨u.val, hu⟩
      rw [h0]
      exact Nat.zero_le _
    · have hul : u = Fin.last m := Fin.ext (by have := u.isLt; simp; omega)
      rw [hul, hlast_none]
      have hMh_last : advMh2 (Fin.last m) = none := by simp [advMh2]
      rw [hMh_last]
  -- Step 3: By opposing interests, each woman `w` gets `u_{next w}` (rank 0) or `u_w` (rank 1).
  have hwoman_choice : ∀ w : Fin m,
      M.symm w = some (Fin.castSucc w) ∨
        M.symm w = some (Fin.castSucc (nextCyclic (by omega) w)) := by
    intro w
    have hwdom := womenDominates_of_menDominates
      ((advStage2 hm).isIndividuallyRational_toIncomplete advMh2)
      (((advStage2 hm).isStable_iff_toIncomplete M).1 hM) hdom w
    have hMhw : advMh2.symm w = some (Fin.castSucc w) :=
      advMh2.eq_some_iff.2 (by simp [advMh2, w.isLt])
    rw [hMhw, CompleteInstance.toIncomplete_recvRank_some] at hwdom
    have hrank1 : ((advStage2 hm).womenRank w (Fin.castSucc w)).val = 1 := by
      simp only [advStage2, CompleteInstance.womenRank_mk, appendLastPerm, Equiv.coe_fn_symm_mk,
        Fin.val_castSucc, w.isLt, ↓reduceDIte, Fin.eta]
      exact cyclicWomenPerm_symm_self hm w
    rw [hrank1] at hwdom
    cases hMw : M.symm w with
    | none =>
      rw [hMw, CompleteInstance.toIncomplete_recvRank_none] at hwdom
      omega
    | some u =>
      rw [hMw, CompleteInstance.toIncomplete_recvRank_some] at hwdom
      have hr01 : ((advStage2 hm).womenRank w u).val = 0 ∨
          ((advStage2 hm).womenRank w u).val = 1 := by omega
      rcases hr01 with hr0 | hr1
      · right
        have h0 : ((advStage2 hm).womenRank w
            (Fin.castSucc (nextCyclic (by omega) w))).val = 0 := by
          simp only [advStage2, CompleteInstance.womenRank_mk, appendLastPerm, Equiv.coe_fn_symm_mk,
            Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta]
          exact cyclicWomenPerm_symm_next (by omega) w
        have hueq : u = Fin.castSucc (nextCyclic (by omega) w) :=
          (advStage2 hm).womenRank_injective w (Fin.ext (hr0.trans h0.symm))
        rw [hueq]
      · left
        have hueq : u = Fin.castSucc w :=
          (advStage2 hm).womenRank_injective w (Fin.ext (hr1.trans hrank1.symm))
        rw [hueq]
  -- Step 4: Either every woman chooses `u_{next w}` (`M = advMf2 hm`), or some woman chooses `u_w`
  -- which propagates around the cycle so every woman chooses `u_w` (`M = advMh2`).
  by_cases hall : ∀ w : Fin m, M.symm w = some (Fin.castSucc (nextCyclic (by omega) w))
  · right
    refine PEquiv.ext fun u => ?_
    by_cases hu : u.val < m
    · let i : Fin m := ⟨u.val, hu⟩
      have hu_eq : u = Fin.castSucc i := Fin.ext rfl
      have hsym := hall (prevCyclic (by omega) i)
      rw [nextCyclic_prevCyclic] at hsym
      have hMu : M u = some (prevCyclic (by omega) i) :=
        (congrArg M hu_eq).trans (M.eq_some_iff.1 hsym)
      simpa [advMf2, hu, i] using hMu
    · have hul : u = Fin.last m := Fin.ext (by have := u.isLt; simp; omega)
      simp [advMf2, hul, hlast_none]
  · left
    push Not at hall
    obtain ⟨w₀, hw₀ne⟩ := hall
    have hw₀ : M.symm w₀ = some (Fin.castSucc w₀) :=
      (hwoman_choice w₀).resolve_right hw₀ne
    -- Backward step around the cycle: `M.symm w = some w → M.symm (prev w) = some (prev w)`.
    have hstep : ∀ w : Fin m, M.symm w = some (Fin.castSucc w) →
        M.symm (prevCyclic (by omega) w) = some (Fin.castSucc (prevCyclic (by omega) w)) := by
      intro w hw
      rcases hwoman_choice (prevCyclic (by omega) w) with hself | hnext
      · exact hself
      · rw [nextCyclic_prevCyclic] at hnext
        have heq := Option.some.inj ((M.eq_some_iff.1 hnext).symm.trans (M.eq_some_iff.1 hw))
        exact absurd (congrArg (nextCyclic (by omega)) heq)
          (by rw [nextCyclic_prevCyclic]; exact (nextCyclic_ne_self hm w).symm)
    -- By induction on `d`, `M.symm (prev^[d] w₀) = some (prev^[d] w₀)`.
    have hiter : ∀ d : ℕ, M.symm ((prevCyclic (by omega))^[d] w₀) =
        some (Fin.castSucc ((prevCyclic (by omega))^[d] w₀)) := by
      intro d
      induction d with
      | zero => exact hw₀
      | succ d ih =>
        rw [Function.iterate_succ_apply']
        exact hstep _ ih
    have hall_self : ∀ w : Fin m, M.symm w = some (Fin.castSucc w) := by
      intro w
      -- `prev^[d] w₀ = w` for `d = (w₀ + m - w) % m`.
      have hprev_iter : ∀ d : ℕ, ((prevCyclic (by omega))^[d] w₀).val =
          (w₀.val + m - d % m) % m := by
        intro d
        induction d with
        | zero =>
          simp only [Function.iterate_zero, id_eq, Nat.zero_mod, Nat.sub_zero]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt w₀.isLt]
        | succ d ih =>
          rw [Function.iterate_succ_apply']
          simp only [prevCyclic, ih]
          have h1 : ((w₀.val + m - d % m) % m + m - 1) % m =
              (w₀.val + m - (d + 1) % m) % m := by
            have hd := Nat.mod_lt d (show 0 < m by omega)
            have hw0 := w₀.isLt
            by_cases hdlast : d % m + 1 = m
            · have hmod1 : (d + 1) % m = 0 := by
                rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < m by omega), hdlast, Nat.mod_self]
              rw [hmod1, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hw0]
              have hsub : (w₀.val + m - d % m) % m = (w₀.val + 1) % m := by
                have : w₀.val + m - d % m = w₀.val + 1 := by omega
                rw [this]
              rw [hsub]
              by_cases hwlast : w₀.val + 1 = m
              · rw [hwlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
                omega
              · have hmodw : (w₀.val + 1) % m = w₀.val + 1 := Nat.mod_eq_of_lt (by omega)
                rw [hmodw]
                have : w₀.val + 1 + m - 1 = w₀.val + m := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hw0]
            · have hmod1 : (d + 1) % m = d % m + 1 := by
                rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < m by omega),
                  Nat.mod_eq_of_lt (by omega)]
              rw [hmod1]
              by_cases hcmp : d % m ≤ w₀.val
              · have hsub : (w₀.val + m - d % m) % m = w₀.val - d % m := by
                  have : w₀.val + m - d % m = (w₀.val - d % m) + m := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hsub]
                congr 1; omega
              · have hsub : (w₀.val + m - d % m) % m = w₀.val + m - d % m :=
                  Nat.mod_eq_of_lt (by omega)
                rw [hsub]
                have : w₀.val + m - d % m + m - 1 = (w₀.val + m - (d % m + 1)) + m := by omega
                rw [this, Nat.add_mod_right]
          exact h1
      let d := (w₀.val + m - w.val) % m
      have hd_eq : (prevCyclic (by omega))^[d] w₀ = w := by
        refine Fin.ext ?_
        rw [hprev_iter d]
        have hw := w.isLt; have hw0 := w₀.isLt
        have hd_lt : d < m := Nat.mod_lt _ (by omega)
        rw [Nat.mod_eq_of_lt hd_lt]
        by_cases hcmp : w.val ≤ w₀.val
        · have hd_val : d = w₀.val - w.val := by
            have : w₀.val + m - w.val = (w₀.val - w.val) + m := by omega
            simp only [d, this, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hd_val]
          have : w₀.val + m - (w₀.val - w.val) = w.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hw]
        · have hd_val : d = w₀.val + m - w.val := Nat.mod_eq_of_lt (by omega)
          rw [hd_val]
          have : w₀.val + m - (w₀.val + m - w.val) = w.val := by omega
          rw [this, Nat.mod_eq_of_lt hw]
      exact hd_eq ▸ hiter d
    refine PEquiv.ext fun u => ?_
    by_cases hu : u.val < m
    · have hsym := hall_self ⟨u.val, hu⟩
      have hMu : M u = some ⟨u.val, hu⟩ := M.eq_some_iff.1 hsym
      simpa [advMh2, hu] using hMu
    · have hul : u = Fin.last m := Fin.ext (by have := u.isLt; simp; omega)
      simp [advMh2, hul, hlast_none]

private theorem isStable_advMf3 {m : ℕ} (hm : 2 ≤ m) :
    (advStage3Case1 hm).IsStable (advMf3 hm) := by
  intro u w ⟨_, _, hwu⟩
  by_cases hw : w.val < m
  · let w₀ : Fin m := ⟨w.val, hw⟩
    have hw_eq : w = Fin.castSucc w₀ := Fin.ext rfl
    have hsym : (advMf3 hm).symm w = some (Fin.castSucc (nextCyclic (by omega) w₀)) :=
      (advMf3 hm).eq_some_iff.2 (by
        simp [advMf3, hw_eq, prevCyclic_nextCyclic])
    rw [hsym] at hwu
    rcases hwu with hnone | ⟨u', hu', hlt⟩
    · cases hnone
    · have hu'eq : u' = Fin.castSucc (nextCyclic (by omega) w₀) := Option.some.inj hu'.symm
      rw [hu'eq, Fin.lt_def] at hlt
      have h0 : ((advStage3Case1 hm).womenRank w (Fin.castSucc (nextCyclic (by omega) w₀))).val =
          0 := by
        simp only [advStage3Case1, advStage2, CompleteInstance.womenRank_mk, hw, ↓reduceDIte,
          appendLastPerm, Equiv.coe_fn_symm_mk, Fin.val_castSucc, Fin.is_lt, Fin.eta]
        exact cyclicWomenPerm_symm_next (by omega) w₀
      rw [h0] at hlt
      exact Nat.not_lt_zero _ hlt
  · have hwl : w = Fin.last m := Fin.ext (by have := w.isLt; simp; omega)
    have hsym : (advMf3 hm).symm w = some (Fin.last m) :=
      (advMf3 hm).eq_some_iff.2 (by simp [advMf3, hwl])
    rw [hsym] at hwu
    rcases hwu with hnone | ⟨u', hu', hlt⟩
    · cases hnone
    · have hu'eq : u' = Fin.last m := Option.some.inj hu'.symm
      rw [hu'eq, Fin.lt_def] at hlt
      have h0 : ((advStage3Case1 hm).womenRank w (Fin.last m)).val = 0 := by
        simp [advStage3Case1, CompleteInstance.womenRank_mk, hw]
      rw [h0] at hlt
      exact Nat.not_lt_zero _ hlt

private theorem advStage3Case2_unique {m : ℕ} (hm : 2 ≤ m)
    {M₃ : PartialMatching (m + 1) (m + 1)} (hM₃ : (advStage3Case2 hm).IsStable M₃) :
    M₃ = advMh3 := by
  -- Every man is matched in `M₃` (equal sides `m + 1 = m + 1`).
  have hperf : ∀ u : Fin (m + 1), (M₃ u).isSome :=
    (advStage3Case2 hm).isSome_of_isStable_of_le hM₃ le_rfl
  -- Step 1: `M₃ (Fin.last m) = some (Fin.last m)` (`main.tex:552`).
  have hlast : M₃ (Fin.last m) = some (Fin.last m) := by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hperf (Fin.last m))
    by_contra hne
    have hw_lt : w.val < m := by
      have := w.isLt
      have hwne : w.val ≠ m := fun h => hne (hw.trans (congrArg some (Fin.ext h)))
      omega
    let i : Fin m := ⟨w.val, hw_lt⟩
    have hw_eq : w = Fin.castSucc i := Fin.ext rfl
    have hne_i : M₃ (Fin.castSucc i) ≠ some w := fun h =>
      absurd (M₃.inj h hw) (by intro hEq; have := congrArg Fin.val hEq; simp at this; omega)
    refine hM₃ (Fin.castSucc i) w ⟨hne_i, ?_, ?_⟩
    · obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.1 (hperf (Fin.castSucc i))
      have hw'ne : w' ≠ w := fun heq => hne_i (heq ▸ hw')
      refine Or.inr ⟨w', hw', ?_⟩
      rw [Fin.lt_def]
      have h0 : ((advStage3Case2 hm).menRank (Fin.castSucc i) w).val = 0 := by
        simp only [advStage3Case2, CompleteInstance.menRank_mk, insertLastAtOnePerm,
          Equiv.coe_fn_symm_mk, Fin.val_castSucc, i.isLt, ↓reduceDIte, hw_lt, Fin.eta]
        have hzero : ((cyclicMenPerm (by omega) i).symm ⟨w.val, hw_lt⟩).val = 0 :=
          cyclicMenPerm_symm_self (by omega) i
        simp only [hzero, ↓reduceIte]
      rw [h0]
      have hnz : ((advStage3Case2 hm).menRank (Fin.castSucc i) w').val ≠ 0 := by
        intro hz
        exact hw'ne ((advStage3Case2 hm).menRank_injective _ (Fin.ext (hz.trans h0.symm)))
      exact Nat.pos_of_ne_zero hnz
    · refine Or.inr ⟨Fin.last m, M₃.eq_some_iff.2 hw, ?_⟩
      rw [Fin.lt_def]
      have h1 : ((advStage3Case2 hm).womenRank w (Fin.castSucc i)).val < m := by
        simp [advStage3Case2, advStage2, CompleteInstance.womenRank_mk, hw_lt,
          appendLastPerm, i.isLt]
      have h2 : ((advStage3Case2 hm).womenRank w (Fin.last m)).val = m := by
        simp [advStage3Case2, advStage2, CompleteInstance.womenRank_mk, hw_lt, appendLastPerm]
      omega
  -- Step 2: For every `i < m`, `M₃ (Fin.castSucc i) = some (Fin.castSucc i)` (`main.tex:554`).
  refine PEquiv.ext fun u => ?_
  simp only [advMh3, PartialMatching.ofInjOn_apply]
  by_cases hu : u.val < m
  · let i : Fin m := ⟨u.val, hu⟩
    have hu_eq : u = Fin.castSucc i := Fin.ext rfl
    by_contra hne
    obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.1 (hperf u)
    have hw'ne_i : w' ≠ u := fun heq => hne (heq ▸ hw')
    have hw'ne_last : w' ≠ Fin.last m := fun heq =>
      absurd (M₃.inj (heq ▸ hw') hlast)
        (by intro hEq; have := congrArg Fin.val hEq; simp at this; omega)
    have hw'_lt : w'.val < m := by
      have := w'.isLt
      have : w'.val ≠ m := fun h => hw'ne_last (Fin.ext h)
      omega
    have hne_last : M₃ u ≠ some (Fin.last m) :=
      fun h => hw'ne_last (Option.some.inj (hw'.symm.trans h))
    refine hM₃ u (Fin.last m) ⟨hne_last, Or.inr ⟨w', hw', ?_⟩,
      Or.inr ⟨Fin.last m, M₃.eq_some_iff.2 hlast, ?_⟩⟩
    · rw [Fin.lt_def]
      have hr_last : ((advStage3Case2 hm).menRank u (Fin.last m)).val = 1 := by
        simp [advStage3Case2, CompleteInstance.menRank_mk, hu, insertLastAtOnePerm]
      have hr_w' : 2 ≤ ((advStage3Case2 hm).menRank u w').val := by
        simp only [advStage3Case2, CompleteInstance.menRank_mk, hu, ↓reduceDIte,
          insertLastAtOnePerm, Equiv.coe_fn_symm_mk, hw'_lt]
        have hnz : ((cyclicMenPerm (by omega) ⟨u.val, hu⟩).symm ⟨w'.val, hw'_lt⟩).val ≠ 0 := by
          intro hz
          have hEq := (cyclicMenPerm (by omega) ⟨u.val, hu⟩).symm.injective
            (Fin.ext (hz.trans (cyclicMenPerm_symm_self (by omega) ⟨u.val, hu⟩).symm))
          exact hw'ne_i (Fin.ext (by simpa using congrArg Fin.val hEq))
        simp only [hnz, ↓reduceIte]
        omega
      omega
    · simp only [advStage3Case2, CompleteInstance.womenRank_mk, Fin.val_last, lt_self_iff_false,
        ↓reduceDIte]
      change u < Fin.last m
      exact Fin.lt_def.2 hu
  · have hul : u = Fin.last m := Fin.ext (by have := u.isLt; simp; omega)
    rw [hul, hlast]

private theorem isStable_advMh3 {m : ℕ} (hm : 2 ≤ m) :
    (advStage3Case2 hm).IsStable (advMh3 (m := m)) := by
  obtain ⟨M₃, hM₃⟩ := (advStage3Case2 hm).exists_isStable
  rwa [← advStage3Case2_unique hm hM₃]

/-! ### Exact divorce counts for the adversarial instances -/

private theorem divorceCount_advM1_advMh2 {m : ℕ} (hm : 2 ≤ m) :
    divorceCount (castWomen (show 1 ≤ m by omega) advM1) advMh2 = 1 := by
  rw [divorceCount_eq_card_divorcedMen]
  have heq : divorcedMen (castWomen (show 1 ≤ m by omega) advM1) advMh2 =
      {⟨1, by omega⟩} := by
    ext u
    simp only [mem_divorcedMen, Finset.mem_singleton, castWomen_apply]
    by_cases hu1 : u.val = 1
    · have h1m : 1 < m + 1 := by omega
      have hueq : u = ⟨1, h1m⟩ := Fin.ext hu1
      have h1lt : (1 : ℕ) < m := by omega
      subst hueq
      simp only [advM1, advMh2, PartialMatching.ofInjOn_apply, h1lt, ↓reduceIte, ↓reduceDIte,
        Option.map_some, Option.isSome_some, ne_eq, Option.some.injEq, true_and, iff_true]
      intro hEq
      have hval := congrArg Fin.val hEq
      simp at hval
    · have hne : u ≠ ⟨1, by omega⟩ := fun h => hu1 (congrArg Fin.val h)
      simp [advM1, hu1, hne]
  rw [heq, Finset.card_singleton]

private theorem divorceCount_advM1_advMf2 {m : ℕ} (hm : 2 ≤ m) :
    divorceCount (castWomen (show 1 ≤ m by omega) advM1) (advMf2 hm) = 0 := by
  rw [divorceCount_eq_card_divorcedMen, Finset.card_eq_zero]
  ext u
  simp only [mem_divorcedMen, Finset.notMem_empty, iff_false, castWomen_apply]
  by_cases hu1 : u.val = 1
  · have h1m : 1 < m + 1 := by omega
    have hueq : u = ⟨1, h1m⟩ := Fin.ext hu1
    have h1lt : (1 : ℕ) < m := by omega
    subst hueq
    simp only [advM1, advMf2, PartialMatching.ofInjOn_apply, h1lt, ↓reduceIte, ↓reduceDIte,
      Option.map_some, Option.isSome_some, ne_eq, Option.some.injEq, true_and, not_not]
    refine Fin.ext ?_
    simp only [Fin.val_castLE, prevCyclic]
    have : 1 + m - 1 = m := by omega
    rw [this, Nat.mod_self]
  · simp [advM1, hu1]

private theorem divorceCount_advMf2_advMf3 {m : ℕ} (hm : 2 ≤ m) :
    divorceCount (castWomen (Nat.le_succ m) (advMf2 hm)) (advMf3 hm) = 0 := by
  rw [divorceCount_eq_card_divorcedMen, Finset.card_eq_zero]
  ext u
  simp only [mem_divorcedMen, Finset.notMem_empty, iff_false, castWomen_apply]
  by_cases hu : u.val < m
  · simp only [advMf2, advMf3, PartialMatching.ofInjOn_apply, hu, ↓reduceDIte, Option.map_some,
      Option.isSome_some, ne_eq, Option.some.injEq, true_and, not_not]
    exact Fin.ext rfl
  · simp [advMf2, hu]

private theorem divorceCount_advMh2_advMh3 {m : ℕ} :
    divorceCount (castWomen (Nat.le_succ m) (advMh2 (m := m))) advMh3 = 0 := by
  rw [divorceCount_eq_card_divorcedMen, Finset.card_eq_zero]
  ext u
  simp only [mem_divorcedMen, Finset.notMem_empty, iff_false, castWomen_apply]
  by_cases hu : u.val < m
  · simp only [advMh2, advMh3, PartialMatching.ofInjOn_apply, hu, ↓reduceDIte, Option.map_some,
      Option.isSome_some, ne_eq, Option.some.injEq, true_and, not_not]
    exact Fin.ext rfl
  · simp [advMh2, hu]

private theorem divorceCount_advMf2_advMh3 {m : ℕ} (hm : 2 ≤ m) :
    divorceCount (castWomen (Nat.le_succ m) (advMf2 hm)) advMh3 = m := by
  rw [divorceCount_eq_card_divorcedMen]
  have heq : divorcedMen (castWomen (Nat.le_succ m) (advMf2 hm)) advMh3 =
      Finset.univ.filter fun u : Fin (m + 1) => u.val < m := by
    ext u
    simp only [mem_divorcedMen, Finset.mem_filter, Finset.mem_univ, true_and, castWomen_apply]
    by_cases hu : u.val < m
    · simp only [advMf2, advMh3, PartialMatching.ofInjOn_apply, hu, ↓reduceDIte, Option.map_some,
        Option.isSome_some, ne_eq, Option.some.injEq, true_and, iff_true]
      intro hEq
      have hprev : prevCyclic (by omega) ⟨u.val, hu⟩ = ⟨u.val, hu⟩ :=
        Fin.ext (by simpa using congrArg Fin.val hEq)
      have hnext := congrArg (nextCyclic (by omega)) hprev
      rw [nextCyclic_prevCyclic] at hnext
      exact nextCyclic_ne_self hm ⟨u.val, hu⟩ hnext.symm
    · simp [advMf2, hu]
  rw [heq]
  have hbij : (Finset.univ.filter fun u : Fin (m + 1) => u.val < m).card =
      (Finset.univ : Finset (Fin m)).card := by
    refine Finset.card_bij (fun u hu => ⟨u.val, (Finset.mem_filter.1 hu).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun u₁ _ u₂ _ hEq => Fin.ext (by simpa using congrArg Fin.val hEq))
      (fun i _ => ⟨Fin.castSucc i, Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
  simpa using hbij

/-! ### Theorem 3 and Remark (`main.tex:508-558`) -/

/-- **Remark (`main.tex:558`)**: for every `n ≥ 3` and every `c < (n - 1 : ℝ)`, no deterministic
online algorithm for `3-A-SMP` on `n` men is `c`-competitive. -/
theorem no_competitive_threeStage_fixed_n {n : ℕ} (hn : 3 ≤ n) {c : ℝ}
    (hc : c < ((n - 1 : ℕ) : ℝ)) (alg : OnlineThreeStageArrivalAlg) :
    ¬ alg.IsCompetitiveForMen n c := by
  intro hcomp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  have h12 : 1 ≤ m := by omega
  have h23 : m ≤ m + 1 := Nat.le_succ m
  have hM1_eq : alg.stage1 ((advStage2 hm).restrictWomen h12) = advM1 :=
    advM1_unique hm (alg.stage1_stable _)
  rcases advStage2_stable_cases hm (alg.stage2_stable h12 (advStage2 hm)) with hMh | hMf
  · -- Case 1 (`main.tex:543-545`): `alg` picks `M^h_2`; extend to `advStage3Case1 hm` (`OPT = 0`).
    have hbound := hcomp h12 h23 (advStage3Case1 hm) advM1 (advMf2 hm) (advMf3 hm)
      (by rw [advStage3Case1_restrictWomen]; exact isStable_advM1 hm)
      (by rw [advStage3Case1_restrictWomen]; exact isStable_advMf2 hm)
      (isStable_advMf3 hm)
    have hopt : divorceCount (castWomen h12 advM1) (advMf2 hm) +
        divorceCount (castWomen h23 (advMf2 hm)) (advMf3 hm) = 0 := by
      rw [divorceCount_advM1_advMf2 hm, divorceCount_advMf2_advMf3 hm]
    have halg_ge : 1 ≤ alg.divorcesOn h12 h23 (advStage3Case1 hm) := by
      simp only [OnlineThreeStageArrivalAlg.divorcesOn, advStage3Case1_restrictWomen, hM1_eq, hMh,
        divorceCount_advM1_advMh2 hm]
      omega
    rw [hopt] at hbound
    have h1 : (1 : ℝ) ≤ (alg.divorcesOn h12 h23 (advStage3Case1 hm) : ℝ) := by
      exact_mod_cast halg_ge
    simp only [Nat.cast_zero, mul_zero] at hbound
    linarith
  · -- Case 2 (`main.tex:547-556`): `alg` picks `M^f_2`; extend to `advStage3Case2 hm` where
    -- `OPT = 1` and `ALG = m = n - 1`.
    have hbound := hcomp h12 h23 (advStage3Case2 hm) advM1 advMh2 advMh3
      (by rw [advStage3Case2_restrictWomen]; exact isStable_advM1 hm)
      (by rw [advStage3Case2_restrictWomen]; exact isStable_advMh2 hm)
      (isStable_advMh3 hm)
    have hopt : divorceCount (castWomen h12 advM1) advMh2 +
        divorceCount (castWomen h23 (advMh2 (m := m))) advMh3 = 1 := by
      rw [divorceCount_advM1_advMh2 hm, divorceCount_advMh2_advMh3]
    have hM3_eq : alg.stage3 h12 h23 (advStage3Case2 hm) = advMh3 :=
      advStage3Case2_unique hm (alg.stage3_stable h12 h23 (advStage3Case2 hm))
    have halg_eq : alg.divorcesOn h12 h23 (advStage3Case2 hm) = m := by
      simp only [OnlineThreeStageArrivalAlg.divorcesOn, advStage3Case2_restrictWomen, hM1_eq, hMf,
        hM3_eq, divorceCount_advM1_advMf2 hm, divorceCount_advMf2_advMh3 hm, zero_add]
    rw [hopt, halg_eq] at hbound
    simp only [Nat.cast_one, mul_one] at hbound
    simp only [Nat.add_sub_cancel] at hc
    linarith

/-- **Theorem 3 (`main.tex:508-510`)**: for 3 stages and any constant `c : ℝ`, there is no
`c`-competitive deterministic online algorithm for `3-A-SMP`. -/
theorem no_competitive_threeStage (c : ℝ) (alg : OnlineThreeStageArrivalAlg) :
    ¬ alg.IsCompetitive c := by
  intro hcomp
  obtain ⟨N, hN⟩ := exists_nat_gt c
  let m : ℕ := max 2 N
  have hm : 3 ≤ m + 1 := by omega
  have hc : c < (((m + 1) - 1 : ℕ) : ℝ) := by
    simp only [Nat.add_sub_cancel]
    have hle : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 2 N
    exact lt_of_lt_of_le hN hle
  exact no_competitive_threeStage_fixed_n hm hc alg (hcomp (m + 1))


/-! ### Non-vacuity witness for `OnlineThreeStageArrivalAlg` and Theorem 3 -/

/-- The type `OnlineThreeStageArrivalAlg` is inhabited (for instance, by the greedy algorithm that
returns the men-optimal stable matching at every stage), confirming Theorem 3 is non-vacuous. -/
theorem onlineThreeStageArrivalAlg_nonempty : Nonempty OnlineThreeStageArrivalAlg :=
  ⟨{ stage1 := fun I₁ => I₁.menOptimal
     stage2 := fun _ I₂ => I₂.menOptimal
     stage3 := fun _ _ I₃ => I₃.menOptimal
     stage1_stable := fun I₁ => I₁.isStable_menOptimal
     stage2_stable := fun _ I₂ => I₂.isStable_menOptimal
     stage3_stable := fun _ _ I₃ => I₃.isStable_menOptimal }⟩

end Papers.arxiv_2207_02057
