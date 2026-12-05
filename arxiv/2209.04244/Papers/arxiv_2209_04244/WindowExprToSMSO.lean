module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S Hitarth, M. Praveen, "WEX: Formal
   Specifications for Windows in Stream Processing", arXiv:2209.04244,
   https://arxiv.org/abs/2209.04244. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04244.WindowExpr

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin

/-!
# Window Expressions to Guarded S-MSO (`lem:ExprToWSMSO`)

This module formalizes the second half of Appendix B (`main.tex:1555-1581`) of arXiv:2209.04244
(*WEX: Formal Specifications for Windows in Stream Processing*): translating every window
expression `R` (and optional-prefix window expression `OptWindowExpr`) into an equivalent
guarded S-MSO formula `φ(x_b, x_e)`.

## Main results

* `Papers.arxiv_2209_04244.windowExpr_to_guardedSMSO`: `lem:ExprToWSMSO`
  (`main.tex:1555-1581`) for all `k ≤ i_b ≤ i_e < w.length`.
* `Papers.arxiv_2209_04244.optWindowExpr_to_guardedSMSO`: Converse of
  `guardedSMSO_to_optWindowExpr`, completing exact expressive equivalence between `GuardedSMSO`
  and `OptWindowExpr` on all `k ≤ i_b ≤ i_e < w.length`.
-/

public section

namespace Papers.arxiv_2209_04244

section ExprToWSMSO

variable {α Ψ : Type*} {k : ℕ}

private lemma snoc1_xb {N : ℕ} (v : Fin 2 → Fin N) (t : Fin N) :
    Fin.snoc (α := fun _ ↦ Fin N) v t (0 : Fin 2).castSucc = v 0 :=
  Fin.snoc_castSucc (α := fun _ ↦ Fin N) t v 0

private lemma snoc1_xe {N : ℕ} (v : Fin 2 → Fin N) (t : Fin N) :
    Fin.snoc (α := fun _ ↦ Fin N) v t (1 : Fin 2).castSucc = v 1 :=
  Fin.snoc_castSucc (α := fun _ ↦ Fin N) t v 1

private lemma snoc1_one {N : ℕ} (v : Fin 2 → Fin N) (t : Fin N) :
    Fin.snoc (α := fun _ ↦ Fin N) v t 1 = v 1 := by
  rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl]
  exact snoc1_xe v t

private lemma snoc1_last {N : ℕ} (v : Fin 2 → Fin N) (t : Fin N) :
    Fin.snoc (α := fun _ ↦ Fin N) v t (Fin.last 2) = t :=
  Fin.snoc_last (α := fun _ ↦ Fin N) t v

private lemma snoc2_xb {N : ℕ} (v : Fin 2 → Fin N) (t₁ t₂ : Fin N) :
    Fin.snoc (α := fun _ ↦ Fin N) (Fin.snoc v t₁) t₂ (0 : Fin 2).castSucc.castSucc = v 0 := by
  rw [Fin.snoc_castSucc (α := fun _ ↦ Fin N), snoc1_xb]

private lemma snoc2_one {N : ℕ} (v : Fin 2 → Fin N) (t₁ t₂ : Fin N) :
    Fin.snoc (α := fun _ ↦ Fin N) (Fin.snoc v t₁) t₂ 1 = v 1 := by
  rw [show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl,
    Fin.snoc_castSucc (α := fun _ ↦ Fin N), snoc1_one]

private lemma snoc2_x {N : ℕ} (v : Fin 2 → Fin N) (t₁ t₂ : Fin N) :
    Fin.snoc (α := fun _ ↦ Fin N) (Fin.snoc v t₁) t₂ (Fin.last 2).castSucc = t₁ := by
  rw [Fin.snoc_castSucc (α := fun _ ↦ Fin N), snoc1_last]

private lemma snoc2_y {N : ℕ} (v : Fin 2 → Fin N) (t₁ t₂ : Fin N) :
    Fin.snoc (α := fun _ ↦ Fin N) (Fin.snoc v t₁) t₂ (Fin.last 3) = t₂ :=
  Fin.snoc_last (α := fun _ ↦ Fin N) t₂ (Fin.snoc v t₁)

private lemma snoc3_x {N : ℕ} (v : Fin 2 → Fin N) (t₁ t₂ t₃ : Fin N) :
    Fin.snoc (α := fun _ ↦ Fin N) (Fin.snoc (Fin.snoc v t₁) t₂) t₃
      (Fin.last 2).castSucc.castSucc = t₁ := by
  rw [Fin.snoc_castSucc (α := fun _ ↦ Fin N), snoc2_x]

private lemma snoc3_y {N : ℕ} (v : Fin 2 → Fin N) (t₁ t₂ t₃ : Fin N) :
    Fin.snoc (α := fun _ ↦ Fin N) (Fin.snoc (Fin.snoc v t₁) t₂) t₃
      (Fin.last 3).castSucc = t₂ := by
  rw [Fin.snoc_castSucc (α := fun _ ↦ Fin N), snoc2_y]

private lemma snoc3_z {N : ℕ} (v : Fin 2 → Fin N) (t₁ t₂ t₃ : Fin N) :
    Fin.snoc (α := fun _ ↦ Fin N) (Fin.snoc (Fin.snoc v t₁) t₂) t₃ (Fin.last 4) = t₃ :=
  Fin.snoc_last (α := fun _ ↦ Fin N) t₃ (Fin.snoc (Fin.snoc v t₁) t₂)

/-- Guarded S-MSO formula asserting that a `k`-SLA on `Fin r` accepts `w.take i_b`
(and in particular `i_b ≥ k + 1`, so the block index `x_b > 0`). -/
private def prefixKSLAtoGuarded {r : ℕ} (init : Fin r) (final : Fin r → Bool)
    (delta : Fin r → Fin r → Ψ) : GuardedSMSO Ψ 0 0 :=
  let allStates : List (Fin r) := List.finRange r
  let x : Fin 3 := Fin.last 2
  let y : Fin 4 := Fin.last 3
  let x' : Fin 4 := x.castSucc
  let xb2 : Fin 3 := (0 : Fin 2).castSucc
  let xb3 : Fin 4 := xb2.castSucc
  let nonemptyPre : GuardedSMSO Ψ 0 r := .exLe (.lt x xb2)
  let partCov : GuardedSMSO Ψ 1 r :=
    GuardedSMSO.imp (.lt x xb2) (GuardedSMSO.bigOr (allStates.map fun q ↦ .mem x q))
  let partDisj : GuardedSMSO Ψ 1 r :=
    GuardedSMSO.imp (.lt x xb2)
      (GuardedSMSO.bigAnd (allStates.flatMap fun q₁ ↦
        (allStates.filter fun q₂ ↦ decide (q₁ ≠ q₂)).map fun q₂ ↦
          .not (GuardedSMSO.and (.mem x q₁) (.mem x q₂))))
  let isFirst : GuardedSMSO Ψ 1 r := .not (.exLe (.lt y x'))
  let initCond : GuardedSMSO Ψ 1 r :=
    GuardedSMSO.imp (GuardedSMSO.and (.lt x xb2) isFirst)
      (GuardedSMSO.bigOr (allStates.map fun q ↦
        GuardedSMSO.and (.mem x q) (.guard (delta init q) x)))
  let z4 : Fin 5 := Fin.last 4
  let isSucc : GuardedSMSO Ψ 2 r :=
    GuardedSMSO.and (.lt x' y)
      (.not (.exLe (GuardedSMSO.and (.lt x'.castSucc z4) (.lt z4 y.castSucc))))
  let stepCond : GuardedSMSO Ψ 2 r :=
    GuardedSMSO.imp (GuardedSMSO.and (.lt x' xb3) (GuardedSMSO.and (.lt y xb3) isSucc))
      (GuardedSMSO.bigOr (allStates.flatMap fun q₁ ↦
        allStates.map fun q₂ ↦
          GuardedSMSO.and (.mem x' q₁) (GuardedSMSO.and (.mem y q₂) (.guard (delta q₁ q₂) y))))
  let isLastPre : GuardedSMSO Ψ 1 r :=
    GuardedSMSO.and (.lt x xb2)
      (.not (.exLe (GuardedSMSO.and (.lt x' y) (.lt y xb3))))
  let finalCond : GuardedSMSO Ψ 1 r :=
    GuardedSMSO.imp isLastPre
      (GuardedSMSO.bigOr ((allStates.filter fun q ↦ final q).map fun q ↦ .mem x q))
  GuardedSMSO.exSubs
    (GuardedSMSO.and nonemptyPre
      (GuardedSMSO.and (GuardedSMSO.allLe partCov)
        (GuardedSMSO.and (GuardedSMSO.allLe partDisj)
          (GuardedSMSO.and (GuardedSMSO.allLe initCond)
            (GuardedSMSO.and (GuardedSMSO.allLe (GuardedSMSO.allLe stepCond))
              (GuardedSMSO.allLe finalCond))))))

/-- Guarded S-MSO formula asserting that a `k`-SLA on `Fin r` accepts `w[x_b - k : x_e]`,
partitioning `[x_b, x_e]` into state sets `⊆ [0, x_e]`. -/
private def windowKSLAtoGuarded {r : ℕ} (init : Fin r) (final : Fin r → Bool)
    (delta : Fin r → Fin r → Ψ) : GuardedSMSO Ψ 0 0 :=
  let allStates : List (Fin r) := List.finRange r
  let x : Fin 3 := Fin.last 2
  let y : Fin 4 := Fin.last 3
  let x' : Fin 4 := x.castSucc
  let xb2 : Fin 3 := (0 : Fin 2).castSucc
  let xe2 : Fin 3 := (1 : Fin 2).castSucc
  let xb3 : Fin 4 := xb2.castSucc
  let inWin (u : Fin 3) : GuardedSMSO Ψ 1 r := GuardedSMSO.le xb2 u
  let partCov : GuardedSMSO Ψ 1 r :=
    GuardedSMSO.imp (inWin x) (GuardedSMSO.bigOr (allStates.map fun q ↦ .mem x q))
  let partDisj : GuardedSMSO Ψ 1 r :=
    GuardedSMSO.imp (inWin x)
      (GuardedSMSO.bigAnd (allStates.flatMap fun q₁ ↦
        (allStates.filter fun q₂ ↦ decide (q₁ ≠ q₂)).map fun q₂ ↦
          .not (GuardedSMSO.and (.mem x q₁) (.mem x q₂))))
  let initCond : GuardedSMSO Ψ 1 r :=
    GuardedSMSO.imp (GuardedSMSO.eq x xb2)
      (GuardedSMSO.bigOr (allStates.map fun q ↦
        GuardedSMSO.and (.mem x q) (.guard (delta init q) x)))
  let z4 : Fin 5 := Fin.last 4
  let isSucc : GuardedSMSO Ψ 2 r :=
    GuardedSMSO.and (.lt x' y)
      (.not (.exLe (GuardedSMSO.and (.lt x'.castSucc z4) (.lt z4 y.castSucc))))
  let stepCond : GuardedSMSO Ψ 2 r :=
    GuardedSMSO.imp
      (GuardedSMSO.and (GuardedSMSO.le xb3 x') (GuardedSMSO.and (GuardedSMSO.le xb3 y) isSucc))
      (GuardedSMSO.bigOr (allStates.flatMap fun q₁ ↦
        allStates.map fun q₂ ↦
          GuardedSMSO.and (.mem x' q₁) (GuardedSMSO.and (.mem y q₂) (.guard (delta q₁ q₂) y))))
  let finalCond : GuardedSMSO Ψ 1 r :=
    GuardedSMSO.imp (GuardedSMSO.eq x xe2)
      (GuardedSMSO.bigOr ((allStates.filter fun q ↦ final q).map fun q ↦ .mem x q))
  GuardedSMSO.exSubs
    (GuardedSMSO.and (GuardedSMSO.allLe partCov)
      (GuardedSMSO.and (GuardedSMSO.allLe partDisj)
        (GuardedSMSO.and (GuardedSMSO.allLe initCond)
          (GuardedSMSO.and (GuardedSMSO.allLe (GuardedSMSO.allLe stepCond))
            (GuardedSMSO.allLe finalCond)))))

private lemma realize_prefixKSLAtoGuarded {r : ℕ} (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (S : KSLA k 𝒜 (Fin r)) (finalB : Fin r → Bool) (hfin : ∀ q, finalB q = true ↔ q ∈ S.final)
    (w : List α) (i_b i_e : ℕ) (h : k ≤ i_b ∧ i_b ≤ i_e ∧ i_e < w.length) :
    (prefixKSLAtoGuarded S.init finalB S.delta).RecognizesWindow 𝒜 w i_b i_e ↔
      w.take i_b ∈ S.language := by
  rw [GuardedSMSO.recognizesWindow_iff 𝒜 _ w h, KSLA.mem_language_iff]
  let v : Fin 2 → Fin (blockList k w).length :=
    ![⟨i_b - k, by rw [length_blockList]; omega⟩, ⟨i_e - k, by rw [length_blockList]; omega⟩]
  have hv0 : (v 0).val = i_b - k := rfl
  have hv1 : (v 1).val = i_e - k := rfl
  have hlenW : (blockList k w).length = w.length - k := length_blockList k w
  change (prefixKSLAtoGuarded S.init finalB S.delta).toSMSO.RealizeBlocks 𝒜 (blockList k w) v
    Fin.elim0 ↔ _
  rw [prefixKSLAtoGuarded, GuardedSMSO.realize_exSubs]
  constructor
  · rintro ⟨W, _, hbody⟩
    simp only [GuardedSMSO.realize_and] at hbody
    rcases hbody with ⟨hnePre, hcov, hdisj, hinit, hstep, hlast⟩
    rw [GuardedSMSO.realize_exLe] at hnePre
    rcases hnePre with ⟨t0, _, ht0_lt⟩
    rw [GuardedSMSO.realize_lt, snoc1_last, snoc1_xb] at ht0_lt
    have hib_pos : k + 1 ≤ i_b := by
      have : t0.val < (v 0).val := ht0_lt
      omega
    have hpre_len : (w.take i_b).length = i_b := by rw [List.length_take]; omega
    have hbl_pre_len : (blockList k (w.take i_b)).length = i_b - k := by
      rw [length_blockList, hpre_len]
    have hbl_get : ∀ (t : Fin (i_b - k)),
        (blockList k (w.take i_b))[t.val]'(by omega) =
        (blockList k w)[t.val]'(by omega) := by
      intro t; funext j
      rw [getElem_blockList, getElem_blockList, List.getElem_take]
    have hle_xe : ∀ t : Fin (blockList k w).length, t < v 0 → t ≤ v 1 := by
      intro t ht
      change t.val ≤ (v 1).val
      have : t.val < (v 0).val := ht
      omega
    have hexQ : ∀ t : Fin (i_b - k), ∃ q : Fin r,
        (⟨t.val, by omega⟩ : Fin (blockList k w).length) ∈ W q := by
      intro t
      let t' : Fin (blockList k w).length := ⟨t.val, by omega⟩
      have ht'lt : t' < v 0 := by change t.val < i_b - k; exact t.isLt
      rw [GuardedSMSO.realize_allLe] at hcov
      have h1 := hcov t' (hle_xe t' ht'lt)
      rw [GuardedSMSO.realize_imp, GuardedSMSO.realize_bigOr] at h1
      have h2 := h1 (by rw [GuardedSMSO.realize_lt, snoc1_last, snoc1_xb]; exact ht'lt)
      simp only [List.mem_map, List.mem_finRange, true_and] at h2
      rcases h2 with ⟨_, ⟨q, rfl⟩, hqt⟩
      rw [GuardedSMSO.realize_mem, snoc1_last] at hqt
      exact ⟨q, hqt⟩
    have huniqQ : ∀ (t : Fin (i_b - k)) (q₁ q₂ : Fin r),
        (⟨t.val, by omega⟩ : Fin (blockList k w).length) ∈ W q₁ →
        (⟨t.val, by omega⟩ : Fin (blockList k w).length) ∈ W q₂ →
        q₁ = q₂ := by
      intro t q₁ q₂ h1 h2
      by_contra hne_q
      let t' : Fin (blockList k w).length := ⟨t.val, by omega⟩
      have ht'lt : t' < v 0 := by change t.val < i_b - k; exact t.isLt
      rw [GuardedSMSO.realize_allLe] at hdisj
      have hd1 := hdisj t' (hle_xe t' ht'lt)
      rw [GuardedSMSO.realize_imp, GuardedSMSO.realize_bigAnd] at hd1
      have hd2 := hd1 (by rw [GuardedSMSO.realize_lt, snoc1_last, snoc1_xb]; exact ht'lt)
      have hd3 := hd2 (.not (GuardedSMSO.and (.mem (Fin.last 2) q₁) (.mem (Fin.last 2) q₂))) (by
        simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq]
        exact ⟨q₁, q₂, hne_q, rfl⟩)
      rw [GuardedSMSO.realize_not, GuardedSMSO.realize_and, GuardedSMSO.realize_mem,
        GuardedSMSO.realize_mem, snoc1_last] at hd3
      exact hd3 ⟨h1, h2⟩
    let stateAt : Fin (i_b - k) → Fin r := fun t ↦ Classical.choose (hexQ t)
    have hstateAt : ∀ t, (⟨t.val, by omega⟩ : Fin (blockList k w).length) ∈ W (stateAt t) :=
      fun t ↦ Classical.choose_spec (hexQ t)
    let lastIdx : Fin (i_b - k) := ⟨i_b - k - 1, by omega⟩
    have hqf : stateAt lastIdx ∈ S.final := by
      let t' : Fin (blockList k w).length := ⟨lastIdx.val, by omega⟩
      have ht'lt : t' < v 0 := by change i_b - k - 1 < i_b - k; omega
      rw [GuardedSMSO.realize_allLe] at hlast
      have hl1 := hlast t' (hle_xe t' ht'lt)
      rw [GuardedSMSO.realize_imp, GuardedSMSO.realize_and, GuardedSMSO.realize_bigOr] at hl1
      have hl2 := hl1 ⟨by
        rw [GuardedSMSO.realize_lt, snoc1_last, snoc1_xb]; exact ht'lt, by
        rw [GuardedSMSO.realize_not, GuardedSMSO.realize_exLe]
        rintro ⟨y, _, hy⟩
        rw [GuardedSMSO.realize_and, GuardedSMSO.realize_lt, GuardedSMSO.realize_lt,
          snoc2_x, snoc2_y, snoc2_xb] at hy
        have h1' : t'.val < y.val := hy.1
        have h2' : y.val < (v 0).val := hy.2
        have : t'.val = i_b - k - 1 := rfl
        omega⟩
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hl2
      rcases hl2 with ⟨_, ⟨q, hqmem, rfl⟩, hqt⟩
      rw [GuardedSMSO.realize_mem, snoc1_last] at hqt
      have heq := huniqQ lastIdx (stateAt lastIdx) q (hstateAt lastIdx) hqt
      rw [heq]; exact (hfin q).mp hqmem
    refine ⟨stateAt lastIdx, hqf, by omega, (S.reachable_iff_exists_seq _ _ _).mpr ?_⟩
    let runSeq : Fin ((blockList k (w.take i_b)).length + 1) → Fin r :=
      Fin.cons S.init (fun t ↦ stateAt (Fin.cast hbl_pre_len t))
    refine ⟨runSeq, rfl, ?_, ?_⟩
    · have hc : (Fin.last (blockList k (w.take i_b)).length :
          Fin ((blockList k (w.take i_b)).length + 1)) =
          (Fin.cast hbl_pre_len.symm lastIdx).succ := by
        ext; simp [lastIdx, hbl_pre_len]; omega
      rw [hc]
      exact (Fin.cons_succ (α := fun _ ↦ Fin r) S.init _ _).trans (by simp)
    · intro t
      by_cases ht0 : t.val = 0
      · let t0 : Fin (blockList k w).length := ⟨0, by omega⟩
        have ht0lt : t0 < v 0 := by change 0 < i_b - k; omega
        rw [GuardedSMSO.realize_allLe] at hinit
        have hi1 := hinit t0 (hle_xe t0 ht0lt)
        rw [GuardedSMSO.realize_imp, GuardedSMSO.realize_and, GuardedSMSO.realize_bigOr] at hi1
        have hi2 := hi1 ⟨by
          rw [GuardedSMSO.realize_lt, snoc1_last, snoc1_xb]; exact ht0lt, by
          rw [GuardedSMSO.realize_not, GuardedSMSO.realize_exLe]
          rintro ⟨y, _, hy⟩
          rw [GuardedSMSO.realize_lt, snoc2_y, snoc2_x] at hy
          have : y.val < 0 := hy
          omega⟩
        simp only [List.mem_map, List.mem_finRange, true_and] at hi2
        rcases hi2 with ⟨_, ⟨q, rfl⟩, hboth⟩
        rw [GuardedSMSO.realize_and, GuardedSMSO.realize_mem, GuardedSMSO.realize_guard,
          snoc1_last] at hboth
        let z0 : Fin (i_b - k) := ⟨0, by omega⟩
        have heq := huniqQ z0 (stateAt z0) q (hstateAt z0) hboth.1
        have hr0 : runSeq t.castSucc = S.init := by
          have : t.castSucc = 0 := Fin.ext ht0
          rw [this]; rfl
        have hr1 : runSeq t.succ = q := by
          have h1 := Fin.cons_succ (α := fun _ ↦ Fin r) S.init
            (fun u ↦ stateAt (Fin.cast hbl_pre_len u)) t
          have h2 : Fin.cast hbl_pre_len t = z0 := Fin.ext ht0
          rw [show runSeq t.succ = _ from h1, h2, heq]
        rw [hr0, hr1]
        have hget := hbl_get z0
        have hget' : (blockList k (w.take i_b))[t.val] = (blockList k w)[0]'(by omega) := by
          have : (blockList k (w.take i_b))[t.val] = (blockList k (w.take i_b))[0]'(by omega) := by
            congr 1
          rw [this]; exact hget
        rw [hget']
        exact hboth.2
      · let prev : Fin (i_b - k) := ⟨t.val - 1, by have := t.isLt; omega⟩
        let curr : Fin (i_b - k) := ⟨t.val, by have := t.isLt; omega⟩
        let p' : Fin (blockList k w).length := ⟨t.val - 1, by have := t.isLt; omega⟩
        let c' : Fin (blockList k w).length := ⟨t.val, by have := t.isLt; omega⟩
        have hp'lt : p' < v 0 := by change t.val - 1 < i_b - k; have := t.isLt; omega
        have hc'lt : c' < v 0 := by change t.val < i_b - k; have := t.isLt; omega
        rw [GuardedSMSO.realize_allLe] at hstep
        have hs1 := hstep p' (hle_xe p' hp'lt)
        rw [GuardedSMSO.realize_allLe] at hs1
        have hs2 := hs1 c' (by rw [snoc1_one]; exact hle_xe c' hc'lt)
        rw [GuardedSMSO.realize_imp, GuardedSMSO.realize_and, GuardedSMSO.realize_and,
          GuardedSMSO.realize_and, GuardedSMSO.realize_bigOr] at hs2
        have hs3 := hs2 ⟨by
          rw [GuardedSMSO.realize_lt, snoc2_x, snoc2_xb]; exact hp'lt, by
          rw [GuardedSMSO.realize_lt, snoc2_y, snoc2_xb]; exact hc'lt, by
          rw [GuardedSMSO.realize_lt, snoc2_x, snoc2_y]
          change t.val - 1 < t.val; omega, by
          rw [GuardedSMSO.realize_not, GuardedSMSO.realize_exLe]
          rintro ⟨z, _, hz⟩
          rw [GuardedSMSO.realize_and, GuardedSMSO.realize_lt, GuardedSMSO.realize_lt,
            snoc3_x, snoc3_z, snoc3_y] at hz
          have h1' : p'.val < z.val := hz.1
          have h2' : z.val < c'.val := hz.2
          have : p'.val = t.val - 1 := rfl
          have : c'.val = t.val := rfl
          omega⟩
        simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hs3
        rcases hs3 with ⟨_, ⟨q₁, q₂, rfl⟩, hall⟩
        rw [GuardedSMSO.realize_and, GuardedSMSO.realize_and, GuardedSMSO.realize_mem,
          GuardedSMSO.realize_mem, GuardedSMSO.realize_guard, snoc2_x, snoc2_y] at hall
        have heq1 := huniqQ prev (stateAt prev) q₁ (hstateAt prev) hall.1
        have heq2 := huniqQ curr (stateAt curr) q₂ (hstateAt curr) hall.2.1
        have hr1 : runSeq t.castSucc = q₁ := by
          let pt : Fin (blockList k (w.take i_b)).length := ⟨t.val - 1, by have := t.isLt; omega⟩
          have hpt : t.castSucc = pt.succ := by ext; simp [pt]; omega
          rw [hpt]
          exact (Fin.cons_succ (α := fun _ ↦ Fin r) S.init _ pt).trans heq1
        have hr2 : runSeq t.succ = q₂ :=
          (Fin.cons_succ (α := fun _ ↦ Fin r) S.init _ t).trans heq2
        rw [hr1, hr2, hbl_get curr]
        exact hall.2.2
  · rintro ⟨qf, hqf, hpre_ge, hr⟩
    have hib_pos : k + 1 ≤ i_b := by
      have : (w.take i_b).length ≤ i_b := List.length_take_le _ _
      omega
    have hpre_len : (w.take i_b).length = i_b := by rw [List.length_take]; omega
    have hbl_pre_len : (blockList k (w.take i_b)).length = i_b - k := by
      rw [length_blockList, hpre_len]
    rw [S.reachable_iff_exists_seq] at hr
    rcases hr with ⟨runSeq, hr0, hrl, hrstep⟩
    let W : Fin r → Set (Fin (blockList k w).length) := fun q ↦
      { t | ∃ ht : t.val < (blockList k (w.take i_b)).length,
        runSeq (⟨t.val, ht⟩ : Fin (blockList k (w.take i_b)).length).succ = q }
    have hWb : ∀ q t, t ∈ W q → t ≤ v 1 := by
      intro q t ⟨ht, _⟩
      change t.val ≤ (v 1).val; omega
    refine ⟨W, hWb, ?_⟩
    simp only [GuardedSMSO.realize_and]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [GuardedSMSO.realize_exLe]
      refine ⟨⟨0, by omega⟩, by change 0 ≤ (v 1).val; omega, ?_⟩
      rw [GuardedSMSO.realize_lt, snoc1_last, snoc1_xb]
      change 0 < (v 0).val; omega
    · rw [GuardedSMSO.realize_allLe]
      intro t _
      rw [GuardedSMSO.realize_imp, GuardedSMSO.realize_bigOr]
      intro hlt
      rw [GuardedSMSO.realize_lt, snoc1_last, snoc1_xb] at hlt
      have ht_pre : t.val < (blockList k (w.take i_b)).length := by
        have : t.val < (v 0).val := hlt; omega
      let q := runSeq (⟨t.val, ht_pre⟩ : Fin (blockList k (w.take i_b)).length).succ
      refine ⟨.mem (Fin.last 2) q, ?_, ?_⟩
      · simp only [List.mem_map, List.mem_finRange, true_and]; exact ⟨q, rfl⟩
      · rw [GuardedSMSO.realize_mem, snoc1_last]
        exact ⟨ht_pre, rfl⟩
    · rw [GuardedSMSO.realize_allLe]
      intro t _
      rw [GuardedSMSO.realize_imp, GuardedSMSO.realize_bigAnd]
      intro _ _ hmem
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hmem
      rcases hmem with ⟨q₁, q₂, hne, rfl⟩
      rw [GuardedSMSO.realize_not, GuardedSMSO.realize_and, GuardedSMSO.realize_mem,
        GuardedSMSO.realize_mem, snoc1_last]
      rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
      exact hne (h1.symm.trans h2)
    · rw [GuardedSMSO.realize_allLe]
      intro t _
      rw [GuardedSMSO.realize_imp, GuardedSMSO.realize_and, GuardedSMSO.realize_bigOr]
      rintro ⟨hlt, hnot⟩
      rw [GuardedSMSO.realize_lt, snoc1_last, snoc1_xb] at hlt
      have ht_pre : t.val < (blockList k (w.take i_b)).length := by
        have : t.val < (v 0).val := hlt; omega
      have ht0 : t.val = 0 := by
        by_contra hne
        rw [GuardedSMSO.realize_not, GuardedSMSO.realize_exLe] at hnot
        apply hnot
        refine ⟨⟨0, by omega⟩, by rw [snoc1_one]; change 0 ≤ (v 1).val; omega, ?_⟩
        rw [GuardedSMSO.realize_lt, snoc2_y, snoc2_x]
        change 0 < t.val; omega
      let tPre : Fin (blockList k (w.take i_b)).length := ⟨t.val, ht_pre⟩
      let q := runSeq tPre.succ
      refine ⟨GuardedSMSO.and (.mem (Fin.last 2) q) (.guard (S.delta S.init q) (Fin.last 2)),
        ?_, ?_⟩
      · simp only [List.mem_map, List.mem_finRange, true_and]; exact ⟨q, rfl⟩
      · rw [GuardedSMSO.realize_and, GuardedSMSO.realize_mem, GuardedSMSO.realize_guard,
          snoc1_last]
        refine ⟨⟨ht_pre, rfl⟩, ?_⟩
        have hs := hrstep tPre
        have hcast : runSeq tPre.castSucc = S.init := by
          have : tPre.castSucc = 0 := Fin.ext ht0
          rw [this, hr0]
        rw [hcast] at hs
        have hget : (blockList k (w.take i_b))[t.val] = (blockList k w)[t.val] := by
          funext j; rw [getElem_blockList, getElem_blockList, List.getElem_take]
        simpa [tPre, q, hget] using hs
    · rw [GuardedSMSO.realize_allLe]
      intro t₁ _
      rw [GuardedSMSO.realize_allLe]
      intro t₂ _
      rw [GuardedSMSO.realize_imp, GuardedSMSO.realize_and, GuardedSMSO.realize_and,
        GuardedSMSO.realize_and, GuardedSMSO.realize_bigOr]
      rintro ⟨hlt1, hlt2, hlt12, hnot⟩
      rw [GuardedSMSO.realize_lt, snoc2_x, snoc2_xb] at hlt1
      rw [GuardedSMSO.realize_lt, snoc2_y, snoc2_xb] at hlt2
      rw [GuardedSMSO.realize_lt, snoc2_x, snoc2_y] at hlt12
      have ht1_pre : t₁.val < (blockList k (w.take i_b)).length := by
        have : t₁.val < (v 0).val := hlt1; omega
      have ht2_pre : t₂.val < (blockList k (w.take i_b)).length := by
        have : t₂.val < (v 0).val := hlt2; omega
      have hsucc : t₂.val = t₁.val + 1 := by
        by_contra hne
        rw [GuardedSMSO.realize_not, GuardedSMSO.realize_exLe] at hnot
        have hm_lt : t₁.val + 1 < (blockList k w).length := by
          have : t₁.val < t₂.val := hlt12; have := t₂.isLt; omega
        let mid : Fin (blockList k w).length := ⟨t₁.val + 1, hm_lt⟩
        apply hnot
        refine ⟨mid, by rw [snoc2_one]; change t₁.val + 1 ≤ (v 1).val; omega, ?_⟩
        rw [GuardedSMSO.realize_and, GuardedSMSO.realize_lt, GuardedSMSO.realize_lt,
          snoc3_x, snoc3_z, snoc3_y]
        have : t₁.val < t₂.val := hlt12
        exact ⟨by change t₁.val < t₁.val + 1; omega, by change t₁.val + 1 < t₂.val; omega⟩
      let p1 : Fin (blockList k (w.take i_b)).length := ⟨t₁.val, ht1_pre⟩
      let p2 : Fin (blockList k (w.take i_b)).length := ⟨t₂.val, ht2_pre⟩
      let q₁ := runSeq p1.succ
      let q₂ := runSeq p2.succ
      refine ⟨GuardedSMSO.and (.mem (Fin.last 2).castSucc q₁)
        (GuardedSMSO.and (.mem (Fin.last 3) q₂) (.guard (S.delta q₁ q₂) (Fin.last 3))), ?_, ?_⟩
      · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
        exact ⟨q₁, q₂, rfl⟩
      · rw [GuardedSMSO.realize_and, GuardedSMSO.realize_and, GuardedSMSO.realize_mem,
          GuardedSMSO.realize_mem, GuardedSMSO.realize_guard, snoc2_x, snoc2_y]
        refine ⟨⟨ht1_pre, rfl⟩, ⟨ht2_pre, rfl⟩, ?_⟩
        have hs := hrstep p2
        have hcast : p2.castSucc = p1.succ := by ext; simp [p1, p2, hsucc]
        rw [hcast] at hs
        have hget : (blockList k (w.take i_b))[t₂.val] = (blockList k w)[t₂.val] := by
          funext j; rw [getElem_blockList, getElem_blockList, List.getElem_take]
        simpa [p2, q₁, q₂, hget] using hs
    · rw [GuardedSMSO.realize_allLe]
      intro t _
      rw [GuardedSMSO.realize_imp, GuardedSMSO.realize_and, GuardedSMSO.realize_bigOr]
      rintro ⟨hlt, hnot⟩
      rw [GuardedSMSO.realize_lt, snoc1_last, snoc1_xb] at hlt
      have ht_lt : t.val < i_b - k := hlt
      have ht_last : t.val + 1 = i_b - k := by
        by_contra hne
        rw [GuardedSMSO.realize_not, GuardedSMSO.realize_exLe] at hnot
        let nxt : Fin (blockList k w).length := ⟨t.val + 1, by omega⟩
        apply hnot
        refine ⟨nxt, by rw [snoc1_one]; change t.val + 1 ≤ (v 1).val; omega, ?_⟩
        rw [GuardedSMSO.realize_and, GuardedSMSO.realize_lt, GuardedSMSO.realize_lt,
          snoc2_x, snoc2_y, snoc2_xb]
        exact ⟨by change t.val < t.val + 1; omega, by change t.val + 1 < (v 0).val; omega⟩
      have ht_pre : t.val < (blockList k (w.take i_b)).length := by omega
      let pLast : Fin (blockList k (w.take i_b)).length := ⟨t.val, ht_pre⟩
      have hsucc_last : pLast.succ = Fin.last (blockList k (w.take i_b)).length := by
        ext; simp [pLast, Fin.last, hbl_pre_len, ht_last]
      have hqfin : runSeq pLast.succ ∈ S.final := by rw [hsucc_last, hrl]; exact hqf
      refine ⟨.mem (Fin.last 2) (runSeq pLast.succ), ?_, ?_⟩
      · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
        exact ⟨runSeq pLast.succ, (hfin _).mpr hqfin, rfl⟩
      · rw [GuardedSMSO.realize_mem, snoc1_last]
        exact ⟨ht_pre, rfl⟩

private lemma realize_windowKSLAtoGuarded {r : ℕ} (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (S : KSLA k 𝒜 (Fin r)) (finalB : Fin r → Bool) (hfin : ∀ q, finalB q = true ↔ q ∈ S.final)
    (w : List α) (i_b i_e : ℕ) (h : k ≤ i_b ∧ i_b ≤ i_e ∧ i_e < w.length) :
    (windowKSLAtoGuarded S.init finalB S.delta).RecognizesWindow 𝒜 w i_b i_e ↔
      wordSlice w (i_b - k) i_e ∈ S.language := by
  rw [GuardedSMSO.recognizesWindow_iff 𝒜 _ w h, KSLA.mem_language_iff]
  let v : Fin 2 → Fin (blockList k w).length :=
    ![⟨i_b - k, by rw [length_blockList]; omega⟩, ⟨i_e - k, by rw [length_blockList]; omega⟩]
  have hv0 : (v 0).val = i_b - k := rfl
  have hv1 : (v 1).val = i_e - k := rfl
  have hlenW : (blockList k w).length = w.length - k := length_blockList k w
  have hwin_len : (wordSlice w (i_b - k) i_e).length = i_e + 1 - (i_b - k) :=
    length_wordSlice (by omega : i_b - k ≤ i_e) h.2.2
  have hwin_ge : k + 1 ≤ (wordSlice w (i_b - k) i_e).length := by omega
  have hbl_win_len : (blockList k (wordSlice w (i_b - k) i_e)).length = i_e + 1 - i_b := by
    rw [length_blockList, hwin_len]; omega
  have hbl_get : ∀ (t : Fin (i_e + 1 - i_b)),
      (blockList k (wordSlice w (i_b - k) i_e))[t.val]'(by omega) =
      (blockList k w)[i_b - k + t.val]'(by omega) := by
    intro t; funext j
    rw [getElem_blockList, getElem_blockList, getElem_wordSlice]
    congr 1; omega
  change (windowKSLAtoGuarded S.init finalB S.delta).toSMSO.RealizeBlocks 𝒜 (blockList k w) v
    Fin.elim0 ↔ _
  rw [windowKSLAtoGuarded, GuardedSMSO.realize_exSubs]
  constructor
  · rintro ⟨W, _, hbody⟩
    simp only [GuardedSMSO.realize_and] at hbody
    rcases hbody with ⟨hcov, hdisj, hinit, hstep, hlast⟩
    have hexQ : ∀ t : Fin (i_e + 1 - i_b), ∃ q : Fin r,
        (⟨i_b - k + t.val, by omega⟩ : Fin (blockList k w).length) ∈ W q := by
      intro t
      let t' : Fin (blockList k w).length := ⟨i_b - k + t.val, by omega⟩
      have ht'ge : v 0 ≤ t' := by change i_b - k ≤ i_b - k + t.val; omega
      have ht'le : t' ≤ v 1 := by change i_b - k + t.val ≤ i_e - k; have := t.isLt; omega
      rw [GuardedSMSO.realize_allLe] at hcov
      have h1 := hcov t' ht'le
      rw [GuardedSMSO.realize_imp, GuardedSMSO.realize_le, snoc1_xb, snoc1_last,
        GuardedSMSO.realize_bigOr] at h1
      have h2 := h1 ht'ge
      simp only [List.mem_map, List.mem_finRange, true_and] at h2
      rcases h2 with ⟨_, ⟨q, rfl⟩, hqt⟩
      rw [GuardedSMSO.realize_mem, snoc1_last] at hqt
      exact ⟨q, hqt⟩
    have huniqQ : ∀ (t : Fin (i_e + 1 - i_b)) (q₁ q₂ : Fin r),
        (⟨i_b - k + t.val, by omega⟩ : Fin (blockList k w).length) ∈ W q₁ →
        (⟨i_b - k + t.val, by omega⟩ : Fin (blockList k w).length) ∈ W q₂ →
        q₁ = q₂ := by
      intro t q₁ q₂ h1 h2
      by_contra hne_q
      let t' : Fin (blockList k w).length := ⟨i_b - k + t.val, by omega⟩
      have ht'ge : v 0 ≤ t' := by change i_b - k ≤ i_b - k + t.val; omega
      have ht'le : t' ≤ v 1 := by change i_b - k + t.val ≤ i_e - k; have := t.isLt; omega
      rw [GuardedSMSO.realize_allLe] at hdisj
      have hd1 := hdisj t' ht'le
      rw [GuardedSMSO.realize_imp, GuardedSMSO.realize_le, snoc1_xb, snoc1_last,
        GuardedSMSO.realize_bigAnd] at hd1
      have hd2 := hd1 ht'ge
      have hd3 := hd2 (.not (GuardedSMSO.and (.mem (Fin.last 2) q₁) (.mem (Fin.last 2) q₂))) (by
        simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq]
        exact ⟨q₁, q₂, hne_q, rfl⟩)
      rw [GuardedSMSO.realize_not, GuardedSMSO.realize_and, GuardedSMSO.realize_mem,
        GuardedSMSO.realize_mem, snoc1_last] at hd3
      exact hd3 ⟨h1, h2⟩
    let stateAt : Fin (i_e + 1 - i_b) → Fin r := fun t ↦ Classical.choose (hexQ t)
    have hstateAt : ∀ t,
        (⟨i_b - k + t.val, by omega⟩ : Fin (blockList k w).length) ∈ W (stateAt t) :=
      fun t ↦ Classical.choose_spec (hexQ t)
    let lastIdx : Fin (i_e + 1 - i_b) := ⟨i_e - i_b, by omega⟩
    have hqf : stateAt lastIdx ∈ S.final := by
      let t' : Fin (blockList k w).length := ⟨i_b - k + lastIdx.val, by omega⟩
      have heq_xe : t' = v 1 := by ext; change i_b - k + (i_e - i_b) = i_e - k; omega
      rw [GuardedSMSO.realize_allLe] at hlast
      have hl1 := hlast t' (le_of_eq heq_xe)
      rw [GuardedSMSO.realize_imp, GuardedSMSO.realize_eq, snoc1_last, snoc1_xe,
        GuardedSMSO.realize_bigOr] at hl1
      have hl2 := hl1 heq_xe
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hl2
      rcases hl2 with ⟨_, ⟨q, hqmem, rfl⟩, hqt⟩
      rw [GuardedSMSO.realize_mem, snoc1_last] at hqt
      have heq := huniqQ lastIdx (stateAt lastIdx) q (hstateAt lastIdx) hqt
      rw [heq]; exact (hfin q).mp hqmem
    refine ⟨stateAt lastIdx, hqf, hwin_ge, (S.reachable_iff_exists_seq _ _ _).mpr ?_⟩
    let runSeq : Fin ((blockList k (wordSlice w (i_b - k) i_e)).length + 1) → Fin r :=
      Fin.cons S.init (fun t ↦ stateAt (Fin.cast hbl_win_len t))
    refine ⟨runSeq, rfl, ?_, ?_⟩
    · have hc : (Fin.last (blockList k (wordSlice w (i_b - k) i_e)).length :
          Fin ((blockList k (wordSlice w (i_b - k) i_e)).length + 1)) =
          (Fin.cast hbl_win_len.symm lastIdx).succ := by
        ext; simp [lastIdx, hbl_win_len]; omega
      rw [hc]
      exact (Fin.cons_succ (α := fun _ ↦ Fin r) S.init _ _).trans (by simp)
    · intro t
      by_cases ht0 : t.val = 0
      · let t0 : Fin (blockList k w).length := ⟨i_b - k + 0, by omega⟩
        have heq_xb : t0 = v 0 := by ext; simp [t0, v]
        have ht0le : t0 ≤ v 1 := by change i_b - k + 0 ≤ i_e - k; omega
        rw [GuardedSMSO.realize_allLe] at hinit
        have hi1 := hinit t0 ht0le
        rw [GuardedSMSO.realize_imp, GuardedSMSO.realize_eq, snoc1_last, snoc1_xb,
          GuardedSMSO.realize_bigOr] at hi1
        have hi2 := hi1 heq_xb
        simp only [List.mem_map, List.mem_finRange, true_and] at hi2
        rcases hi2 with ⟨_, ⟨q, rfl⟩, hboth⟩
        rw [GuardedSMSO.realize_and, GuardedSMSO.realize_mem, GuardedSMSO.realize_guard,
          snoc1_last] at hboth
        let z0 : Fin (i_e + 1 - i_b) := ⟨0, by omega⟩
        have heq := huniqQ z0 (stateAt z0) q (hstateAt z0) hboth.1
        have hr0 : runSeq t.castSucc = S.init := by
          have : t.castSucc = 0 := Fin.ext ht0
          rw [this]; rfl
        have hr1 : runSeq t.succ = q := by
          have h1 := Fin.cons_succ (α := fun _ ↦ Fin r) S.init
            (fun u ↦ stateAt (Fin.cast hbl_win_len u)) t
          have h2 : Fin.cast hbl_win_len t = z0 := Fin.ext ht0
          rw [show runSeq t.succ = _ from h1, h2, heq]
        rw [hr0, hr1]
        have hget' : (blockList k (wordSlice w (i_b - k) i_e))[t.val] =
            (blockList k w)[i_b - k + 0]'(by omega) := by
          have : (blockList k (wordSlice w (i_b - k) i_e))[t.val] =
              (blockList k (wordSlice w (i_b - k) i_e))[0]'(by omega) := by congr 1
          rw [this]; exact hbl_get z0
        rw [hget']
        exact hboth.2
      · let prev : Fin (i_e + 1 - i_b) := ⟨t.val - 1, by have := t.isLt; omega⟩
        let curr : Fin (i_e + 1 - i_b) := ⟨t.val, by have := t.isLt; omega⟩
        let p' : Fin (blockList k w).length := ⟨i_b - k + (t.val - 1), by have := t.isLt; omega⟩
        let c' : Fin (blockList k w).length := ⟨i_b - k + t.val, by have := t.isLt; omega⟩
        have hp'le : p' ≤ v 1 := by change i_b - k + (t.val - 1) ≤ i_e - k; have := t.isLt; omega
        have hc'le : c' ≤ v 1 := by change i_b - k + t.val ≤ i_e - k; have := t.isLt; omega
        rw [GuardedSMSO.realize_allLe] at hstep
        have hs1 := hstep p' hp'le
        rw [GuardedSMSO.realize_allLe] at hs1
        have hs2 := hs1 c' (by rw [snoc1_one]; exact hc'le)
        rw [GuardedSMSO.realize_imp, GuardedSMSO.realize_and, GuardedSMSO.realize_and,
          GuardedSMSO.realize_and, GuardedSMSO.realize_bigOr] at hs2
        have hs3 := hs2 ⟨by
          rw [GuardedSMSO.realize_le, snoc2_xb, snoc2_x]
          change i_b - k ≤ i_b - k + (t.val - 1); omega, by
          rw [GuardedSMSO.realize_le, snoc2_xb, snoc2_y]
          change i_b - k ≤ i_b - k + t.val; omega, by
          rw [GuardedSMSO.realize_lt, snoc2_x, snoc2_y]
          change i_b - k + (t.val - 1) < i_b - k + t.val; omega, by
          rw [GuardedSMSO.realize_not, GuardedSMSO.realize_exLe]
          rintro ⟨z, _, hz⟩
          rw [GuardedSMSO.realize_and, GuardedSMSO.realize_lt, GuardedSMSO.realize_lt,
            snoc3_x, snoc3_z, snoc3_y] at hz
          have h1' : p'.val < z.val := hz.1
          have h2' : z.val < c'.val := hz.2
          have : p'.val = i_b - k + (t.val - 1) := rfl
          have : c'.val = i_b - k + t.val := rfl
          omega⟩
        simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hs3
        rcases hs3 with ⟨_, ⟨q₁, q₂, rfl⟩, hall⟩
        rw [GuardedSMSO.realize_and, GuardedSMSO.realize_and, GuardedSMSO.realize_mem,
          GuardedSMSO.realize_mem, GuardedSMSO.realize_guard, snoc2_x, snoc2_y] at hall
        have heq1 := huniqQ prev (stateAt prev) q₁ (hstateAt prev) hall.1
        have heq2 := huniqQ curr (stateAt curr) q₂ (hstateAt curr) hall.2.1
        have hr1 : runSeq t.castSucc = q₁ := by
          let pt : Fin (blockList k (wordSlice w (i_b - k) i_e)).length :=
            ⟨t.val - 1, by have := t.isLt; omega⟩
          have hpt : t.castSucc = pt.succ := by ext; simp [pt]; omega
          rw [hpt]
          exact (Fin.cons_succ (α := fun _ ↦ Fin r) S.init _ pt).trans heq1
        have hr2 : runSeq t.succ = q₂ :=
          (Fin.cons_succ (α := fun _ ↦ Fin r) S.init _ t).trans heq2
        rw [hr1, hr2, hbl_get curr]
        exact hall.2.2
  · rintro ⟨qf, hqf, _, hr⟩
    rw [S.reachable_iff_exists_seq] at hr
    rcases hr with ⟨runSeq, hr0, hrl, hrstep⟩
    let W : Fin r → Set (Fin (blockList k w).length) := fun q ↦
      { t | i_b - k ≤ t.val ∧
        ∃ ht : t.val - (i_b - k) < (blockList k (wordSlice w (i_b - k) i_e)).length,
          runSeq (⟨t.val - (i_b - k), ht⟩ :
            Fin (blockList k (wordSlice w (i_b - k) i_e)).length).succ = q }
    have hWb : ∀ q t, t ∈ W q → t ≤ v 1 := by
      intro q t ⟨_, ht, _⟩
      change t.val ≤ (v 1).val; omega
    refine ⟨W, hWb, ?_⟩
    simp only [GuardedSMSO.realize_and]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [GuardedSMSO.realize_allLe]
      intro t ht_le
      rw [GuardedSMSO.realize_imp, GuardedSMSO.realize_le, snoc1_xb, snoc1_last,
        GuardedSMSO.realize_bigOr]
      intro ht_ge
      have hge' : i_b - k ≤ t.val := ht_ge
      have hle' : t.val ≤ i_e - k := ht_le
      have hlt : t.val - (i_b - k) < (blockList k (wordSlice w (i_b - k) i_e)).length := by omega
      let q := runSeq (⟨t.val - (i_b - k), hlt⟩ :
        Fin (blockList k (wordSlice w (i_b - k) i_e)).length).succ
      refine ⟨.mem (Fin.last 2) q, ?_, ?_⟩
      · simp only [List.mem_map, List.mem_finRange, true_and]; exact ⟨q, rfl⟩
      · rw [GuardedSMSO.realize_mem, snoc1_last]
        exact ⟨hge', hlt, rfl⟩
    · rw [GuardedSMSO.realize_allLe]
      intro t _
      rw [GuardedSMSO.realize_imp, GuardedSMSO.realize_bigAnd]
      intro _ _ hmem
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hmem
      rcases hmem with ⟨q₁, q₂, hne, rfl⟩
      rw [GuardedSMSO.realize_not, GuardedSMSO.realize_and, GuardedSMSO.realize_mem,
        GuardedSMSO.realize_mem, snoc1_last]
      rintro ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩
      exact hne (h1.symm.trans h2)
    · rw [GuardedSMSO.realize_allLe]
      intro t _
      rw [GuardedSMSO.realize_imp, GuardedSMSO.realize_eq, snoc1_last, snoc1_xb,
        GuardedSMSO.realize_bigOr]
      intro heq
      have ht_eq : t.val = i_b - k := congr_arg Fin.val heq
      have hge' : i_b - k ≤ t.val := by omega
      have hlt : t.val - (i_b - k) < (blockList k (wordSlice w (i_b - k) i_e)).length := by omega
      let tWin : Fin (blockList k (wordSlice w (i_b - k) i_e)).length :=
        ⟨t.val - (i_b - k), hlt⟩
      let q := runSeq tWin.succ
      refine ⟨GuardedSMSO.and (.mem (Fin.last 2) q) (.guard (S.delta S.init q) (Fin.last 2)),
        ?_, ?_⟩
      · simp only [List.mem_map, List.mem_finRange, true_and]; exact ⟨q, rfl⟩
      · rw [GuardedSMSO.realize_and, GuardedSMSO.realize_mem, GuardedSMSO.realize_guard,
          snoc1_last]
        refine ⟨⟨hge', hlt, rfl⟩, ?_⟩
        have hs := hrstep tWin
        have hcast : runSeq tWin.castSucc = S.init := by
          have : tWin.castSucc = 0 := by ext; simp [tWin, ht_eq]
          rw [this, hr0]
        rw [hcast] at hs
        have hget : (blockList k (wordSlice w (i_b - k) i_e))[tWin.val] =
            (blockList k w)[t.val] := by
          have h0 := hbl_get ⟨tWin.val, by omega⟩
          have heq_idx : i_b - k + tWin.val = t.val := by simp [tWin, ht_eq]
          rw [h0]; congr 1
        simpa [q, hget] using hs
    · rw [GuardedSMSO.realize_allLe]
      intro t₁ _
      rw [GuardedSMSO.realize_allLe]
      intro t₂ ht2_le
      rw [snoc1_one] at ht2_le
      rw [GuardedSMSO.realize_imp, GuardedSMSO.realize_and, GuardedSMSO.realize_and,
        GuardedSMSO.realize_and, GuardedSMSO.realize_bigOr]
      rintro ⟨hge1, hge2, hlt12, hnot⟩
      rw [GuardedSMSO.realize_le, snoc2_xb, snoc2_x] at hge1
      rw [GuardedSMSO.realize_le, snoc2_xb, snoc2_y] at hge2
      rw [GuardedSMSO.realize_lt, snoc2_x, snoc2_y] at hlt12
      have h1ge : i_b - k ≤ t₁.val := hge1
      have h2ge : i_b - k ≤ t₂.val := hge2
      have h12 : t₁.val < t₂.val := hlt12
      have h2le : t₂.val ≤ i_e - k := ht2_le
      have hsucc : t₂.val = t₁.val + 1 := by
        by_contra hne
        rw [GuardedSMSO.realize_not, GuardedSMSO.realize_exLe] at hnot
        let mid : Fin (blockList k w).length := ⟨t₁.val + 1, by have := t₂.isLt; omega⟩
        apply hnot
        refine ⟨mid, by rw [snoc2_one]; change t₁.val + 1 ≤ (v 1).val; omega, ?_⟩
        rw [GuardedSMSO.realize_and, GuardedSMSO.realize_lt, GuardedSMSO.realize_lt,
          snoc3_x, snoc3_z, snoc3_y]
        exact ⟨by change t₁.val < t₁.val + 1; omega, by change t₁.val + 1 < t₂.val; omega⟩
      have hlt1 : t₁.val - (i_b - k) < (blockList k (wordSlice w (i_b - k) i_e)).length := by omega
      have hlt2 : t₂.val - (i_b - k) < (blockList k (wordSlice w (i_b - k) i_e)).length := by omega
      let p1 : Fin (blockList k (wordSlice w (i_b - k) i_e)).length :=
        ⟨t₁.val - (i_b - k), hlt1⟩
      let p2 : Fin (blockList k (wordSlice w (i_b - k) i_e)).length :=
        ⟨t₂.val - (i_b - k), hlt2⟩
      let q₁ := runSeq p1.succ
      let q₂ := runSeq p2.succ
      refine ⟨GuardedSMSO.and (.mem (Fin.last 2).castSucc q₁)
        (GuardedSMSO.and (.mem (Fin.last 3) q₂) (.guard (S.delta q₁ q₂) (Fin.last 3))), ?_, ?_⟩
      · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
        exact ⟨q₁, q₂, rfl⟩
      · rw [GuardedSMSO.realize_and, GuardedSMSO.realize_and, GuardedSMSO.realize_mem,
          GuardedSMSO.realize_mem, GuardedSMSO.realize_guard, snoc2_x, snoc2_y]
        refine ⟨⟨h1ge, hlt1, rfl⟩, ⟨h2ge, hlt2, rfl⟩, ?_⟩
        have hs := hrstep p2
        have hcast : p2.castSucc = p1.succ := by ext; simp [p1, p2]; omega
        rw [hcast] at hs
        have hget : (blockList k (wordSlice w (i_b - k) i_e))[p2.val] =
            (blockList k w)[t₂.val] := by
          have h0 := hbl_get ⟨p2.val, by omega⟩
          have heq_idx : i_b - k + p2.val = t₂.val := by simp [p2]; omega
          rw [h0]; congr 1
        simpa [q₁, q₂, hget] using hs
    · rw [GuardedSMSO.realize_allLe]
      intro t _
      rw [GuardedSMSO.realize_imp, GuardedSMSO.realize_eq, snoc1_last, snoc1_xe,
        GuardedSMSO.realize_bigOr]
      intro heq
      have ht_eq : t.val = i_e - k := congr_arg Fin.val heq
      have hge' : i_b - k ≤ t.val := by omega
      have hlt : t.val - (i_b - k) < (blockList k (wordSlice w (i_b - k) i_e)).length := by omega
      let pLast : Fin (blockList k (wordSlice w (i_b - k) i_e)).length :=
        ⟨t.val - (i_b - k), hlt⟩
      have hsucc_last : pLast.succ =
          Fin.last (blockList k (wordSlice w (i_b - k) i_e)).length := by
        ext; simp [pLast, Fin.last, hbl_win_len]; omega
      have hqfin : runSeq pLast.succ ∈ S.final := by rw [hsucc_last, hrl]; exact hqf
      refine ⟨.mem (Fin.last 2) (runSeq pLast.succ), ?_, ?_⟩
      · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
        exact ⟨runSeq pLast.succ, (hfin _).mpr hqfin, rfl⟩
      · rw [GuardedSMSO.realize_mem, snoc1_last]
        exact ⟨hge', hlt, rfl⟩

/-- Helper converting a finite `k`-SLA to a `Fin`-indexed `k`-SLA with identical language. -/
private noncomputable def reindexFin {Q : Type*} [Fintype Q]
    {𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ} (S : KSLA k 𝒜 Q) :
    KSLA k 𝒜 (Fin (Fintype.card Q)) :=
  let e := Fintype.equivFin Q
  { init := e S.init
    final := { i | e.symm i ∈ S.final }
    delta := fun i j ↦ S.delta (e.symm i) (e.symm j) }

private lemma language_reindexFin {Q : Type*} [Fintype Q]
    {𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ} (S : KSLA k 𝒜 Q) :
    (reindexFin S).language = S.language := by
  let e := Fintype.equivFin Q
  have hreach : ∀ (q₁ q₂ : Q) (bs : List (Fin (k + 1) → α)),
      (reindexFin S).Reachable (e q₁) bs (e q₂) ↔ S.Reachable q₁ bs q₂ := by
    intro q₁ q₂ bs
    induction bs generalizing q₁ with
    | nil => simp
    | cons b bs ih =>
      simp only [KSLA.reachable_cons]
      constructor
      · rintro ⟨i, hi, hrest⟩
        refine ⟨e.symm i, ?_, (ih (e.symm i)).mp (by simpa [e] using hrest)⟩
        simpa [reindexFin, e] using hi
      · rintro ⟨q, hq, hrest⟩
        refine ⟨e q, ?_, (ih q).mpr hrest⟩
        simpa [reindexFin, e] using hq
  ext w
  rw [KSLA.mem_language_iff, KSLA.mem_language_iff]
  constructor
  · rintro ⟨i, hi, hlen, hr⟩
    exact ⟨e.symm i, hi, hlen, (hreach S.init (e.symm i) _).mp (by simpa [reindexFin, e] using hr)⟩
  · rintro ⟨qf, hqf, hlen, hr⟩
    exact ⟨e qf, by simpa [reindexFin, e] using hqf, hlen, (hreach S.init qf _).mpr hr⟩

/-- Lemma `lem:ExprToWSMSO` (`main.tex:1555-1581`): every window expression `R` has an
equivalent guarded S-MSO formula `φ(x_b, x_e)` recognizing the exact same set of windows
for all `k ≤ i_b ≤ i_e < w.length`. -/
theorem windowExpr_to_guardedSMSO (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (R : WindowExpr Ψ) :
    ∃ φ : GuardedSMSO Ψ 0 0, ∀ (w : List α) (i_b i_e : ℕ),
      φ.RecognizesWindow 𝒜 w i_b i_e ↔ R.RecognizesWindow 𝒜 w i_b i_e := by
  classical
  let pairFormula (p : SRE Ψ × SRE Ψ) : GuardedSMSO Ψ 0 0 :=
    let S₁ := reindexFin (p.1.toKSLA 𝒜)
    let S₂ := reindexFin (p.2.toKSLA 𝒜)
    GuardedSMSO.and
      (prefixKSLAtoGuarded S₁.init (fun i ↦ decide (i ∈ S₁.final)) S₁.delta)
      (windowKSLAtoGuarded S₂.init (fun i ↦ decide (i ∈ S₂.final)) S₂.delta)
  refine ⟨GuardedSMSO.bigOr (R.map pairFormula), fun w i_b i_e ↦ ?_⟩
  by_cases h : k ≤ i_b ∧ i_b ≤ i_e ∧ i_e < w.length
  · rw [GuardedSMSO.recognizesWindow_iff 𝒜 _ w h, GuardedSMSO.realize_bigOr,
      WindowExpr.recognizesWindow_iff]
    simp only [h, true_and, List.mem_map]
    constructor
    · rintro ⟨_, ⟨p, hpR, rfl⟩, hpair⟩
      rw [GuardedSMSO.realize_and] at hpair
      have h1 := (realize_prefixKSLAtoGuarded 𝒜 (reindexFin (p.1.toKSLA 𝒜)) _
        (fun i ↦ decide_eq_true_iff) w i_b i_e h).mp
        ((GuardedSMSO.recognizesWindow_iff 𝒜 _ w h).mpr hpair.1)
      have h2 := (realize_windowKSLAtoGuarded 𝒜 (reindexFin (p.2.toKSLA 𝒜)) _
        (fun i ↦ decide_eq_true_iff) w i_b i_e h).mp
        ((GuardedSMSO.recognizesWindow_iff 𝒜 _ w h).mpr hpair.2)
      rw [language_reindexFin, SRE.language_toKSLA] at h1 h2
      exact ⟨p, hpR, h1, h2⟩
    · rintro ⟨p, hpR, h1, h2⟩
      refine ⟨pairFormula p, ⟨p, hpR, rfl⟩, ?_⟩
      rw [GuardedSMSO.realize_and]
      rw [← SRE.language_toKSLA, ← language_reindexFin] at h1 h2
      have hp1 := (GuardedSMSO.recognizesWindow_iff 𝒜 _ w h).mp
        ((realize_prefixKSLAtoGuarded 𝒜 (reindexFin (p.1.toKSLA 𝒜)) _
          (fun i ↦ decide_eq_true_iff) w i_b i_e h).mpr h1)
      have hp2 := (GuardedSMSO.recognizesWindow_iff 𝒜 _ w h).mp
        ((realize_windowKSLAtoGuarded 𝒜 (reindexFin (p.2.toKSLA 𝒜)) _
          (fun i ↦ decide_eq_true_iff) w i_b i_e h).mpr h2)
      exact ⟨hp1, hp2⟩
  · constructor
    · intro hrec; exact False.elim (h (GuardedSMSO.recognizesWindow_bounds 𝒜 _ w hrec))
    · intro hrec
      rw [WindowExpr.recognizesWindow_iff] at hrec
      exact False.elim (h ⟨hrec.1, hrec.2.1, hrec.2.2.1⟩)

/-- Converse translation for optional-prefix window expressions: every `OptWindowExpr` has an
equivalent guarded S-MSO formula on all `k ≤ i_b ≤ i_e < w.length`. -/
theorem optWindowExpr_to_guardedSMSO (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (R : OptWindowExpr Ψ) :
    ∃ φ : GuardedSMSO Ψ 0 0, ∀ (w : List α) (i_b i_e : ℕ),
      φ.RecognizesWindow 𝒜 w i_b i_e ↔ R.RecognizesWindow 𝒜 w i_b i_e := by
  classical
  let atStartK : GuardedSMSO Ψ 0 0 :=
    .not (.exLe (.lt (Fin.last 2) (0 : Fin 2).castSucc))
  let pairFormula (p : Option (SRE Ψ) × SRE Ψ) : GuardedSMSO Ψ 0 0 :=
    let S₂ := reindexFin (p.2.toKSLA 𝒜)
    let winF := windowKSLAtoGuarded S₂.init (fun i ↦ decide (i ∈ S₂.final)) S₂.delta
    match p.1 with
    | none => GuardedSMSO.and atStartK winF
    | some r₁ =>
        let S₁ := reindexFin (r₁.toKSLA 𝒜)
        GuardedSMSO.and
          (prefixKSLAtoGuarded S₁.init (fun i ↦ decide (i ∈ S₁.final)) S₁.delta) winF
  refine ⟨GuardedSMSO.bigOr (R.map pairFormula), fun w i_b i_e ↦ ?_⟩
  by_cases h : k ≤ i_b ∧ i_b ≤ i_e ∧ i_e < w.length
  · have hatStart : atStartK.toSMSO.RealizeBlocks 𝒜 (blockList k w)
        ![⟨i_b - k, by rw [length_blockList]; omega⟩,
          ⟨i_e - k, by rw [length_blockList]; omega⟩] Fin.elim0 ↔ i_b = k := by
      rw [show atStartK = .not (.exLe (.lt (Fin.last 2) (0 : Fin 2).castSucc)) from rfl,
        GuardedSMSO.realize_not, GuardedSMSO.realize_exLe]
      constructor
      · intro hno
        by_contra hne
        have hlenW := length_blockList k w
        apply hno
        refine ⟨⟨0, by omega⟩, by change 0 ≤ i_e - k; omega, ?_⟩
        rw [GuardedSMSO.realize_lt, snoc1_last, snoc1_xb]
        change 0 < i_b - k; omega
      · intro hik
        rintro ⟨t, _, hlt⟩
        rw [GuardedSMSO.realize_lt, snoc1_last, snoc1_xb] at hlt
        have : t.val < i_b - k := hlt
        omega
    rw [GuardedSMSO.recognizesWindow_iff 𝒜 _ w h, GuardedSMSO.realize_bigOr,
      OptWindowExpr.recognizesWindow_iff]
    simp only [h, true_and, List.mem_map]
    constructor
    · rintro ⟨_, ⟨p, hpR, rfl⟩, hpair⟩
      rcases p with ⟨op, r₂⟩
      cases op with
      | none =>
        rw [GuardedSMSO.realize_and] at hpair
        have h1 := hatStart.mp hpair.1
        have h2 := (realize_windowKSLAtoGuarded 𝒜 (reindexFin (r₂.toKSLA 𝒜)) _
          (fun i ↦ decide_eq_true_iff) w i_b i_e h).mp
          ((GuardedSMSO.recognizesWindow_iff 𝒜 _ w h).mpr hpair.2)
        rw [language_reindexFin, SRE.language_toKSLA] at h2
        exact ⟨(none, r₂), hpR, h1, h2⟩
      | some r₁ =>
        rw [GuardedSMSO.realize_and] at hpair
        have h1 := (realize_prefixKSLAtoGuarded 𝒜 (reindexFin (r₁.toKSLA 𝒜)) _
          (fun i ↦ decide_eq_true_iff) w i_b i_e h).mp
          ((GuardedSMSO.recognizesWindow_iff 𝒜 _ w h).mpr hpair.1)
        have h2 := (realize_windowKSLAtoGuarded 𝒜 (reindexFin (r₂.toKSLA 𝒜)) _
          (fun i ↦ decide_eq_true_iff) w i_b i_e h).mp
          ((GuardedSMSO.recognizesWindow_iff 𝒜 _ w h).mpr hpair.2)
        rw [language_reindexFin, SRE.language_toKSLA] at h1 h2
        exact ⟨(some r₁, r₂), hpR, h1, h2⟩
    · rintro ⟨⟨op, r₂⟩, hpR, h1, h2⟩
      refine ⟨pairFormula (op, r₂), ⟨(op, r₂), hpR, rfl⟩, ?_⟩
      cases op with
      | none =>
        dsimp only at h1 h2
        rw [GuardedSMSO.realize_and]
        rw [← SRE.language_toKSLA, ← language_reindexFin] at h2
        have hp2 := (GuardedSMSO.recognizesWindow_iff 𝒜 _ w h).mp
          ((realize_windowKSLAtoGuarded 𝒜 (reindexFin (r₂.toKSLA 𝒜)) _
            (fun i ↦ decide_eq_true_iff) w i_b i_e h).mpr h2)
        exact ⟨hatStart.mpr h1, hp2⟩
      | some r₁ =>
        dsimp only at h1 h2
        rw [GuardedSMSO.realize_and]
        rw [← SRE.language_toKSLA, ← language_reindexFin] at h1 h2
        have hp1 := (GuardedSMSO.recognizesWindow_iff 𝒜 _ w h).mp
          ((realize_prefixKSLAtoGuarded 𝒜 (reindexFin (r₁.toKSLA 𝒜)) _
            (fun i ↦ decide_eq_true_iff) w i_b i_e h).mpr h1)
        have hp2 := (GuardedSMSO.recognizesWindow_iff 𝒜 _ w h).mp
          ((realize_windowKSLAtoGuarded 𝒜 (reindexFin (r₂.toKSLA 𝒜)) _
            (fun i ↦ decide_eq_true_iff) w i_b i_e h).mpr h2)
        exact ⟨hp1, hp2⟩
  · constructor
    · intro hrec; exact False.elim (h (GuardedSMSO.recognizesWindow_bounds 𝒜 _ w hrec))
    · intro hrec
      rw [OptWindowExpr.recognizesWindow_iff] at hrec
      exact False.elim (h ⟨hrec.1, hrec.2.1, hrec.2.2.1⟩)

end ExprToWSMSO

end Papers.arxiv_2209_04244
