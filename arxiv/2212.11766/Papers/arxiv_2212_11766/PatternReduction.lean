module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zengjing Chen, Huaijin Liang, Wei Wang,
   Xiaodong Yan, "Long bet will lose: demystifying seemingly fair gambling via two-armed
   Futurity bandit", arXiv:2212.11766 (v1), https://arxiv.org/abs/2212.11766. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11766.Defs
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic Shift Invariance and Alternating Strategy Reduction

This module establishes the cyclic shift invariance of the periodic Futurity award probability
$p^\circ_D$ and casino profit expectation $R_D$, proves that every non-random periodic strategy
containing both arms rotates cyclically to the canonical alternating run-length form
$D(\boldsymbol{a}(h, r, s)) = A^{r_1} B^{s_1} \cdots A^{r_h} B^{s_h}$, and verifies the boundary
and coalescing identities for the strategy family $D_k$. All results are proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2212_11766.patternFuturityProb_eq_of_stepWinProb_shift`,
  `Papers.arxiv_2212_11766.patternFuturityProb_rotate`,
  `Papers.arxiv_2212_11766.patternCasinoProfit_rotate`,
  `Papers.arxiv_2212_11766.patternFuturityProb_example_roundTable`: cyclic shift invariance of
  $p^\circ_D$ and $R_D$, plus the round-table equality $p^\circ_{AABABA} = p^\circ_{ABABAA}$.
* `Papers.arxiv_2212_11766.alternatingPattern_count_armA`,
  `Papers.arxiv_2212_11766.alternatingPattern_count_armB`,
  `Papers.arxiv_2212_11766.alternatingPattern_ne_nil`,
  `Papers.arxiv_2212_11766.exists_rotate_eq_alternatingPattern`: canonical alternating run-length
  representation of any periodic strategy containing at least one `armA` and at least one `armB`.
* `Papers.arxiv_2212_11766.partiallyMergedPattern_one`,
  `Papers.arxiv_2212_11766.partiallyMergedPattern_self`,
  `Papers.arxiv_2212_11766.partiallyMergedPattern_eq_alternatingPattern`: boundary and
  alternating-form identities for the partially coalesced strategy family $D_k$.

## Source correspondence

* `arXiv:2212.11766v1`, Section "Results" (, `reconstruction.tex:258-262`) and
  Section "Method" (`reconstruction.tex:634-662, 676-678`).

## Formalization Notes

* None in this module.
-/

public section

namespace Papers.arxiv_2212_11766

/-! ### Arm list counts and cyclic shift invariance -/

private lemma arm_eq_armB_of_ne_armA {a : Arm} (h : a ≠ Arm.armA) : a = Arm.armB := by
  cases a with
  | armA => exact absurd rfl h
  | armB => rfl

private lemma arm_eq_armA_of_ne_armB {a : Arm} (h : a ≠ Arm.armB) : a = Arm.armA := by
  cases a with
  | armA => rfl
  | armB => exact absurd rfl h

private lemma list_length_eq_count_add_count (W : List Arm) :
    W.length = W.count Arm.armA + W.count Arm.armB := by
  induction W with
  | nil => simp
  | cons a tl ih => cases a <;> simp [ih] <;> omega

private lemma periodicArm_mod_length (W : List Arm) (n : ℕ) :
    periodicArm W (n % W.length) = periodicArm W n := by
  rw [periodicArm_def, periodicArm_def, Nat.mod_mod]

private lemma sum_Icc_one_eq_sum_range (g : ℕ → ℝ) (L : ℕ) :
    ∑ j ∈ Finset.Icc 1 L, g j = ∑ m ∈ Finset.range L, g (m + 1) := by
  refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_ <;> intro x hx <;>
    simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢
  · omega
  · omega
  · omega
  · omega
  · exact congrArg g (by omega)

private lemma prod_Icc_add_eq_prod_range (g : ℕ → ℝ) (j m : ℕ) :
    ∏ i ∈ Finset.Icc (j + 1) (j + m), g i = ∏ t ∈ Finset.range m, g (j + 1 + t) := by
  refine Finset.prod_nbij' (fun i ↦ i - (j + 1)) (fun t ↦ j + 1 + t) ?_ ?_ ?_ ?_ ?_ <;>
    intro x hx <;> simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢
  · omega
  · omega
  · omega
  · omega
  · exact congrArg g (by omega)

private lemma sum_range_shift_of_periodic {g : ℕ → ℝ} {L : ℕ}
    (hper : ∀ n, g (n + L) = g n) (l : ℕ) :
    ∑ m ∈ Finset.range L, g (m + l) = ∑ m ∈ Finset.range L, g m := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← ih]
    rcases Nat.eq_zero_or_pos L with rfl | _
    · simp
    · let f : ℕ → ℝ := fun m ↦ g (m + l)
      have h1 := Finset.sum_range_succ f L
      have h2 := Finset.sum_range_succ' f L
      have h3 : f L = f 0 := by
        dsimp [f]
        rw [Nat.zero_add, Nat.add_comm L l, hper l]
      have hsum : ∑ m ∈ Finset.range L, f (m + 1) = ∑ m ∈ Finset.range L, f m := by linarith
      simpa [f, Nat.add_right_comm, Nat.add_assoc] using hsum

/-- If two periodic patterns `W₁` and `W₂` have equal arm counts `(r, s)` and their step win
probabilities satisfy $p^{W_1}_i = p^{W_2}_{i + l}$ for all $1 \le i \le r + s$ at some shift
$1 \le l \le r + s$, then they induce the same asymptotic Futurity award probability $p^\circ$. -/
theorem patternFuturityProb_eq_of_stepWinProb_shift {W₁ W₂ : List Arm}
    (hA : W₁.count Arm.armA = W₂.count Arm.armA)
    (hB : W₁.count Arm.armB = W₂.count Arm.armB) {pA pB : ℝ} (l : ℕ)
    (hl : l ∈ Finset.Icc 1 (W₁.count Arm.armA + W₁.count Arm.armB))
    (hshift : ∀ i ∈ Finset.Icc 1 (W₁.count Arm.armA + W₁.count Arm.armB),
      stepWinProb W₁ pA pB i = stepWinProb W₂ pA pB (i + l)) :
    patternFuturityProb W₁ pA pB = patternFuturityProb W₂ pA pB := by
  set L := W₁.count Arm.armA + W₁.count Arm.armB
  have hL₁ : W₁.length = L := list_length_eq_count_add_count W₁
  have hL₂ : W₂.length = L := by rw [list_length_eq_count_add_count W₂, ← hA, ← hB]
  have hLpos : 0 < L := by
    simp only [Finset.mem_Icc] at hl
    omega
  have hwin_all : ∀ i, 1 ≤ i → stepWinProb W₁ pA pB i = stepWinProb W₂ pA pB (i + l) := by
    intro i hi
    let i' := (i - 1) % L + 1
    have hi'_mem : i' ∈ Finset.Icc 1 L := by
      simp only [Finset.mem_Icc, i']
      exact ⟨by omega, by have := Nat.mod_lt (i - 1) hLpos; omega⟩
    have h₁ : stepWinProb W₁ pA pB i = stepWinProb W₁ pA pB i' := by
      rw [stepWinProb_def, stepWinProb_def]
      dsimp [i']
      rw [← hL₁, periodicArm_mod_length]
    have h₂ : stepWinProb W₂ pA pB (i' + l) = stepWinProb W₂ pA pB (i + l) := by
      rw [stepWinProb_def, stepWinProb_def, periodicArm_def, periodicArm_def, hL₂]
      have hmod : (i' + l - 1) % L = (i + l - 1) % L := by
        dsimp [i']
        rw [show (i - 1) % L + 1 + l - 1 = (i - 1) % L + l by omega, Nat.mod_add_mod,
          show i - 1 + l = i + l - 1 by omega]
      rw [hmod]
    rw [h₁, hshift i' hi'_mem, h₂]
  have hfail_all : ∀ i, 1 ≤ i → stepFailProb W₁ pA pB i = stepFailProb W₂ pA pB (i + l) := by
    intro i hi
    rw [stepFailProb_def, stepFailProb_def, hwin_all i hi]
  rw [patternFuturityProb_def, patternFuturityProb_def]
  simp only [← hA, ← hB]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let F₂ : ℕ → ℝ := fun m ↦
    stepWinProb W₂ pA pB (m + 1) *
      ∏ t ∈ Finset.range (2 * k), stepFailProb W₂ pA pB (m + 2 + t)
  have hF₂_per : ∀ m, F₂ (m + L) = F₂ m := by
    intro m
    dsimp [F₂]
    have hw : stepWinProb W₂ pA pB (m + L + 1) = stepWinProb W₂ pA pB (m + 1) := by
      rw [stepWinProb_def, stepWinProb_def, show m + L + 1 - 1 = m + W₂.length by omega,
        periodicArm_add_length, Nat.add_sub_cancel]
    have hp : (∏ t ∈ Finset.range (2 * k), stepFailProb W₂ pA pB (m + L + 2 + t)) =
        ∏ t ∈ Finset.range (2 * k), stepFailProb W₂ pA pB (m + 2 + t) := by
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [stepFailProb_def, stepFailProb_def, stepWinProb_def, stepWinProb_def,
        show m + L + 2 + t - 1 = (m + 1 + t) + W₂.length by omega, periodicArm_add_length,
        show m + 2 + t - 1 = m + 1 + t by omega]
    rw [hw, hp]
  rw [sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range]
  have hterm₁ : ∀ m ∈ Finset.range L,
      stepWinProb W₁ pA pB (m + 1) *
          (∏ i ∈ Finset.Icc (m + 1 + 1) (m + 1 + 2 * k), stepFailProb W₁ pA pB i) =
        F₂ (m + l) := by
    intro m _
    rw [hwin_all (m + 1) (by omega), prod_Icc_add_eq_prod_range]
    dsimp [F₂]
    rw [show m + 1 + l = m + l + 1 by omega]
    refine congrArg (stepWinProb W₂ pA pB (m + l + 1) * ·) ?_
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [hfail_all (m + 1 + 1 + t) (by omega)]
    exact congrArg (stepFailProb W₂ pA pB) (by omega)
  have hterm₂ : ∀ m ∈ Finset.range L,
      stepWinProb W₂ pA pB (m + 1) *
          (∏ i ∈ Finset.Icc (m + 1 + 1) (m + 1 + 2 * k), stepFailProb W₂ pA pB i) =
        F₂ m := by
    intro m _
    rw [prod_Icc_add_eq_prod_range]
  rw [Finset.sum_congr rfl hterm₁, Finset.sum_congr rfl hterm₂]
  exact sum_range_shift_of_periodic hF₂_per l

/-- Rotating a periodic pattern `W` by `l` steps leaves the asymptotic Futurity award probability
$p^\circ_D$ unchanged. -/
theorem patternFuturityProb_rotate (W : List Arm) (l : ℕ) (pA pB : ℝ) :
    patternFuturityProb (W.rotate l) pA pB = patternFuturityProb W pA pB := by
  by_cases hW : W = []
  · subst hW
    simp
  · have hA : (W.rotate l).count Arm.armA = W.count Arm.armA :=
      (List.rotate_perm W l).count_eq Arm.armA
    have hB : (W.rotate l).count Arm.armB = W.count Arm.armB :=
      (List.rotate_perm W l).count_eq Arm.armB
    set L := (W.rotate l).count Arm.armA + (W.rotate l).count Arm.armB
    have hL : W.length = L := by rw [list_length_eq_count_add_count W, ← hA, ← hB]
    have hLpos : 0 < L := hL ▸ List.length_pos_of_ne_nil hW
    have hWrot : W.rotate l ≠ [] := fun hnil ↦ hW (List.rotate_eq_nil_iff.mp hnil)
    let l' := if l % L = 0 then L else l % L
    have hl' : l' ∈ Finset.Icc 1 L := by
      dsimp [l']
      split_ifs with h0
      · exact Finset.mem_Icc.mpr ⟨hLpos, le_rfl⟩
      · exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0, Nat.le_of_lt (Nat.mod_lt l hLpos)⟩
    refine patternFuturityProb_eq_of_stepWinProb_shift hA hB l' hl' ?_
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [stepWinProb_def, stepWinProb_def, periodicArm_eq_getElem hWrot, periodicArm_eq_getElem hW]
    congr 1
    have hlen_rot : (W.rotate l).length = L := by rw [List.length_rotate, hL]
    have hmod_lt : (i - 1) % (W.rotate l).length < (W.rotate l).length :=
      Nat.mod_lt _ (hlen_rot ▸ hLpos)
    rw [List.getElem_rotate W l ((i - 1) % (W.rotate l).length) hmod_lt]
    congr 1
    rw [hlen_rot, hL]
    have hl'_mod : l' % L = l % L := by
      dsimp [l']
      split_ifs with h0
      · rw [Nat.mod_self, h0]
      · exact Nat.mod_mod l L
    calc ((i - 1) % L + l) % L
      _ = (i - 1 + l) % L := Nat.mod_add_mod _ _ _
      _ = (i - 1 + l % L) % L := (Nat.add_mod_mod _ _ _).symm
      _ = (i - 1 + l' % L) % L := by rw [hl'_mod]
      _ = (i - 1 + l') % L := Nat.add_mod_mod _ _ _
      _ = (i + l' - 1) % L := by rw [show i - 1 + l' = i + l' - 1 by omega]

/-- Rotating a periodic pattern `W` by `l` steps leaves the casino's asymptotic profit expectation
$R_D$ unchanged. -/
theorem patternCasinoProfit_rotate (W : List Arm) (l : ℕ) (pA pB : ℝ) :
    patternCasinoProfit (W.rotate l) pA pB = patternCasinoProfit W pA pB := by
  rw [patternCasinoProfit_def, patternCasinoProfit_def, patternFuturityProb_rotate]
  have hA : (W.rotate l).count Arm.armA = W.count Arm.armA :=
    (List.rotate_perm W l).count_eq Arm.armA
  have hB : (W.rotate l).count Arm.armB = W.count Arm.armB :=
    (List.rotate_perm W l).count_eq Arm.armB
  simp only [hA, hB]

/-- Concrete six-coup round-table equality $p^\circ_{AABABA} = p^\circ_{ABABAA}$ for $r = 4$ and
$s = 2$. -/
theorem patternFuturityProb_example_roundTable (pA pB : ℝ) :
    patternFuturityProb [Arm.armA, Arm.armA, Arm.armB, Arm.armA, Arm.armB, Arm.armA] pA pB =
      patternFuturityProb [Arm.armA, Arm.armB, Arm.armA, Arm.armB, Arm.armA, Arm.armA] pA pB := by
  have hrot : ([Arm.armA, Arm.armA, Arm.armB, Arm.armA, Arm.armB, Arm.armA] : List Arm).rotate 1 =
      [Arm.armA, Arm.armB, Arm.armA, Arm.armB, Arm.armA, Arm.armA] := rfl
  rw [← hrot, patternFuturityProb_rotate]

/-! ### Canonical alternating run-length decomposition and partial coalescing -/

private lemma count_flatMap_arm {α : Type*} (xs : List α) (f : α → List Arm) (a : Arm) :
    (xs.flatMap f).count a = (xs.map fun x ↦ (f x).count a).sum := by
  induction xs with
  | nil => simp
  | cons x tl ih => simp [List.flatMap_cons, List.count_append, ih]

/-- Total count of `Arm.armA` in `alternatingPattern h rRun sRun` equals $\sum_k r_k$. -/
theorem alternatingPattern_count_armA (h : ℕ) (rRun sRun : Fin h → ℕ) :
    (alternatingPattern h rRun sRun).count Arm.armA = ∑ k, rRun k := by
  rw [alternatingPattern_def, count_flatMap_arm]
  have hmap : ((List.finRange h).map fun k ↦
      (List.replicate (rRun k) Arm.armA ++ List.replicate (sRun k) Arm.armB).count Arm.armA) =
      (List.finRange h).map rRun := by
    refine List.map_congr_left fun k _ ↦ ?_
    simp [List.count_append, List.count_replicate]
  rw [hmap, ← Fin.sum_univ_def]

/-- Total count of `Arm.armB` in `alternatingPattern h rRun sRun` equals $\sum_k s_k$. -/
theorem alternatingPattern_count_armB (h : ℕ) (rRun sRun : Fin h → ℕ) :
    (alternatingPattern h rRun sRun).count Arm.armB = ∑ k, sRun k := by
  rw [alternatingPattern_def, count_flatMap_arm]
  have hmap : ((List.finRange h).map fun k ↦
      (List.replicate (rRun k) Arm.armA ++ List.replicate (sRun k) Arm.armB).count Arm.armB) =
      (List.finRange h).map sRun := by
    refine List.map_congr_left fun k _ ↦ ?_
    simp [List.count_append, List.count_replicate]
  rw [hmap, ← Fin.sum_univ_def]

/-- An alternating run-length pattern with $h > 0$ and positive $A$-run lengths is nonempty. -/
theorem alternatingPattern_ne_nil {h : ℕ} (hh : 0 < h) {rRun sRun : Fin h → ℕ}
    (hr : ∀ k, 0 < rRun k) : alternatingPattern h rRun sRun ≠ [] := by
  intro hnil
  have hc : (alternatingPattern h rRun sRun).count Arm.armA = 0 := by simp [hnil]
  rw [alternatingPattern_count_armA] at hc
  have hle : rRun ⟨0, hh⟩ ≤ ∑ k, rRun k :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
  have hpos := hr ⟨0, hh⟩
  omega

private lemma takeWhile_beq_eq_replicate (V : List Arm) (a : Arm) :
    V.takeWhile (· == a) = List.replicate (V.takeWhile (· == a)).length a := by
  induction V with
  | nil => simp
  | cons x xs ih =>
    simp only [List.takeWhile_cons]
    by_cases hx : (x == a) = true
    · have hxa : x = a := eq_of_beq hx
      subst hxa
      simp only [beq_self_eq_true, ↓reduceIte, List.length_cons, List.replicate_succ]
      exact congrArg (x :: ·) ih
    · simp [hx]

private lemma dropWhile_beq_head_ne {V : List Arm} {a : Arm}
    (hne : V.dropWhile (· == a) ≠ []) :
    (V.dropWhile (· == a))[0]'(List.length_pos_of_ne_nil hne) ≠ a := by
  induction V with
  | nil => simp at hne
  | cons x xs ih =>
    simp only [List.dropWhile_cons] at hne ⊢
    by_cases hx : (x == a) = true
    · simp only [hx, ↓reduceIte] at hne ⊢
      exact ih hne
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, List.getElem_cons_zero]
      intro hxa
      subst hxa
      simp at hx

private lemma alternatingPattern_cons (r₀ s₀ h : ℕ) (rRun sRun : Fin h → ℕ) :
    List.replicate r₀ Arm.armA ++ List.replicate s₀ Arm.armB ++
        alternatingPattern h rRun sRun =
      alternatingPattern (h + 1) (Fin.cons r₀ rRun) (Fin.cons s₀ sRun) := by
  rw [alternatingPattern_def, alternatingPattern_def, List.finRange_succ, List.flatMap_cons,
    List.flatMap_map]
  simp [Fin.cons_zero, Fin.cons_succ, List.append_assoc]

private lemma exists_alternating_of_ends :
    ∀ n : ℕ, ∀ V : List Arm, V.length = n → (hV : V ≠ []) →
      V[0]'(List.length_pos_of_ne_nil hV) = Arm.armA →
      V[V.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hV) Nat.one_pos) = Arm.armB →
      ∃ (h : ℕ), 0 < h ∧ ∃ (rRun sRun : Fin h → ℕ),
        (∀ k, 0 < rRun k) ∧ (∀ k, 0 < sRun k) ∧ V = alternatingPattern h rRun sRun := by
  intro n
  refine Nat.strongRecOn n fun n ih V hlen hV hhead hlast ↦ ?_
  let r₀ := (V.takeWhile (· == Arm.armA)).length
  let V₁ := V.dropWhile (· == Arm.armA)
  have hsplit₁ : List.replicate r₀ Arm.armA ++ V₁ = V := by
    rw [← takeWhile_beq_eq_replicate V Arm.armA]
    exact List.takeWhile_append_dropWhile
  have hr₀ : 0 < r₀ := by
    rcases V with _ | ⟨x, xs⟩
    · exact absurd rfl hV
    · simp only [List.getElem_cons_zero] at hhead
      subst hhead
      simp [r₀]
  have hV₁_ne : V₁ ≠ [] := by
    intro hnil
    have hVrep : V = List.replicate r₀ Arm.armA := by simpa [hnil] using hsplit₁.symm
    have hlastA : V[V.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hV) Nat.one_pos) =
        Arm.armA := by
      conv_lhs => simp only [hVrep, List.getElem_replicate]
    rw [hlast] at hlastA
    cases hlastA
  have hV₁_head : V₁[0]'(List.length_pos_of_ne_nil hV₁_ne) = Arm.armB :=
    arm_eq_armB_of_ne_armA (dropWhile_beq_head_ne hV₁_ne)
  have hV₁_last : V₁[V₁.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hV₁_ne) Nat.one_pos) =
      Arm.armB := by
    have hlen₁ : 0 < V₁.length := List.length_pos_of_ne_nil hV₁_ne
    have hidx : V.length - 1 = r₀ + (V₁.length - 1) := by
      have := congrArg List.length hsplit₁
      simp only [List.length_append, List.length_replicate] at this
      omega
    have hget : V[V.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hV) Nat.one_pos) =
        (List.replicate r₀ Arm.armA ++ V₁)[r₀ + (V₁.length - 1)]'(by
          simp only [List.length_append, List.length_replicate]; omega) := by
      congr 1
      · exact hsplit₁.symm
    rw [List.getElem_append_right (by simp)] at hget
    simpa [Nat.add_sub_cancel_left] using hget.symm.trans hlast
  let s₀ := (V₁.takeWhile (· == Arm.armB)).length
  let V₂ := V₁.dropWhile (· == Arm.armB)
  have hsplit₂ : List.replicate s₀ Arm.armB ++ V₂ = V₁ := by
    rw [← takeWhile_beq_eq_replicate V₁ Arm.armB]
    exact List.takeWhile_append_dropWhile
  have hs₀ : 0 < s₀ := by
    rcases hV₁ : V₁ with _ | ⟨x, xs⟩
    · exact absurd hV₁ hV₁_ne
    · have hx : x = Arm.armB := by simpa [hV₁] using hV₁_head
      subst hx
      simp [s₀, hV₁]
  have hV_eq : List.replicate r₀ Arm.armA ++ List.replicate s₀ Arm.armB ++ V₂ = V := by
    rw [List.append_assoc, hsplit₂, hsplit₁]
  by_cases hV₂ : V₂ = []
  · refine ⟨1, Nat.one_pos, fun _ ↦ r₀, fun _ ↦ s₀, fun _ ↦ hr₀, fun _ ↦ hs₀, ?_⟩
    rw [alternatingPattern_def]
    have hfr : List.finRange 1 = [0] := rfl
    rw [hfr]
    simpa [hV₂] using hV_eq.symm
  · have hV₂_lt : V₂.length < n := by
      have := congrArg List.length hV_eq
      simp only [List.length_append, List.length_replicate] at this
      omega
    have hV₂_head : V₂[0]'(List.length_pos_of_ne_nil hV₂) = Arm.armA :=
      arm_eq_armA_of_ne_armB (dropWhile_beq_head_ne hV₂)
    have hV₂_last : V₂[V₂.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hV₂) Nat.one_pos) =
        Arm.armB := by
      have hlen₂ : 0 < V₂.length := List.length_pos_of_ne_nil hV₂
      have hget : V₁[V₁.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hV₁_ne) Nat.one_pos) =
          (List.replicate s₀ Arm.armB ++ V₂)[s₀ + (V₂.length - 1)]'(by
            simp only [List.length_append, List.length_replicate]; omega) := by
        have hidx : V₁.length - 1 = s₀ + (V₂.length - 1) := by
          have := congrArg List.length hsplit₂
          simp only [List.length_append, List.length_replicate] at this
          omega
        congr 1
        · exact hsplit₂.symm
      rw [List.getElem_append_right (by simp)] at hget
      simpa [Nat.add_sub_cancel_left] using hget.symm.trans hV₁_last
    obtain ⟨h', hh', rRun', sRun', hr', hs', hV₂_alt⟩ :=
      ih V₂.length hV₂_lt V₂ rfl hV₂ hV₂_head hV₂_last
    refine ⟨h' + 1, Nat.succ_pos h', Fin.cons r₀ rRun', Fin.cons s₀ sRun', ?_, ?_, ?_⟩
    · intro k
      refine Fin.cases hr₀ (fun j ↦ hr' j) k
    · intro k
      refine Fin.cases hs₀ (fun j ↦ hs' j) k
    · rw [← alternatingPattern_cons, ← hV₂_alt, hV_eq]

/-- Every periodic pattern `W` containing at least one `Arm.armA` and at least one `Arm.armB`
rotates cyclically to `alternatingPattern h rRun sRun` for some $h > 0$ and strictly positive run
lengths summing to the arm counts of `W`. -/
theorem exists_rotate_eq_alternatingPattern {W : List Arm} (hr : 0 < W.count Arm.armA)
    (hs : 0 < W.count Arm.armB) :
    ∃ (l h : ℕ), 0 < h ∧ ∃ (rRun sRun : Fin h → ℕ),
      (∀ k, 0 < rRun k) ∧ (∀ k, 0 < sRun k) ∧
      (∑ k, rRun k = W.count Arm.armA) ∧ (∑ k, sRun k = W.count Arm.armB) ∧
      W.rotate l = alternatingPattern h rRun sRun := by
  have hmemA : Arm.armA ∈ W := List.count_pos_iff.mp hr
  obtain ⟨iA, hiA, hWiA⟩ := List.getElem_of_mem hmemA
  let U := W.rotate iA
  have hU_len : U.length = W.length := List.length_rotate W iA
  have hLpos : 0 < U.length := by omega
  have hU0 : U[0]'hLpos = Arm.armA := by
    dsimp [U]
    rw [List.getElem_rotate W iA 0 (by simp; omega)]
    simp [Nat.mod_eq_of_lt hiA, hWiA]
  have hsU : 0 < U.count Arm.armB := by
    dsimp [U]
    rwa [(List.rotate_perm W iA).count_eq Arm.armB]
  obtain ⟨iB, hiB, hUiB⟩ := List.getElem_of_mem (List.count_pos_iff.mp hsU)
  let S : Finset (Fin U.length) := Finset.univ.filter fun j : Fin U.length ↦ U[j.1] = Arm.armB
  have hS_ne : S.Nonempty := ⟨⟨iB, hiB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUiB⟩⟩
  let m : Fin U.length := S.max' hS_ne
  have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
  have hUm : U[m.1] = Arm.armB := (Finset.mem_filter.mp hm_mem).2
  let V := U.rotate (m.1 + 1)
  have hV_rot : W.rotate (iA + (m.1 + 1)) = V := by
    dsimp [V, U]
    rw [List.rotate_rotate]
  have hV_len : V.length = U.length := List.length_rotate U (m.1 + 1)
  have hVpos : 0 < V.length := by omega
  have hV_ne : V ≠ [] := List.ne_nil_of_length_pos hVpos
  have hV0 : V[0]'hVpos = Arm.armA := by
    dsimp [V]
    rw [List.getElem_rotate U (m.1 + 1) 0 (by simp; omega), Nat.zero_add]
    by_cases htop : m.1 + 1 = U.length
    · simp [htop, hU0]
    · have hlt : m.1 + 1 < U.length := by omega
      simp only [Nat.mod_eq_of_lt hlt]
      refine arm_eq_armA_of_ne_armB fun hB' ↦ ?_
      have hmem' : (⟨m.1 + 1, hlt⟩ : Fin U.length) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'⟩
      have hle := Finset.le_max' S ⟨m.1 + 1, hlt⟩ hmem'
      change m.1 + 1 ≤ m.1 at hle
      omega
  have hVlast : V[V.length - 1]'(Nat.sub_lt hVpos Nat.one_pos) = Arm.armB := by
    dsimp [V]
    rw [List.getElem_rotate U (m.1 + 1) ((U.rotate (m.1 + 1)).length - 1)
      (by simp; omega)]
    have hidx : (U.length - 1 + (m.1 + 1)) % U.length = m.1 := by
      rw [show U.length - 1 + (m.1 + 1) = m.1 + 1 * U.length by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt m.2]
    simp only [List.length_rotate, hidx, hUm]
  obtain ⟨h, hh, rRun, sRun, hrRun, hsRun, hValt⟩ :=
    exists_alternating_of_ends V.length V rfl hV_ne hV0 hVlast
  refine ⟨iA + (m.1 + 1), h, hh, rRun, sRun, hrRun, hsRun, ?_, ?_, hV_rot.trans hValt⟩
  · rw [← alternatingPattern_count_armA h rRun sRun, ← hValt, ← hV_rot]
    exact (List.rotate_perm W _).count_eq Arm.armA
  · rw [← alternatingPattern_count_armB h rRun sRun, ← hValt, ← hV_rot]
    exact (List.rotate_perm W _).count_eq Arm.armB

/-- At $k = 1$, `partiallyMergedPattern h rRun sRun 1` coalesces all $A$-runs and all $B$-runs into
the two-block pattern $A^{\sum r_j} B^{\sum s_j}$. -/
theorem partiallyMergedPattern_one (h : ℕ) (rRun sRun : Fin h → ℕ) :
    partiallyMergedPattern h rRun sRun 1 =
      List.replicate (∑ j, rRun j) Arm.armA ++ List.replicate (∑ j, sRun j) Arm.armB := by
  rw [partiallyMergedPattern_def]
  simp

/-- At $k = h > 0$, `partiallyMergedPattern h rRun sRun h` coincides with
`alternatingPattern h rRun sRun`. -/
theorem partiallyMergedPattern_self (h : ℕ) (hh : 0 < h) (rRun sRun : Fin h → ℕ) :
    partiallyMergedPattern h rRun sRun h = alternatingPattern h rRun sRun := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  rw [partiallyMergedPattern_def, alternatingPattern_def, List.finRange_succ_last]
  have hfilt : ((List.finRange m).map Fin.castSucc ++ [Fin.last m]).filter
      (fun j : Fin (m + 1) ↦ decide (j.1 + 1 < m + 1)) =
      (List.finRange m).map Fin.castSucc := by
    rw [List.filter_append]
    have h₁ : ((List.finRange m).map Fin.castSucc).filter
        (fun j : Fin (m + 1) ↦ decide (j.1 + 1 < m + 1)) =
        (List.finRange m).map Fin.castSucc := by
      rw [List.filter_eq_self]
      intro j hj
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
      simp [Fin.val_castSucc]
    have h₂ : ([Fin.last m] : List (Fin (m + 1))).filter
        (fun j : Fin (m + 1) ↦ decide (j.1 + 1 < m + 1)) = [] := by
      simp [Fin.last]
    rw [h₁, h₂, List.append_nil]
  have hset : Finset.univ.filter (fun j : Fin (m + 1) ↦ m + 1 ≤ j.1 + 1) = {Fin.last m} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      exact Fin.ext (by simp [Fin.last]; omega)
    · rintro rfl
      simp [Fin.last]
  rw [hfilt, hset, Finset.sum_singleton, Finset.sum_singleton, List.flatMap_append,
    List.flatMap_singleton, List.append_assoc]

/-- Coalesced run-length vector of length `k` ($1 \le k \le h$) keeping the first `k - 1` runs and
summing the tail from index `k - 1` onward. -/
def coalescedRun (h : ℕ) (run : Fin h → ℕ) (k : ℕ) (hk : k ≤ h) (i : Fin k) : ℕ :=
  if i.1 + 1 < k then run ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
  else ∑ j : Fin h with k ≤ j.1 + 1, run j

theorem coalescedRun_def (h : ℕ) (run : Fin h → ℕ) (k : ℕ) (hk : k ≤ h) (i : Fin k) :
    coalescedRun h run k hk i =
      if i.1 + 1 < k then run ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
      else ∑ j : Fin h with k ≤ j.1 + 1, run j := by rfl

private lemma finRange_filter_lt :
    ∀ (h m : ℕ) (hm : m ≤ h),
      (List.finRange h).filter (fun j : Fin h ↦ decide (j.1 < m)) =
        (List.finRange m).map fun i : Fin m ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩
  | 0, m, hm => by
      have : m = 0 := by omega
      subst this; simp
  | h' + 1, m, hm => by
      by_cases htop : m = h' + 1
      · subst htop
        have hall : (List.finRange (h' + 1)).filter
            (fun j : Fin (h' + 1) ↦ decide (j.1 < h' + 1)) = List.finRange (h' + 1) := by
          rw [List.filter_eq_self]
          intro j _
          simp [j.2]
        have hmap : (List.finRange (h' + 1)).map
            (fun i : Fin (h' + 1) ↦ (⟨i.1, i.2⟩ : Fin (h' + 1))) = List.finRange (h' + 1) := by
          simp
        rw [hall, hmap]
      · have hle : m ≤ h' := by omega
        rw [List.finRange_succ_last, List.filter_append]
        have hlast : ([Fin.last h'] : List (Fin (h' + 1))).filter
            (fun j : Fin (h' + 1) ↦ decide (j.1 < m)) = [] := by
          simp [Fin.last, show ¬ h' < m by omega]
        have hmap_f : ((List.finRange h').map Fin.castSucc).filter
            (fun j : Fin (h' + 1) ↦ decide (j.1 < m)) =
            ((List.finRange h').filter (fun j : Fin h' ↦ decide (j.1 < m))).map Fin.castSucc := by
          rw [List.filter_map]
          rfl
        rw [hmap_f, hlast, List.append_nil, finRange_filter_lt h' m hle, List.map_map]
        rfl

/-- Every intermediate pattern `partiallyMergedPattern h rRun sRun k` ($1 \le k \le h$) is an
alternating pattern of `k` block pairs with `coalescedRun` run lengths. -/
theorem partiallyMergedPattern_eq_alternatingPattern {h k : ℕ} (hk1 : 1 ≤ k) (hkh : k ≤ h)
    (rRun sRun : Fin h → ℕ) :
    partiallyMergedPattern h rRun sRun k =
      alternatingPattern k (coalescedRun h rRun k hkh) (coalescedRun h sRun k hkh) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk1)
  rw [partiallyMergedPattern_def, alternatingPattern_def, List.finRange_succ_last,
    List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
  have heq_f : (fun j : Fin h ↦ decide (j.1 + 1 < m + 1)) =
      (fun j : Fin h ↦ decide (j.1 < m)) := by
    ext j; simp
  rw [heq_f, finRange_filter_lt h m (by omega), List.flatMap_map]
  have hinit_eq : ((List.finRange m).flatMap fun i : Fin m ↦
      List.replicate (rRun ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩) Arm.armA ++
        List.replicate (sRun ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩) Arm.armB) =
      (List.finRange m).flatMap fun i : Fin m ↦
        List.replicate (coalescedRun h rRun (m + 1) hkh i.castSucc) Arm.armA ++
          List.replicate (coalescedRun h sRun (m + 1) hkh i.castSucc) Arm.armB := by
    refine List.flatMap_congr fun i _ ↦ ?_
    simp [coalescedRun, Fin.val_castSucc]
  have hlast_false : ¬ (Fin.last m).1 + 1 < m + 1 := by simp [Fin.last]
  rw [hinit_eq]
  simp only [coalescedRun, hlast_false, ↓reduceIte, List.append_assoc]

end Papers.arxiv_2212_11766
