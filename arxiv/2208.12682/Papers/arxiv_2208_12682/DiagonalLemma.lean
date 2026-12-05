module

/- Source paper attribution (adapted work):
Title: Saturation of multidimensional 0-1 matrices
Authors: Shen-Fu Tsai
Source: arXiv:2208.12682 (v1), https://arxiv.org/abs/2208.12682v1
Copyright: Copyright (c) 2022 Shen-Fu Tsai
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import PaperLib.Order.Chain.StrictProduct
public import Papers.arxiv_2208_12682.Defs
public import Papers.arxiv_2208_12682.Basics
public import Papers.arxiv_2208_12682.Extremal

/-!
# Diagonal Lemma and Boundary-Shell Extension

Structural staircase extraction and shell-extension lemmas (under standard Lean axioms) for
Shen-Fu Tsai, *Saturation of multidimensional 0-1 matrices* (`arXiv:2208.12682v1`):

* `ZeroOneMatrix.supportFinset` and `ZeroOneMatrix.staircaseWeight` (Section 3).
* `ZeroOneMatrix.snocGridEmb`, `ZeroOneMatrix.liftGridEmb`, and `ZeroOneMatrix.initGridEmb`:
  grid-embedding extension, lifting, and prefix restriction helpers.
* `ZeroOneMatrix.exists_completeStaircase_of_isSaturating` (Section 4):
  complete-staircase extraction for matrices saturating a pattern whose shell has only the corner as
  a `1`-entry.
* `ZeroOneMatrix.pos_add_one`, `ZeroOneMatrix.shellExtend`, and
  `ZeroOneMatrix.isSaturating_shellExtend_of_isSaturating` (Section 4):
  boundary-shell extension from `n - 1` to `n` preserving saturation under double diagonal
  concatenation with `identityMatrix d 1`.
-/

namespace Papers.arxiv_2208_12682

public section

open PaperLib
open scoped Finset

namespace ZeroOneMatrix

/-! ### Support Finset and Staircase Weight -/

section SupportAndStaircaseWeight

variable {d : ℕ} {n : Fin d → ℕ}

/-- The finite set of coordinates of `1`-entries (`M x = true`) of a 0-1 matrix `M`. -/
def supportFinset (M : ZeroOneMatrix n) : Finset (∀ i : Fin d, Fin (n i)) :=
  Finset.univ.filter fun x ↦ M x = true

/-- Definitional unfolding of `supportFinset`. -/
theorem supportFinset_def (M : ZeroOneMatrix n) :
    supportFinset M = Finset.univ.filter fun x ↦ M x = true := by rfl

@[simp, grind =]
theorem mem_supportFinset_iff {M : ZeroOneMatrix n} {x : ∀ i : Fin d, Fin (n i)} :
    x ∈ supportFinset M ↔ M x = true := by simp [supportFinset]

/-- The cardinality of `supportFinset M` equals `weight M`. -/
theorem card_supportFinset (M : ZeroOneMatrix n) : #(supportFinset M) = weight M := by
  rw [supportFinset_def, weight_def]

@[simp, grind =]
theorem supportFinset_zeroMatrix (n : Fin d → ℕ) : supportFinset (zeroMatrix n) = ∅ := by
  ext x; simp

/-- The weight of a finset (such as a staircase) `S` in a 0-1 matrix `M`, defined as the number
of `1`-entries of `M` belonging to `S`. -/
def staircaseWeight (M : ZeroOneMatrix n) (S : Finset (∀ i : Fin d, Fin (n i))) : ℕ :=
  #(S.filter fun x ↦ M x = true)

/-- Definitional unfolding of `staircaseWeight`. -/
theorem staircaseWeight_def (M : ZeroOneMatrix n) (S : Finset (∀ i : Fin d, Fin (n i))) :
    staircaseWeight M S = #(S.filter fun x ↦ M x = true) := by rfl

/-- The weight of `S` in `M` never exceeds `#S`. -/
theorem staircaseWeight_le_card (M : ZeroOneMatrix n) (S : Finset (∀ i : Fin d, Fin (n i))) :
    staircaseWeight M S ≤ #S :=
  Finset.card_filter_le S _

/-- The weight of `S` in `M` equals `#S` if and only if every element of `S` is a `1`-entry of
`M`. -/
theorem staircaseWeight_eq_card_iff {M : ZeroOneMatrix n} {S : Finset (∀ i : Fin d, Fin (n i))} :
    staircaseWeight M S = #S ↔ ∀ x ∈ S, M x = true := by
  rw [staircaseWeight_def, Finset.card_filter_eq_iff]

end SupportAndStaircaseWeight

/-! ### Grid Embedding Surgery Helpers -/

section GridEmbHelpers

variable {d : ℕ}

private def replaceCornerGridEmb {l n : Fin d → ℕ} (ψ : GridEmb l n) (u : ∀ i, Fin (n i))
    (hu : ∀ i (k : Fin (l i)), (k : ℕ) + 1 < l i → ψ i k < u i) : GridEmb l n :=
  fun i ↦ OrderEmbedding.ofStrictMono (fun k ↦ if (k : ℕ) + 1 < l i then ψ i k else u i)
    (fun x y hxy ↦ by
      have hx : (x : ℕ) + 1 < l i := by
        have := Fin.lt_def.mp hxy; have := y.isLt; omega
      by_cases hy : (y : ℕ) + 1 < l i
      · simp only [hx, hy, ↓reduceIte]; exact (ψ i).strictMono hxy
      · simp only [hx, hy, ↓reduceIte]; exact hu i x hx)

private lemma replaceCornerGridEmb_applyPoint_corner {l n : Fin d → ℕ} (hl : ∀ i, 0 < l i)
    (ψ : GridEmb l n) (u : ∀ i, Fin (n i))
    (hu : ∀ i (k : Fin (l i)), (k : ℕ) + 1 < l i → ψ i k < u i) :
    (replaceCornerGridEmb ψ u hu).applyPoint (Order.strictChainCorner hl) = u := by
  funext i
  have hnot : ¬ ((Order.strictChainCorner hl i : ℕ) + 1 < l i) := by
    have := hl i; simp only [Order.strictChainCorner_apply]; omega
  change (if (Order.strictChainCorner hl i : ℕ) + 1 < l i then
    ψ i (Order.strictChainCorner hl i) else u i) = u i
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

private lemma replaceCornerGridEmb_applyPoint_of_notMem_shell {l n : Fin d → ℕ}
    (hl : ∀ i, 0 < l i) (ψ : GridEmb l n) (u : ∀ i, Fin (n i))
    (hu : ∀ i (k : Fin (l i)), (k : ℕ) + 1 < l i → ψ i k < u i)
    {y : ∀ i, Fin (l i)} (hy : y ∉ Order.strictChainShell l) :
    (replaceCornerGridEmb ψ u hu).applyPoint y = ψ.applyPoint y := by
  have hlt := (Order.notMem_strictChainShell_iff_strictChainLT_corner hl).mp hy
  funext i
  have hyi : (y i : ℕ) + 1 < l i := by
    have hci := Fin.lt_def.mp (Order.strictChainLT_iff.mp hlt i)
    have := hl i; simp only [Order.strictChainCorner_apply] at hci; omega
  change (if (y i : ℕ) + 1 < l i then ψ i (y i) else u i) = ψ i (y i)
  simp [hyi]

/-- Appends an upper-bound coordinate `t` to `φ : GridEmb m n` along `fun i ↦ m i + 1`. -/
def snocGridEmb {m n : Fin d → ℕ} (φ : GridEmb m n) (t : ∀ i, Fin (n i))
    (ht : ∀ i (x : Fin (m i)), φ i x < t i) : GridEmb (fun i ↦ m i + 1) n :=
  fun i ↦ OrderEmbedding.ofStrictMono
    (fun k ↦ if hk : (k : ℕ) < m i then φ i ⟨k, hk⟩ else t i)
    (fun x y hxy ↦ by
      have hx : (x : ℕ) < m i := by
        have := Fin.lt_def.mp hxy; have : (y : ℕ) < m i + 1 := y.isLt; omega
      by_cases hy : (y : ℕ) < m i
      · simp only [hx, hy, ↓reduceDIte]
        exact (φ i).strictMono (Fin.lt_def.mpr (Fin.lt_def.mp hxy))
      · simp only [hx, hy, ↓reduceDIte]; exact ht i ⟨x, hx⟩)

/-- Evaluating `snocGridEmb φ t ht` on `Fin.castAdd 1` coordinates recovers `φ.applyPoint`. -/
theorem snocGridEmb_applyPoint_castAdd {m n : Fin d → ℕ} (φ : GridEmb m n)
    (t : ∀ i, Fin (n i)) (ht : ∀ i (x : Fin (m i)), φ i x < t i) (y : ∀ i, Fin (m i)) :
    (snocGridEmb φ t ht).applyPoint (fun i ↦ Fin.castAdd 1 (y i)) = φ.applyPoint y := by
  funext i
  have hy : ((Fin.castAdd 1 (y i) : Fin (m i + 1)) : ℕ) < m i := (y i).isLt
  change (if hk : ((Fin.castAdd 1 (y i) : Fin (m i + 1)) : ℕ) < m i then
    φ i ⟨(Fin.castAdd 1 (y i) : ℕ), hk⟩ else t i) = φ i (y i)
  rw [dite_eq_left_of_eq_true (eq_true hy)]; rfl

/-- Evaluating `snocGridEmb φ t ht` at the corner of `fun i ↦ m i + 1` yields `t`. -/
theorem snocGridEmb_applyPoint_corner {m n : Fin d → ℕ} (φ : GridEmb m n)
    (t : ∀ i, Fin (n i)) (ht : ∀ i (x : Fin (m i)), φ i x < t i) :
    (snocGridEmb φ t ht).applyPoint (Order.strictChainCorner (fun i ↦ Nat.succ_pos (m i))) = t := by
  funext i
  let ci := Order.strictChainCorner (fun i ↦ Nat.succ_pos (m i)) i
  have hnot : ¬ ((ci : ℕ) < m i) := by simp [ci, Order.strictChainCorner_apply]
  change (if hk : (ci : ℕ) < m i then φ i ⟨(ci : ℕ), hk⟩ else t i) = t i
  exact dite_eq_right_of_eq_false (eq_false hnot)

/-- Lifts a grid embedding `φ : GridEmb m m'` along coordinatewise bounds `m' i ≤ n i`. -/
@[expose] def liftGridEmb {m m' n : Fin d → ℕ} (hmn : ∀ i, m' i ≤ n i) (φ : GridEmb m m') :
    GridEmb m n :=
  fun i ↦ (φ i).trans (Fin.castLEOrderEmb (hmn i))

/-- Pointwise evaluation of `liftGridEmb hmn φ` equals `Order.liftPoint hmn ∘ φ.applyPoint`. -/
theorem liftGridEmb_applyPoint {m m' n : Fin d → ℕ} (hmn : ∀ i, m' i ≤ n i)
    (φ : GridEmb m m') (y : ∀ i, Fin (m i)) :
    (liftGridEmb hmn φ).applyPoint y = Order.liftPoint hmn (φ.applyPoint y) := rfl

/-- Restricts `ψ` on `fun i ↦ m i + 1` to `m` when `Fin.castAdd 1` images lie below `m'`. -/
def initGridEmb {m m' n : Fin d → ℕ} (ψ : GridEmb (fun i ↦ m i + 1) n)
    (hm' : ∀ i (x : Fin (m i)), (ψ i (Fin.castAdd 1 x) : ℕ) < m' i) : GridEmb m m' :=
  fun i ↦ OrderEmbedding.ofStrictMono (fun x ↦ ⟨(ψ i (Fin.castAdd 1 x) : ℕ), hm' i x⟩)
    (fun _ _ hxy ↦ Fin.lt_def.mpr ((ψ i).strictMono (Fin.lt_def.mpr (Fin.lt_def.mp hxy))))

/-- Lifting `initGridEmb ψ hm'` back to `n` agrees with evaluating `ψ` on `Fin.castAdd 1`. -/
theorem liftPoint_initGridEmb_applyPoint {m m' n : Fin d → ℕ} (hmn : ∀ i, m' i ≤ n i)
    (ψ : GridEmb (fun i ↦ m i + 1) n)
    (hm' : ∀ i (x : Fin (m i)), (ψ i (Fin.castAdd 1 x) : ℕ) < m' i) (y : ∀ i, Fin (m i)) :
    Order.liftPoint hmn ((initGridEmb ψ hm').applyPoint y) =
      ψ.applyPoint (fun i ↦ Fin.castAdd 1 (y i)) :=
  funext fun _ ↦ Fin.ext rfl

end GridEmbHelpers

/-! ### Complete-Staircase Extraction for Corner-Shell Patterns -/

section DiagonalLemma

private lemma contains_of_potentiallyMatches_corner_of_le {d : ℕ} {l n : Fin d → ℕ}
    (hd : 0 < d) (hl0 : ∀ i, 0 < l i) {P : ZeroOneMatrix l}
    (hP_shell : ∀ y ∈ Order.strictChainShell l, P y = true → y = Order.strictChainCorner hl0)
    {M : ZeroOneMatrix n} {z u : ∀ i : Fin d, Fin (n i)}
    (hpm : PotentiallyMatches M P z (Order.strictChainCorner hl0))
    (huM : M u = true) (hzu : ∀ i, (z i : ℕ) ≤ (u i : ℕ)) :
    Contains M P := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let c := Order.strictChainCorner hl0
  obtain ⟨-, -, ψ, hψc, hrest⟩ := potentiallyMatches_iff.mp hpm
  have hu_lt : ∀ i (k : Fin (l i)), (k : ℕ) + 1 < l i → ψ i k < u i := fun i k hk ↦ by
    have hkc : k < c i := by
      have := hl0 i; simp only [Fin.lt_def, c, Order.strictChainCorner_apply]; omega
    have hlt : (ψ i k : ℕ) < (ψ.applyPoint c i : ℕ) := Fin.lt_def.mp ((ψ i).strictMono hkc)
    have hzc : (ψ.applyPoint c i : ℕ) = (z i : ℕ) := congrArg Fin.val (congrFun hψc i)
    have := hzu i; exact Fin.lt_def.mpr (by omega)
  refine contains_iff.mpr ⟨replaceCornerGridEmb ψ u hu_lt, isCopy_iff.mpr fun y hyP ↦ ?_⟩
  by_cases hys : y ∈ Order.strictChainShell l
  · rw [hP_shell y hys hyP, replaceCornerGridEmb_applyPoint_corner hl0 ψ u hu_lt]; exact huM
  · rw [replaceCornerGridEmb_applyPoint_of_notMem_shell hl0 ψ u hu_lt hys]
    exact hrest y hyP fun heq ↦ hys (heq ▸ Order.strictChainCorner_mem_strictChainShell hl0)

private lemma not_potentiallyMatches_corner_of_mem_diagOrigins {d : ℕ} {l n : Fin d → ℕ}
    (hl : ∀ i, 1 < l i) {P : ZeroOneMatrix l} {M : ZeroOneMatrix n}
    {v : ∀ i : Fin d, Fin (n i)} (hv : v ∈ Order.diagOrigins n) :
    ¬ PotentiallyMatches M P v (Order.strictChainCorner (fun i ↦ Nat.zero_lt_of_lt (hl i))) := by
  intro hpm
  let hl0 : ∀ i, 0 < l i := fun i ↦ Nat.zero_lt_of_lt (hl i)
  obtain ⟨-, -, φ, hφc, -⟩ := potentiallyMatches_iff.mp hpm
  obtain ⟨i, hvi⟩ := Order.mem_diagOrigins_iff.mp hv
  have hle := GridEmb.val_le_applyPoint φ (Order.strictChainCorner hl0) i
  rw [congrArg Fin.val (congrFun hφc i), hvi, Order.strictChainCorner_apply] at hle
  dsimp only at hle; have := hl i; omega

private lemma potentiallyMatches_diagStep_of_forall_false {d : ℕ} [Nonempty (Fin d)]
    {l n : Fin d → ℕ} (hd : 0 < d) (hl0 : ∀ i, 0 < l i) {P : ZeroOneMatrix l}
    (hP_corner : P (Order.strictChainCorner hl0) = true)
    (hP_shell : ∀ y ∈ Order.strictChainShell l, P y = true → y = Order.strictChainCorner hl0)
    {M : ZeroOneMatrix n} (hM : IsSaturating M P) (v : ∀ i : Fin d, Fin (n i)) :
    ∀ (k t : ℕ) (ht : t ≤ Order.diagMaxStep v), Order.diagMaxStep v - t = k →
      (∀ s (hs : s ≤ Order.diagMaxStep v), t ≤ s → M (Order.diagStep v s hs) = false) →
      PotentiallyMatches M P (Order.diagStep v t ht) (Order.strictChainCorner hl0) := by
  intro k
  induction k with
  | zero =>
    intro t ht hsub hfalse
    obtain rfl : t = Order.diagMaxStep v := by omega
    obtain ⟨o, ho⟩ := hM.exists_potentiallyMatches (hfalse _ le_rfl le_rfl)
    obtain rfl : o = Order.strictChainCorner hl0 := by
      by_contra hne
      obtain ⟨-, hoP, φ, hφo, -⟩ := potentiallyMatches_iff.mp ho
      have hlt_oc := (Order.notMem_strictChainShell_iff_strictChainLT_corner hl0).mp
        fun hs ↦ hne (hP_shell o hs hoP)
      exact Order.not_exists_strictChainLT_diagStep_max v
        ⟨φ.applyPoint (Order.strictChainCorner hl0),
          hφo ▸ Order.strictChainLT_iff.mpr fun i ↦
            (φ i).strictMono (Order.strictChainLT_iff.mp hlt_oc i)⟩
    exact ho
  | succ k ih =>
    intro t ht hsub hfalse
    have ht1 : t + 1 ≤ Order.diagMaxStep v := by omega
    have hpm1 := ih (t + 1) ht1 (by omega) fun s hs hts ↦ hfalse s hs (by omega)
    obtain ⟨o, ho⟩ := hM.exists_potentiallyMatches (hfalse t ht le_rfl)
    obtain rfl : o = Order.strictChainCorner hl0 := by
      by_contra hne
      obtain ⟨-, hoP, φ, hφo, hrest⟩ := potentiallyMatches_iff.mp ho
      have hlt_oc := (Order.notMem_strictChainShell_iff_strictChainLT_corner hl0).mp
        fun hs ↦ hne (hP_shell o hs hoP)
      have hMc := hrest (Order.strictChainCorner hl0) hP_corner (Ne.symm hne)
      have hzu : ∀ i, (Order.diagStep v (t + 1) ht1 i : ℕ) ≤
          (φ.applyPoint (Order.strictChainCorner hl0) i : ℕ) := fun i ↦ by
        have hlt_i :
            (φ.applyPoint o i : ℕ) < (φ.applyPoint (Order.strictChainCorner hl0) i : ℕ) :=
          Fin.lt_def.mp ((φ i).strictMono (Order.strictChainLT_iff.mp hlt_oc i))
        have hzo : (φ.applyPoint o i : ℕ) = (Order.diagStep v t ht i : ℕ) :=
          congrArg Fin.val (congrFun hφo i)
        simp only [Order.diagStep_apply] at hzo ⊢; omega
      exact avoids_iff.mp hM.1
        (contains_of_potentiallyMatches_corner_of_le hd hl0 hP_shell hpm1 hMc hzu)
    exact ho

/-- Let `P` be a `d`-dimensional `l₁ × ⋯ × l_d` 0-1 matrix with `1 < l i` for every `i`, whose
corner is the unique `1`-entry in `Order.strictChainShell l`. For every `d`-dimensional 0-1 matrix
`M` on a positive grid `n` saturating for `P`, there exists a complete staircase `S` of `1`-entries
of `M` such that every coordinate strictly below `S` is a `0`-entry that potentially matches the
corner of `P`. -/
theorem exists_completeStaircase_of_isSaturating {d : ℕ} {l n : Fin d → ℕ}
    (hd : 0 < d) (hl : ∀ i, 1 < l i) (hn : ∀ i, 0 < n i) {P : ZeroOneMatrix l}
    (hP_corner : P (Order.strictChainCorner (fun i ↦ Nat.zero_lt_of_lt (hl i))) = true)
    (hP_shell : ∀ y ∈ Order.strictChainShell l, P y = true →
      y = Order.strictChainCorner (fun i ↦ Nat.zero_lt_of_lt (hl i)))
    {M : ZeroOneMatrix n} (hM : IsSaturating M P) :
    ∃ S : Finset (∀ i : Fin d, Fin (n i)),
      Order.IsCompleteStaircase S ∧ (∀ x ∈ S, M x = true) ∧
      (∀ x, Order.BelowStaircase S x →
        M x = false ∧
        PotentiallyMatches M P x (Order.strictChainCorner (fun i ↦ Nat.zero_lt_of_lt (hl i)))) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let _ : ∀ i, NeZero (n i) := fun i ↦ ⟨Nat.ne_of_gt (hn i)⟩
  let hl0 : ∀ i, 0 < l i := fun i ↦ Nat.zero_lt_of_lt (hl i)
  let c := Order.strictChainCorner hl0
  let stepOnes (v : ∀ i : Fin d, Fin (n i)) : Finset ℕ :=
    (Finset.Iic (Order.diagMaxStep v)).filter fun t ↦
      if ht : t ≤ Order.diagMaxStep v then M (Order.diagStep v t ht) = true else False
  have hstepOnes_ne : ∀ v ∈ Order.diagOrigins n, (stepOnes v).Nonempty := fun v hv ↦ by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall_false : ∀ s (hs : s ≤ Order.diagMaxStep v), 0 ≤ s →
        M (Order.diagStep v s hs) = false := fun s hs _ ↦ by
      cases hMs : M (Order.diagStep v s hs)
      · rfl
      · exact False.elim (Finset.notMem_empty s (hempty ▸ by simp [stepOnes, hs, hMs]))
    have hpm0 := potentiallyMatches_diagStep_of_forall_false hd hl0 hP_corner hP_shell hM v
      (Order.diagMaxStep v) 0 (Nat.zero_le _) (Nat.sub_zero _) hall_false
    rw [Order.diagStep_zero] at hpm0
    exact not_potentiallyMatches_corner_of_mem_diagOrigins hl hv hpm0
  let botIdx (v : {v // v ∈ Order.diagOrigins n}) : ℕ := (stepOnes v.1).max' (hstepOnes_ne v.1 v.2)
  have hbotIdx_le : ∀ v : {v // v ∈ Order.diagOrigins n}, botIdx v ≤ Order.diagMaxStep v.1 :=
    fun v ↦ Finset.mem_Iic.mp (Finset.mem_filter.mp (Finset.max'_mem _ (hstepOnes_ne v.1 v.2))).1
  let botPt (v : {v // v ∈ Order.diagOrigins n}) := Order.diagStep v.1 (botIdx v) (hbotIdx_le v)
  have hbotPt_true : ∀ v : {v // v ∈ Order.diagOrigins n}, M (botPt v) = true := fun v ↦ by
    have hmem := (Finset.mem_filter.mp (Finset.max'_mem (stepOnes v.1) (hstepOnes_ne v.1 v.2))).2
    change (if ht : botIdx v ≤ Order.diagMaxStep v.1 then
      M (Order.diagStep v.1 (botIdx v) ht) = true else False) at hmem
    rwa [dite_eq_left_of_eq_true (eq_true (hbotIdx_le v))] at hmem
  have hbelow_bot : ∀ (v : {v // v ∈ Order.diagOrigins n}) (s : ℕ) (hs : s ≤ Order.diagMaxStep v.1),
      botIdx v < s → M (Order.diagStep v.1 s hs) = false ∧
        PotentiallyMatches M P (Order.diagStep v.1 s hs) c := fun v s hs hlt ↦ by
    have hfalse : ∀ s' (hs' : s' ≤ Order.diagMaxStep v.1), s ≤ s' →
        M (Order.diagStep v.1 s' hs') = false := fun s' hs' _ ↦ by
      cases hMs' : M (Order.diagStep v.1 s' hs')
      · rfl
      · have hle := Finset.le_max' (stepOnes v.1) s' (by simp [stepOnes, hs', hMs'])
        change s' ≤ botIdx v at hle; omega
    exact ⟨hfalse s hs le_rfl,
      potentiallyMatches_diagStep_of_forall_false hd hl0 hP_corner hP_shell hM v.1
        (Order.diagMaxStep v.1 - s) s hs rfl hfalse⟩
  let S : Finset (∀ i : Fin d, Fin (n i)) := (Order.diagOrigins n).attach.image botPt
  have hS_stair : Order.IsStaircase S := by
    rw [Order.isStaircase_iff]
    intro s₁ hs₁ s₂ hs₂ _ hlt
    rcases Finset.mem_image.mp hs₁ with ⟨v₁, -, rfl⟩
    rcases Finset.mem_image.mp hs₂ with ⟨v₂, -, rfl⟩
    have hu₁ := Order.one_le_diagMaxStep_of_strictChainLT hlt
    let z₁ := Order.diagStep (botPt v₁) 1 hu₁
    obtain ⟨s, hs, hz₁_eq⟩ := Order.exists_diagStep_of_sameDiagonal
      (Order.mem_diagOrigins_iff.mp v₁.2)
      ((Order.sameDiagonal_diagStep (botPt v₁) 1 hu₁).trans
        (Order.sameDiagonal_diagStep v₁.1 (botIdx v₁) (hbotIdx_le v₁)))
    have hlt_z₁ : Order.StrictChainLT (botPt v₁) z₁ :=
      Order.strictChainLT_iff.mpr fun i ↦ Fin.lt_def.mpr (by simp [z₁, Order.diagStep_apply])
    have hbot_lt_s : botIdx v₁ < s :=
      (Order.strictChainLT_diagStep_iff v₁.1 (hbotIdx_le v₁) hs).mp (hz₁_eq ▸ hlt_z₁)
    exact avoids_iff.mp hM.1 (contains_of_potentiallyMatches_corner_of_le hd hl0 hP_shell
      (hz₁_eq.symm ▸ (hbelow_bot v₁ s hs hbot_lt_s).2) (hbotPt_true v₂)
      (Order.val_diagStep_one_le_of_strictChainLT hlt hu₁))
  have hS_comp : Order.IsCompleteStaircase S :=
    Order.isCompleteStaircase_of_isStaircase_of_forall_sameDiagonal hS_stair fun x ↦ by
      let v : {v // v ∈ Order.diagOrigins n} :=
        ⟨Order.diagOrigin x, Order.diagOrigin_mem_diagOrigins x⟩
      exact ⟨botPt v, Finset.mem_image_of_mem botPt (Finset.mem_attach _ v),
        (Order.sameDiagonal_diagStep v.1 (botIdx v) (hbotIdx_le v)).trans
          (Order.sameDiagonal_diagOrigin x).symm⟩
  refine ⟨S, hS_comp, fun x hx ↦ ?_, fun x hbelow ↦ ?_⟩
  · rcases Finset.mem_image.mp hx with ⟨v, -, rfl⟩; exact hbotPt_true v
  · let v : {v // v ∈ Order.diagOrigins n} :=
      ⟨Order.diagOrigin x, Order.diagOrigin_mem_diagOrigins x⟩
    have hlt : Order.StrictChainLT (botPt v) x :=
      hS_comp.strictChainLT_of_belowStaircase_of_sameDiagonal hbelow
        (Finset.mem_image_of_mem botPt (Finset.mem_attach _ v))
        ((Order.sameDiagonal_diagStep v.1 (botIdx v) (hbotIdx_le v)).trans
          (Order.sameDiagonal_diagOrigin x).symm)
    obtain ⟨s, hs, hx_eq⟩ := Order.exists_diagStep_of_sameDiagonal
      (Order.mem_diagOrigins_iff.mp v.2) (Order.sameDiagonal_diagOrigin x)
    exact hx_eq.symm ▸ hbelow_bot v s hs
      ((Order.strictChainLT_diagStep_iff v.1 (hbotIdx_le v) hs).mp (hx_eq ▸ hlt))

end DiagonalLemma

/-! ### Shell Extension and Double Diagonal-Concatenation Helpers -/

section ShellExtend

/-- Positivity of `m + 1` for any natural number `m`. -/
theorem pos_add_one (m : ℕ) : 0 < m + 1 := Nat.add_pos_right m Nat.one_pos

/-- The corner entry of `diagConcat B (identityMatrix d 1)` is `true` for `0 < d`. -/
theorem diagConcat_identityMatrix_one_corner {d : ℕ} {m : Fin d → ℕ} (hd : 0 < d)
    (B : ZeroOneMatrix m) :
    diagConcat B (identityMatrix d 1)
      (Order.strictChainCorner (fun i ↦ pos_add_one (m i))) = true := by
  have hge : ∀ i, m i ≤ (Order.strictChainCorner (fun i ↦ pos_add_one (m i)) i : ℕ) :=
    fun i ↦ by simp [Order.strictChainCorner_apply]
  rw [diagConcat_apply_right B (identityMatrix d 1) hd hge, identityMatrix_apply_eq_true]
  exact fun _ _ ↦ Subsingleton.elim _ _

/-- Any coordinate `y` shifted from `m` by `v : Fin d → Fin 1` equals the corner of `m + 1`. -/
theorem eq_corner_of_fin_one_shift {d : ℕ} {m : Fin d → ℕ}
    {y : ∀ i : Fin d, Fin (m i + 1)} {v : Fin d → Fin 1}
    (hyv : ∀ i, (y i : ℕ) = m i + v i) :
    y = Order.strictChainCorner (fun i ↦ pos_add_one (m i)) :=
  funext fun i ↦ Fin.ext (by
    have := Nat.lt_one_iff.mp (v i).isLt; have := hyv i
    simp only [Order.strictChainCorner_apply]; omega)

/-- The unique `1`-entry of `diagConcat B (identityMatrix d 1)` in `Order.strictChainShell` is its
corner. -/
theorem eq_corner_of_mem_strictChainShell_diagConcat_identityMatrix_one {d : ℕ}
    {m : Fin d → ℕ} (hd : 0 < d) (B : ZeroOneMatrix m)
    {y : ∀ i : Fin d, Fin (m i + 1)} (hys : y ∈ Order.strictChainShell (fun i ↦ m i + 1))
    (hyB : diagConcat B (identityMatrix d 1) y = true) :
    y = Order.strictChainCorner (fun i ↦ pos_add_one (m i)) := by
  obtain ⟨i₀, hi₀⟩ := Order.mem_strictChainShell_iff.mp hys
  rcases (diagConcat_eq_true_iff hd).mp hyB with ⟨u, hyu, -⟩ | ⟨u, hyu, -⟩
  · have := (u i₀).isLt; have := hyu i₀; omega
  · exact eq_corner_of_fin_one_shift hyu

/-- Evaluating `diagConcat B (identityMatrix d 1)` on `Fin.castAdd 1` coordinates recovers `B`. -/
theorem diagConcat_identityMatrix_one_castAdd {d : ℕ} {m : Fin d → ℕ}
    (B : ZeroOneMatrix m) (u : ∀ i : Fin d, Fin (m i)) :
    diagConcat B (identityMatrix d 1) (fun i ↦ Fin.castAdd 1 (u i)) = B u := by
  rw [diagConcat_apply_left B (identityMatrix d 1) (fun i ↦ (u i).isLt)]; rfl

/-- Under `ψ`, any `Fin.castAdd 1` image is strictly below the corner image in `StrictChainLT`. -/
theorem strictChainLT_applyPoint_castAdd_corner {d : ℕ} {m n : Fin d → ℕ}
    (ψ : GridEmb (fun i ↦ m i + 1) n) (y : ∀ i : Fin d, Fin (m i)) :
    Order.StrictChainLT (ψ.applyPoint (fun i ↦ Fin.castAdd 1 (y i)))
      (ψ.applyPoint (Order.strictChainCorner (fun i ↦ pos_add_one (m i)))) :=
  Order.strictChainLT_iff.mpr fun i ↦ (ψ i).strictMono
    (Fin.lt_def.mpr (by simp [Order.strictChainCorner_apply, Fin.val_castAdd]))

/-- Under `ψ : GridEmb (fun i ↦ m i + 1) n`, every `Fin.castAdd 1` image is below `n i - 1`. -/
theorem castAdd_lt_sub_one_of_gridEmb {d : ℕ} {m n : Fin d → ℕ}
    (ψ : GridEmb (fun i ↦ m i + 1) n) (i : Fin d) (x : Fin (m i)) :
    (ψ i (Fin.castAdd 1 x) : ℕ) < n i - 1 := by
  let c := Order.strictChainCorner (fun i ↦ pos_add_one (m i))
  have hlt := Fin.lt_def.mp ((ψ i).strictMono (show Fin.castAdd 1 x < c i by
    simp [Fin.lt_def, c, Order.strictChainCorner_apply, Fin.val_castAdd]))
  have := (ψ i (c i)).isLt; omega

/-- Every `x ∉ Order.strictChainShell n` on a positive grid `n` is an `Order.liftPoint` image. -/
theorem exists_liftPoint_eq_of_notMem_strictChainShell {d : ℕ} {n : Fin d → ℕ}
    (hn : ∀ i, 0 < n i) {x : ∀ i : Fin d, Fin (n i)} (hxs : x ∉ Order.strictChainShell n) :
    ∃ x' : ∀ i : Fin d, Fin (n i - 1),
      Order.liftPoint (fun i ↦ Nat.sub_le (n i) 1) x' = x := by
  have hxlt : ∀ i, (x i : ℕ) < n i - 1 := fun i ↦ by
    have hne : (x i : ℕ) + 1 ≠ n i := fun heq ↦ hxs (Order.mem_strictChainShell_iff.mpr ⟨i, heq⟩)
    have := (x i).isLt; have := hn i; omega
  exact ⟨fun i ↦ ⟨x i, hxlt i⟩, funext fun i ↦ Fin.ext (by simp [Order.liftPoint_apply])⟩

/-- Extends an `(n₁ - 1) × ⋯ × (n_d - 1)` 0-1 matrix `M'` to an `n₁ × ⋯ × n_d` 0-1 matrix by
filling `Order.strictChainShell n` with `true` (`1`-entries). -/
def shellExtend {d : ℕ} {n : Fin d → ℕ} (M' : ZeroOneMatrix (fun i ↦ n i - 1)) :
    ZeroOneMatrix n :=
  fun x ↦ if hx : ∀ i, (x i : ℕ) < n i - 1 then M' (fun i ↦ ⟨x i, hx i⟩) else true

/-- Definitional unfolding of `shellExtend`. -/
theorem shellExtend_def {d : ℕ} {n : Fin d → ℕ} (M' : ZeroOneMatrix (fun i ↦ n i - 1)) :
    shellExtend M' =
      fun x ↦ if hx : ∀ i, (x i : ℕ) < n i - 1 then M' (fun i ↦ ⟨x i, hx i⟩) else true := by rfl

@[simp, grind =]
theorem shellExtend_apply_liftPoint {d : ℕ} {n : Fin d → ℕ} {hsub : ∀ i, n i - 1 ≤ n i}
    (M' : ZeroOneMatrix (fun i ↦ n i - 1)) (x' : ∀ i : Fin d, Fin (n i - 1)) :
    shellExtend M' (Order.liftPoint hsub x') = M' x' := by
  have hx : ∀ i, (Order.liftPoint hsub x' i : ℕ) < n i - 1 := fun i ↦ by
    rw [Order.liftPoint_apply, Fin.val_castLE]; exact (x' i).isLt
  rw [shellExtend_def]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hx)]; rfl

/-- `shellExtend M'` evaluates to `true` at every coordinate in `Order.strictChainShell n`. -/
theorem shellExtend_apply_of_mem_strictChainShell {d : ℕ} {n : Fin d → ℕ}
    (M' : ZeroOneMatrix (fun i ↦ n i - 1)) {x : ∀ i : Fin d, Fin (n i)}
    (hx : x ∈ Order.strictChainShell n) :
    shellExtend M' x = true := by
  obtain ⟨i₀, hi₀⟩ := Order.mem_strictChainShell_iff.mp hx
  have hnot : ¬ ∀ i, (x i : ℕ) < n i - 1 := fun hall ↦ by have := hall i₀; omega
  rw [shellExtend_def]; dsimp only; exact dite_eq_right_of_eq_false (eq_false hnot)

/-- On a positive grid `n`, `supportFinset (shellExtend M')` is the union of
`Order.strictChainShell n` and the lifted support of `M'`. -/
theorem supportFinset_shellExtend {d : ℕ} {n : Fin d → ℕ} (hn : ∀ i, 0 < n i)
    (M' : ZeroOneMatrix (fun i ↦ n i - 1)) :
    supportFinset (shellExtend M') =
      Order.strictChainShell n ∪
        (supportFinset M').map (Order.liftPoint (fun i ↦ Nat.sub_le (n i) 1)) := by
  ext x
  simp only [mem_supportFinset_iff, Finset.mem_union, Finset.mem_map]
  by_cases hxs : x ∈ Order.strictChainShell n
  · simp [hxs, shellExtend_apply_of_mem_strictChainShell M' hxs]
  · simp only [hxs, false_or]
    obtain ⟨x', rfl⟩ := exists_liftPoint_eq_of_notMem_strictChainShell hn hxs
    exact ⟨fun hMx ↦ ⟨x', by rwa [shellExtend_apply_liftPoint] at hMx, rfl⟩,
      fun ⟨y', hy', hy_eq⟩ ↦ hy_eq ▸ (shellExtend_apply_liftPoint M' y').trans hy'⟩

/-- For `0 < d` and `∀ i, 0 < n i`, extending `M'` by `1`-entries on `Order.strictChainShell n`
increases its weight by `(∏ i, n i) - ∏ i, (n i - 1)`. -/
theorem weight_shellExtend {d : ℕ} {n : Fin d → ℕ} (hd : 0 < d) (hn : ∀ i, 0 < n i)
    (M' : ZeroOneMatrix (fun i ↦ n i - 1)) :
    weight (shellExtend M') = weight M' + ((∏ i, n i) - ∏ i, (n i - 1)) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hdisj := (Order.disjoint_map_liftPoint_strictChainShell (fun i ↦ Nat.sub_le (n i) 1)
    (fun i ↦ by have := hn i; omega) (supportFinset M')).symm
  rw [← card_supportFinset, supportFinset_shellExtend hn, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, card_supportFinset,
    (Order.isCompleteStaircase_strictChainShell n).card_eq hn, Nat.add_comm]

/-- If `M'` is saturating for `P' = diagConcat A (identityMatrix d 1)` on `fun i ↦ n i - 1`, then
`shellExtend M'` is saturating for `P = diagConcat P' (identityMatrix d 1)` on `n`. -/
theorem isSaturating_shellExtend_of_isSaturating {d : ℕ} {l n : Fin d → ℕ} (hd : 0 < d)
    {A : ZeroOneMatrix l} {M' : ZeroOneMatrix (fun i ↦ n i - 1)}
    (hM' : IsSaturating M' (diagConcat A (identityMatrix d 1))) :
    IsSaturating (shellExtend M')
      (diagConcat (diagConcat A (identityMatrix d 1)) (identityMatrix d 1)) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let P' := diagConcat A (identityMatrix d 1)
  let hsub : ∀ i, n i - 1 ≤ n i := fun i ↦ Nat.sub_le (n i) 1
  rw [isSaturating_def]
  refine ⟨avoids_iff.mpr ?_, fun z hz ↦ ?_⟩
  · rintro ⟨φ, hcopy⟩
    refine avoids_iff.mp hM'.1 (contains_iff.mpr ⟨initGridEmb φ (castAdd_lt_sub_one_of_gridEmb φ),
      isCopy_iff.mpr fun y hyP' ↦ ?_⟩)
    have hM := isCopy_iff.mp hcopy _ ((diagConcat_identityMatrix_one_castAdd P' y).trans hyP')
    rwa [← liftPoint_initGridEmb_applyPoint hsub φ _ y, shellExtend_apply_liftPoint] at hM
  · have hn : ∀ i, 0 < n i := fun i ↦ (z i).pos
    have hz_notshell : z ∉ Order.strictChainShell n := fun hzs ↦
      Bool.false_ne_true (hz.symm.trans (shellExtend_apply_of_mem_strictChainShell M' hzs))
    obtain ⟨z', rfl⟩ := exists_liftPoint_eq_of_notMem_strictChainShell hn hz_notshell
    have hz' : M' z' = false := (shellExtend_apply_liftPoint M' z').symm.trans hz
    obtain ⟨φ', hcopy'⟩ := contains_iff.mp ((isSaturating_def _ _).mp hM' |>.2 z' hz')
    let φ_lift := liftGridEmb hsub φ'
    have ht_lt : ∀ i (x : Fin (l i + 1)), φ_lift i x < Order.strictChainCorner hn i := fun i x ↦ by
      refine Fin.lt_def.mpr ?_; rw [Order.strictChainCorner_apply]; exact (φ' i x).isLt
    refine contains_iff.mpr ⟨snocGridEmb φ_lift (Order.strictChainCorner hn) ht_lt,
      isCopy_iff.mpr fun y hyP ↦ ?_⟩
    rcases (diagConcat_eq_true_iff hd).mp hyP with ⟨y', hyy', hyP'⟩ | ⟨u, hyu, -⟩
    · rw [show y = fun i ↦ Fin.castAdd 1 (y' i) from funext fun i ↦ Fin.ext (hyy' i),
        snocGridEmb_applyPoint_castAdd, liftGridEmb_applyPoint]
      rcases flipEntry_eq_true_iff.mp (isCopy_iff.mp hcopy' y' hyP') with heq' | hM'y'
      · rw [heq', flipEntry_self]
      · exact flipEntry_eq_true_iff.mpr
          (Or.inr ((shellExtend_apply_liftPoint M' (φ'.applyPoint y')).trans hM'y'))
    · rw [eq_corner_of_fin_one_shift hyu, snocGridEmb_applyPoint_corner]
      exact flipEntry_eq_true_iff.mpr (Or.inr (shellExtend_apply_of_mem_strictChainShell M'
        (Order.strictChainCorner_mem_strictChainShell hn)))

end ShellExtend

end ZeroOneMatrix

end

end Papers.arxiv_2208_12682
