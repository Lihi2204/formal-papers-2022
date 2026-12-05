module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Spahn, Doron Zeilberger, "Counting
   Permutations Where The Difference Between Entries Located $r$ Places Apart Can never be $s$
   (For any given positive integers $r$ and $s$)", arXiv:2211.02550,
   https://arxiv.org/abs/2211.02550. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02550.Prop1Proof
public import Papers.arxiv_2211_02550.CombinatorialProofs

/-!
# Proof of Lemma 2 and Proposition 2 (Riordan's Recurrence)

Proves `lemma2_abs_recurrence` (`n ≥ 2`) via a 3-way collapse/expansion partition of
`singleAbsViolationPerms n` and `prop2_riordan_recurrence` (`n ≥ 4`) via `negShift` eliminating
`b, c` from Lemmas 1–3 (`main.tex:435-475`).
-/

public section

namespace Papers.arxiv_2211_02550

/-! ### Undirected violation characterization under `expandVal` -/

private lemma val_succAbove_succ {m : ℕ} (i v : Fin m) :
    (i.succ.succAbove v : ℕ) = if v.1 < i.1 + 1 then v.1 else v.1 + 1 := by
  simp only [Fin.succAbove, apply_ite Fin.val, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]

private lemma succAbove_succ_abs_eq_one_iff {m : ℕ} (i a b : Fin m) (ha : a ≠ i) (hb : b ≠ i) :
    ((i.succ.succAbove b : ℕ) = (i.succ.succAbove a : ℕ) + 1 ∨
      (i.succ.succAbove a : ℕ) = (i.succ.succAbove b : ℕ) + 1) ↔
    (b.1 = a.1 + 1 ∨ a.1 = b.1 + 1) := by
  rw [succAbove_succ_eq_iff i a b ha hb, succAbove_succ_eq_iff i b a hb ha]

private lemma abs_pair_pred_iff {m : ℕ} (i v : Fin m) (hv : v ≠ i) (down : Bool) :
    ((if down then i.succ else i.castSucc : Fin (m + 1)).1 = (i.succ.succAbove v : ℕ) + 1 ∨
      (i.succ.succAbove v : ℕ) = (if down then i.succ else i.castSucc : Fin (m + 1)).1 + 1) ↔
    ((down = false ∧ v.1 + 1 = i.1) ∨ (down = true ∧ v.1 = i.1 + 1)) := by
  have hne : v.1 ≠ i.1 := fun h ↦ hv (Fin.ext h); rw [val_succAbove_succ]
  cases down <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Fin.val_castSucc,
    Fin.val_succ, true_and, false_and, or_false, false_or] <;>
    split_ifs <;> exact ⟨fun h ↦ by rcases h with h | h <;> omega, fun h ↦ by omega⟩

private lemma abs_pair_succ_iff {m : ℕ} (i v : Fin m) (hv : v ≠ i) (down : Bool) :
    ((i.succ.succAbove v : ℕ) = (if down then i.castSucc else i.succ : Fin (m + 1)).1 + 1 ∨
      (if down then i.castSucc else i.succ : Fin (m + 1)).1 = (i.succ.succAbove v : ℕ) + 1) ↔
    ((down = true ∧ v.1 + 1 = i.1) ∨ (down = false ∧ v.1 = i.1 + 1)) := by
  have hswap : (if down then i.castSucc else i.succ : Fin (m + 1)) =
      (if !down then i.succ else i.castSucc) := by cases down <;> rfl
  rw [hswap, or_comm, abs_pair_pred_iff i v hv (!down)]
  cases down <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
    true_and, false_and, or_false, false_or]

/-- Characterization of the undirected violations of `expandVal i down σ` in terms of `σ` and
the expansion point `σ.symm i`. -/
theorem mem_absViolations_expandVal {m : ℕ} (i : Fin m) (down : Bool)
    (σ : Equiv.Perm (Fin m)) (x : Fin m) :
    x ∈ absViolations (expandVal i down σ) ↔
      x = σ.symm i ∨
        (∃ j ∈ absViolations σ,
          (x.1 + 1 < (σ.symm i).1 ∧ j.1 = x.1) ∨
            ((σ.symm i).1 + 1 < x.1 ∧ j.1 + 1 = x.1)) ∨
        (x.1 + 1 = (σ.symm i).1 ∧
          ((down = false ∧ (σ x : ℕ) + 1 = i.1) ∨ (down = true ∧ (σ x : ℕ) = i.1 + 1))) ∨
        (x.1 = (σ.symm i).1 + 1 ∧
          ((down = true ∧ (σ x : ℕ) + 1 = i.1) ∨ (down = false ∧ (σ x : ℕ) = i.1 + 1))) := by
  set p := σ.symm i; have hp_val : σ p = i := σ.apply_symm_apply i
  by_cases hx : x = p
  · subst hx; exact iff_of_true (mem_absViolations_expandVal_self i down σ) (Or.inl rfl)
  · have hxne : x.1 ≠ p.1 := fun h ↦ hx (Fin.ext h)
    have hσx_ne : σ x ≠ i := fun h ↦ hx (σ.injective (h.trans hp_val.symm))
    rcases lt_or_gt_of_ne hxne with hxp | hpx
    · by_cases hx1 : x.1 + 1 = p.1
      · obtain ⟨h0, h1⟩ := expandVal_pair_pred i down σ hx1
        rw [mem_absViolations_succ, h0, h1, abs_pair_pred_iff i (σ x) hσx_ne down]
        refine ⟨fun h ↦ Or.inr (Or.inr (Or.inl ⟨hx1, h⟩)), ?_⟩
        rintro (rfl | ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, h⟩ | ⟨_, _⟩) <;>
          first | exact (hx rfl).elim | exact h | omega
      · have hlt : x.1 + 1 < p.1 := by omega
        obtain ⟨h0, h1⟩ := expandVal_pair_lt i down σ hlt
        have hσx1_ne : σ ⟨x.1 + 1, by omega⟩ ≠ i := fun h ↦
          hlt.ne (congrArg Fin.val ((Equiv.symm_apply_eq σ).mpr h.symm)).symm
        let j₀ : Fin (m - 1) := ⟨x.1, by omega⟩
        rw [mem_absViolations_succ, h0, h1, succAbove_succ_abs_eq_one_iff i _ _ hσx_ne hσx1_ne]
        refine ⟨fun h ↦ Or.inr (Or.inl ⟨j₀, mem_absViolations_val.mpr h, Or.inl ⟨hlt, rfl⟩⟩), ?_⟩
        rintro (rfl | ⟨j, hj, ⟨_, hjx⟩ | ⟨_, _⟩⟩ | ⟨_, _⟩ | ⟨_, _⟩)
        · exact (hx rfl).elim
        · rw [show j = j₀ from Fin.ext hjx] at hj; exact mem_absViolations_val.mp hj
        all_goals omega
    · by_cases hx1 : x.1 = p.1 + 1
      · obtain ⟨h0, h1⟩ := expandVal_pair_succ i down σ hx1
        rw [mem_absViolations_succ, h0, h1, abs_pair_succ_iff i (σ x) hσx_ne down]
        refine ⟨fun h ↦ Or.inr (Or.inr (Or.inr ⟨hx1, h⟩)), ?_⟩
        rintro (rfl | ⟨_, _, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, _⟩ | ⟨_, h⟩) <;>
          first | exact (hx rfl).elim | exact h | omega
      · have hgt : p.1 + 1 < x.1 := by omega
        obtain ⟨h0, h1⟩ := expandVal_pair_gt i down σ hgt
        have hσx1_ne : σ ⟨x.1 - 1, by omega⟩ ≠ i := fun h ↦ by
          have : p.1 = x.1 - 1 := congrArg Fin.val ((Equiv.symm_apply_eq σ).mpr h.symm); omega
        let j₀ : Fin (m - 1) := ⟨x.1 - 1, by omega⟩
        have hj_mem := mem_absViolations_val (π := σ) (i := j₀)
        rw [show (⟨j₀.1 + 1, by omega⟩ : Fin m) = x from Fin.ext (by dsimp [j₀]; omega)] at hj_mem
        rw [mem_absViolations_succ, h0, h1, succAbove_succ_abs_eq_one_iff i _ _ hσx1_ne hσx_ne]
        refine ⟨fun h ↦
          Or.inr (Or.inl ⟨j₀, hj_mem.mpr h, Or.inr ⟨hgt, by dsimp [j₀]; omega⟩⟩), ?_⟩
        rintro (rfl | ⟨j, hj, ⟨_, _⟩ | ⟨_, hjx⟩⟩ | ⟨_, _⟩ | ⟨_, _⟩)
        · exact (hx rfl).elim
        · omega
        · rw [show j = j₀ from Fin.ext (by dsimp [j₀]; omega)] at hj; exact hj_mem.mp hj
        all_goals omega

private lemma singleAbsViolation_expandVal_iff {m : ℕ} (i : Fin m) (down : Bool)
    (σ : Equiv.Perm (Fin m)) :
    absViolations (expandVal i down σ) = {σ.symm i} ↔
      ∀ j ∈ absViolations σ,
        (j.1 + 1 = (σ.symm i).1 ∧
          ((down = true ∧ (σ ⟨j.1, by omega⟩ : ℕ) + 1 = i.1) ∨
            (down = false ∧ (σ ⟨j.1, by omega⟩ : ℕ) = i.1 + 1))) ∨
        (j.1 = (σ.symm i).1 ∧
          ((down = false ∧ (σ ⟨j.1 + 1, by omega⟩ : ℕ) + 1 = i.1) ∨
            (down = true ∧ (σ ⟨j.1 + 1, by omega⟩ : ℕ) = i.1 + 1))) := by
  set p := σ.symm i; have hp_val : σ p = i := σ.apply_symm_apply i
  have hmem := mem_absViolations_expandVal i down σ; constructor
  · intro hset j hj; have hjv := mem_absViolations_val.mp hj
    have hxn : ∀ x : Fin m, x.1 ≠ p.1 → x ∉ absViolations (expandVal i down σ) := fun x hxp h ↦
      hxp (congrArg Fin.val (Finset.mem_singleton.mp (hset ▸ h)))
    by_cases hjp : j.1 < p.1
    · have hnm := hxn ⟨j.1, by omega⟩ (by dsimp; omega)
      have hx1 : j.1 + 1 = p.1 := by_contra fun _ ↦
        hnm ((hmem _).mpr (Or.inr (Or.inl ⟨j, hj, Or.inl ⟨by dsimp; omega, rfl⟩⟩)))
      have hnot : ¬ ((down = false ∧ (σ ⟨j.1, by omega⟩ : ℕ) + 1 = i.1) ∨
          (down = true ∧ (σ ⟨j.1, by omega⟩ : ℕ) = i.1 + 1)) :=
        fun hb ↦ hnm ((hmem _).mpr (Or.inr (Or.inr (Or.inl ⟨hx1, hb⟩))))
      rw [show (⟨j.1 + 1, by omega⟩ : Fin m) = p from Fin.ext hx1, hp_val] at hjv
      refine Or.inl ⟨hx1, ?_⟩; cases down <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
        false_and, true_and, false_or, or_false] at hnot ⊢ <;> omega
    · have hnm := hxn ⟨j.1 + 1, by omega⟩ (by dsimp; omega)
      have hx1 : j.1 = p.1 := by_contra fun _ ↦
        hnm ((hmem _).mpr (Or.inr (Or.inl ⟨j, hj, Or.inr ⟨by dsimp; omega, rfl⟩⟩)))
      have hnot : ¬ ((down = true ∧ (σ ⟨j.1 + 1, by omega⟩ : ℕ) + 1 = i.1) ∨
          (down = false ∧ (σ ⟨j.1 + 1, by omega⟩ : ℕ) = i.1 + 1)) :=
        fun hb ↦ hnm ((hmem _).mpr (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, hb⟩))))
      rw [show (⟨j.1, by omega⟩ : Fin m) = p from Fin.ext hx1, hp_val] at hjv
      refine Or.inr ⟨hx1, ?_⟩; cases down <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
        false_and, true_and, false_or, or_false] at hnot ⊢ <;> omega
  · intro hall; ext x; rw [Finset.mem_singleton, hmem]; refine ⟨?_, fun h ↦ Or.inl h⟩
    rintro (rfl | ⟨j, hj, h⟩ | ⟨hx1, hbad⟩ | ⟨hx1, hbad⟩)
    · rfl
    · rcases hall j hj with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rcases hall ⟨x.1, by omega⟩ (by
        rw [mem_absViolations_val, show (⟨x.1 + 1, by omega⟩ : Fin m) = p from Fin.ext hx1,
          show (⟨x.1, by omega⟩ : Fin m) = x from rfl, hp_val]
        rcases hbad with ⟨_, h⟩ | ⟨_, h⟩ <;> omega) with ⟨_, hgood⟩ | ⟨h1, _⟩
      · rw [show (⟨x.1, by omega⟩ : Fin m) = x from rfl] at hgood
        rcases hbad with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hgood with ⟨hd, _⟩ | ⟨hd, _⟩ <;>
          cases hd <;> omega
      · dsimp at h1; omega
    · rcases hall ⟨p.1, by omega⟩ (by
        rw [mem_absViolations_val, show (⟨p.1, by omega⟩ : Fin m) = p from rfl,
          show (⟨p.1 + 1, by omega⟩ : Fin m) = x from Fin.ext hx1.symm, hp_val]
        rcases hbad with ⟨_, h⟩ | ⟨_, h⟩ <;> omega) with ⟨h1, _⟩ | ⟨_, hgood⟩
      · dsimp at h1; omega
      · rw [show (⟨p.1 + 1, by omega⟩ : Fin m) = x from Fin.ext hx1.symm] at hgood
        rcases hbad with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hgood with ⟨hd, _⟩ | ⟨hd, _⟩ <;>
          cases hd <;> omega

private lemma mem_singleAbs_of_expandVal_iff {m : ℕ} (i : Fin m) (down : Bool)
    (σ : Equiv.Perm (Fin m)) : expandVal i down σ ∈ singleAbsViolationPerms (m + 1) ↔
      absViolations (expandVal i down σ) = {σ.symm i} := by
  rw [mem_singleAbsViolationPerms]
  refine ⟨fun hc ↦ ?_, fun hs ↦ by rw [hs, Finset.card_singleton]⟩
  rcases Finset.card_eq_one.mp hc with ⟨w, hw⟩
  have hw_eq : σ.symm i = w :=
    Finset.mem_singleton.mp (hw ▸ mem_absViolations_expandVal_self i down σ)
  rw [hw, hw_eq]

/-! ### 3-way collapse/expansion partition for Lemma 2 -/

private noncomputable def uniqueAbs {m : ℕ} {π : Equiv.Perm (Fin (m + 1))}
    (h : (absViolations π).card = 1) : Fin m := (Finset.card_eq_one.mp h).choose

private lemma uniqueAbs_spec {m : ℕ} {π : Equiv.Perm (Fin (m + 1))}
    (h : (absViolations π).card = 1) : absViolations π = {uniqueAbs h} :=
  (Finset.card_eq_one.mp h).choose_spec

private lemma uniqueAbs_mem {m : ℕ} {π : Equiv.Perm (Fin (m + 1))}
    (h : (absViolations π).card = 1) : uniqueAbs h ∈ absViolations π :=
  uniqueAbs_spec h ▸ Finset.mem_singleton_self _

private lemma uniqueAbs_eq {m : ℕ} {π : Equiv.Perm (Fin (m + 1))}
    (h : (absViolations π).card = 1) {k : Fin m} (hk : k ∈ absViolations π) :
    uniqueAbs h = k := (Finset.mem_singleton.mp (uniqueAbs_spec h ▸ hk)).symm

private lemma collapsePerm_congr {m : ℕ} {π π' : Equiv.Perm (Fin (m + 1))}
    {k k' : Fin m} {hk : k ∈ absViolations π} {hk' : k' ∈ absViolations π'}
    (hπ : π = π') (hk_eq : k = k') : collapsePerm π k hk = collapsePerm π' k' hk' := by
  subst hπ hk_eq; rfl

private lemma collapsePerm_expandVal_unique {m : ℕ} (i : Fin m) (down : Bool)
    (σ : Equiv.Perm (Fin m)) {k : Fin m} (hk : k ∈ absViolations (expandVal i down σ))
    (hk_eq : k = σ.symm i) : collapsePerm (expandVal i down σ) k hk = σ :=
  (collapsePerm_congr (hk' := mem_absViolations_expandVal_self i down σ) rfl hk_eq).trans
    (collapsePerm_expandVal i down σ)

private lemma pair_values_of_abs {m : ℕ} {σ : Equiv.Perm (Fin (m + 1))} {j : Fin m}
    (hj : j ∈ absViolations σ) :
    (collapseDown σ j = false →
      σ j.castSucc = (collapseVal σ j).castSucc ∧ σ j.succ = (collapseVal σ j).succ) ∧
    (collapseDown σ j = true →
      σ j.castSucc = (collapseVal σ j).succ ∧ σ j.succ = (collapseVal σ j).castSucc) := by
  have hjv := mem_absViolations_succ.mp hj; have hm := collapseVal_eq_min hj
  exact ⟨fun h ↦ by have := (collapseDown_eq_false_iff σ j).mp h; simp only [Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ, hm]; constructor <;> omega,
    fun h ↦ by have := (collapseDown_eq_true_iff σ j).mp h; simp only [Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ, hm]; constructor <;> omega⟩

private noncomputable def singleAbsFiber (m c : ℕ) : Finset (Equiv.Perm (Fin (m + 1))) := by
  classical
  exact (singleAbsViolationPerms (m + 1)).filter fun π ↦
    ∃ (k : Fin m) (hk : k ∈ absViolations π), (absViolations (collapsePerm π k hk)).card = c

private lemma mem_singleAbsFiber_iff {m c : ℕ} {π : Equiv.Perm (Fin (m + 1))} :
    π ∈ singleAbsFiber m c ↔ π ∈ singleAbsViolationPerms (m + 1) ∧ ∃ (k : Fin m)
      (hk : k ∈ absViolations π), (absViolations (collapsePerm π k hk)).card = c := by
  classical
  simp only [singleAbsFiber, Finset.mem_filter]

private lemma card_collapse_uniqueAbs {m c : ℕ} {π : Equiv.Perm (Fin (m + 1))}
    (hπ : π ∈ singleAbsFiber m c) :
    (absViolations (collapsePerm π (uniqueAbs (mem_singleAbsViolationPerms.mp
      (mem_singleAbsFiber_iff.mp hπ).1)) (uniqueAbs_mem _))).card = c := by
  rcases mem_singleAbsFiber_iff.mp hπ with ⟨hπ1, _, hk0, hc⟩
  rwa [collapsePerm_congr rfl (uniqueAbs_eq (mem_singleAbsViolationPerms.mp hπ1) hk0)]

private lemma singleAbsFiber_eq_empty_of_lt {m c : ℕ} (hm : m - 1 < c) :
    singleAbsFiber m c = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun π hπ ↦ by
  rcases mem_singleAbsFiber_iff.mp hπ with ⟨_, k, hk, hc⟩
  have hle := Finset.card_le_univ (absViolations (collapsePerm π k hk))
  rw [Fintype.card_fin] at hle; omega

private lemma absViolations_collapsePerm_subset {m : ℕ} {π : Equiv.Perm (Fin (m + 1))}
    {k : Fin m} (hkset : absViolations π = {k}) :
    let hk : k ∈ absViolations π := by rw [hkset]; exact Finset.mem_singleton_self k
    absViolations (collapsePerm π k hk) ⊆
      (if h0 : 0 < k.1 then {⟨k.1 - 1, by have := k.isLt; omega⟩} else ∅) ∪
        (if h1 : k.1 < m - 1 then {⟨k.1, h1⟩} else ∅) := by
  intro hk; set σ := collapsePerm π k hk; set i := collapseVal π k; set down := collapseDown π k
  have hp : σ.symm i = k := collapsePerm_symm_collapseVal π k hk
  have hall := (singleAbsViolation_expandVal_iff i down σ).mp
    (by rw [expandVal_collapse_eq π k hk, hp, hkset])
  intro j hj; rw [Finset.mem_union]; rcases hall j hj with ⟨hj1, _⟩ | ⟨hj1, _⟩ <;> rw [hp] at hj1
  · left; simp only [show 0 < k.1 by omega, ↓reduceDIte, Finset.mem_singleton]
    exact Fin.ext (by dsimp; omega)
  · right; simp only [show k.1 < m - 1 by have := j.isLt; omega, ↓reduceDIte,
      Finset.mem_singleton]; exact Fin.ext hj1

private lemma card_collapse_le_two {m : ℕ} {π : Equiv.Perm (Fin (m + 1))}
    (hπ : π ∈ singleAbsViolationPerms (m + 1)) {k : Fin m} (hk : k ∈ absViolations π) :
    (absViolations (collapsePerm π k hk)).card ≤ 2 := by
  have hcard := mem_singleAbsViolationPerms.mp hπ
  have hle := (Finset.card_le_card (absViolations_collapsePerm_subset
    (by rw [uniqueAbs_spec hcard, uniqueAbs_eq hcard hk]))).trans (Finset.card_union_le _ _)
  by_cases h0 : 0 < k.1 <;> by_cases h1 : k.1 < m - 1 <;>
    simp only [h0, h1, ↓reduceDIte, Finset.card_singleton, Finset.card_empty] at hle <;> omega

private lemma card_singleAbsViolationPerms_succ_split (m : ℕ) :
    (singleAbsViolationPerms (m + 1)).card =
      (singleAbsFiber m 0).card + (singleAbsFiber m 1).card + (singleAbsFiber m 2).card := by
  have hdisj : ∀ a b, a ≠ b → Disjoint (singleAbsFiber m a) (singleAbsFiber m b) := fun a b hab ↦
    Finset.disjoint_left.mpr fun _ ha hb ↦
      hab ((card_collapse_uniqueAbs ha).symm.trans (card_collapse_uniqueAbs hb))
  have hunion : singleAbsViolationPerms (m + 1) =
      singleAbsFiber m 0 ∪ singleAbsFiber m 1 ∪ singleAbsFiber m 2 := by
    ext π; simp only [Finset.mem_union, mem_singleAbsFiber_iff]
    refine ⟨fun hπ ↦ ?_, by rintro ((⟨hπ, _⟩ | ⟨hπ, _⟩) | ⟨hπ, _⟩) <;> exact hπ⟩
    have hk := uniqueAbs_mem (mem_singleAbsViolationPerms.mp hπ)
    have hle := card_collapse_le_two hπ hk; set cnt := (absViolations (collapsePerm π _ hk)).card
    rcases (by omega : cnt = 0 ∨ cnt = 1 ∨ cnt = 2) with h | h | h
    exacts [Or.inl (Or.inl ⟨hπ, _, hk, h⟩), Or.inl (Or.inr ⟨hπ, _, hk, h⟩), Or.inr ⟨hπ, _, hk, h⟩]
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨hdisj 0 2 (by decide), hdisj 1 2 (by decide)⟩),
    Finset.card_union_of_disjoint (hdisj 0 1 (by decide))]

private lemma card_singleAbsFiber_zero {m : ℕ} (hm : 1 ≤ m) :
    (singleAbsFiber m 0).card = 2 * m * countAvoidAbsDiff 1 1 m := by
  classical
  rw [countAvoidAbsDiff_def, show 2 * m * (avoidAbsDiffPerms 1 1 m).card = ((Finset.univ : Finset
    (Fin m)) ×ˢ ((Finset.univ : Finset Bool) ×ˢ avoidAbsDiffPerms 1 1 m)).card by simp only
    [Finset.card_product, Finset.card_univ, Fintype.card_fin, Fintype.card_bool]; ring]; symm
  have hset_of : ∀ (i : Fin m) (d : Bool) (σ : Equiv.Perm (Fin m)), σ ∈ avoidAbsDiffPerms 1 1 m →
      absViolations σ = ∅ ∧ absViolations (expandVal i d σ) = {σ.symm i} := fun i d σ hσ ↦
    have hno := (avoidsAbsDiff_one_one_iff_absViolations_empty σ).mp (mem_avoidAbsDiffPerms.mp hσ)
    ⟨hno, (singleAbsViolation_expandVal_iff i d σ).mpr
      fun j hj ↦ (Finset.notMem_empty j (hno ▸ hj)).elim⟩
  refine Finset.card_nbij' (fun p : Fin m × Bool × Equiv.Perm (Fin m) ↦ expandVal p.1 p.2.1 p.2.2)
    (fun π ↦ if h : (absViolations π).card = 1 then (collapseVal π (uniqueAbs h),
      collapseDown π (uniqueAbs h), collapsePerm π (uniqueAbs h) (uniqueAbs_mem h))
      else (⟨0, hm⟩, false, Equiv.refl _)) ?_ ?_ ?_ ?_
  · rintro ⟨i, d, σ⟩ hp; rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product] at hp
    obtain ⟨hno, hset⟩ := hset_of i d σ hp.2.2
    exact mem_singleAbsFiber_iff.mpr ⟨(mem_singleAbs_of_expandVal_iff i d σ).mpr hset, σ.symm i,
      mem_absViolations_expandVal_self i d σ,
      by rw [collapsePerm_expandVal, hno, Finset.card_empty]⟩
  · intro π hπ; have hcard := mem_singleAbsViolationPerms.mp (mem_singleAbsFiber_iff.mp hπ).1
    simp only [hcard, ↓reduceDIte, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
      mem_avoidAbsDiffPerms, avoidsAbsDiff_one_one_iff_absViolations_empty]
    exact Finset.card_eq_zero.mp (card_collapse_uniqueAbs hπ)
  · rintro ⟨i, d, σ⟩ hp; rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product] at hp
    have hcard : (absViolations (expandVal i d σ)).card = 1 := by
      rw [(hset_of i d σ hp.2.2).2, Finset.card_singleton]
    have hk := uniqueAbs_eq hcard (mem_absViolations_expandVal_self i d σ)
    simp only [hcard, ↓reduceDIte]
    exact Prod.ext ((congrArg (collapseVal _) hk).trans (collapseVal_expandVal i d σ)) (Prod.ext
      ((congrArg (collapseDown _) hk).trans (collapseDown_expandVal i d σ))
      (collapsePerm_expandVal_unique i d σ _ hk))
  · intro π hπ; simp only [mem_singleAbsViolationPerms.mp (mem_singleAbsFiber_iff.mp hπ).1,
      ↓reduceDIte]; exact expandVal_collapse_eq π _ _

/-! #### Fiber `card = 1`: `2 * countSingleAbsViolation m` -/

private noncomputable def expandOne {r : ℕ} (side : Bool) (σ : Equiv.Perm (Fin (r + 2))) :
    Equiv.Perm (Fin (r + 3)) :=
  if h : (absViolations σ).card = 1 then
    let j := uniqueAbs h; let v := collapseVal σ j; let d := collapseDown σ j
    expandVal (if side then v.succ else v.castSucc) (!d) σ
  else Equiv.refl _

private noncomputable def collapseOne {r : ℕ} (π : Equiv.Perm (Fin (r + 3))) :
    Bool × Equiv.Perm (Fin (r + 2)) :=
  if hπ : (absViolations π).card = 1 then
    let k := uniqueAbs hπ; let σ := collapsePerm π k (uniqueAbs_mem hπ)
    if hσ : (absViolations σ).card = 1 then
      (decide ((collapseVal σ (uniqueAbs hσ) : ℕ) < (collapseVal π k : ℕ)), σ)
    else (false, Equiv.refl _)
  else (false, Equiv.refl _)

private lemma expandOne_fwd_aux {r : ℕ} (side : Bool) {σ : Equiv.Perm (Fin (r + 2))}
    {j : Fin (r + 1)} (hjset : absViolations σ = {j}) :
    absViolations (expandVal (if side then (collapseVal σ j).succ
        else (collapseVal σ j).castSucc) (!(collapseDown σ j)) σ) =
      {σ.symm (if side then (collapseVal σ j).succ else (collapseVal σ j).castSucc)} := by
  have hpv := pair_values_of_abs (hjset ▸ Finset.mem_singleton_self j)
  have hsymm {a b : Fin (r + 2)} (h : σ a = b) : a.1 = (σ.symm b).1 :=
    congrArg Fin.val ((Equiv.symm_apply_eq σ).mpr h.symm).symm
  rw [singleAbsViolation_expandVal_iff]; intro j' hj'
  rw [show j' = j from Finset.mem_singleton.mp (hjset ▸ hj')]
  cases hd : collapseDown σ j
  · obtain ⟨h0, h1⟩ := hpv.1 hd; cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
    exacts [Or.inr ⟨hsymm h0, Or.inr ⟨rfl, congrArg Fin.val h1⟩⟩,
      Or.inl ⟨hsymm h1, Or.inl ⟨rfl, congrArg (fun x ↦ x.1 + 1) h0⟩⟩]
  · obtain ⟨h0, h1⟩ := hpv.2 hd; cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
    exacts [Or.inl ⟨hsymm h1, Or.inr ⟨rfl, congrArg Fin.val h0⟩⟩,
      Or.inr ⟨hsymm h0, Or.inl ⟨rfl, congrArg (fun x ↦ x.1 + 1) h1⟩⟩]

private lemma collapseOne_expandOne {r : ℕ} (side : Bool) {σ : Equiv.Perm (Fin (r + 2))}
    (hσ : σ ∈ singleAbsViolationPerms (r + 2)) : collapseOne (expandOne side σ) = (side, σ) := by
  have hcard := mem_singleAbsViolationPerms.mp hσ
  dsimp only [expandOne]; simp only [hcard, ↓reduceDIte]
  set j := uniqueAbs hcard; let v := collapseVal σ j; let d := collapseDown σ j
  let i : Fin (r + 2) := if side then v.succ else v.castSucc; set π := expandVal i (!d) σ
  have hπcard : (absViolations π).card = 1 := by
    rw [expandOne_fwd_aux side (uniqueAbs_spec hcard), Finset.card_singleton]
  dsimp only [collapseOne]; simp only [hπcard, ↓reduceDIte]
  have hk_eq := uniqueAbs_eq hπcard (mem_absViolations_expandVal_self i (!d) σ)
  set σ' := collapsePerm π (uniqueAbs hπcard) (uniqueAbs_mem hπcard)
  have hperm_eq : σ' = σ := collapsePerm_expandVal_unique i (!d) σ (uniqueAbs_mem hπcard) hk_eq
  have hσcard' : (absViolations σ').card = 1 := by rw [hperm_eq, hcard]
  simp only [hσcard', ↓reduceDIte]; refine Prod.ext ?_ hperm_eq
  have hj'_eq := uniqueAbs_eq hσcard' (by rw [hperm_eq]; exact uniqueAbs_mem hcard)
  have hv' : collapseVal σ' (uniqueAbs hσcard') = v := congrArg₂ collapseVal hperm_eq hj'_eq
  have hi' : collapseVal π (uniqueAbs hπcard) = i := by rw [hk_eq, collapseVal_expandVal]
  rw [hv', hi']
  cases side <;> simp only [i, Bool.false_eq_true, ↓reduceIte, Fin.val_castSucc, Fin.val_succ]
  exacts [decide_eq_false (by omega), decide_eq_true (by omega)]

private lemma expandOne_collapseOne {r : ℕ} {π : Equiv.Perm (Fin (r + 3))}
    (hπ : π ∈ singleAbsFiber (r + 2) 1) : expandOne (collapseOne π).1 (collapseOne π).2 = π := by
  have hcard := mem_singleAbsViolationPerms.mp (mem_singleAbsFiber_iff.mp hπ).1
  have hσcard := card_collapse_uniqueAbs hπ
  dsimp only [collapseOne, expandOne]; simp only [hcard, hσcard, ↓reduceDIte]
  set k := uniqueAbs hcard; have hk : k ∈ absViolations π := uniqueAbs_mem hcard
  set σ := collapsePerm π k hk; set j := uniqueAbs hσcard
  have hj : j ∈ absViolations σ := uniqueAbs_mem hσcard
  let i := collapseVal π k; let down := collapseDown π k
  have hp : σ.symm i = k := collapsePerm_symm_collapseVal π k hk
  have hp_val : σ k = i := by rw [← hp]; exact σ.apply_symm_apply i
  have hall := (singleAbsViolation_expandVal_iff i down σ).mp
    (by rw [expandVal_collapse_eq π k hk, hp, uniqueAbs_spec hcard]) j hj
  have hv_min := collapseVal_eq_min hj
  have hrel : down = !(collapseDown σ j) ∧
      ((collapseVal σ j : ℕ) + 1 = i.1 ∨ (collapseVal σ j : ℕ) = i.1) := by
    rcases hall with ⟨hj1, h⟩ | ⟨hj1, h⟩
    · have hσj : (σ j.succ : ℕ) = i.1 :=
        congrArg Fin.val (by rw [show j.succ = k from Fin.ext (hp ▸ hj1), hp_val])
      rcases h with ⟨hd, h⟩ | ⟨hd, h⟩
      · have hc : (σ j.castSucc : ℕ) + 1 = i.1 := h
        exact ⟨by rw [hd, (collapseDown_eq_false_iff σ j).mpr (by omega)]; rfl,
          Or.inl (by rw [hv_min]; omega)⟩
      · have hc : (σ j.castSucc : ℕ) = i.1 + 1 := h
        exact ⟨by rw [hd, (collapseDown_eq_true_iff σ j).mpr (by omega)]; rfl,
          Or.inr (by rw [hv_min]; omega)⟩
    · have hσj : (σ j.castSucc : ℕ) = i.1 :=
        congrArg Fin.val (by rw [show j.castSucc = k from Fin.ext (hp ▸ hj1), hp_val])
      rcases h with ⟨hd, h⟩ | ⟨hd, h⟩
      · have hc : (σ j.succ : ℕ) + 1 = i.1 := h
        exact ⟨by rw [hd, (collapseDown_eq_true_iff σ j).mpr (by omega)]; rfl,
          Or.inl (by rw [hv_min]; omega)⟩
      · have hc : (σ j.succ : ℕ) = i.1 + 1 := h
        exact ⟨by rw [hd, (collapseDown_eq_false_iff σ j).mpr (by omega)]; rfl,
          Or.inr (by rw [hv_min]; omega)⟩
  have hi : i = if decide ((collapseVal σ j : ℕ) < i.1) then (collapseVal σ j).succ
      else (collapseVal σ j).castSucc := by
    apply Fin.ext; split_ifs with hlt <;> simp only [decide_eq_true_eq] at hlt
    · rw [Fin.val_succ]; rcases hrel.2 with hm | hm <;> omega
    · rw [Fin.val_castSucc]; rcases hrel.2 with hm | hm <;> omega
  rw [← hrel.1, ← hi]; exact expandVal_collapse_eq π k hk

private lemma card_singleAbsFiber_one (m : ℕ) :
    (singleAbsFiber m 1).card = 2 * countSingleAbsViolation m := by
  rcases le_or_gt m 1 with hm | hm
  · rw [singleAbsFiber_eq_empty_of_lt (by omega), Finset.card_empty]
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;>
      simp only [countSingleAbsViolation_zero, countSingleAbsViolation_one, mul_zero]
  · obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
    classical
    rw [countSingleAbsViolation_def, show 2 * (singleAbsViolationPerms (r + 2)).card =
        ((Finset.univ : Finset Bool) ×ˢ singleAbsViolationPerms (r + 2)).card by
      simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool]]; symm
    refine Finset.card_nbij' (fun p : Bool × Equiv.Perm (Fin (r + 2)) ↦ expandOne p.1 p.2)
      collapseOne (fun p hp ↦ ?_) (fun π hπ ↦ ?_)
      (fun p hp ↦ collapseOne_expandOne p.1 (Finset.mem_product.mp hp).2)
      (fun _ hπ ↦ expandOne_collapseOne hπ)
    · have hcard := mem_singleAbsViolationPerms.mp (Finset.mem_product.mp hp).2
      dsimp only [expandOne]; simp only [hcard, ↓reduceDIte]
      exact mem_singleAbsFiber_iff.mpr ⟨(mem_singleAbs_of_expandVal_iff _ _ p.2).mpr
        (expandOne_fwd_aux p.1 (uniqueAbs_spec hcard)), _, mem_absViolations_expandVal_self _ _ _,
        by rw [collapsePerm_expandVal, hcard]⟩
    · have hcard := mem_singleAbsViolationPerms.mp (mem_singleAbsFiber_iff.mp hπ).1
      have hσcard := card_collapse_uniqueAbs hπ
      dsimp only [collapseOne]; simp only [hcard, ↓reduceDIte, hσcard]
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, mem_singleAbsViolationPerms.mpr hσcard⟩

/-! #### Fiber `card = 2`: `countSingleAbsViolation (m - 1)` -/

private noncomputable def expandTwo {r : ℕ} (τ : Equiv.Perm (Fin (r + 2))) :
    Equiv.Perm (Fin (r + 4)) :=
  if hτ : (absViolations τ).card = 1 then
    let j := uniqueAbs hτ; let v := collapseVal τ j; let d := collapseDown τ j
    expandVal v.succ.castSucc (!d) (expandVal (if d then v.castSucc else v.succ) d τ)
  else Equiv.refl _

private noncomputable def collapseTwo {r : ℕ} (π : Equiv.Perm (Fin (r + 4))) :
    Equiv.Perm (Fin (r + 2)) :=
  if hπ : (absViolations π).card = 1 then
    let k := uniqueAbs hπ; let σ := collapsePerm π k (uniqueAbs_mem hπ)
    if hk' : k.1 < r + 2 then
      let k2 : Fin (r + 2) := ⟨k.1, hk'⟩
      if hk2 : k2 ∈ absViolations σ then collapsePerm σ k2 hk2 else Equiv.refl _
    else Equiv.refl _
  else Equiv.refl _

private lemma expandTwo_fwd_aux {r : ℕ} {τ : Equiv.Perm (Fin (r + 2))} {j : Fin (r + 1)}
    (hjset : absViolations τ = {j}) :
    let v := collapseVal τ j; let d := collapseDown τ j
    let i1 : Fin (r + 2) := if d then v.castSucc else v.succ
    let i2 : Fin (r + 3) := v.succ.castSucc; let σ := expandVal i1 d τ
    absViolations σ = {j.castSucc, j.succ} ∧
      absViolations (expandVal i2 (!d) σ) = {σ.symm i2} ∧ σ.symm i2 = j.succ.castSucc := by
  have hpv := pair_values_of_abs (hjset ▸ Finset.mem_singleton_self j)
  set v := collapseVal τ j; set d := collapseDown τ j
  let i1 : Fin (r + 2) := if d then v.castSucc else v.succ
  let i2 : Fin (r + 3) := v.succ.castSucc; set σ := expandVal i1 d τ
  have hτ_p : τ.symm i1 = j.succ := (Equiv.symm_apply_eq τ).mpr <| by
    cases hd : d <;> simp only [i1, hd, Bool.false_eq_true, ↓reduceIte]
    exacts [(hpv.1 hd).2.symm, (hpv.2 hd).2.symm]
  have hσ_set : absViolations σ = {j.castSucc, j.succ} := by
    ext x; rw [mem_absViolations_expandVal, hτ_p, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨j', hj', h⟩ | ⟨hx1, _⟩ | ⟨hx1, hbad⟩)
      · exact Or.inr rfl
      · rcases Finset.mem_singleton.mp (hjset ▸ hj') with rfl
        rw [Fin.val_succ] at h; rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · exact Or.inl (Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ] at hx1 ⊢; omega))
      · rw [Fin.val_succ] at hx1; have := x.isLt
        have hj'_mem : (⟨j.1 + 1, by omega⟩ : Fin (r + 1)) ∈ absViolations τ := by
          rw [mem_absViolations_val,
            show (⟨j.1 + 1 + 1, by omega⟩ : Fin (r + 2)) = x from Fin.ext (by dsimp; omega),
            show (⟨j.1 + 1, by omega⟩ : Fin (r + 2)) = τ.symm i1 from
              Fin.ext (by rw [hτ_p, Fin.val_succ]), τ.apply_symm_apply]
          rcases hbad with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
        have := congrArg Fin.val (Finset.mem_singleton.mp (hjset ▸ hj'_mem)); dsimp at this; omega
    · rintro (rfl | rfl)
      · refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)); cases hd : d
        · exact Or.inl ⟨rfl, by dsimp only [i1]; rw [hd]; simp only [Bool.false_eq_true,
            ↓reduceIte, congrArg Fin.val (hpv.1 hd).1, Fin.val_castSucc, Fin.val_succ]⟩
        · exact Or.inr ⟨rfl, by dsimp only [i1]; rw [hd]; simp only [↓reduceIte,
            congrArg Fin.val (hpv.2 hd).1, Fin.val_succ, Fin.val_castSucc]⟩
      · exact Or.inl rfl
  have hσ_p : σ.symm i2 = j.succ.castSucc := (Equiv.symm_apply_eq σ).mpr <| by
    rw [show j.succ.castSucc = (τ.symm i1).castSucc from congrArg Fin.castSucc hτ_p.symm]
    dsimp only [σ]; rw [expandVal_apply_castSucc_self]
    cases hd : d <;> simp only [i1, i2, hd, Bool.false_eq_true, ↓reduceIte]; rfl
  have hσ_nb0 : (σ j.castSucc.castSucc : ℕ) = if d then v.1 + 2 else v.1 := by
    have h1 := congrArg Fin.val (expandVal_pair_pred i1 d τ
      (show j.castSucc.1 + 1 = (τ.symm i1).1 by rw [hτ_p]; rfl)).1
    change (σ j.castSucc.castSucc : ℕ) = _ at h1; rw [h1, val_succAbove_succ]
    cases hd : d <;> simp only [i1, hd, Bool.false_eq_true, ↓reduceIte, Fin.val_castSucc,
      Fin.val_succ] <;> [rw [congrArg Fin.val (hpv.1 hd).1, Fin.val_castSucc];
        rw [congrArg Fin.val (hpv.2 hd).1, Fin.val_succ]] <;> split_ifs <;> omega
  have hσ_nb2 : (σ j.succ.succ : ℕ) = if d then v.1 else v.1 + 2 := by
    dsimp only [σ]; rw [show j.succ.succ = (τ.symm i1).succ from congrArg Fin.succ hτ_p.symm,
      expandVal_apply_succ_self]
    cases hd : d <;> simp only [i1, hd, Bool.false_eq_true, ↓reduceIte, Fin.val_castSucc,
      Fin.val_succ]
  have hkill : absViolations (expandVal i2 (!d) σ) = {σ.symm i2} := by
    rw [singleAbsViolation_expandVal_iff]; rintro j' hj'
    rw [hσ_set, Finset.mem_insert, Finset.mem_singleton] at hj'; rcases hj' with rfl | rfl
    · refine Or.inl ⟨by rw [hσ_p]; rfl, ?_⟩
      rw [show (⟨j.castSucc.1, by omega⟩ : Fin (r + 3)) = j.castSucc.castSucc from rfl, hσ_nb0]
      cases d <;> first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
    · refine Or.inr ⟨by rw [hσ_p]; rfl, ?_⟩
      rw [show (⟨j.succ.1 + 1, by omega⟩ : Fin (r + 3)) = j.succ.succ from rfl, hσ_nb2]
      cases d <;> first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
  exact ⟨hσ_set, hkill, hσ_p⟩

private lemma collapseTwo_expandTwo {r : ℕ} {τ : Equiv.Perm (Fin (r + 2))}
    (hτ : τ ∈ singleAbsViolationPerms (r + 2)) : collapseTwo (expandTwo τ) = τ := by
  have hcard := mem_singleAbsViolationPerms.mp hτ; dsimp only [expandTwo]
  simp only [hcard, ↓reduceDIte]
  set j := uniqueAbs hcard; let v := collapseVal τ j; let d := collapseDown τ j
  let i1 : Fin (r + 2) := if d then v.castSucc else v.succ
  set σ := expandVal i1 d τ; set π := expandVal v.succ.castSucc (!d) σ
  obtain ⟨_, hkill, hσ_p⟩ := expandTwo_fwd_aux (uniqueAbs_spec hcard)
  have hπcard : (absViolations π).card = 1 := by rw [hkill, Finset.card_singleton]
  dsimp only [collapseTwo]; simp only [hπcard, ↓reduceDIte]
  have hk_eq := uniqueAbs_eq hπcard (mem_absViolations_expandVal_self v.succ.castSucc (!d) σ)
  have hk_lt : (uniqueAbs hπcard).1 < r + 2 := by
    rw [hk_eq, hσ_p, Fin.val_castSucc, Fin.val_succ]; omega
  have hperm_eq : collapsePerm π (uniqueAbs hπcard) (uniqueAbs_mem hπcard) = σ :=
    collapsePerm_expandVal_unique v.succ.castSucc (!d) σ _ hk_eq
  have hpv := pair_values_of_abs (uniqueAbs_mem hcard)
  have hτ_p : τ.symm i1 = ⟨(uniqueAbs hπcard).1, hk_lt⟩ := Fin.ext <| by
    have hsymm : τ.symm i1 = j.succ := (Equiv.symm_apply_eq τ).mpr <| by
      cases hd : d <;> simp only [i1, hd, Bool.false_eq_true, ↓reduceIte]
      exacts [(hpv.1 hd).2.symm, (hpv.2 hd).2.symm]
    dsimp only; rw [hsymm, Fin.val_succ, hk_eq, hσ_p, Fin.val_castSucc, Fin.val_succ]
  have hk2 : (⟨(uniqueAbs hπcard).1, hk_lt⟩ : Fin (r + 2)) ∈
      absViolations (collapsePerm π (uniqueAbs hπcard) (uniqueAbs_mem hπcard)) := by
    rw [hperm_eq, ← hτ_p]; exact mem_absViolations_expandVal_self i1 d τ
  simp only [hk_lt, hk2, ↓reduceDIte]
  rw [collapsePerm_congr hperm_eq hτ_p.symm (hk' := mem_absViolations_expandVal_self i1 d τ),
    collapsePerm_expandVal]

private lemma collapseTwo_bwd_aux {r : ℕ} {π : Equiv.Perm (Fin (r + 4))} {k : Fin (r + 3)}
    (hkset : absViolations π = {k}) (hcσ : (absViolations (collapsePerm π k
      (by rw [hkset]; exact Finset.mem_singleton_self k))).card = 2) :
    let hk : k ∈ absViolations π := by rw [hkset]; exact Finset.mem_singleton_self k
    let σ := collapsePerm π k hk
    ∃ hk' : k.1 < r + 2, ∃ hk2 : (⟨k.1, hk'⟩ : Fin (r + 2)) ∈ absViolations σ,
      let τ := collapsePerm σ ⟨k.1, hk'⟩ hk2
      ∃ j : Fin (r + 1), absViolations τ = {j} ∧ collapseDown τ j = !collapseDown π k ∧
        (if collapseDown τ j then (collapseVal τ j).castSucc else (collapseVal τ j).succ) =
          collapseVal σ ⟨k.1, hk'⟩ ∧ (collapseVal τ j).succ.castSucc = collapseVal π k ∧
        collapseDown σ ⟨k.1, hk'⟩ = collapseDown τ j := by
  have hk : k ∈ absViolations π := by rw [hkset]; exact Finset.mem_singleton_self k
  set σ := collapsePerm π k hk; set i := collapseVal π k; set down := collapseDown π k
  have hp : σ.symm i = k := collapsePerm_symm_collapseVal π k hk
  have hp_val : σ k = i := by rw [← hp]; exact σ.apply_symm_apply i
  have hall := (singleAbsViolation_expandVal_iff i down σ).mp
    (by rw [expandVal_collapse_eq π k hk, hp, hkset])
  have hsub : absViolations σ ⊆ (if h0 : 0 < k.1 then {⟨k.1 - 1, by have := k.isLt; omega⟩}
      else ∅) ∪ (if h1 : k.1 < r + 2 then {⟨k.1, h1⟩} else ∅) :=
    absViolations_collapsePerm_subset hkset
  have hk_pos : 0 < k.1 := by_contra fun h0 ↦ by
    have hle := Finset.card_le_card hsub; by_cases h1 : k.1 < r + 2 <;> simp only [h0, h1,
      ↓reduceDIte, Finset.empty_union, Finset.card_singleton, Finset.card_empty, hcσ] at hle <;>
      omega
  have hk_lt : k.1 < r + 2 := by_contra fun h1 ↦ by
    have hle := Finset.card_le_card hsub; simp only [hk_pos, h1, ↓reduceDIte, Finset.union_empty,
      Finset.card_singleton, hcσ] at hle; omega
  let k1 : Fin (r + 2) := ⟨k.1 - 1, by omega⟩; let k2 : Fin (r + 2) := ⟨k.1, hk_lt⟩
  have hσ_set : absViolations σ = {k1, k2} := Finset.eq_of_subset_of_card_le
    (fun j hj ↦ by have hm := hsub hj; simp only [hk_pos, hk_lt, ↓reduceDIte, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_insert] at hm ⊢; exact hm)
    (by rw [hcσ, Finset.card_pair fun h ↦ by
      have := congrArg Fin.val h; dsimp [k1, k2] at this; omega])
  have hk1 : k1 ∈ absViolations σ := hσ_set ▸ Finset.mem_insert_self k1 {k2}
  have hk2 : k2 ∈ absViolations σ :=
    hσ_set ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hcond1 := ((hall k1 hk1).resolve_right fun ⟨hb, _⟩ ↦ by
    rw [hp] at hb; dsimp [k1] at hb; omega).2
  have hcond2 := ((hall k2 hk2).resolve_left fun ⟨hb, _⟩ ↦ by
    rw [hp] at hb; dsimp [k2] at hb; omega).2
  set τ := collapsePerm σ k2 hk2; set i1 := collapseVal σ k2; set d1 := collapseDown σ k2
  have hσ_eq : expandVal i1 d1 τ = σ := expandVal_collapse_eq σ k2 hk2
  have hτ_p : τ.symm i1 = k2 := collapsePerm_symm_collapseVal σ k2 hk2
  have hτ_val : τ k2 = i1 := by rw [← hτ_p]; exact τ.apply_symm_apply i1
  let k1' : Fin (r + 1) := ⟨k.1 - 1, by omega⟩
  have hk1'_succ : k1'.succ = k2 := Fin.ext (by dsimp [k1', k2]; omega)
  have hpred : (σ ⟨k.1 - 1, by omega⟩ : ℕ) = (i1.succ.succAbove (τ k1'.castSucc) : ℕ) := by
    have hcast := congrArg Fin.val (expandVal_pair_pred i1 d1 τ
      (show k1'.castSucc.1 + 1 = (τ.symm i1).1 by rw [hτ_p]; dsimp [k1', k2]; omega)).1
    rwa [hσ_eq] at hcast
  have hτ_data : (down = true ∧ d1 = false ∧ i1.1 = i.1 ∧ (τ k1'.castSucc : ℕ) + 1 = i.1) ∨
      (down = false ∧ d1 = true ∧ i1.1 + 1 = i.1 ∧ (τ k1'.castSucc : ℕ) = i.1) := by
    have hcast : σ k2.castSucc = i := hp_val
    have hmin := collapseVal_eq_min hk2; rw [hcast] at hmin
    dsimp only [k1] at hcond1; dsimp only [k2] at hcond2; rw [val_succAbove_succ] at hpred
    rw [show (⟨k.1 + 1, by omega⟩ : Fin (r + 3)) = k2.succ from rfl] at hcond2
    cases hd : down <;> simp only [hd, Bool.false_eq_true, Bool.true_eq_false, false_and,
      true_and, false_or, or_false] at hcond1 hcond2
    · exact Or.inr ⟨rfl, (collapseDown_eq_true_iff σ k2).mpr (by rw [hcast]; omega), by omega,
        by split_ifs at hpred <;> omega⟩
    · exact Or.inl ⟨rfl, (collapseDown_eq_false_iff σ k2).mpr (by rw [hcast]; omega), by omega,
        by split_ifs at hpred <;> omega⟩
  have hk1'_mem : k1' ∈ absViolations τ := by
    rw [mem_absViolations_succ, hk1'_succ, hτ_val]
    rcases hτ_data with ⟨_, _, hi1, hτk⟩ | ⟨_, _, hi1, hτk⟩ <;> omega
  have hτ_set : absViolations τ = {k1'} := by
    ext j'; rw [Finset.mem_singleton]
    refine ⟨fun hj' ↦ by_contra fun hj'_ne ↦ ?_, fun h ↦ h ▸ hk1'_mem⟩
    have hσ_vals : ∀ x ∈ absViolations σ, x.1 = k.1 - 1 ∨ x.1 = k.1 := fun x hx ↦
      (Finset.mem_insert.mp (hσ_set ▸ hx)).elim (fun h ↦ Or.inl (congrArg Fin.val h))
        fun h ↦ Or.inr (congrArg Fin.val (Finset.mem_singleton.mp h))
    have hmem := mem_absViolations_expandVal i1 d1 τ
    have hτ_p_val : (τ.symm i1).1 = k.1 := by rw [hτ_p]
    rcases lt_or_gt_of_ne (show j'.1 ≠ k.1 - 1 from fun h ↦ hj'_ne (Fin.ext h)) with hlt | hgt
    · have := hσ_vals _ (hσ_eq ▸ (hmem ⟨j'.1, by omega⟩).mpr
        (Or.inr (Or.inl ⟨j', hj', Or.inl ⟨by dsimp; omega, rfl⟩⟩))); dsimp at this; omega
    · by_cases hjk : j'.1 = k.1
      · have hnot5 : ¬ ((d1 = true ∧ (τ j'.succ : ℕ) + 1 = i1.1) ∨
            (d1 = false ∧ (τ j'.succ : ℕ) = i1.1 + 1)) := fun hb ↦ by
          rcases hσ_vals _ (hσ_eq ▸ (hmem j'.succ).mpr
            (Or.inr (Or.inr (Or.inr ⟨by rw [Fin.val_succ]; omega, hb⟩)))) with h | h <;>
            (rw [Fin.val_succ] at h; omega)
        have hj'v := mem_absViolations_succ.mp hj'
        rw [show j'.castSucc = k2 from Fin.ext (by dsimp [k2]; omega), hτ_val] at hj'v
        have heq_x : τ j'.succ = τ k1'.castSucc := Fin.ext <| by_contra fun hne ↦ hnot5 <| by
          rcases hτ_data with ⟨_, hd1, hi1, hτk⟩ | ⟨_, hd1, hi1, hτk⟩
          exacts [Or.inr ⟨hd1, by omega⟩, Or.inl ⟨hd1, by omega⟩]
        have := congrArg Fin.val (τ.injective heq_x)
        simp only [k1', Fin.val_succ, Fin.val_castSucc] at this; omega
      · have := hσ_vals _ (hσ_eq ▸ (hmem ⟨j'.1 + 1, by omega⟩).mpr
          (Or.inr (Or.inl ⟨j', hj', Or.inr ⟨by dsimp; omega, by dsimp⟩⟩))); dsimp at this; omega
  have hmin := collapseVal_eq_min hk1'_mem; rw [hk1'_succ, hτ_val] at hmin
  have hdown_eq : collapseDown τ k1' = !down := by
    rcases hτ_data with ⟨hdown, _, hi1, hτk⟩ | ⟨hdown, _, hi1, hτk⟩
    · rw [hdown]; exact (collapseDown_eq_false_iff τ k1').mpr (by rw [hk1'_succ, hτ_val]; omega)
    · rw [hdown]; exact (collapseDown_eq_true_iff τ k1').mpr (by rw [hk1'_succ, hτ_val]; omega)
  have hmin_val : (collapseVal τ k1' : ℕ) + 1 = i.1 := by
    rcases hτ_data with ⟨_, _, hi1, hτk⟩ | ⟨_, _, hi1, hτk⟩ <;> omega
  refine ⟨hk_lt, hk2, k1', hτ_set, hdown_eq, ?_, Fin.ext hmin_val, ?_⟩
  · rcases hτ_data with ⟨hdown, _, hi1, _⟩ | ⟨hdown, _, hi1, _⟩ <;>
    · change (if collapseDown τ k1' then (collapseVal τ k1').castSucc
        else (collapseVal τ k1').succ) = i1
      rw [hdown_eq, hdown]; apply Fin.ext
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        Fin.val_castSucc, Fin.val_succ]; omega
  · rcases hτ_data with ⟨hdown, hd1, _⟩ | ⟨hdown, hd1, _⟩ <;>
      (change d1 = collapseDown τ k1'; rw [hdown_eq, hdown, hd1]; rfl)

private lemma expandTwo_collapseTwo {r : ℕ} {π : Equiv.Perm (Fin (r + 4))}
    (hπ : π ∈ singleAbsFiber (r + 3) 2) : expandTwo (collapseTwo π) = π := by
  have hcard := mem_singleAbsViolationPerms.mp (mem_singleAbsFiber_iff.mp hπ).1
  rcases collapseTwo_bwd_aux (uniqueAbs_spec hcard) (card_collapse_uniqueAbs hπ) with
    ⟨hk', hk2, j, hτ_set, hd_eq, hi1_eq, hi2_eq, hd1_eq⟩
  dsimp only [collapseTwo]; simp only [hcard, hk', hk2, ↓reduceDIte]
  set k := uniqueAbs hcard; have hk := uniqueAbs_mem hcard
  set τ := collapsePerm (collapsePerm π k hk) ⟨k.1, hk'⟩ hk2
  have hτcard : (absViolations τ).card = 1 := by rw [hτ_set, Finset.card_singleton]
  dsimp only [expandTwo]; simp only [hτcard, ↓reduceDIte]
  rw [uniqueAbs_eq hτcard (hτ_set ▸ Finset.mem_singleton_self j), hi1_eq, hi2_eq,
    ← hd1_eq, expandVal_collapse_eq (collapsePerm π k hk) ⟨k.1, hk'⟩ hk2, hd1_eq, hd_eq,
    Bool.not_not, expandVal_collapse_eq π k hk]

private lemma card_singleAbsFiber_two (m : ℕ) :
    (singleAbsFiber m 2).card = countSingleAbsViolation (m - 1) := by
  rcases le_or_gt m 2 with hm | hm
  · rw [singleAbsFiber_eq_empty_of_lt (by omega), Finset.card_empty]; symm
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    exacts [countSingleAbsViolation_zero, countSingleAbsViolation_zero,
      countSingleAbsViolation_one]
  · obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
    classical
    rw [countSingleAbsViolation_def]; symm
    refine Finset.card_nbij' expandTwo collapseTwo (fun τ hτ ↦ ?_) (fun π hπ ↦ ?_)
      (fun _ hτ ↦ collapseTwo_expandTwo hτ) (fun _ hπ ↦ expandTwo_collapseTwo hπ)
    · have hcard := mem_singleAbsViolationPerms.mp hτ; dsimp only [expandTwo]
      simp only [hcard, ↓reduceDIte]
      set j := uniqueAbs hcard; let v := collapseVal τ j; let d := collapseDown τ j
      obtain ⟨hσ_set, hkill, _⟩ := expandTwo_fwd_aux (uniqueAbs_spec hcard)
      refine mem_singleAbsFiber_iff.mpr
        ⟨(mem_singleAbs_of_expandVal_iff v.succ.castSucc (!d) _).mpr hkill,
          _, mem_absViolations_expandVal_self _ _ _, ?_⟩
      rw [collapsePerm_expandVal, hσ_set, Finset.card_pair fun h ↦ by
        have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega]
    · have hcard := mem_singleAbsViolationPerms.mp (mem_singleAbsFiber_iff.mp hπ).1
      rcases collapseTwo_bwd_aux (uniqueAbs_spec hcard) (card_collapse_uniqueAbs hπ) with
        ⟨hk', hk2, _, hτ_set, _⟩
      dsimp only [collapseTwo]; simp only [hcard, hk', hk2, ↓reduceDIte]
      exact mem_singleAbsViolationPerms.mpr (by rw [hτ_set, Finset.card_singleton])

/-- Lemma 2 (`main.tex:455`): recurrence `b(n) = 2(n - 1) b_{1,1}(n - 1) + 2 b(n - 1) + b(n - 2)`
for `n ≥ 2` via the 3-way collapse/expansion partition of `singleAbsViolationPerms n`. -/
theorem lemma2_abs_recurrence (n : ℕ) (hn : 2 ≤ n) :
    countSingleAbsViolation n =
      2 * (n - 1) * countAvoidAbsDiff 1 1 (n - 1) +
        2 * countSingleAbsViolation (n - 1) +
        countSingleAbsViolation (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, show m + 1 - 2 = m - 1 from by omega, countSingleAbsViolation_def,
    card_singleAbsViolationPerms_succ_split m, card_singleAbsFiber_zero (by omega),
    card_singleAbsFiber_one m, card_singleAbsFiber_two m]

/-! ### Negative-shift operator and Proposition 2 (Riordan's recurrence) -/

/-- The negative-shift operator `N f(k) = f(k - 1)` on `ℤ`-valued sequences (`main.tex:465`). -/
def negShift (f : ℕ → ℤ) (k : ℕ) : ℤ := f (k - 1)

theorem negShift_def (f : ℕ → ℤ) : negShift f = fun k ↦ f (k - 1) := by rfl

@[simp]
theorem negShift_apply (f : ℕ → ℤ) (k : ℕ) : negShift f k = f (k - 1) := by rfl

private lemma prop2_riordan_recurrence_ge_five (n : ℕ) (hn : 5 ≤ n) :
    (countAvoidAbsDiff 1 1 n : ℤ) =
      (n + 1 : ℤ) * countAvoidAbsDiff 1 1 (n - 1) -
        (n - 2 : ℤ) * countAvoidAbsDiff 1 1 (n - 2) -
        (n - 5 : ℤ) * countAvoidAbsDiff 1 1 (n - 3) +
        (n - 3 : ℤ) * countAvoidAbsDiff 1 1 (n - 4) := by
  let a : ℕ → ℤ := fun k ↦ (countAvoidAbsDiff 1 1 k : ℤ)
  let b : ℕ → ℤ := fun k ↦ (countSingleAbsViolation k : ℤ)
  let c : ℕ → ℤ := fun k ↦ (countLastPosAbsViolation k : ℤ)
  have hL1 : ∀ k, 2 ≤ k → a k - (k - 2 : ℤ) * negShift a k = negShift b k - negShift c k := by
    intro k hk; have h : a k = ((k - 2 : ℕ) : ℤ) * a (k - 1) + b (k - 1) - c (k - 1) := by
      dsimp only [a, b, c]; exact_mod_cast lemma1_abs_recurrence k hk
    rw [show ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 from by omega] at h
    simp only [negShift_apply]; linarith
  have hL2 : ∀ k, 2 ≤ k → b k - 2 * negShift b k - negShift (negShift b) k =
      2 * (k - 1 : ℤ) * negShift a k := by
    intro k hk; have h : b k = 2 * ((k - 1 : ℕ) : ℤ) * a (k - 1) + 2 * b (k - 1) + b (k - 2) := by
      dsimp only [a, b]; exact_mod_cast lemma2_abs_recurrence k hk
    rw [show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 from by omega] at h
    simp only [negShift_apply, Nat.sub_sub, Nat.reduceAdd]; linarith
  have hL3 : ∀ k, 2 ≤ k → c k - negShift c k = 2 * negShift a k := fun k hk ↦ by
    have h : c k = 2 * a (k - 1) + c (k - 1) := by
      dsimp only [a, c]; exact_mod_cast lemma3_abs_recurrence_pos k hk
    simp only [negShift_apply]; linarith
  let pa : ℕ → ℤ := fun k ↦ a k - (k - 2 : ℤ) * negShift a k
  let db : ℕ → ℤ := fun k ↦ b k - 2 * negShift b k - negShift (negShift b) k
  let dc : ℕ → ℤ := fun k ↦ c k - negShift c k
  have helim : (pa n - 3 * negShift pa n + negShift (negShift pa) n +
        negShift (negShift (negShift pa)) n) = (negShift db n - negShift (negShift db) n) -
        (negShift dc n - 2 * negShift (negShift dc) n - negShift (negShift (negShift dc)) n) := by
    have h1 := hL1 n (by omega); have h2 := hL1 (n - 1) (by omega)
    have h3 := hL1 (n - 2) (by omega); have h4 := hL1 (n - 3) (by omega)
    dsimp only [pa, db, dc]
    simp only [negShift_apply, Nat.sub_sub, Nat.reduceAdd] at h1 h2 h3 h4 ⊢
    linear_combination h1 - 3 * h2 + h3 + h4
  have hdb1 := hL2 (n - 1) (by omega); have hdb2 := hL2 (n - 2) (by omega)
  have hdc1 := hL3 (n - 1) (by omega); have hdc2 := hL3 (n - 2) (by omega)
  have hdc3 := hL3 (n - 3) (by omega); dsimp only [pa, db, dc] at helim
  simp only [negShift_apply, Nat.sub_sub, Nat.reduceAdd, Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_one,
    Nat.cast_ofNat] at helim hdb1 hdb2 hdc1 hdc2 hdc3
  rw [hdb1, hdb2, hdc1, hdc2, hdc3] at helim; dsimp only [a] at helim; linarith

/-- Proposition 2 (`main.tex:435, 463-475`): Riordan's linear recurrence for `b_{1,1}(n)` for all
`n ≥ 4`:
`b_{1,1}(n) = (n + 1) b_{1,1}(n - 1) - (n - 2) b_{1,1}(n - 2) - (n - 5) b_{1,1}(n - 3) +
  (n - 3) b_{1,1}(n - 4)`. -/
theorem prop2_riordan_recurrence (n : ℕ) (hn : 4 ≤ n) :
    (countAvoidAbsDiff 1 1 n : ℤ) =
      (n + 1 : ℤ) * countAvoidAbsDiff 1 1 (n - 1) -
        (n - 2 : ℤ) * countAvoidAbsDiff 1 1 (n - 2) -
        (n - 5 : ℤ) * countAvoidAbsDiff 1 1 (n - 3) +
        (n - 3 : ℤ) * countAvoidAbsDiff 1 1 (n - 4) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · have ha0 := countAvoidAbsDiff_zero 1 1; have ha1 := countAvoidAbsDiff_of_le 1 1 1 (le_refl 1)
    have hb0 := countSingleAbsViolation_zero; have hb1 := countSingleAbsViolation_one
    have hc1 := countLastPosAbsViolation_one; have h14 := lemma1_abs_recurrence 4 (by decide)
    have h12 := lemma1_abs_recurrence 2 (by decide)
    have h22 := lemma2_abs_recurrence 2 (by decide)
    have h32 := lemma3_abs_recurrence_pos 2 (by decide)
    have h13 := lemma1_abs_recurrence 3 (by decide)
    have h23 := lemma2_abs_recurrence 3 (by decide)
    have h33 := lemma3_abs_recurrence_pos 3 (by decide)
    norm_num [ha0, ha1, hb0, hb1, hc1] at *; omega
  · exact prop2_riordan_recurrence_ge_five n hgt

end Papers.arxiv_2211_02550
