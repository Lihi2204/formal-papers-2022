module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tooru Akagi, Kouta Okabe, Takuya Mieno,
   Yuto Nakashima, Shunsuke Inenaga, "Minimal Absent Words on Run-Length Encoded Strings",
   arXiv:2202.13591, https://arxiv.org/abs/2202.13591. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13591.RepM4List

/-!
# Section 5.4: Inner Row-Scan Loop of Algorithm 1 (`d4RowLoopCode`)

This module defines the inner row-scan loop `d4RowLoopCode` of **Algorithm 1**
(`alg_M4_enumerate`, `main.tex:967-985`) in Akagi–Okabe–Mieno–Nakashima–Inenaga
(`arXiv:2202.13591`) and proves its amortized Word-RAM time bound `d4RowLoopCode_exec`.

## Main definitions

- `d4RowLoopCode`: inner `while` loop walking the singly-linked candidate list `C_R` for one left
  vertex `v_L`.

## Main results

- `d4RowLoopCode_exec`: `d4RowLoopCode` updates `HoldsSList` to `rowKeep S w₀ vL C₀` and appends
  `encodeQuads (m4RowQuads S w₀ vL)` in amortized `O(|adj| + Δ|C_R| + |out|)` instructions.
-/

public section

namespace Papers.arxiv_2202_13591

open Cslib.WordRAM

private theorem list_sum_const4_row {α : Type*} (l : List α) (k : ℕ) :
    (l.map fun _ => k).sum = k * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.mul_succ]; omega

private def d4CurStepCode : Code .standard 20 := ram[
  ⟪d4CurPrefCode⟫;
  if d4MaxER < d4Tmp2 then [
    d4Cur ← #0
  ] else [
    ⟪d4SkipAdjCode⟫;
    ⟪d4LoadNextCode⟫;
    ⟪d4EdgeOrNonEdgeCode⟫
  ]
]

/-- Inner row-scan loop of Algorithm 1 (`alg_M4_enumerate`): walks the singly-linked list `C_R`,
breaks once `e_R > maxER(v_L)`, skips incident edges, deletes vertices with `maxEL < e_L`, and
outputs MAW quadruples for qualifying non-edges. -/
def d4RowLoopCode : Code .standard 20 := ram[
  while d4Zero < d4Cur do [
    ⟪d4CurStepCode⟫
  ]
]

private def rowRemOf (C₀ : List ℕ) (cur : ℕ) : List ℕ :=
  if cur = 0 then [] else C₀.filter (cur - 1 ≤ ·)

private def rowHeadOf : List ℕ → ℕ
  | [] => 0
  | j :: _ => j + 1

private theorem rowRemOf_init_cons {C₀ : List ℕ} {j₀ : ℕ} {rest₀ : List ℕ}
    (hCsort : C₀.Pairwise (· < ·)) (hC0 : C₀ = j₀ :: rest₀) :
    rowRemOf C₀ (j₀ + 1) = C₀ := by
  subst hC0
  rw [List.pairwise_cons] at hCsort
  simp only [rowRemOf, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  rw [List.filter_eq_self]
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu'
  · simp
  · exact decide_eq_true (by have := hCsort.1 u hu'; omega)

private theorem rowRemOf_step {C₀ : List ℕ} {j : ℕ} {rest : List ℕ}
    (hCr_s : (j :: rest).Pairwise (· < ·)) (hrem_eq : rowRemOf C₀ (j + 1) = j :: rest) :
    rowRemOf C₀ (rowHeadOf rest) = rest := by
  cases hrest : rest with
  | nil => simp [rowHeadOf, rowRemOf]
  | cons j' rest' =>
    have hCr_s' : (j :: j' :: rest').Pairwise (· < ·) := by rwa [hrest] at hCr_s
    rw [List.pairwise_cons] at hCr_s'
    have hjlt' : j < j' := hCr_s'.1 j' List.mem_cons_self
    have h1 : (j :: j' :: rest').filter (j' ≤ ·) = j' :: rest' := by
      have hr_s := List.pairwise_cons.mp hCr_s'.2
      simp only [List.filter_cons, decide_eq_false (by omega : ¬(j' ≤ j)),
        Bool.false_eq_true, ↓reduceIte, decide_eq_true le_rfl]
      congr 1; rw [List.filter_eq_self]
      intro u hu; exact decide_eq_true (by have := hr_s.1 u hu; omega)
    have h2 : (C₀.filter (j ≤ ·)).filter (j' ≤ ·) = C₀.filter (j' ≤ ·) := by
      rw [List.filter_filter]
      refine List.filter_congr fun u _ => ?_
      by_cases hu : j' ≤ u <;> simp [hu]; omega
    have hrem_j : C₀.filter (j ≤ ·) = j :: j' :: rest' := by
      rw [hrest] at hrem_eq; simpa [rowRemOf] using hrem_eq
    have hsub_C : C₀.filter (j' ≤ ·) = j' :: rest' := by rw [← h2, hrem_j, h1]
    simpa [rowHeadOf, rowRemOf] using hsub_C

private structure RowLoopState {σ : ℕ} (S w₀ : List (Fin σ)) (vL : Fin σ × ℕ) (C₀ : List ℕ)
    (rBase adjBase scrBase outCur : ℕ) (x y : Data 20)
    (C_kept C_rem : List ℕ) (idx : ℕ) (emitted : List MawQuad) : Prop where
  hCk_s : C_kept.Pairwise (· < ·)
  hCr_s : C_rem.Pairwise (· < ·)
  hlt_kr : ∀ u ∈ C_kept, ∀ v ∈ C_rem, u < v
  hCk_lt : ∀ u ∈ C_kept, u < (m4VRReal S w₀).length
  hCr_lt : ∀ v ∈ C_rem, v < (m4VRReal S w₀).length
  hkeep_eq : C_kept ++ rowKeep S w₀ vL C_rem = rowKeep S w₀ vL C₀
  hemit_eq : emitted ++ rowEmit S w₀ vL C_rem = m4RowQuads S w₀ vL
  hidx_le : idx ≤ (m4RowAdj S w₀ vL).length
  hadj_lt : ∀ j ∈ C_rem, ∀ t, t < idx → ∀ (ht' : t < (m4RowAdj S w₀ vL).length),
    (m4RowAdj S w₀ vL)[t]'ht' < j
  hcur0 : y.regs d4Cur = 0 → rowKeep S w₀ vL C_rem = C_rem ∧ rowEmit S w₀ vL C_rem = []
  hcur_pos : 0 < y.regs d4Cur → ∃ j rest, C_rem = j :: rest ∧ y.regs d4Cur = j + 1 ∧
    rowRemOf C₀ (y.regs d4Cur) = j :: rest
  hprev_le : y.regs d4Prev ≤ (m4VRReal S w₀).length
  hprev_lt : ∀ v ∈ C_rem, y.regs d4Prev ≤ v
  hseg : HoldsSListSeg scrBase 0 C_kept (y.regs d4Prev) y.mem
  hsuf : HoldsSList scrBase (y.regs d4Prev) C_rem y.mem
  hyptr : y.regs d4Ptr = adjBase + idx
  hyout : y.regs regOut = outCur + 4 * emitted.length
  hy0 : y.regs d4Zero = 0
  hy1 : y.regs d4One = 1
  hywr : y.regs d4WRem = x.regs d4WRem
  hyrw : y.regs d4Rw = rleSize w₀ + 1
  hylr : y.regs d4LRem = x.regs d4LRem
  hyrb : y.regs d4RBase = rBase
  hya : y.regs d4A = vL.1.val
  hyel : y.regs d4EL = vL.2
  hymer : y.regs d4MaxER = m4MaxER S (w₀.map some) (some vL.1, vL.2)
  hyend : y.regs d4AdjEnd = adjBase + (m4RowAdj S w₀ vL).length
  hyscr : y.regs regScr = scrBase
  hyhdr : y.regs regOutHdr = x.regs regOutHdr
  hyhold : Block.HoldsList outCur (encodeQuads emitted) y.mem
  hymem : ∀ addr, (addr < scrBase ∨ scrBase + (m4VRReal S w₀).length + 1 ≤ addr) →
    (addr < outCur ∨ outCur + 4 * emitted.length ≤ addr) → y.mem addr = x.mem addr

private def RowLoopInv {σ : ℕ} (S w₀ : List (Fin σ)) (vL : Fin σ × ℕ) (C₀ : List ℕ)
    (rBase adjBase scrBase outCur : ℕ) (x y : Data 20) : Prop :=
  ∃ C_kept C_rem idx emitted,
    RowLoopState S w₀ vL C₀ rBase adjBase scrBase outCur x y C_kept C_rem idx emitted

private noncomputable def rowLoopPhi {σ : ℕ} (S w₀ : List (Fin σ)) (vL : Fin σ × ℕ) (C₀ : List ℕ)
    (adjBase : ℕ) (y : Data 20) : ℕ :=
  (if 0 < y.regs d4Cur then 10 else 0) +
  28 * (adjBase + (m4RowAdj S w₀ vL).length - y.regs d4Ptr) +
  36 * ((rowRemOf C₀ (y.regs d4Cur)).length -
    (rowKeep S w₀ vL (rowRemOf C₀ (y.regs d4Cur))).length) +
  46 * (rowEmit S w₀ vL (rowRemOf C₀ (y.regs d4Cur))).length

private theorem rowHead_conds {σ : ℕ} (S w₀ : List (Fin σ)) (vL : Fin σ × ℕ) (C₀ : List ℕ)
    {rest : List ℕ} (hrem_rest : rowRemOf C₀ (rowHeadOf rest) = rest) :
    (rowHeadOf rest = 0 → rowKeep S w₀ vL rest = rest ∧ rowEmit S w₀ vL rest = []) ∧
    (0 < rowHeadOf rest → ∃ j' r', rest = j' :: r' ∧ rowHeadOf rest = j' + 1 ∧
      rowRemOf C₀ (rowHeadOf rest) = j' :: r') := by
  cases hrest : rest with
  | nil => simp [rowHeadOf, rowKeep_nil, rowEmit_nil]
  | cons j' r' =>
    refine ⟨fun h => by simp [rowHeadOf] at h, fun _ => ⟨j', r', rfl, rfl, by
      simpa [hrest] using hrem_rest⟩⟩

private theorem rowLoopPhi_step_le {σ : ℕ} {S w₀ : List (Fin σ)} {vL : Fin σ × ℕ} {C₀ : List ℕ}
    {adjBase idx idx' j T dk de : ℕ} {rest : List ℕ} {y z : Data 20}
    (hycur : y.regs d4Cur = j + 1) (hz_cur : z.regs d4Cur = rowHeadOf rest)
    (hyptr : y.regs d4Ptr = adjBase + idx) (hzptr : z.regs d4Ptr = adjBase + idx')
    (hrem_eq : rowRemOf C₀ (y.regs d4Cur) = j :: rest)
    (hrem_rest : rowRemOf C₀ (rowHeadOf rest) = rest)
    (hkeep : (rowKeep S w₀ vL (j :: rest)).length = (rowKeep S w₀ vL rest).length + dk)
    (hemit : (rowEmit S w₀ vL (j :: rest)).length = (rowEmit S w₀ vL rest).length + de)
    (hidx_le : idx ≤ idx') (hidx'_le : idx' ≤ (m4RowAdj S w₀ vL).length) (hdk : dk ≤ 1)
    (hT : T + 2 ≤ 28 * (idx' - idx) + 36 * (1 - dk) + 46 * de) :
    T + 2 + rowLoopPhi S w₀ vL C₀ adjBase z ≤ rowLoopPhi S w₀ vL C₀ adjBase y := by
  have hcur_gt : 0 < y.regs d4Cur := by omega
  have hif : (if 0 < rowHeadOf rest then 10 else 0) ≤ 10 := by split_ifs <;> omega
  have hdel_le := rowKeep_length_le S w₀ vL rest
  simp only [rowLoopPhi, hz_cur, hzptr, hyptr, hrem_eq, hrem_rest, hkeep, hemit,
    List.length_cons, hcur_gt, ↓reduceIte]
  omega

private theorem d4RowLoop_step_earlyExit {σ w : ℕ} {S w₀ : List (Fin σ)} {vL : Fin σ × ℕ}
    {C₀ C_k rest : List ℕ} {rBase adjBase scrBase outCur idx j : ℕ}
    {em : List MawQuad} {x y s₁ : Data 20}
    (hst : RowLoopState S w₀ vL C₀ rBase adjBase scrBase outCur x y C_k (j :: rest) idx em)
    (hjlt : j < (m4VRReal S w₀).length)
    (hycur : y.regs d4Cur = j + 1) (hrem_eq : rowRemOf C₀ (y.regs d4Cur) = j :: rest)
    (hs1_exec : ExecWithin w d4CurPrefCode y s₁ 5)
    (hs1_mem : s₁.mem = y.mem)
    (hs1_t2 : s₁.regs d4Tmp2 = ((m4VRReal S w₀)[j]'hjlt).1)
    (hs1_0 : s₁.regs d4Zero = 0) (hs1_1 : s₁.regs d4One = 1)
    (hs1_wr : s₁.regs d4WRem = x.regs d4WRem) (hs1_rw : s₁.regs d4Rw = rleSize w₀ + 1)
    (hs1_lr : s₁.regs d4LRem = x.regs d4LRem) (hs1_rb : s₁.regs d4RBase = rBase)
    (hs1_a : s₁.regs d4A = vL.1.val) (hs1_el : s₁.regs d4EL = vL.2)
    (hs1_mer : s₁.regs d4MaxER = m4MaxER S (w₀.map some) (some vL.1, vL.2))
    (hs1_ptr : s₁.regs d4Ptr = adjBase + idx)
    (hs1_end : s₁.regs d4AdjEnd = adjBase + (m4RowAdj S w₀ vL).length)
    (hs1_prev : s₁.regs d4Prev = y.regs d4Prev)
    (hs1_out : s₁.regs regOut = outCur + 4 * em.length)
    (hs1_scr : s₁.regs regScr = scrBase) (hs1_hdr : s₁.regs regOutHdr = x.regs regOutHdr)
    (hgt : m4MaxER S (w₀.map some) (some vL.1, vL.2) < ((m4VRReal S w₀)[j]'hjlt).1)
    (hfit0 : Fits w 0) :
    ∃ z T, ExecWithin w d4CurStepCode y z T ∧
      RowLoopInv S w₀ vL C₀ rBase adjBase scrBase outCur x z ∧
      T + 2 + rowLoopPhi S w₀ vL C₀ adjBase z ≤ rowLoopPhi S w₀ vL C₀ adjBase y := by
  have hR_sort : ((m4VRReal S w₀).map Prod.fst).Pairwise (· ≤ ·) := m4VRReal_sorted_exp S w₀
  have hgt_all : ∀ u ∈ j :: rest, ∀ (hu : u < (m4VRReal S w₀).length),
      m4MaxER S (w₀.map some) (some vL.1, vL.2) < ((m4VRReal S w₀)[u]'hu).1 := by
    intro u hu hu_lt
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact hgt
    · have hju : j < u := (List.pairwise_cons.mp hst.hCr_s).1 u hu'
      have hle := (List.pairwise_iff_getElem.mp hR_sort) j u (by simpa using hjlt)
        (by simpa using hu_lt) hju
      simp only [List.getElem_map] at hle; omega
  have hrk_id := rowKeep_eq_self_of_gt_maxER S w₀ vL hst.hCr_lt hgt_all
  have hre_nil := rowEmit_eq_nil_of_gt_maxER S w₀ vL hst.hCr_lt hgt_all
  obtain ⟨z, hz_set, hz_mem, hz_cur, hz_prev, hz_ptr, hz_out, hz_0, hz_1, hz_wr, hz_rw, hz_lr,
      hz_rb, hz_a, hz_el, hz_mer, hz_end, hz_scr, hz_hdr⟩ := d4SetCurZero_exec (x := s₁) hfit0
  have hcond : (Cond.lt d4MaxER d4Tmp2).Holds s₁ := by
    simp only [Cond.holds_lt, hs1_mer, hs1_t2]; exact hgt
  have hstep : ExecWithin w d4CurStepCode y z 7 := by
    unfold d4CurStepCode
    exact (hs1_exec.seq (ExecWithin.branch_pos hcond hz_set)).mono (by omega)
  refine ⟨z, 7, hstep, ⟨C_k, j :: rest, idx, em,
    { hst with
      hcur0 := fun _ => ⟨hrk_id, hre_nil⟩
      hcur_pos := fun h => by omega
      hprev_le := by rw [hz_prev, hs1_prev]; exact hst.hprev_le
      hprev_lt := by rw [hz_prev, hs1_prev]; exact hst.hprev_lt
      hseg := by rw [hz_prev, hs1_prev, hz_mem, hs1_mem]; exact hst.hseg
      hsuf := by rw [hz_prev, hs1_prev, hz_mem, hs1_mem]; exact hst.hsuf
      hyptr := by rw [hz_ptr, hs1_ptr]
      hyout := by rw [hz_out, hs1_out]
      hy0 := by rw [hz_0, hs1_0]
      hy1 := by rw [hz_1, hs1_1]
      hywr := by rw [hz_wr, hs1_wr]
      hyrw := by rw [hz_rw, hs1_rw]
      hylr := by rw [hz_lr, hs1_lr]
      hyrb := by rw [hz_rb, hs1_rb]
      hya := by rw [hz_a, hs1_a]
      hyel := by rw [hz_el, hs1_el]
      hymer := by rw [hz_mer, hs1_mer]
      hyend := by rw [hz_end, hs1_end]
      hyscr := by rw [hz_scr, hs1_scr]
      hyhdr := by rw [hz_hdr, hs1_hdr]
      hyhold := by rw [hz_mem, hs1_mem]; exact hst.hyhold
      hymem := fun addr h1' h2' => by rw [hz_mem, hs1_mem]; exact hst.hymem addr h1' h2' }⟩, ?_⟩
  have hcur_gt : 0 < y.regs d4Cur := by omega
  have hrem0 : rowRemOf C₀ 0 = [] := by simp [rowRemOf]
  simp only [rowLoopPhi, hz_cur, hz_ptr, hs1_ptr, hst.hyptr, hrem_eq, hrem0, hrk_id, hre_nil,
    hcur_gt, lt_self_iff_false, ↓reduceIte, rowKeep_nil, rowEmit_nil, List.length_nil]
  omega

private theorem d4RowLoop_step_edge {σ w : ℕ} {S w₀ : List (Fin σ)} {vL : Fin σ × ℕ}
    {C₀ C_k rest : List ℕ} {rBase adjBase scrBase outCur idx idx1 j : ℕ}
    {em : List MawQuad} {x y s₃ : Data 20}
    (hst : RowLoopState S w₀ vL C₀ rBase adjBase scrBase outCur x y C_k (j :: rest) idx em)
    (hjlt : j < (m4VRReal S w₀).length) (hycur : y.regs d4Cur = j + 1)
    (hrem_eq : rowRemOf C₀ (y.regs d4Cur) = j :: rest)
    (hidx_le1 : idx ≤ idx1) (hidx1_eq : idx1 = ((m4RowAdj S w₀ vL).filter (· < j)).length)
    (hedge : j ∈ m4RowAdj S w₀ vL)
    (hs3_m : s₃.mem = y.mem) (hs3_1 : s₃.regs d4One = 1) (hs3_0 : s₃.regs d4Zero = 0)
    (hs3_ptr : s₃.regs d4Ptr = adjBase + idx1)
    (hs3_end : s₃.regs d4AdjEnd = adjBase + (m4RowAdj S w₀ vL).length)
    (hs3_j : s₃.regs d4J = j) (hs3_cur : s₃.regs d4Cur = j + 1)
    (hs3_next : s₃.regs d4Next = rowHeadOf rest)
    (hs3_out : s₃.regs regOut = outCur + 4 * em.length)
    (hs3_wr : s₃.regs d4WRem = x.regs d4WRem) (hs3_rw : s₃.regs d4Rw = rleSize w₀ + 1)
    (hs3_lr : s₃.regs d4LRem = x.regs d4LRem) (hs3_rb : s₃.regs d4RBase = rBase)
    (hs3_a : s₃.regs d4A = vL.1.val) (hs3_el : s₃.regs d4EL = vL.2)
    (hs3_mer : s₃.regs d4MaxER = m4MaxER S (w₀.map some) (some vL.1, vL.2))
    (hs3_scr : s₃.regs regScr = scrBase) (hs3_hdr : s₃.regs regOutHdr = x.regs regOutHdr)
    (hadj_y : Block.HoldsList adjBase (m4RowAdj S w₀ vL) y.mem)
    (hfitA : Fits w (adjBase + (m4RowAdj S w₀ vL).length))
    (hlift : ∀ {z : Data 20} {T_e : ℕ}, ExecWithin w d4EdgeOrNonEdgeCode s₃ z T_e →
      ExecWithin w d4CurStepCode y z (5 + ((6 * (idx1 - idx) + 10 + (2 + T_e)) + 2))) :
    ∃ z T, ExecWithin w d4CurStepCode y z T ∧
      RowLoopInv S w₀ vL C₀ rBase adjBase scrBase outCur x z ∧
      T + 2 + rowLoopPhi S w₀ vL C₀ adjBase z ≤ rowLoopPhi S w₀ vL C₀ adjBase y := by
  have hadj_sort : (m4RowAdj S w₀ vL).Pairwise (· < ·) := (m4RowAdj_spec S w₀ vL).1
  have hpref_j := sorted_lt_prefix hadj_sort j
  obtain ⟨hlt_idx, hget_idx, hstep_idx⟩ := hpref_j.2.2.2.2.1 hedge
  have hlt_idx1 : idx1 < (m4RowAdj S w₀ vL).length := by rwa [hidx1_eq]
  have hget_idx1 : (m4RowAdj S w₀ vL)[idx1]'hlt_idx1 = j := by simpa [hidx1_eq] using hget_idx
  have hmem_adj : s₃.mem (adjBase + idx1) = j := by
    rw [hs3_m]; have := hadj_y.get idx1 hlt_idx1; rwa [hget_idx1] at this
  have hrk_step := rowKeep_cons_mem_adj S w₀ vL hjlt rest hedge
  have hre_step := rowEmit_cons_mem_adj S w₀ vL hjlt rest hedge
  have hrem_rest := rowRemOf_step hst.hCr_s (by rwa [hycur] at hrem_eq)
  have hnext_c := rowHead_conds S w₀ vL C₀ hrem_rest
  have hCr_cons := List.pairwise_cons.mp hst.hCr_s
  have hsuf_cons := (holdsSList_cons_iff _ _ _ _ _).mp hst.hsuf
  obtain ⟨z, hz_post, hz_mem, hz_ptr, hz_prev, hz_cur, hz_out, hz0, hz1, hzwr, hzrw, hzlr,
      hzrb, hza, hzel, hzmer, hzend, hzscr, hzhdr⟩ :=
    d4EdgeOrNonEdgeCode_edge_exec hs3_1 hs3_ptr hs3_end hs3_j hs3_cur hs3_next hlt_idx1
      hmem_adj hfitA
  rw [hs3_m] at hz_mem; rw [hs3_out] at hz_out; rw [hs3_0] at hz0; rw [hs3_wr] at hzwr
  rw [hs3_rw] at hzrw; rw [hs3_lr] at hzlr; rw [hs3_rb] at hzrb; rw [hs3_a] at hza
  rw [hs3_el] at hzel; rw [hs3_mer] at hzmer; rw [hs3_scr] at hzscr; rw [hs3_hdr] at hzhdr
  refine ⟨z, _, hlift hz_post, ⟨C_k ++ [j], rest, idx1 + 1, em,
    { hCk_s := by
        rw [List.pairwise_append]
        exact ⟨hst.hCk_s, List.pairwise_singleton _ _, fun u hu _ hv => by
          rw [List.mem_singleton.mp hv]; exact hst.hlt_kr u hu j List.mem_cons_self⟩
      hCr_s := hCr_cons.2
      hlt_kr := fun u hu v hv => by
        rcases List.mem_append.mp hu with hu' | hu'
        · exact hst.hlt_kr u hu' v (List.mem_cons_of_mem _ hv)
        · rw [List.mem_singleton.mp hu']; exact hCr_cons.1 v hv
      hCk_lt := fun u hu => by
        rcases List.mem_append.mp hu with hu' | hu'
        · exact hst.hCk_lt u hu'
        · rw [List.mem_singleton.mp hu']; exact hjlt
      hCr_lt := fun v hv => hst.hCr_lt v (List.mem_cons_of_mem _ hv)
      hkeep_eq := by rw [List.append_assoc, List.singleton_append, ← hrk_step]; exact hst.hkeep_eq
      hemit_eq := by rw [← hre_step]; exact hst.hemit_eq
      hidx_le := by omega
      hadj_lt := fun u hu t ht _ => by
        have hju : j < u := hCr_cons.1 u hu
        have ht_lt : t < ((m4RowAdj S w₀ vL).filter (· < j + 1)).length := by omega
        have := (sorted_lt_prefix hadj_sort (j + 1)).2.2.1 t ht_lt; omega
      hcur0 := by rw [hz_cur]; exact hnext_c.1
      hcur_pos := by rw [hz_cur]; exact hnext_c.2
      hprev_le := by rw [hz_prev]; omega
      hprev_lt := fun v hv => by rw [hz_prev]; have := hCr_cons.1 v hv; omega
      hseg := by rw [hz_prev, hz_mem]; exact holdsSListSeg_append_one hst.hseg hsuf_cons.1
      hsuf := by rw [hz_prev, hz_mem]; exact hsuf_cons.2
      hyptr := hz_ptr, hyout := hz_out, hy0 := hz0, hy1 := hz1, hywr := hzwr, hyrw := hzrw,
      hylr := hzlr, hyrb := hzrb, hya := hza, hyel := hzel, hymer := hzmer, hyend := hzend,
      hyscr := hzscr, hyhdr := hzhdr
      hyhold := by rw [hz_mem]; exact hst.hyhold
      hymem := fun addr h1' h2' => by rw [hz_mem]; exact hst.hymem addr h1' h2' }⟩, ?_⟩
  exact rowLoopPhi_step_le (dk := 1) (de := 0) hycur hz_cur hst.hyptr hz_ptr hrem_eq hrem_rest
    (by simp [hrk_step]) (by simp [hre_step]) (by omega) (by omega) le_rfl (by omega)

private theorem d4RowLoop_step_del {σ w : ℕ} {S w₀ : List (Fin σ)} {vL : Fin σ × ℕ}
    {C₀ C_k rest : List ℕ} {rBase adjBase scrBase outCur idx idx1 j : ℕ}
    {em : List MawQuad} {x y s₃ : Data 20}
    (hst : RowLoopState S w₀ vL C₀ rBase adjBase scrBase outCur x y C_k (j :: rest) idx em)
    (hjlt : j < (m4VRReal S w₀).length) (hycur : y.regs d4Cur = j + 1)
    (hrem_eq : rowRemOf C₀ (y.regs d4Cur) = j :: rest)
    (hidx_le1 : idx ≤ idx1) (hidx1_eq : idx1 = ((m4RowAdj S w₀ vL).filter (· < j)).length)
    (hle_eR : ((m4VRReal S w₀)[j]'hjlt).1 ≤ m4MaxER S (w₀.map some) (some vL.1, vL.2))
    (hedge : j ∉ m4RowAdj S w₀ vL)
    (hdel : m4MaxEL S (w₀.map some)
      (((m4VRReal S w₀)[j]'hjlt).1, some ((m4VRReal S w₀)[j]'hjlt).2) < vL.2)
    (hs3_m : s₃.mem = y.mem) (hs3_1 : s₃.regs d4One = 1) (hs3_0 : s₃.regs d4Zero = 0)
    (hs3_ptr : s₃.regs d4Ptr = adjBase + idx1)
    (hs3_end : s₃.regs d4AdjEnd = adjBase + (m4RowAdj S w₀ vL).length)
    (hs3_j : s₃.regs d4J = j) (hs3_cur : s₃.regs d4Cur = j + 1)
    (hs3_prev : s₃.regs d4Prev = y.regs d4Prev) (hs3_next : s₃.regs d4Next = rowHeadOf rest)
    (hs3_out : s₃.regs regOut = outCur + 4 * em.length)
    (hs3_wr : s₃.regs d4WRem = x.regs d4WRem) (hs3_rw : s₃.regs d4Rw = rleSize w₀ + 1)
    (hs3_lr : s₃.regs d4LRem = x.regs d4LRem) (hs3_rb : s₃.regs d4RBase = rBase)
    (hs3_a : s₃.regs d4A = vL.1.val) (hs3_el : s₃.regs d4EL = vL.2)
    (hs3_mer : s₃.regs d4MaxER = m4MaxER S (w₀.map some) (some vL.1, vL.2))
    (hs3_scr : s₃.regs regScr = scrBase) (hs3_hdr : s₃.regs regOutHdr = x.regs regOutHdr)
    (hne_mem : idx1 < (m4RowAdj S w₀ vL).length → s₃.mem (adjBase + idx1) ≠ j)
    (hmem_mEL : y.mem (rBase + 3 * j + 1) =
      m4MaxEL S (w₀.map some) (((m4VRReal S w₀)[j]'hjlt).1, some ((m4VRReal S w₀)[j]'hjlt).2))
    (hmem_pos : y.mem (rBase + 3 * j + 2) =
      m4RightRunPos S w₀ ((m4VRReal S w₀)[j]'hjlt).1 ((m4VRReal S w₀)[j]'hjlt).2)
    (hdisjScr_out : scrBase + (m4VRReal S w₀).length + 1 ≤ outCur)
    (hfitR2 : Fits w (rBase + 3 * j + 2)) (hfitScr : Fits w (scrBase + y.regs d4Prev))
    (hlift : ∀ {z : Data 20} {T_e : ℕ}, ExecWithin w d4EdgeOrNonEdgeCode s₃ z T_e →
      ExecWithin w d4CurStepCode y z (5 + ((6 * (idx1 - idx) + 10 + (2 + T_e)) + 2))) :
    ∃ z T, ExecWithin w d4CurStepCode y z T ∧
      RowLoopInv S w₀ vL C₀ rBase adjBase scrBase outCur x z ∧
      T + 2 + rowLoopPhi S w₀ vL C₀ adjBase z ≤ rowLoopPhi S w₀ vL C₀ adjBase y := by
  have hadj_sort : (m4RowAdj S w₀ vL).Pairwise (· < ·) := (m4RowAdj_spec S w₀ vL).1
  have hpref_j := sorted_lt_prefix hadj_sort j
  have hidx1_le : idx1 ≤ (m4RowAdj S w₀ vL).length := by rw [hidx1_eq]; exact hpref_j.2.1
  have hrk_step := rowKeep_cons_del S w₀ vL hjlt rest hle_eR hedge hdel
  have hre_step := rowEmit_cons_del S w₀ vL hjlt rest hdel
  have hrem_rest := rowRemOf_step hst.hCr_s (by rwa [hycur] at hrem_eq)
  have hnext_c := rowHead_conds S w₀ vL C₀ hrem_rest
  have hCr_cons := List.pairwise_cons.mp hst.hCr_s
  have hsuf_cons := (holdsSList_cons_iff _ _ _ _ _).mp hst.hsuf
  obtain ⟨z, hz_post, hz_out, hz_prev, hz_cur, hz_ptr, hz0, hz1, hzwr, hzrw, hzlr, hzrb,
      hza, hzel, hzmer, hzend, hzscr, hzhdr, hz_mem⟩ :=
    d4EdgeOrNonEdgeCode_nonEdge_exec (T_ne := 9) (P := fun z =>
      z.regs regOut = outCur + 4 * em.length ∧ z.regs d4Prev = y.regs d4Prev ∧
      z.regs d4Cur = rowHeadOf rest ∧ z.regs d4Ptr = adjBase + idx1 ∧ z.regs d4Zero = 0 ∧
      z.regs d4One = 1 ∧ z.regs d4WRem = x.regs d4WRem ∧ z.regs d4Rw = rleSize w₀ + 1 ∧
      z.regs d4LRem = x.regs d4LRem ∧ z.regs d4RBase = rBase ∧ z.regs d4A = vL.1.val ∧
      z.regs d4EL = vL.2 ∧ z.regs d4MaxER = m4MaxER S (w₀.map some) (some vL.1, vL.2) ∧
      z.regs d4AdjEnd = adjBase + (m4RowAdj S w₀ vL).length ∧ z.regs regScr = scrBase ∧
      z.regs regOutHdr = x.regs regOutHdr ∧
      z.mem = Function.update y.mem (scrBase + y.regs d4Prev) (rowHeadOf rest))
      hs3_ptr hs3_end hs3_j hne_mem fun s' hsm h1' hrb' hscr' hout' hj' ha' hel' hrw' hprev'
        hcur' hnext' hptr' h0' hwr' hlr' hmer' hend' hhdr' => by
        rw [hs3_m] at hsm; rw [hs3_1] at h1'; rw [hs3_rb] at hrb'; rw [hs3_scr] at hscr'
        rw [hs3_out] at hout'; rw [hs3_a] at ha'; rw [hs3_el] at hel'; rw [hs3_rw] at hrw'
        rw [hs3_prev] at hprev'; rw [hs3_cur] at hcur'; rw [hs3_next] at hnext'
        rw [hs3_0] at h0'; rw [hs3_wr] at hwr'; rw [hs3_lr] at hlr'; rw [hs3_mer] at hmer'
        rw [hs3_hdr] at hhdr'
        obtain ⟨z, hze, h1'', h2'', h3'', h4'', h5'', h6'', h7'', h8'', h9'', h10'', h11'', h12'',
          h13'', h14'', h15'', h16'', h17''⟩ :=
          (d4NonEdgeCode_exec (pos := m4RightRunPos S w₀ ((m4VRReal S w₀)[j]'hjlt).1
            ((m4VRReal S w₀)[j]'hjlt).2)
            h1' hrb' hscr' hout' hj' ha' hel' hrw' hprev' hcur' hnext'
            (by rw [hsm]; exact hmem_mEL) (by rw [hsm]; exact hmem_pos) hfitR2 hfitScr
            (fun h => by omega)).1 hdel
        exact ⟨z, hze, h1'', h2'', h3'', by rw [h4'', hptr'], by rw [h5'', h0'], h6'',
          by rw [h7'', hwr'], h8'', by rw [h9'', hlr'], h10'', h11'', h12'',
          by rw [h13'', hmer'], by rw [h14'', hend'], h15'', by rw [h16'', hhdr'],
          by rw [h17'', hsm]⟩
  have hseg_lt := holdsSListSeg_mem_lt_tail hst.hseg hst.hCk_s (fun _ _ => Nat.zero_le _)
  have hprev_le := hst.hprev_le
  refine ⟨z, _, hlift hz_post, ⟨C_k, rest, idx1, em,
    { hCk_s := hst.hCk_s, hCr_s := hCr_cons.2
      hlt_kr := fun u hu v hv => hst.hlt_kr u hu v (List.mem_cons_of_mem _ hv)
      hCk_lt := hst.hCk_lt, hCr_lt := fun v hv => hst.hCr_lt v (List.mem_cons_of_mem _ hv)
      hkeep_eq := by rw [← hrk_step]; exact hst.hkeep_eq
      hemit_eq := by rw [← hre_step]; exact hst.hemit_eq
      hidx_le := hidx1_le
      hadj_lt := fun u hu t ht _ => by
        have hju : j < u := hCr_cons.1 u hu
        have := hpref_j.2.2.1 t (by omega); omega
      hcur0 := by rw [hz_cur]; exact hnext_c.1
      hcur_pos := by rw [hz_cur]; exact hnext_c.2
      hprev_le := by rw [hz_prev]; exact hprev_le
      hprev_lt := fun v hv => by rw [hz_prev]; exact hst.hprev_lt v (List.mem_cons_of_mem _ hv)
      hseg := by
        rw [hz_prev, hz_mem]
        refine holdsSListSeg_frame hst.hseg (fun hne => ?_) (fun u hu => ?_)
        · have := hseg_lt.1 hne; exact Function.update_of_ne (by omega) _ _
        · have := hseg_lt.2 u hu; exact Function.update_of_ne (by omega) _ _
      hsuf := by
        rw [hz_prev, hz_mem]
        cases rest with
        | nil => rw [holdsSList_nil_iff]; simp [rowHeadOf]
        | cons j' r' =>
          have hprev_lt_j : y.regs d4Prev ≤ j := hst.hprev_lt j List.mem_cons_self
          have hjj' : j < j' := hCr_cons.1 j' List.mem_cons_self
          have hr'_s := List.pairwise_cons.mp hCr_cons.2
          have hsuf2 := (holdsSList_cons_iff _ _ _ _ _).mp hsuf_cons.2
          rw [holdsSList_cons_iff]
          refine ⟨by simp [rowHeadOf], holdsSList_frame hsuf2.2
            (Function.update_of_ne (by omega) _ _) fun u hu =>
              Function.update_of_ne (by have := hr'_s.1 u hu; omega) _ _⟩
      hyptr := hz_ptr, hyout := hz_out, hy0 := hz0, hy1 := hz1, hywr := hzwr, hyrw := hzrw,
      hylr := hzlr, hyrb := hzrb, hya := hza, hyel := hzel, hymer := hzmer, hyend := hzend,
      hyscr := hzscr, hyhdr := hzhdr
      hyhold := by
        rw [hz_mem]
        exact hst.hyhold.frame fun addr ha1 _ => Function.update_of_ne (by omega) _ _
      hymem := fun addr h1' h2' => by
        rw [hz_mem, Function.update_of_ne (by omega)]; exact hst.hymem addr h1' h2' }⟩, ?_⟩
  exact rowLoopPhi_step_le (dk := 0) (de := 0) hycur hz_cur hst.hyptr hz_ptr hrem_eq hrem_rest
    (by simp [hrk_step]) (by simp [hre_step]) hidx_le1 hidx1_le (Nat.zero_le 1) (by omega)

private theorem d4RowLoop_step_emit {σ w : ℕ} {S w₀ : List (Fin σ)} {vL : Fin σ × ℕ}
    {C₀ C_k rest : List ℕ} {rBase adjBase scrBase outCur idx idx1 j : ℕ}
    {em : List MawQuad} {x y s₃ : Data 20}
    (hst : RowLoopState S w₀ vL C₀ rBase adjBase scrBase outCur x y C_k (j :: rest) idx em)
    (hjlt : j < (m4VRReal S w₀).length) (hycur : y.regs d4Cur = j + 1)
    (hrem_eq : rowRemOf C₀ (y.regs d4Cur) = j :: rest)
    (hidx_le1 : idx ≤ idx1) (hidx1_eq : idx1 = ((m4RowAdj S w₀ vL).filter (· < j)).length)
    (hle_eR : ((m4VRReal S w₀)[j]'hjlt).1 ≤ m4MaxER S (w₀.map some) (some vL.1, vL.2))
    (hedge : j ∉ m4RowAdj S w₀ vL)
    (hge_el : vL.2 ≤ m4MaxEL S (w₀.map some)
      (((m4VRReal S w₀)[j]'hjlt).1, some ((m4VRReal S w₀)[j]'hjlt).2))
    (hs3_m : s₃.mem = y.mem) (hs3_1 : s₃.regs d4One = 1) (hs3_0 : s₃.regs d4Zero = 0)
    (hs3_ptr : s₃.regs d4Ptr = adjBase + idx1)
    (hs3_end : s₃.regs d4AdjEnd = adjBase + (m4RowAdj S w₀ vL).length)
    (hs3_j : s₃.regs d4J = j) (hs3_cur : s₃.regs d4Cur = j + 1)
    (hs3_prev : s₃.regs d4Prev = y.regs d4Prev) (hs3_next : s₃.regs d4Next = rowHeadOf rest)
    (hs3_out : s₃.regs regOut = outCur + 4 * em.length)
    (hs3_wr : s₃.regs d4WRem = x.regs d4WRem) (hs3_rw : s₃.regs d4Rw = rleSize w₀ + 1)
    (hs3_lr : s₃.regs d4LRem = x.regs d4LRem) (hs3_rb : s₃.regs d4RBase = rBase)
    (hs3_a : s₃.regs d4A = vL.1.val) (hs3_el : s₃.regs d4EL = vL.2)
    (hs3_mer : s₃.regs d4MaxER = m4MaxER S (w₀.map some) (some vL.1, vL.2))
    (hs3_scr : s₃.regs regScr = scrBase) (hs3_hdr : s₃.regs regOutHdr = x.regs regOutHdr)
    (hne_mem : idx1 < (m4RowAdj S w₀ vL).length → s₃.mem (adjBase + idx1) ≠ j)
    (hmem_mEL : y.mem (rBase + 3 * j + 1) =
      m4MaxEL S (w₀.map some) (((m4VRReal S w₀)[j]'hjlt).1, some ((m4VRReal S w₀)[j]'hjlt).2))
    (hmem_pos : y.mem (rBase + 3 * j + 2) =
      m4RightRunPos S w₀ ((m4VRReal S w₀)[j]'hjlt).1 ((m4VRReal S w₀)[j]'hjlt).2)
    (hdisjScr_out : scrBase + (m4VRReal S w₀).length + 1 ≤ outCur)
    (hfitR2 : Fits w (rBase + 3 * j + 2)) (hfitScr : Fits w (scrBase + y.regs d4Prev))
    (hfitOut : Fits w (outCur + 4 * (m4RowQuads S w₀ vL).length))
    (hlift : ∀ {z : Data 20} {T_e : ℕ}, ExecWithin w d4EdgeOrNonEdgeCode s₃ z T_e →
      ExecWithin w d4CurStepCode y z (5 + ((6 * (idx1 - idx) + 10 + (2 + T_e)) + 2))) :
    ∃ z T, ExecWithin w d4CurStepCode y z T ∧
      RowLoopInv S w₀ vL C₀ rBase adjBase scrBase outCur x z ∧
      T + 2 + rowLoopPhi S w₀ vL C₀ adjBase z ≤ rowLoopPhi S w₀ vL C₀ adjBase y := by
  have hadj_sort : (m4RowAdj S w₀ vL).Pairwise (· < ·) := (m4RowAdj_spec S w₀ vL).1
  have hpref_j := sorted_lt_prefix hadj_sort j
  have hidx1_le : idx1 ≤ (m4RowAdj S w₀ vL).length := by rw [hidx1_eq]; exact hpref_j.2.1
  set vR := (m4VRReal S w₀)[j]'hjlt
  set q : MawQuad := ⟨vL.1.val, vL.2, m4RightRunPos S w₀ vR.1 vR.2, rleSize w₀ + 1⟩
  have hrk_step := rowKeep_cons_emit S w₀ vL hjlt rest hge_el
  have hre_step : rowEmit S w₀ vL (j :: rest) = q :: rowEmit S w₀ vL rest :=
    rowEmit_cons_emit S w₀ vL hjlt rest hle_eR hedge hge_el
  have hem_lt_all : em.length + 1 ≤ (m4RowQuads S w₀ vL).length := by
    have := congrArg List.length hst.hemit_eq
    rw [hre_step, List.length_append, List.length_cons] at this; omega
  have hrem_rest := rowRemOf_step hst.hCr_s (by rwa [hycur] at hrem_eq)
  have hnext_c := rowHead_conds S w₀ vL C₀ hrem_rest
  have hCr_cons := List.pairwise_cons.mp hst.hCr_s
  have hsuf_cons := (holdsSList_cons_iff _ _ _ _ _).mp hst.hsuf
  obtain ⟨z, hz_post, hz_out, hz_prev, hz_cur, hz_ptr, hz0, hz1, hzwr, hzrw, hzlr, hzrb,
      hza, hzel, hzmer, hzend, hzscr, hzhdr, hz_qhold, hz_frame⟩ :=
    d4EdgeOrNonEdgeCode_nonEdge_exec (T_ne := 19) (P := fun z =>
      z.regs regOut = outCur + 4 * em.length + 4 ∧ z.regs d4Prev = j + 1 ∧
      z.regs d4Cur = rowHeadOf rest ∧ z.regs d4Ptr = adjBase + idx1 ∧ z.regs d4Zero = 0 ∧
      z.regs d4One = 1 ∧ z.regs d4WRem = x.regs d4WRem ∧ z.regs d4Rw = rleSize w₀ + 1 ∧
      z.regs d4LRem = x.regs d4LRem ∧ z.regs d4RBase = rBase ∧ z.regs d4A = vL.1.val ∧
      z.regs d4EL = vL.2 ∧ z.regs d4MaxER = m4MaxER S (w₀.map some) (some vL.1, vL.2) ∧
      z.regs d4AdjEnd = adjBase + (m4RowAdj S w₀ vL).length ∧ z.regs regScr = scrBase ∧
      z.regs regOutHdr = x.regs regOutHdr ∧
      Block.HoldsList (outCur + 4 * em.length)
        [vL.1.val, vL.2, m4RightRunPos S w₀ vR.1 vR.2, rleSize w₀ + 1] z.mem ∧
      (∀ addr, addr < outCur + 4 * em.length ∨ outCur + 4 * em.length + 4 ≤ addr →
        z.mem addr = y.mem addr))
      hs3_ptr hs3_end hs3_j hne_mem fun s' hsm h1' hrb' hscr' hout' hj' ha' hel' hrw' hprev'
        hcur' hnext' hptr' h0' hwr' hlr' hmer' hend' hhdr' => by
        rw [hs3_m] at hsm; rw [hs3_1] at h1'; rw [hs3_rb] at hrb'; rw [hs3_scr] at hscr'
        rw [hs3_out] at hout'; rw [hs3_a] at ha'; rw [hs3_el] at hel'; rw [hs3_rw] at hrw'
        rw [hs3_prev] at hprev'; rw [hs3_cur] at hcur'; rw [hs3_next] at hnext'
        rw [hs3_0] at h0'; rw [hs3_wr] at hwr'; rw [hs3_lr] at hlr'; rw [hs3_mer] at hmer'
        rw [hs3_hdr] at hhdr'
        obtain ⟨z, hze, h1'', h2'', h3'', h4'', h5'', h6'', h7'', h8'', h9'', h10'', h11'', h12'',
          h13'', h14'', h15'', h16'', h17'', h18''⟩ :=
          (d4NonEdgeCode_exec (pos := m4RightRunPos S w₀ vR.1 vR.2)
            h1' hrb' hscr' hout' hj' ha' hel' hrw' hprev' hcur' hnext'
            (by rw [hsm]; exact hmem_mEL) (by rw [hsm]; exact hmem_pos) hfitR2 hfitScr
            (fun _ => hfitOut.of_le (by omega))).2 hge_el
        exact ⟨z, hze, h1'', h2'', h3'', by rw [h4'', hptr'], by rw [h5'', h0'], h6'',
          by rw [h7'', hwr'], h8'', by rw [h9'', hlr'], h10'', h11'', h12'',
          by rw [h13'', hmer'], by rw [h14'', hend'], h15'', by rw [h16'', hhdr'], h17'',
          fun addr had => by rw [h18'' addr had, hsm]⟩
  have hprev_le := hst.hprev_le
  have hlen_e : (encodeQuads em).length = 4 * em.length := length_encodeQuads em
  refine ⟨z, _, hlift hz_post, ⟨C_k ++ [j], rest, idx1, em ++ [q],
    { hCk_s := by
        rw [List.pairwise_append]
        exact ⟨hst.hCk_s, List.pairwise_singleton _ _, fun u hu _ hv => by
          rw [List.mem_singleton.mp hv]; exact hst.hlt_kr u hu j List.mem_cons_self⟩
      hCr_s := hCr_cons.2
      hlt_kr := fun u hu v hv => by
        rcases List.mem_append.mp hu with hu' | hu'
        · exact hst.hlt_kr u hu' v (List.mem_cons_of_mem _ hv)
        · rw [List.mem_singleton.mp hu']; exact hCr_cons.1 v hv
      hCk_lt := fun u hu => by
        rcases List.mem_append.mp hu with hu' | hu'
        · exact hst.hCk_lt u hu'
        · rw [List.mem_singleton.mp hu']; exact hjlt
      hCr_lt := fun v hv => hst.hCr_lt v (List.mem_cons_of_mem _ hv)
      hkeep_eq := by rw [List.append_assoc, List.singleton_append, ← hrk_step]; exact hst.hkeep_eq
      hemit_eq := by rw [List.append_assoc, List.singleton_append, ← hre_step]; exact hst.hemit_eq
      hidx_le := hidx1_le
      hadj_lt := fun u hu t ht _ => by
        have hju : j < u := hCr_cons.1 u hu
        have := hpref_j.2.2.1 t (by omega); omega
      hcur0 := by rw [hz_cur]; exact hnext_c.1
      hcur_pos := by rw [hz_cur]; exact hnext_c.2
      hprev_le := by rw [hz_prev]; omega
      hprev_lt := fun v hv => by rw [hz_prev]; have := hCr_cons.1 v hv; omega
      hseg := by
        rw [hz_prev]
        have hseg' : HoldsSListSeg scrBase 0 C_k (y.regs d4Prev) z.mem :=
          holdsSListSeg_frame hst.hseg (fun _ => hz_frame _ (Or.inl (by omega)))
            fun u hu => hz_frame _ (Or.inl (by
              have := hst.hCk_lt u (List.dropLast_subset _ hu); omega))
        exact holdsSListSeg_append_one hseg' (by
          rw [hz_frame _ (Or.inl (by omega))]; exact hsuf_cons.1)
      hsuf := by
        rw [hz_prev]
        exact holdsSList_frame hsuf_cons.2 (hz_frame _ (Or.inl (by omega))) fun u hu =>
          hz_frame _ (Or.inl (by have := hst.hCr_lt u (List.mem_cons_of_mem _ hu); omega))
      hyptr := hz_ptr
      hyout := by rw [hz_out, List.length_append, List.length_singleton]; omega
      hy0 := hz0, hy1 := hz1, hywr := hzwr, hyrw := hzrw, hylr := hzlr, hyrb := hzrb,
      hya := hza, hyel := hzel, hymer := hzmer, hyend := hzend, hyscr := hzscr, hyhdr := hzhdr
      hyhold := by
        have henc : encodeQuads (em ++ [q]) =
            encodeQuads em ++
              [vL.1.val, vL.2, m4RightRunPos S w₀ vR.1 vR.2, rleSize w₀ + 1] := by
          rw [encodeQuads_append, encodeQuads_singleton]
        rw [henc, Block.holdsList_append_iff, hlen_e]
        exact ⟨hst.hyhold.frame fun addr _ ha2 => hz_frame addr (Or.inl (by omega)), hz_qhold⟩
      hymem := fun addr h1' h2' => by
        rw [List.length_append, List.length_singleton] at h2'
        rw [hz_frame addr (by omega)]
        exact hst.hymem addr h1' (by omega) }⟩, ?_⟩
  exact rowLoopPhi_step_le (dk := 1) (de := 1) hycur hz_cur hst.hyptr hz_ptr hrem_eq hrem_rest
    (by simp [hrk_step]) (by simp [hre_step]) hidx_le1 hidx1_le le_rfl (by omega)

/-- Amortized Word-RAM specification of Algorithm 1's inner row loop `d4RowLoopCode`: scans `C₀`,
updates the singly-linked list to `rowKeep S w₀ vL C₀`, and appends `encodeQuads (m4RowQuads S w₀
vL)` at `outCur` within `12 + 28 * |adj| + 36 * (|C₀| - |C₁|) + 46 * |rowQuads|` instructions. -/
theorem d4RowLoopCode_exec {σ w : ℕ} {S : List (Fin σ)} {x : Data 20}
    {w₀ : List (Fin σ)} {vL : Fin σ × ℕ} {C₀ : List ℕ}
    {rBase adjBase scrBase outCur : ℕ}
    (hCsort : C₀.Pairwise (· < ·)) (hClt : ∀ j ∈ C₀, j < (m4VRReal S w₀).length)
    (hCcov : ∀ j (hj : j < (m4VRReal S w₀).length),
      vL.2 ≤ m4MaxEL S (w₀.map some) (((m4VRReal S w₀)[j]'hj).1, some ((m4VRReal S w₀)[j]'hj).2) →
      j ∈ C₀)
    (h0 : x.regs d4Zero = 0) (h1 : x.regs d4One = 1)
    (hrw : x.regs d4Rw = rleSize w₀ + 1) (hrb : x.regs d4RBase = rBase)
    (ha : x.regs d4A = vL.1.val) (hel : x.regs d4EL = vL.2)
    (hmer : x.regs d4MaxER = m4MaxER S (w₀.map some) (some vL.1, vL.2))
    (hptr : x.regs d4Ptr = adjBase)
    (hend : x.regs d4AdjEnd = adjBase + (m4RowAdj S w₀ vL).length)
    (hprev : x.regs d4Prev = 0)
    (hcur : x.regs d4Cur = x.mem scrBase)
    (hscr : x.regs regScr = scrBase) (hout : x.regs regOut = outCur)
    (hrHold : Block.HoldsList rBase (d4RightFlat S w₀) x.mem)
    (hadjHold : Block.HoldsList adjBase (m4RowAdj S w₀ vL) x.mem)
    (hslist : HoldsSList scrBase 0 C₀ x.mem)
    (hdisjR_scr : rBase + (d4RightFlat S w₀).length ≤ scrBase)
    (hdisjA_scr : adjBase + (m4RowAdj S w₀ vL).length ≤ scrBase)
    (hdisjScr_out : scrBase + (m4VRReal S w₀).length + 1 ≤ outCur)
    (hfitOut : Fits w (outCur + 4 * (m4RowQuads S w₀ vL).length))
    (hfit1 : Fits w 1) :
    let C₁ := rowKeep S w₀ vL C₀
    ∃ y, ExecWithin w d4RowLoopCode x y
        (12 + 28 * (m4RowAdj S w₀ vL).length + 36 * (C₀.length - C₁.length) +
          46 * (m4RowQuads S w₀ vL).length) ∧
      y.regs regOut = outCur + 4 * (m4RowQuads S w₀ vL).length ∧
      y.regs d4Zero = 0 ∧ y.regs d4One = 1 ∧
      y.regs d4WRem = x.regs d4WRem ∧ y.regs d4Rw = rleSize w₀ + 1 ∧
      y.regs d4LRem = x.regs d4LRem ∧ y.regs d4RBase = rBase ∧
      y.regs d4AdjEnd = adjBase + (m4RowAdj S w₀ vL).length ∧
      y.regs regScr = scrBase ∧ y.regs regOutHdr = x.regs regOutHdr ∧
      HoldsSList scrBase 0 C₁ y.mem ∧
      Block.HoldsList outCur (encodeQuads (m4RowQuads S w₀ vL)) y.mem ∧
      (∀ addr, (addr < scrBase ∨ scrBase + (m4VRReal S w₀).length + 1 ≤ addr) →
        (addr < outCur ∨ outCur + 4 * (m4RowQuads S w₀ vL).length ≤ addr) →
        y.mem addr = x.mem addr) := by
  have hadj_sort : (m4RowAdj S w₀ vL).Pairwise (· < ·) := (m4RowAdj_spec S w₀ vL).1
  have hrow_eq : rowEmit S w₀ vL C₀ = m4RowQuads S w₀ vL :=
    rowEmit_eq_m4RowQuads S w₀ vL hCsort hClt hCcov
  have hr_len : (d4RightFlat S w₀).length = 3 * (m4VRReal S w₀).length := length_d4RightFlat S w₀
  have hr_get : ∀ j (hj : j < (m4VRReal S w₀).length),
      x.mem (rBase + 3 * j) = ((m4VRReal S w₀)[j]'hj).1 ∧
      x.mem (rBase + 3 * j + 1) =
        m4MaxEL S (w₀.map some) (((m4VRReal S w₀)[j]'hj).1, some ((m4VRReal S w₀)[j]'hj).2) ∧
      x.mem (rBase + 3 * j + 2) =
        m4RightRunPos S w₀ ((m4VRReal S w₀)[j]'hj).1 ((m4VRReal S w₀)[j]'hj).2 := by
    intro j hj
    set R := m4VRReal S w₀
    set ww := w₀.map some
    have hsp : R = R.take j ++ (R[j]'hj :: R.drop (j + 1)) := by
      have := List.take_append_drop j R; rw [List.drop_eq_getElem_cons hj] at this; exact this.symm
    have hrf : d4RightFlat S w₀ =
        ((R.take j).flatMap fun vR =>
          [vR.1, m4MaxEL S ww (vR.1, some vR.2), m4RightRunPos S w₀ vR.1 vR.2]) ++
        ([(R[j]'hj).1, m4MaxEL S ww ((R[j]'hj).1, some (R[j]'hj).2),
          m4RightRunPos S w₀ (R[j]'hj).1 (R[j]'hj).2] ++
          ((R.drop (j + 1)).flatMap fun vR =>
            [vR.1, m4MaxEL S ww (vR.1, some vR.2), m4RightRunPos S w₀ vR.1 vR.2])) := by
      rw [d4RightFlat_eq]
      conv_lhs => rw [show m4VRReal S w₀ = R from rfl, hsp]
      rw [List.flatMap_append, List.flatMap_cons]
    have hplen : ((R.take j).flatMap fun vR =>
        [vR.1, m4MaxEL S ww (vR.1, some vR.2), m4RightRunPos S w₀ vR.1 vR.2]).length = 3 * j := by
      simp only [List.length_flatMap, List.length_cons, List.length_nil]
      rw [list_sum_const4_row, List.length_take, Nat.min_eq_left (by omega)]
    rw [hrf] at hrHold
    have hs1 := (Block.holdsList_append_iff.mp hrHold).2
    rw [hplen] at hs1
    have hs2 := (Block.holdsList_append_iff.mp hs1).1
    exact ⟨by simpa using hs2.get 0 (by simp),
      by simpa [Nat.add_assoc] using hs2.get 1 (by simp),
      by simpa [Nat.add_assoc] using hs2.get 2 (by simp)⟩
  have hloop := ExecWithin.loop_potential (w := w) (x := x) (cond := .lt d4Zero d4Cur)
    (body := d4CurStepCode) (RowLoopInv S w₀ vL C₀ rBase adjBase scrBase outCur x)
    (rowLoopPhi S w₀ vL C₀ adjBase) ?_ ?_
  · obtain ⟨y, hy_exec, ⟨C_k, C_r, idx, em, hst⟩, hnc⟩ := hloop
    have hcur_eq0 : y.regs d4Cur = 0 := by
      simp only [Cond.holds_lt, hst.hy0, not_lt] at hnc; omega
    obtain ⟨hrk_id, hre_nil⟩ := hst.hcur0 hcur_eq0
    have hC1_eq : C_k ++ C_r = rowKeep S w₀ vL C₀ := by rw [← hrk_id]; exact hst.hkeep_eq
    have hem_eq : em = m4RowQuads S w₀ vL := by simpa [hre_nil] using hst.hemit_eq
    have hslist1 : HoldsSList scrBase 0 (rowKeep S w₀ vL C₀) y.mem := by
      rw [← hC1_eq]; exact holdsSList_of_seg hst.hseg hst.hsuf
    have hΦ0 : rowLoopPhi S w₀ vL C₀ adjBase x ≤
        10 + 28 * (m4RowAdj S w₀ vL).length + 36 * (C₀.length - (rowKeep S w₀ vL C₀).length) +
        46 * (m4RowQuads S w₀ vL).length := by
      have hcur_init : rowRemOf C₀ (x.regs d4Cur) = C₀ := by
        cases hC0 : C₀ with
        | nil =>
          have h0m : x.mem scrBase = 0 := by
            rw [hC0, holdsSList_nil_iff, Nat.add_zero] at hslist; exact hslist
          simp [rowRemOf, hcur, h0m]
        | cons j₀ rest₀ =>
          have hm : x.mem scrBase = j₀ + 1 := by
            rw [hC0, holdsSList_cons_iff, Nat.add_zero] at hslist; exact hslist.1
          rw [hcur, hm]; exact rowRemOf_init_cons (by rwa [← hC0]) rfl
      simp only [rowLoopPhi, hptr, hcur_init, hrow_eq,
        show adjBase + (m4RowAdj S w₀ vL).length - adjBase = (m4RowAdj S w₀ vL).length by omega]
      have hif : (if 0 < x.regs d4Cur then 10 else 0) ≤ 10 := by split_ifs <;> omega
      omega
    exact ⟨y, hy_exec.mono (by omega), by have := hst.hyout; rwa [hem_eq] at this, hst.hy0,
      hst.hy1, hst.hywr, hst.hyrw, hst.hylr, hst.hyrb, hst.hyend, hst.hyscr, hst.hyhdr, hslist1,
      by have := hst.hyhold; rwa [hem_eq] at this, by have := hst.hymem; rwa [hem_eq] at this⟩
  · rintro y ⟨C_k, C_r, idx, em, hst⟩ hc
    have hcur_gt : 0 < y.regs d4Cur := by simp only [Cond.holds_lt, hst.hy0] at hc; exact hc
    obtain ⟨j, rest, rfl, hycur, hrem_eq⟩ := hst.hcur_pos hcur_gt
    have hjlt : j < (m4VRReal S w₀).length := hst.hCr_lt j List.mem_cons_self
    have hem_le : em.length ≤ (m4RowQuads S w₀ vL).length := by
      have := congrArg List.length hst.hemit_eq; rw [List.length_append] at this; omega
    have hmem_eR : y.mem (rBase + 3 * j) = ((m4VRReal S w₀)[j]'hjlt).1 := by
      rw [hst.hymem _ (Or.inl (by omega)) (Or.inl (by omega))]; exact (hr_get j hjlt).1
    have hmem_mEL : y.mem (rBase + 3 * j + 1) =
        m4MaxEL S (w₀.map some)
          (((m4VRReal S w₀)[j]'hjlt).1, some ((m4VRReal S w₀)[j]'hjlt).2) := by
      rw [hst.hymem _ (Or.inl (by omega)) (Or.inl (by omega))]; exact (hr_get j hjlt).2.1
    have hmem_pos : y.mem (rBase + 3 * j + 2) =
        m4RightRunPos S w₀ ((m4VRReal S w₀)[j]'hjlt).1 ((m4VRReal S w₀)[j]'hjlt).2 := by
      rw [hst.hymem _ (Or.inl (by omega)) (Or.inl (by omega))]; exact (hr_get j hjlt).2.2
    obtain ⟨s₁, hs1_exec, hs1_mem, hs1_j, hs1_t2, hs1_0, hs1_1, hs1_wr, hs1_rw, hs1_lr, hs1_rb,
        hs1_a, hs1_el, hs1_mer, hs1_ptr, hs1_end, hs1_prev, hs1_cur, hs1_out, hs1_scr, hs1_hdr⟩ :=
      d4CurPrefCode_exec hst.hy1 hycur hst.hyrb hmem_eR (hfitOut.of_le (by omega))
    rw [hst.hy0] at hs1_0; rw [hst.hywr] at hs1_wr; rw [hst.hyrw] at hs1_rw
    rw [hst.hylr] at hs1_lr; rw [hst.hya] at hs1_a; rw [hst.hyel] at hs1_el
    rw [hst.hymer] at hs1_mer; rw [hst.hyptr] at hs1_ptr; rw [hst.hyend] at hs1_end
    rw [hst.hyout] at hs1_out; rw [hst.hyscr] at hs1_scr; rw [hst.hyhdr] at hs1_hdr
    by_cases hgt : m4MaxER S (w₀.map some) (some vL.1, vL.2) < ((m4VRReal S w₀)[j]'hjlt).1
    · exact d4RowLoop_step_earlyExit hst hjlt hycur hrem_eq hs1_exec hs1_mem hs1_t2 hs1_0 hs1_1
        hs1_wr hs1_rw hs1_lr hs1_rb hs1_a hs1_el hs1_mer hs1_ptr hs1_end hs1_prev hs1_out hs1_scr
        hs1_hdr hgt (hfit1.of_le (by omega))
    · have hle_eR : ((m4VRReal S w₀)[j]'hjlt).1 ≤ m4MaxER S (w₀.map some) (some vL.1, vL.2) := by
        omega
      have hadj_y : Block.HoldsList adjBase (m4RowAdj S w₀ vL) y.mem :=
        hadjHold.frame fun addr _ ha2 => hst.hymem addr (Or.inl (by omega)) (Or.inl (by omega))
      obtain ⟨s₂, hs2_exec, hs2_mem, hs2_ptr, hs2_0, hs2_1, hs2_wr, hs2_rw, hs2_lr, hs2_rb,
          hs2_a, hs2_el, hs2_mer, hs2_end, hs2_prev, hs2_cur, hs2_j, hs2_out, hs2_scr, hs2_hdr⟩ :=
        d4SkipAdjCode_exec hadj_sort hst.hidx_le hs1_0 hs1_1 hs1_ptr hs1_end hs1_j
          (by rw [hs1_mem]; exact hadj_y) (hfitOut.of_le (by omega)) hfit1
      rw [hs1_wr] at hs2_wr; rw [hs1_rw] at hs2_rw; rw [hs1_lr] at hs2_lr; rw [hs1_rb] at hs2_rb
      rw [hs1_a] at hs2_a; rw [hs1_el] at hs2_el; rw [hs1_mer] at hs2_mer
      rw [hs1_prev] at hs2_prev; rw [hs1_cur] at hs2_cur; rw [hs1_out] at hs2_out
      rw [hs1_scr] at hs2_scr; rw [hs1_hdr] at hs2_hdr
      set idx1 := max idx ((m4RowAdj S w₀ vL).filter (· < j)).length
      have hpref_j := sorted_lt_prefix hadj_sort j
      have hidx_le_f : idx ≤ ((m4RowAdj S w₀ vL).filter (· < j)).length := by
        have hlt_all := hst.hadj_lt j List.mem_cons_self
        by_contra hgt_f
        have h1' := hlt_all ((m4RowAdj S w₀ vL).filter (· < j)).length (by omega)
          (by have := hst.hidx_le; omega)
        have h2' := hpref_j.2.2.2.1 ((m4RowAdj S w₀ vL).filter (· < j)).length le_rfl
          (by have := hst.hidx_le; omega)
        omega
      have hidx1_eq : idx1 = ((m4RowAdj S w₀ vL).filter (· < j)).length := max_eq_right hidx_le_f
      have hsuf_cons := (holdsSList_cons_iff _ _ _ _ _).mp hst.hsuf
      have hrest_head : s₂.mem (scrBase + (j + 1)) = rowHeadOf rest := by
        rw [hs2_mem, hs1_mem]
        cases rest with
        | nil => exact (holdsSList_nil_iff _ _ _).mp hsuf_cons.2
        | cons _ _ => exact ((holdsSList_cons_iff _ _ _ _ _).mp hsuf_cons.2).1
      obtain ⟨s₃, hs3_exec, hs3_mem, hs3_next, hs3_ptr, hs3_end, hs3_j, hs3_cur, hs3_1, hs3_0,
          hs3_wr, hs3_rw, hs3_lr, hs3_rb, hs3_a, hs3_el, hs3_mer, hs3_prev, hs3_out, hs3_scr,
          hs3_hdr⟩ := d4LoadNextCode_exec hs2_scr hs2_cur hrest_head (hfitOut.of_le (by omega))
      have hs3_m : s₃.mem = y.mem := by rw [hs3_mem, hs2_mem, hs1_mem]
      rw [hs2_ptr] at hs3_ptr; rw [hs2_end] at hs3_end; rw [hs2_j] at hs3_j; rw [hs2_1] at hs3_1
      rw [hs2_0] at hs3_0; rw [hs2_wr] at hs3_wr; rw [hs2_rw] at hs3_rw; rw [hs2_lr] at hs3_lr
      rw [hs2_rb] at hs3_rb; rw [hs2_a] at hs3_a; rw [hs2_el] at hs3_el; rw [hs2_mer] at hs3_mer
      rw [hs2_prev] at hs3_prev; rw [hs2_out] at hs3_out; rw [hs2_hdr] at hs3_hdr
      have hlift : ∀ {z : Data 20} {T_e : ℕ}, ExecWithin w d4EdgeOrNonEdgeCode s₃ z T_e →
          ExecWithin w d4CurStepCode y z (5 + ((6 * (idx1 - idx) + 10 + (2 + T_e)) + 2)) := by
        intro z T_e hpost
        have hnc : ¬ (Cond.lt d4MaxER d4Tmp2).Holds s₁ := by
          simp only [Cond.holds_lt, hs1_mer, hs1_t2]; omega
        unfold d4CurStepCode
        exact hs1_exec.seq (ExecWithin.branch_neg hnc (hs2_exec.seq (hs3_exec.seq hpost)))
      by_cases hedge : j ∈ m4RowAdj S w₀ vL
      · exact d4RowLoop_step_edge hst hjlt hycur hrem_eq (le_max_left _ _) hidx1_eq hedge hs3_m
          hs3_1 hs3_0 hs3_ptr hs3_end hs3_j hs3_cur hs3_next hs3_out hs3_wr hs3_rw hs3_lr hs3_rb
          hs3_a hs3_el hs3_mer hs3_scr hs3_hdr hadj_y (hfitOut.of_le (by omega)) hlift
      · have hne_mem : idx1 < (m4RowAdj S w₀ vL).length → s₃.mem (adjBase + idx1) ≠ j := by
          intro hlt_a
          rw [hs3_m, hadj_y.get idx1 hlt_a]
          have := hpref_j.2.2.2.2.2 hedge |>.1 (by rwa [← hidx1_eq])
          simpa [hidx1_eq] using this
        have hprev_le := hst.hprev_le
        by_cases hdel : m4MaxEL S (w₀.map some)
            (((m4VRReal S w₀)[j]'hjlt).1, some ((m4VRReal S w₀)[j]'hjlt).2) < vL.2
        · exact d4RowLoop_step_del hst hjlt hycur hrem_eq (le_max_left _ _) hidx1_eq hle_eR hedge
            hdel hs3_m hs3_1 hs3_0 hs3_ptr hs3_end hs3_j hs3_cur hs3_prev hs3_next hs3_out hs3_wr
            hs3_rw hs3_lr hs3_rb hs3_a hs3_el hs3_mer hs3_scr hs3_hdr hne_mem hmem_mEL hmem_pos
            hdisjScr_out (hfitOut.of_le (by omega)) (hfitOut.of_le (by omega)) hlift
        · exact d4RowLoop_step_emit hst hjlt hycur hrem_eq (le_max_left _ _) hidx1_eq hle_eR hedge
            (by omega) hs3_m hs3_1 hs3_0 hs3_ptr hs3_end hs3_j hs3_cur hs3_prev hs3_next hs3_out
            hs3_wr hs3_rw hs3_lr hs3_rb hs3_a hs3_el hs3_mer hs3_scr hs3_hdr hne_mem hmem_mEL
            hmem_pos hdisjScr_out (hfitOut.of_le (by omega)) (hfitOut.of_le (by omega)) hfitOut
            hlift
  · refine ⟨[], C₀, 0, [],
      { hCk_s := List.Pairwise.nil, hCr_s := hCsort, hlt_kr := fun _ h => (by cases h)
        hCk_lt := fun _ h => (by cases h), hCr_lt := hClt, hkeep_eq := rfl
        hemit_eq := by simpa using hrow_eq, hidx_le := Nat.zero_le _
        hadj_lt := fun _ _ _ ht _ => by omega
        hcur0 := fun hc0 => by
          cases hC0 : C₀ with
          | nil => simp [rowKeep_nil, rowEmit_nil]
          | cons j₀ rest₀ =>
            have hm : x.mem scrBase = j₀ + 1 := by
              rw [hC0, holdsSList_cons_iff, Nat.add_zero] at hslist; exact hslist.1
            omega
        hcur_pos := fun hcpos => by
          cases hC0 : C₀ with
          | nil =>
            have hm : x.mem scrBase = 0 := by
              rw [hC0, holdsSList_nil_iff, Nat.add_zero] at hslist; exact hslist
            omega
          | cons j₀ rest₀ =>
            have hm : x.mem scrBase = j₀ + 1 := by
              rw [hC0, holdsSList_cons_iff, Nat.add_zero] at hslist; exact hslist.1
            refine ⟨j₀, rest₀, rfl, by omega, ?_⟩
            rw [hcur, hm]; exact rowRemOf_init_cons (by rwa [← hC0]) rfl
        hprev_le := by rw [hprev]; exact Nat.zero_le _
        hprev_lt := fun _ _ => by rw [hprev]; exact Nat.zero_le _
        hseg := (holdsSListSeg_nil_iff _ _ _ _).mpr hprev.symm
        hsuf := by simpa [hprev] using hslist, hyptr := by simpa using hptr
        hyout := by simpa using hout, hy0 := h0, hy1 := h1, hywr := rfl, hyrw := hrw
        hylr := rfl, hyrb := hrb, hya := ha, hyel := hel, hymer := hmer, hyend := hend
        hyscr := hscr, hyhdr := rfl
        hyhold := by simpa [encodeQuads_nil] using Block.holdsList_nil outCur x.mem
        hymem := fun _ _ _ => rfl }⟩

end Papers.arxiv_2202_13591
