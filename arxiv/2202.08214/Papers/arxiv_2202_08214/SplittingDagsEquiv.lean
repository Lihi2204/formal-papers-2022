module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, "Lower Bounds for Subset Sum in
   Resolution with Modular Counting", arXiv:2202.08214, https://arxiv.org/abs/2202.08214.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08214.SplittingSystems

import Papers.arxiv_2202_08214.AdditiveComb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Equivalence of `LinDags^(p)` and `Res(lin^≠_{𝔽_p})`

This module formalizes Proposition `\ref{peq}` (`gacr.tex:537-539`) of arXiv:2202.08214:
bidirectional polynomial-size equivalence between `LinDags^(p)` refutations and
`Res(lin^≠_{𝔽_p})` refutations (`linDag_of_resLinNeq` and `resLinNeq_of_linDag`).
-/

public section

namespace Papers.arxiv_2202_08214

open Finset

/-! ### Proposition `\ref{peq}` (`gacr.tex:537-539`): `LinDags^(p)` ↔ `Res(lin^≠)` -/

private theorem resLinNeqStep_mono {p n : ℕ} [NeZero p] {Φ₁ Φ₂ : Set (ResLinNeqClause p n)}
    {l₁ l₂ : List (ResLinNeqClause p n)} {C : ResLinNeqClause p n}
    (hΦ : Φ₁ ⊆ Φ₂) (hl : ∀ D ∈ l₁, D ∈ l₂) (h : ResLinNeqStep Φ₁ l₁ C) :
    ResLinNeqStep Φ₂ l₂ C := by
  rw [resLinNeqStep_iff] at h ⊢
  rcases h with hmem | hbool | hconst | ⟨f, Cs, hpre, rfl⟩ | ⟨C₁, h₁, rfl⟩ | ⟨C₁, h₁, rest⟩
  · exact Or.inl (hΦ hmem)
  · exact Or.inr (Or.inl hbool)
  · exact Or.inr (Or.inr (Or.inl hconst))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨f, Cs, fun a ↦ hl _ (hpre a), rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hl _ h₁, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨C₁, hl _ h₁, rest⟩))))

private theorem resLinNeqSeq_snoc {p n : ℕ} [NeZero p] {Φ : Set (ResLinNeqClause p n)}
    {l : List (ResLinNeqClause p n)} {C : ResLinNeqClause p n}
    (hl : ResLinNeqSeq Φ l) (hC : ResLinNeqStep Φ l C) : ResLinNeqSeq Φ (l ++ [C]) := by
  rw [resLinNeqSeq_iff] at hl ⊢
  intro ⟨i, hi⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < l.length
  · have htake : (l ++ [C]).take i = l.take i := List.take_append_of_le_length hlt.le
    have hget : (l ++ [C]).get ⟨i, by simp; omega⟩ = l.get ⟨i, hlt⟩ := by
      simp [List.get_eq_getElem, List.getElem_append_left hlt]
    rw [htake, hget]
    exact hl ⟨i, hlt⟩
  · have hi_eq : i = l.length := by omega
    subst hi_eq
    have htake : (l ++ [C]).take l.length = l := by simp
    have hget : (l ++ [C]).get ⟨l.length, by simp⟩ = C := by simp [List.get_eq_getElem]
    rw [htake, hget]
    exact hC

private theorem resLinNeqSeq_of_tree {p n : ℕ} [NeZero p] {Φ : Set (ResLinNeqClause p n)}
    {l : List (ResLinNeqClause p n)} (hl : ResLinNeqSeq Φ l) :
    ∀ {C : ResLinNeqClause p n} (t : TreeResLinNeqDeriv Φ C),
    ∃ ladd, ResLinNeqSeq Φ (l ++ ladd) ∧ C ∈ l ++ ladd ∧ ladd.length ≤ t.size := by
  intro C t
  induction t generalizing l with
  | axiom_mem hC =>
    exact ⟨[_], resLinNeqSeq_snoc hl ((resLinNeqStep_iff _ _ _).mpr (Or.inl hC)),
      by simp, by simp⟩
  | boolAxiom i c hc0 hc1 =>
    exact ⟨[_], resLinNeqSeq_snoc hl
        ((resLinNeqStep_iff _ _ _).mpr (Or.inr (Or.inl ⟨i, c, hc0, hc1, rfl⟩))),
      by simp, by simp⟩
  | constAxiom c hc0 =>
    exact ⟨[_], resLinNeqSeq_snoc hl
        ((resLinNeqStep_iff _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨c, hc0, rfl⟩)))),
      by simp, by simp⟩
  | @resolution f Cs pre ih =>
    have hlist : ∀ (L : List (ZMod p)),
        ∃ l1, ResLinNeqSeq Φ (l ++ l1) ∧
          (∀ a ∈ L, insert (LinEq.mk f a) (Cs a) ∈ l ++ l1) ∧
          l1.length ≤ (L.map fun a ↦ (pre a).size).sum := by
      intro L
      induction L with
      | nil => exact ⟨[], by simpa using hl, fun _ h ↦ by simp at h, by simp⟩
      | cons a L' ihL =>
        obtain ⟨l1, hl1, hmem1, hlen1⟩ := ihL
        obtain ⟨l2, hl2, hmem2, hlen2⟩ := ih a hl1
        refine ⟨l1 ++ l2, by simpa [List.append_assoc] using hl2, fun b hb ↦ ?_, ?_⟩
        · rcases List.mem_cons.mp hb with rfl | hb'
          · simpa [List.append_assoc] using hmem2
          · simpa [List.append_assoc] using List.mem_append_left l2 (hmem1 b hb')
        · simp only [List.length_append, List.map_cons, List.sum_cons]
          omega
    obtain ⟨l1, hl1, hmem1, hlen1⟩ := hlist (Finset.univ.toList)
    have hall : ∀ a : ZMod p, insert (LinEq.mk f a) (Cs a) ∈ l ++ l1 :=
      fun a ↦ hmem1 a (Finset.mem_toList.mpr (Finset.mem_univ a))
    have hres := resLinNeqSeq_snoc hl1
      ((resLinNeqStep_iff _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨f, Cs, hall, rfl⟩)))))
    have hsum_eq : (Finset.univ.toList.map fun a : ZMod p ↦ (pre a).size).sum =
        ∑ a : ZMod p, (pre a).size := by
      simp
    refine ⟨l1 ++ [Finset.univ.biUnion Cs], by simpa [List.append_assoc] using hres, by simp, ?_⟩
    simp only [List.length_append, List.length_singleton, TreeResLinNeqDeriv.size_resolution]
    omega
  | @simplify C d0 ih =>
    obtain ⟨l1, hl1, hmem1, hlen1⟩ := ih hl
    have hstep := resLinNeqSeq_snoc hl1
      ((resLinNeqStep_iff _ _ _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨insert 0 C, hmem1, rfl⟩))))))
    refine ⟨l1 ++ [C], by simpa [List.append_assoc] using hstep, by simp, ?_⟩
    simp only [List.length_append, List.length_singleton, TreeResLinNeqDeriv.size_simplify]
    omega
  | @linComb C e₁ e₂ α d0 ih =>
    obtain ⟨l1, hl1, hmem1, hlen1⟩ := ih hl
    have hstep := resLinNeqSeq_snoc hl1
      ((resLinNeqStep_iff _ _ _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨insert e₁ C, hmem1, e₁, e₂, C, α, rfl, rfl⟩))))))
    refine ⟨l1 ++ [insert (e₁ + α • e₂) (insert e₂ C)], by simpa [List.append_assoc] using hstep,
      by simp, ?_⟩
    simp only [List.length_append, List.length_singleton, TreeResLinNeqDeriv.size_linComb]
    omega

/-- **Proposition `\ref{peq}` (`gacr.tex:537-539`, forward direction)**: every `Res(lin^≠_{𝔽_p})`
refutation `π` of a finite system `F` (over prime `p`) translates into a `LinDags^(p)` refutation
of `F` of size at most `π.size + 1` (hence `≤ 2 * π.size`). -/
theorem linDag_of_resLinNeq {p n : ℕ} [Fact p.Prime] {F : Finset (LinEq p n)}
    (π : ResLinNeqRefutation (eqSetToResLinNeqClauses (F : Set (LinEq p n)))) :
    ∃ T : LinDag p n F, T.size ≤ π.size + 1 := by
  classical
  -- Nodes `0 .. π.lines.length - 1` correspond to `F ∪ π.lines[j]`, and `botIdx := π.lines.length`
  -- is a single shared contradictory leaf `{0 = 1}` used as children of Boolean-axiom splits.
  let L := π.lines.length
  let N := L + 1
  have hL_pos : 0 < L := List.length_pos_of_ne_nil π.nonempty
  let botIdx : Fin N := ⟨L, Nat.lt_succ_self L⟩
  let sysOf : Fin N → Finset (LinEq p n) := fun v ↦
    if h : v.1 < L then F ∪ π.lines.get ⟨v.1, h⟩ else {LinEq.contradiction p n}
  have hbot_unsat : ¬ FieldSat (({LinEq.contradiction p n} : Finset (LinEq p n)) :
      Set (LinEq p n)) := by
    intro hsat
    obtain ⟨x, hx⟩ := (fieldSat_iff _).mp hsat
    exact LinEq.not_eval_contradiction x (hx _ (Finset.mem_coe.mpr (Finset.mem_singleton_self _)))
  have hbot_boolUnsat : ¬ BoolSatSet (({LinEq.contradiction p n} : Finset (LinEq p n)) :
      Set (LinEq p n)) := fun hsat ↦ by
    obtain ⟨x, hx⟩ := (boolSatSet_iff _).mp hsat
    exact hbot_unsat ((fieldSat_iff _).mpr ⟨boolVec p x,
      fun e he ↦ (LinEq.eval_iff _ _).mpr ((LinEq.boolSat_iff _ _).mp (hx e he))⟩)
  have hline_unsat : ∀ j : Fin L,
      ¬ BoolSatSet ((F ∪ π.lines.get j : Finset (LinEq p n)) : Set (LinEq p n)) := by
    intro j hsat
    obtain ⟨x, hx⟩ := (boolSatSet_iff _).mp hsat
    have hΦ : ∀ C ∈ eqSetToResLinNeqClauses (F : Set (LinEq p n)), C.BoolSat x := by
      intro C hC
      obtain ⟨e, heF, b, hb, rfl⟩ := (mem_eqSetToResLinNeqClauses_iff _ C).mp hC
      rw [ResLinNeqClause.boolSat_iff]
      refine ⟨LinEq.mk e.coeff b, Finset.mem_singleton_self _, fun hsat' ↦ ?_⟩
      have h1 := (LinEq.boolSat_iff _ _).mp
        (hx e (Finset.mem_coe.mpr (Finset.mem_union_left _ heF)))
      have h2 := (LinEq.boolSat_iff _ _).mp hsat'
      simp only [LinEq.evalForm_eq_sum] at h1 h2
      exact hb (h2.symm.trans h1)
    have hsat_all : ∀ k ≤ L, ∀ C ∈ π.lines.take k, C.BoolSat x := by
      intro k
      induction k with
      | zero => intro _ C hC; simp at hC
      | succ k ih =>
        intro hk C hC
        have hk_lt : k < L := by omega
        have htake : π.lines.take (k + 1) = π.lines.take k ++ [π.lines.get ⟨k, hk_lt⟩] := by
          simp [List.get_eq_getElem]
        rw [htake, List.mem_append, List.mem_singleton] at hC
        rcases hC with hC | rfl
        · exact ih (by omega) C hC
        · exact resLinNeqStep_sound hΦ (ih (by omega))
            ((resLinNeqSeq_iff _ _).mp π.valid ⟨k, hk_lt⟩)
    have hCj : (π.lines.get j).BoolSat x :=
      hsat_all L le_rfl _ (by rw [List.take_length]; exact List.get_mem _ _)
    obtain ⟨e, he, hnsat⟩ := (ResLinNeqClause.boolSat_iff _ _).mp hCj
    exact hnsat (hx e (Finset.mem_coe.mpr (Finset.mem_union_right _ he)))
  let getIdx : ∀ {C : ResLinNeqClause p n} {j : ℕ}, C ∈ π.lines.take j →
      {m : Fin L // m.1 < j ∧ π.lines.get m = C} := fun {C j} hmem ↦ by
    let hex := List.mem_iff_get.mp hmem
    let idx := Classical.choose hex
    have hidx : (π.lines.take j).get idx = C := Classical.choose_spec hex
    have hlt_take : idx.1 < (π.lines.take j).length := idx.2
    have hlt_j : idx.1 < j := (lt_min_iff.mp (by simpa using hlt_take)).1
    have hlt_len : idx.1 < L := (lt_min_iff.mp (by simpa using hlt_take)).2
    refine ⟨⟨idx.1, hlt_len⟩, hlt_j, ?_⟩
    simpa [List.get_eq_getElem] using hidx
  -- By strong recursion on `k < L`, assign `(splitForm, children, topo)` to line `k`.
  -- Every child `v` either equals `botIdx` (with `topo = 0`) or `< k` (with `topo ≤ k + 1`).
  let nodeData : ∀ (k : ℕ) (hk : k < L),
      {r : Option (Fin n → ZMod p) × (ZMod p → Fin N) × ℕ //
        r.2.2 ≤ k + 2 ∧
        (r.1 = none → ¬ FieldSat ((F ∪ π.lines.get ⟨k, hk⟩ : Finset _) : Set (LinEq p n))) ∧
        (∀ f, r.1 = some f →
          ∀ a ∈ boolImage p f,
            let v := r.2.1 a
            (v = botIdx ∨ v.1 < k) ∧
            Submodule.span (ZMod p) (insert (LinEq.mk f a) (sysOf v) : Set (LinEq p n)) ≤
              Submodule.span (ZMod p) (insert (LinEq.mk f a) (F ∪ π.lines.get ⟨k, hk⟩) :
                Set (LinEq p n))) } :=
    WellFounded.fix Nat.lt_wfRel.wf fun k rec hk ↦ by
      have hstep := (resLinNeqStep_iff _ _ _).mp ((resLinNeqSeq_iff _ _).mp π.valid ⟨k, hk⟩)
      set C := π.lines.get ⟨k, hk⟩
      by_cases hunsat_k : ¬ FieldSat ((F ∪ C : Finset (LinEq p n)) : Set (LinEq p n))
      · exact ⟨(none, fun _ ↦ botIdx, 0), by dsimp; omega, fun _ ↦ hunsat_k,
          fun _ h ↦ by simp at h⟩
      · by_cases hbool : ∃ i : Fin n, ∃ c : ZMod p, c ≠ 0 ∧ c ≠ 1 ∧ C = {LinEq.varEq i c}
        · let i := Classical.choose hbool
          let hc := Classical.choose_spec hbool
          let c := Classical.choose hc
          have ⟨hc0, hc1, hCeq⟩ := Classical.choose_spec hc
          refine ⟨(some (Pi.single i 1), fun _ ↦ botIdx, 1), by dsimp; omega,
            fun h ↦ by simp at h, fun f hf a ha ↦ ?_⟩
          injection hf with hf; subst hf
          refine ⟨Or.inl rfl, ?_⟩
          rw [Submodule.span_le]
          rintro e he
          rcases Set.mem_insert_iff.mp he with rfl | hebot
          · exact Submodule.subset_span (Or.inl rfl)
          · have hbot_sys : sysOf botIdx = {LinEq.contradiction p n} := by
              simp [sysOf, botIdx]
            have hebot' : e ∈ sysOf botIdx := Finset.mem_coe.mp hebot
            rw [hbot_sys, Finset.mem_singleton] at hebot'
            subst hebot'
            have hne_ca : c - a ≠ 0 := by
              rw [boolImage_single] at ha
              rcases Finset.mem_insert.mp ha with rfl | ha1
              · simpa using hc0
              · rw [Finset.mem_singleton] at ha1; subst ha1
                exact sub_ne_zero.mpr hc1
            have hcomb : LinEq.contradiction p n =
                (c - a)⁻¹ • (LinEq.varEq i c - LinEq.mk (Pi.single i 1) a) := by
              ext j
              · simp [LinEq.varEq_coeff]
              · simp [inv_mul_cancel₀ hne_ca]
            rw [hcomb]
            refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_
              (Submodule.subset_span (Or.inl rfl)))
            exact Submodule.subset_span (Or.inr (Or.inr (Finset.mem_coe.mpr
              (by rw [hCeq]; exact Finset.mem_singleton_self _))))
        · by_cases hres : ∃ f : Fin n → ZMod p, ∃ Cs : ZMod p → ResLinNeqClause p n,
              (∀ a : ZMod p, insert (LinEq.mk f a) (Cs a) ∈ π.lines.take k) ∧
              C = Finset.univ.biUnion Cs
          · let f := Classical.choose hres
            let hCs := Classical.choose_spec hres
            let Cs := Classical.choose hCs
            have ⟨hpre, hCeq⟩ := Classical.choose_spec hCs
            let ch : ZMod p → Fin N := fun a ↦
              ⟨(getIdx (hpre a)).1.1, by have := (getIdx (hpre a)).1.2; omega⟩
            refine ⟨(some f, ch, k + 2), le_rfl, fun h ↦ by simp at h,
              fun f' hf' a _ ↦ ?_⟩
            injection hf' with hf'; subst hf'
            refine ⟨Or.inr (getIdx (hpre a)).2.1, ?_⟩
            have hsys_ch : sysOf (ch a) = F ∪ π.lines.get (getIdx (hpre a)).1 := by
              have hlt : (ch a).1 < L := (getIdx (hpre a)).1.2
              simp [sysOf, ch, hlt]
            rw [hsys_ch, (getIdx (hpre a)).2.2, Submodule.span_le]
            rintro e he
            rcases Set.mem_insert_iff.mp he with rfl | heU
            · exact Submodule.subset_span (Or.inl rfl)
            · rcases Finset.mem_union.mp (Finset.mem_coe.mp heU) with heF | heC
              · exact Submodule.subset_span
                  (Or.inr (Or.inl (Finset.mem_coe.mpr heF)))
              · rcases Finset.mem_insert.mp heC with rfl | heCs
                · exact Submodule.subset_span (Or.inl rfl)
                · refine Submodule.subset_span (Or.inr (Or.inr (Finset.mem_coe.mpr ?_)))
                  rw [hCeq]
                  exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, heCs⟩
          · -- Must be Simplification or Linear combination; delegate to premise `m < k`.
            have hdel : ∃ m : Fin L, m.1 < k ∧
                Submodule.span (ZMod p) ((F ∪ π.lines.get m : Finset _) : Set (LinEq p n)) ≤
                Submodule.span (ZMod p) ((F ∪ C : Finset _) : Set (LinEq p n)) := by
              rcases hstep with hmem | hbool' | ⟨c, hc0, hCeq⟩ | hres' |
                ⟨C₁, hC₁, hC₁eq⟩ | ⟨C₁, hC₁, e₁, e₂, C', α, hC₁eq, hCeq⟩
              · exfalso; apply hunsat_k
                obtain ⟨e, heF, b, hb, hCeq⟩ := (mem_eqSetToResLinNeqClauses_iff _ C).mp hmem
                intro hsat
                obtain ⟨x, hx⟩ := (fieldSat_iff _).mp hsat
                have h1 := (LinEq.eval_iff _ _).mp
                  (hx e (Finset.mem_coe.mpr (Finset.mem_union_left _ heF)))
                have h2 := (LinEq.eval_iff _ _).mp
                  (hx (LinEq.mk e.coeff b)
                    (Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp [hCeq]))))
                simp only [LinEq.evalForm_eq_sum] at h1 h2
                exact hb (h2.symm.trans h1)
              · exact absurd hbool' hbool
              · exfalso; apply hunsat_k
                intro hsat
                obtain ⟨x, hx⟩ := (fieldSat_iff _).mp hsat
                have h := (LinEq.eval_iff _ _).mp
                  (hx (LinEq.constEq c)
                    (Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp [hCeq]))))
                simp only [LinEq.evalForm_constEq, LinEq.constEq_rhs] at h
                exact hc0 h.symm
              · exact absurd hres' hres
              · obtain ⟨m, hmk, hm_eq⟩ := getIdx hC₁
                refine ⟨m, hmk, ?_⟩
                rw [hm_eq, hC₁eq, Submodule.span_le]
                rintro e he
                rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with heF | heC₁
                · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _ heF))
                · rcases Finset.mem_insert.mp heC₁ with rfl | heC
                  · exact Submodule.zero_mem _
                  · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _ heC))
              · obtain ⟨m, hmk, hm_eq⟩ := getIdx hC₁
                refine ⟨m, hmk, ?_⟩
                rw [hm_eq, hC₁eq, hCeq, Submodule.span_le]
                rintro e he
                rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with heF | heC₁
                · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _ heF))
                · rcases Finset.mem_insert.mp heC₁ with rfl | heC'
                  · have hsub : (e + α • e₂) - α • e₂ ∈ Submodule.span (ZMod p)
                        ((F ∪ insert (e + α • e₂) (insert e₂ C') : Finset _) : Set (LinEq p n)) :=
                      Submodule.sub_mem _
                        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _
                          (Finset.mem_insert_self _ _))))
                        (Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
                          (Finset.mem_union_right _ (Finset.mem_insert_of_mem
                            (Finset.mem_insert_self _ _))))))
                    exact (show ∀ (x y : LinEq p n) (S : Submodule (ZMod p) (LinEq p n)),
                        x = y → x ∈ S → y ∈ S from fun _ _ _ h hx ↦ h ▸ hx)
                      _ _ _ (by abel) hsub
                  · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _
                      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem heC'))))
            let m := Classical.choose hdel
            have ⟨hmk, hspan_m⟩ := Classical.choose_spec hdel
            obtain ⟨⟨sp, ch, tp⟩, htp, hleaf, hsplit⟩ := rec m.1 hmk m.2
            refine ⟨(sp, ch, tp), by omega, fun hnone hsat_k ↦ ?_, fun f hf a ha ↦ ?_⟩
            · exact hleaf hnone (by
                rw [← fieldSat_span_iff] at hsat_k ⊢
                obtain ⟨x, hx⟩ := (fieldSat_iff _).mp hsat_k
                exact (fieldSat_iff _).mpr ⟨x, fun e he ↦ hx e (hspan_m he)⟩)
            · have ⟨hv_ord, hv_span⟩ := hsplit f hf a ha
              refine ⟨hv_ord.imp id (fun hlt ↦ hlt.trans hmk), hv_span.trans ?_⟩
              rw [Submodule.span_le]
              rintro e (rfl | he)
              · exact Submodule.subset_span (Or.inl rfl)
              · exact Submodule.span_mono (Set.subset_insert _ _)
                  (by
                    rw [← Finset.coe_union]
                    exact hspan_m (Submodule.subset_span (by rwa [Finset.coe_union])))
  -- Assemble the `LinDag` with topological rank `v.1 + 1` for `v < L` and `0` for `botIdx`!
  -- Wait: if node `k` delegates to `m < k`, its children have index `< m < k` (or `botIdx`),
  -- so `topo v := if v.1 < L then v.1 + 1 else 0` STRICTLY DECREASES along EVERY edge!
  let rootIdx : Fin N := ⟨L - 1, by omega⟩
  have hroot_last : π.lines.get ⟨L - 1, by omega⟩ = ∅ := by
    have h := π.conclusion
    rwa [List.getLast_eq_getElem] at h
  refine ⟨{
    numNodes := N
    sys := sysOf
    sys_boolUnsat := fun v ↦ by
      dsimp only [sysOf]
      split_ifs with h
      · exact hline_unsat ⟨v.1, h⟩
      · exact hbot_boolUnsat
    root := rootIdx
    root_sys := by
      have hlt : rootIdx.1 < L := by simp [rootIdx]; omega
      dsimp only [sysOf]
      simp only [hlt, ↓reduceDIte]
      simpa [rootIdx] using congrArg (F ∪ ·) hroot_last
    splitForm := fun v ↦ if h : v.1 < L then (nodeData v.1 h).1.1 else none
    children := fun v a ↦ if h : v.1 < L then (nodeData v.1 h).1.2.1 a else botIdx
    topo := fun v ↦ if v.1 < L then v.1 + 1 else 0
    topo_lt := fun v f a hsp ha ↦ by
      by_cases hv : v.1 < L
      · simp only [hv, ↓reduceDIte, ↓reduceIte] at hsp ⊢
        have hv_ord := ((nodeData v.1 hv).2.2.2 f hsp a ha).1
        rcases hv_ord with hbot | hlt
        · simp [hbot, botIdx]
        · have hltL : ((nodeData v.1 hv).1.2.1 a).1 < L := hlt.trans hv
          simp [hltL]; omega
      · simp [hv] at hsp
    edge_span := fun v f a hsp ha ↦ by
      by_cases hv : v.1 < L
      · simp only [hv, ↓reduceDIte] at hsp ⊢
        have hsp_sub := ((nodeData v.1 hv).2.2.2 f hsp a ha).2
        simpa [sysOf, hv] using hsp_sub
      · simp [hv] at hsp
    leaf_fieldUnsat := fun v hsp ↦ by
      by_cases hv : v.1 < L
      · simp only [hv, ↓reduceDIte] at hsp
        simpa [sysOf, hv] using (nodeData v.1 hv).2.2.1 hsp
      · simpa [sysOf, hv] using hbot_unsat
  }, by rw [LinDag.size_eq, ResLinNeqDeriv.size_eq]⟩

/-- Helper: in `ResLinNeqSeq`, if `e ∈ ⟨S⟩` and `insert e C ∈ l`, derive `S ∪ C` in `≤ |S| + 1`
steps. -/
private theorem resLinNeqSeq_expandSpan {p n : ℕ} [NeZero p] {Φ : Set (ResLinNeqClause p n)}
    {l : List (ResLinNeqClause p n)} (hl : ResLinNeqSeq Φ l) {C : ResLinNeqClause p n}
    (S : Finset (LinEq p n)) (e : LinEq p n)
    (he : e ∈ Submodule.span (ZMod p) (S : Set (LinEq p n)))
    (hmem : insert e C ∈ l) :
    ∃ ladd, ResLinNeqSeq Φ (l ++ ladd) ∧ S ∪ C ∈ l ++ ladd ∧ ladd.length ≤ S.card + 1 := by
  classical
  have hrep : ∃ c : LinEq p n → ZMod p, e = ∑ s ∈ S, c s • s := by
    rw [Submodule.mem_span_finset] at he
    obtain ⟨c, -, hsum⟩ := he
    exact ⟨c, hsum.symm⟩
  obtain ⟨c, hc⟩ := hrep
  have haux : ∀ (T : Finset (LinEq p n)) (R : ResLinNeqClause p n)
      (lcur : List (ResLinNeqClause p n)),
      ResLinNeqSeq Φ lcur → insert (∑ s ∈ T, c s • s) R ∈ lcur →
      ∃ ladd, ResLinNeqSeq Φ (lcur ++ ladd) ∧ T ∪ R ∈ lcur ++ ladd ∧ ladd.length ≤ T.card + 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro R lcur hlcur hcur
      simp only [Finset.sum_empty, Finset.empty_union] at hcur ⊢
      exact ⟨[R], resLinNeqSeq_snoc hlcur
        ((resLinNeqStep_iff _ _ _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨insert 0 R, hcur, rfl⟩)))))), by simp, by simp⟩
    | @insert s T' hs ihT =>
      intro R lcur hlcur hcur
      have hsum_ins : ∑ t ∈ insert s T', c t • t = (∑ t ∈ T', c t • t) + c s • s := by
        rw [Finset.sum_insert hs, add_comm]
      have hlin : (∑ t ∈ insert s T', c t • t) + (-c s) • s = ∑ t ∈ T', c t • t := by
        rw [hsum_ins, neg_smul, add_assoc, add_neg_cancel, add_zero]
      let Cnext : ResLinNeqClause p n := insert (∑ t ∈ T', c t • t) (insert s R)
      have hstep : ResLinNeqStep Φ lcur Cnext := by
        rw [resLinNeqStep_iff]
        refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
          ⟨insert (∑ t ∈ insert s T', c t • t) R, hcur,
            ∑ t ∈ insert s T', c t • t, s, R, -c s, rfl, ?_⟩
        rw [hlin]
      have hl1 : ResLinNeqSeq Φ (lcur ++ [Cnext]) := resLinNeqSeq_snoc hlcur hstep
      obtain ⟨l2, hl2, hmem2, hlen2⟩ := ihT (insert s R) (lcur ++ [Cnext]) hl1
        (List.mem_append_right _ (List.mem_singleton_self _))
      have hunion : T' ∪ insert s R = insert s T' ∪ R := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      rw [hunion] at hmem2
      refine ⟨[Cnext] ++ l2, by simpa [List.append_assoc] using hl2,
        by simpa [List.append_assoc] using hmem2, ?_⟩
      rw [List.length_append, List.length_singleton, Finset.card_insert_of_notMem hs]
      omega
  exact haux S C l hl (hc ▸ hmem)

/-- Helper: if every `e ∈ A` lies in `⟨B⟩` and `A ∈ l`, derive `B` in `≤ A.card * (B.card + 1)`
steps (provided `A` is nonempty, or `A = ∅` already gives `A ⊆ B` — here `A` is 0-1 unsat so `A`
is nonempty, or even simpler: `A ∪ B` when `A = ∅`, wait if `A = ∅` then `∅ ∈ l` directly). -/
private theorem resLinNeqSeq_of_span_subset {p n : ℕ} [NeZero p]
    {Φ : Set (ResLinNeqClause p n)} {l : List (ResLinNeqClause p n)} (hl : ResLinNeqSeq Φ l)
    {A B : Finset (LinEq p n)} (hA : A ∈ l)
    (hsub : ∀ e ∈ A, e ∈ Submodule.span (ZMod p) (B : Set (LinEq p n))) :
    ∃ ladd, ResLinNeqSeq Φ (l ++ ladd) ∧ (A = ∅ ∨ B ∈ l ++ ladd) ∧
      ladd.length ≤ A.card * (B.card + 1) := by
  classical
  by_cases hAne : A.Nonempty
  · -- Replace elements of `A` one by one with `B`: after `k ≥ 1` replacements, the clause is
    -- `B ∪ A_rem`, ending at `B ∪ ∅ = B`!
    obtain ⟨e₀, he₀⟩ := hAne
    let A' := A.erase e₀
    have hA_ins : insert e₀ A' ∈ l := by rwa [Finset.insert_erase he₀]
    obtain ⟨l0, hl0, hB0, hlen0⟩ := resLinNeqSeq_expandSpan hl B e₀ (hsub e₀ he₀) hA_ins
    have hloop : ∀ (R : Finset (LinEq p n)),
        (∀ e ∈ R, e ∈ Submodule.span (ZMod p) (B : Set (LinEq p n))) →
        ∀ (lcur : List (ResLinNeqClause p n)), ResLinNeqSeq Φ lcur → B ∪ R ∈ lcur →
        ∃ ladd, ResLinNeqSeq Φ (lcur ++ ladd) ∧ B ∈ lcur ++ ladd ∧
          ladd.length ≤ R.card * (B.card + 1) := by
      intro R
      induction R using Finset.induction_on with
      | empty =>
        intro _ lcur hlcur hcur
        exact ⟨[], by simpa using hlcur, by simpa using hcur, by simp⟩
      | @insert e R' he ihR =>
        intro hRsub lcur hlcur hcur
        have hcur' : insert e (B ∪ R') ∈ lcur := by
          simpa [Finset.union_insert] using hcur
        obtain ⟨l1, hl1, hmem1, hlen1⟩ :=
          resLinNeqSeq_expandSpan hlcur B e (hRsub e (Finset.mem_insert_self _ _)) hcur'
        have heq : B ∪ (B ∪ R') = B ∪ R' := by ext x; simp
        rw [heq] at hmem1
        obtain ⟨l2, hl2, hmem2, hlen2⟩ :=
          ihR (fun d hd ↦ hRsub d (Finset.mem_insert_of_mem hd)) (lcur ++ l1) hl1 hmem1
        refine ⟨l1 ++ l2, by simpa [List.append_assoc] using hl2,
          by simpa [List.append_assoc] using hmem2, ?_⟩
        rw [List.length_append, Finset.card_insert_of_notMem he, Nat.add_mul, one_mul]
        omega
    obtain ⟨l1, hl1, hB1, hlen1⟩ :=
      hloop A' (fun e he ↦ hsub e (Finset.erase_subset _ _ he)) (l ++ l0) hl0 hB0
    have hcard : A'.card + 1 = A.card := Finset.card_erase_add_one he₀
    refine ⟨l0 ++ l1, by simpa [List.append_assoc] using hl1,
      Or.inr (by simpa [List.append_assoc] using hB1), ?_⟩
    rw [List.length_append, ← hcard, Nat.add_mul, one_mul]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne
    exact ⟨[], by simpa using hl, Or.inl hAne, by simp⟩

/-- **Proposition `\ref{peq}` (`gacr.tex:537-539`, reverse direction)**: every `LinDags^(p)`
refutation `T` of a finite system `F` (over prime `p`) translates into a `Res(lin^≠_{𝔽_p})`
refutation of `F` of polynomial size in `T.size`, the maximum node system size, and `p * 2 ^ p`. -/
theorem resLinNeq_of_linDag {p n : ℕ} [Fact p.Prime] {F : Finset (LinEq p n)}
    (T : LinDag p n F) :
    ∃ π : ResLinNeqRefutation (eqSetToResLinNeqClauses (F : Set (LinEq p n))),
      π.size ≤ T.size * (p * ((Finset.univ.sup fun v ↦ (T.sys v).card) + 2) *
        ((Finset.univ.sup fun v ↦ (T.sys v).card) + 2) + p * ((p + 3) * 2 ^ p) + 3) +
        F.card * p + 1 := by
  classical
  let Φ := eqSetToResLinNeqClauses (F : Set (LinEq p n))
  let M : ℕ := Finset.univ.sup fun v : Fin T.numNodes ↦ (T.sys v).card
  have hM : ∀ v : Fin T.numNodes, (T.sys v).card ≤ M := fun v ↦
    Finset.le_sup (f := fun v : Fin T.numNodes ↦ (T.sys v).card) (Finset.mem_univ v)
  let Bstep : ℕ := p * (M + 2) * (M + 2) + p * ((p + 3) * 2 ^ p) + 3
  -- Build a `ResLinNeqSeq` covering all nodes with `T.topo v < k` (or deriving `∅` early!).
  have hbuild : ∀ k : ℕ, ∃ l : List (ResLinNeqClause p n), ResLinNeqSeq Φ l ∧
      (∅ ∈ l ∨ ∀ v : Fin T.numNodes, T.topo v < k → T.sys v ∈ l) ∧
      l.length ≤ (Finset.univ.filter fun v : Fin T.numNodes ↦ T.topo v < k).card * Bstep := by
    intro k
    induction k with
    | zero =>
      exact ⟨[], (resLinNeqSeq_iff _ _).mpr fun i ↦ absurd i.2 (by simp),
        Or.inr fun _ h ↦ by omega, by simp⟩
    | succ k ih =>
      obtain ⟨l0, hl0, hcov0, hlen0⟩ := ih
      rcases hcov0 with hempty0 | hprev0
      · refine ⟨l0, hl0, Or.inl hempty0, hlen0.trans (Nat.mul_le_mul_right _ ?_)⟩
        exact Finset.card_le_card fun v hv ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; omega
      · -- Process all nodes in layer `L_k := {v | T.topo v = k}` one by one.
        let Lk : Finset (Fin T.numNodes) := Finset.univ.filter fun v ↦ T.topo v = k
        have hlayer : ∀ (S : Finset (Fin T.numNodes)), S ⊆ Lk →
            ∃ ladd, ResLinNeqSeq Φ (l0 ++ ladd) ∧
              (∅ ∈ l0 ++ ladd ∨ ∀ v ∈ S, T.sys v ∈ l0 ++ ladd) ∧
              ladd.length ≤ S.card * Bstep := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
            intro _
            exact ⟨[], by simpa using hl0,
              Or.inr fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩
          | @insert v S' hv ihS =>
            intro hsub
            obtain ⟨l1, hl1, hcov1, hlen1⟩ := ihS ((Finset.subset_insert _ _).trans hsub)
            rcases hcov1 with hempty1 | hS'1
            · refine ⟨l1, hl1, Or.inl hempty1, ?_⟩
              rw [Finset.card_insert_of_notMem hv, Nat.add_mul, one_mul]; omega
            · have hv_topo : T.topo v = k :=
                (Finset.mem_filter.mp (hsub (Finset.mem_insert_self _ _))).2
              -- Derive `T.sys v` (or `∅`) from `l0 ++ l1` in `≤ Bstep` steps!
              suffices ∃ l2, ResLinNeqSeq Φ ((l0 ++ l1) ++ l2) ∧
                  (∅ ∈ (l0 ++ l1) ++ l2 ∨ T.sys v ∈ (l0 ++ l1) ++ l2) ∧ l2.length ≤ Bstep by
                obtain ⟨l2, hl2, hv2, hlen2⟩ := this
                refine ⟨l1 ++ l2, by simpa [List.append_assoc] using hl2, ?_, ?_⟩
                · rcases hv2 with hem | hvm
                  · exact Or.inl (by simpa [List.append_assoc] using hem)
                  · refine Or.inr fun u hu ↦ ?_
                    rcases Finset.mem_insert.mp hu with rfl | hu'
                    · simpa [List.append_assoc] using hvm
                    · simpa [List.append_assoc] using List.mem_append_left l2 (hS'1 u hu')
                · rw [List.length_append, Finset.card_insert_of_notMem hv, Nat.add_mul, one_mul]
                  omega
              cases hsp : T.splitForm v with
              | none =>
                -- Terminal leaf: `0 = 1 ∈ span (T.sys v)`.
                have hcontra : LinEq.contradiction p n ∈
                    Submodule.span (ZMod p) (T.sys v : Set (LinEq p n)) := by
                  rw [← not_fieldSat_submodule_iff]
                  intro hsat
                  exact T.leaf_fieldUnsat v hsp ((fieldSat_span_iff _).mp hsat)
                have h01 : ({LinEq.contradiction p n} : ResLinNeqClause p n) =
                    {LinEq.constEq (1 : ZMod p)} := by
                  rw [LinEq.constEq_one_eq_contradiction]
                have hconst := resLinNeqSeq_snoc hl1
                  ((resLinNeqStep_iff _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨1, one_ne_zero, h01⟩))))
                obtain ⟨l2, hl2, hsys2, hlen2⟩ := resLinNeqSeq_expandSpan (C := ∅) hconst (T.sys v)
                  (LinEq.contradiction p n) hcontra (by simp)
                refine ⟨[{LinEq.contradiction p n}] ++ l2, by simpa [List.append_assoc] using hl2,
                  Or.inr (by simpa [List.append_assoc] using hsys2), ?_⟩
                have hvM := hM v
                simp only [List.length_append, List.length_singleton, Bstep]
                have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
                have hle1 : M + 2 ≤ p * (M + 2) := Nat.le_mul_of_pos_left _ hp1
                have hle2 : p * (M + 2) ≤ p * (M + 2) * (M + 2) :=
                  Nat.le_mul_of_pos_right _ (by omega)
                omega
              | some f =>
                -- Splitting node on `f`: prepare premises for every `a : ZMod p`.
                have hprems : ∀ (A : Finset (ZMod p)),
                    ∃ l2, ResLinNeqSeq Φ ((l0 ++ l1) ++ l2) ∧
                      (∅ ∈ (l0 ++ l1) ++ l2 ∨
                        ∀ a ∈ A, insert (LinEq.mk f a) (if a ∈ boolImage p f then T.sys v else ∅) ∈
                          (l0 ++ l1) ++ l2) ∧
                      l2.length ≤ A.card * ((M + 2) * (M + 2) + (p + 3) * 2 ^ p) := by
                  intro A
                  induction A using Finset.induction_on with
                  | empty =>
                    exact ⟨[], by simpa using hl1,
                      Or.inr fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩
                  | @insert a A' ha ihA =>
                    obtain ⟨l2, hl2, hcov2, hlen2⟩ := ihA
                    rcases hcov2 with hem2 | hA'2
                    · refine ⟨l2, hl2, Or.inl hem2, ?_⟩
                      rw [Finset.card_insert_of_notMem ha, Nat.add_mul, one_mul]; omega
                    · by_cases ha_img : a ∈ boolImage p f
                      · have hlt : T.topo (T.children v a) < k :=
                          hv_topo ▸ T.topo_lt v f a hsp ha_img
                        have hch_mem : T.sys (T.children v a) ∈ (l0 ++ l1) ++ l2 :=
                          List.mem_append_left _ (List.mem_append_left _ (hprev0 _ hlt))
                        have hspan_sub : ∀ e ∈ T.sys (T.children v a),
                            e ∈ Submodule.span (ZMod p)
                              ((insert (LinEq.mk f a) (T.sys v) : Finset _) : Set (LinEq p n)) := by
                          intro e he
                          have hle := T.edge_span v f a hsp ha_img
                          rw [Finset.coe_insert]
                          exact hle (Submodule.subset_span (Or.inr he))
                        obtain ⟨l3, hl3, hres3, hlen3⟩ :=
                          resLinNeqSeq_of_span_subset hl2 hch_mem hspan_sub
                        have hcard_ch : (T.sys (T.children v a)).card ≤ M := hM _
                        have hcard_ins : (insert (LinEq.mk f a) (T.sys v)).card ≤ M + 1 :=
                          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hM v) 1)
                        have hmul3 : (T.sys (T.children v a)).card *
                            ((insert (LinEq.mk f a) (T.sys v)).card + 1) ≤ (M + 2) * (M + 2) :=
                          Nat.mul_le_mul (by omega) (by omega)
                        refine ⟨l2 ++ l3, by simpa [List.append_assoc] using hl3, ?_, ?_⟩
                        · rcases hres3 with hch_empty | hins3
                          · rw [hch_empty] at hch_mem
                            exact Or.inl (by simpa [List.append_assoc] using
                              List.mem_append_left l3 hch_mem)
                          · refine Or.inr fun b hb ↦ ?_
                            rcases Finset.mem_insert.mp hb with rfl | hb'
                            · simpa [ha_img, List.append_assoc] using hins3
                            · simpa [List.append_assoc] using List.mem_append_left l3 (hA'2 b hb')
                        · rw [List.length_append, Finset.card_insert_of_notMem ha, Nat.add_mul,
                            one_mul]
                          omega
                      · have hwt : hammingNorm f ≤ p := by
                          by_contra hgt; push Not at hgt
                          obtain ⟨x, hx⟩ :=
                            exists_boolVec_eval_eq_of_weight_ge (by omega : p - 1 ≤ hammingNorm f) a
                          exact ha_img ((mem_boolImage_iff f a).mpr ⟨x, hx⟩)
                        obtain ⟨t, ht⟩ := treeResLinNeq_notMem_boolImage Φ p f hwt a ha_img
                        obtain ⟨l3, hl3, hmem3, hlen3⟩ := resLinNeqSeq_of_tree hl2 t
                        refine ⟨l2 ++ l3, by simpa [List.append_assoc] using hl3,
                          Or.inr fun b hb ↦ ?_, ?_⟩
                        · rcases Finset.mem_insert.mp hb with rfl | hb'
                          · simpa [ha_img, List.append_assoc] using hmem3
                          · simpa [List.append_assoc] using List.mem_append_left l3 (hA'2 b hb')
                        · rw [List.length_append, Finset.card_insert_of_notMem ha, Nat.add_mul,
                            one_mul]
                          omega
                obtain ⟨l2, hl2, hcov2, hlen2⟩ := hprems Finset.univ
                rcases hcov2 with hem2 | hall2
                · refine ⟨l2, hl2, Or.inl hem2, ?_⟩
                  have hcard_u : (Finset.univ : Finset (ZMod p)).card = p := by
                    rw [Finset.card_univ, ZMod.card]
                  rw [hcard_u] at hlen2
                  simp only [Bstep]
                  have heq_mul : p * ((M + 2) * (M + 2) + (p + 3) * 2 ^ p) =
                      p * (M + 2) * (M + 2) + p * ((p + 3) * 2 ^ p) := by ring
                  omega
                · let Cs : ZMod p → ResLinNeqClause p n :=
                    fun a ↦ if a ∈ boolImage p f then T.sys v else ∅
                  have hbiU : Finset.univ.biUnion Cs = T.sys v := by
                    ext e
                    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Cs]
                    constructor
                    · rintro ⟨a, ha⟩
                      split_ifs at ha with h
                      · exact ha
                      · exact absurd ha (Finset.notMem_empty _)
                    · intro he; exact ⟨0, by simp [zero_mem_boolImage, he]⟩
                  have hres_step : ResLinNeqStep Φ ((l0 ++ l1) ++ l2) (T.sys v) :=
                    (resLinNeqStep_iff _ _ _).mpr
                      (Or.inr (Or.inr (Or.inr (Or.inl ⟨f, Cs, fun a ↦ hall2 a (Finset.mem_univ a),
                        hbiU.symm⟩))))
                  have hl3 := resLinNeqSeq_snoc hl2 hres_step
                  refine ⟨l2 ++ [T.sys v], by simpa [List.append_assoc] using hl3,
                    Or.inr (by simp), ?_⟩
                  have hcard_u : (Finset.univ : Finset (ZMod p)).card = p := by
                    rw [Finset.card_univ, ZMod.card]
                  rw [hcard_u] at hlen2
                  simp only [List.length_append, List.length_singleton, Bstep]
                  have heq_mul : p * ((M + 2) * (M + 2) + (p + 3) * 2 ^ p) =
                      p * (M + 2) * (M + 2) + p * ((p + 3) * 2 ^ p) := by ring
                  omega
        obtain ⟨ladd, hladd, hcov_add, hlen_add⟩ := hlayer Lk (Finset.Subset.refl _)
        have hdisj : Disjoint (Finset.univ.filter fun v : Fin T.numNodes ↦ T.topo v < k) Lk := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          simp only [Lk, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
          omega
        have hunion : (Finset.univ.filter fun v : Fin T.numNodes ↦ T.topo v < k) ∪ Lk =
            Finset.univ.filter fun v : Fin T.numNodes ↦ T.topo v < k + 1 := by
          ext v; simp only [Lk, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hcard_sum : (Finset.univ.filter fun v : Fin T.numNodes ↦ T.topo v < k).card + Lk.card =
            (Finset.univ.filter fun v : Fin T.numNodes ↦ T.topo v < k + 1).card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        refine ⟨l0 ++ ladd, hladd, ?_, ?_⟩
        · rcases hcov_add with hem | hLk
          · exact Or.inl hem
          · refine Or.inr fun v hv ↦ ?_
            by_cases hlt : T.topo v < k
            · exact List.mem_append_left _ (hprev0 v hlt)
            · exact hLk v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
        · rw [List.length_append, ← hcard_sum, Nat.add_mul]
          omega
  let Kmax : ℕ := (Finset.univ.sup T.topo) + 1
  obtain ⟨l, hl, hcov, hlen⟩ := hbuild Kmax
  have hcard_le_size :
      (Finset.univ.filter fun v : Fin T.numNodes ↦ T.topo v < Kmax).card ≤ T.size := by
    calc (Finset.univ.filter fun v : Fin T.numNodes ↦ T.topo v < Kmax).card
        ≤ (Finset.univ : Finset (Fin T.numNodes)).card := Finset.card_le_univ _
      _ = T.size := by simp [LinDag.size_eq]
  -- Either `∅ ∈ l` already, or `F = T.sys T.root ∈ l` and we resolve `F` in `≤ F.card * p` steps.
  have hfin : ∃ l', ResLinNeqSeq Φ l' ∧ ∅ ∈ l' ∧ l'.length ≤ T.size * Bstep + F.card * p := by
    rcases hcov with hem | hall
    · exact ⟨l, hl, hem, by nlinarith⟩
    · have hF_mem : F ∈ l := by
        have hrt : T.topo T.root < Kmax :=
          Nat.lt_succ_of_le (Finset.le_sup (f := T.topo) (Finset.mem_univ T.root))
        simpa [T.root_sys] using hall T.root hrt
      have helimF : ∀ (R : Finset (LinEq p n)), R ⊆ F →
          ∀ (lcur : List (ResLinNeqClause p n)), ResLinNeqSeq Φ lcur → R ∈ lcur →
          ∃ ladd, ResLinNeqSeq Φ (lcur ++ ladd) ∧ ∅ ∈ lcur ++ ladd ∧ ladd.length ≤ R.card * p := by
        intro R
        induction R using Finset.induction_on with
        | empty =>
          intro _ lcur hlcur hcur
          exact ⟨[], by simpa using hlcur, by simpa using hcur, by simp⟩
        | @insert e R' he ihR =>
          intro hsub lcur hlcur hcur
          have heF : e ∈ F := hsub (Finset.mem_insert_self _ _)
          -- Emit the `p - 1` unit axioms `{LinEq.mk e.coeff b}` (`b ≠ e.rhs`), then resolve.
          have hax : ∀ (S : Finset (ZMod p)), e.rhs ∉ S →
              ∃ l1, ResLinNeqSeq Φ (lcur ++ l1) ∧
                (∀ b ∈ S, ({LinEq.mk e.coeff b} : ResLinNeqClause p n) ∈ lcur ++ l1) ∧
                l1.length ≤ S.card := by
            intro S
            induction S using Finset.induction_on with
            | empty =>
              intro _
              exact ⟨[], by simpa using hlcur, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩
            | @insert b S' hb ihS =>
              intro hnot
              have hne : b ≠ e.rhs := fun h ↦ hnot (h ▸ Finset.mem_insert_self _ _)
              obtain ⟨l1, hl1, hmem1, hlen1⟩ :=
                ihS (fun h ↦ hnot (Finset.mem_insert_of_mem h))
              have hstep := resLinNeqSeq_snoc hl1
                ((resLinNeqStep_iff _ _ _).mpr
                  (Or.inl ((mem_eqSetToResLinNeqClauses_iff _ _).mpr ⟨e, heF, b, hne, rfl⟩)))
              refine ⟨l1 ++ [{LinEq.mk e.coeff b}], by simpa [List.append_assoc] using hstep,
                fun c hc ↦ ?_, ?_⟩
              · rcases Finset.mem_insert.mp hc with rfl | hc'
                · simp
                · simpa [List.append_assoc] using
                    List.mem_append_left [{LinEq.mk e.coeff b}] (hmem1 c hc')
              · rw [List.length_append, List.length_singleton, Finset.card_insert_of_notMem hb]
                omega
          obtain ⟨l1, hl1, hmem1, hlen1⟩ :=
            hax (Finset.univ.erase e.rhs) (Finset.notMem_erase _ _)
          let Cs : ZMod p → ResLinNeqClause p n := fun b ↦ if b = e.rhs then R' else ∅
          have hbiU : Finset.univ.biUnion Cs = R' := by
            ext x
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Cs]
            constructor
            · rintro ⟨b, hb⟩
              split_ifs at hb with h
              · exact hb
              · exact absurd hb (Finset.notMem_empty _)
            · intro hx; exact ⟨e.rhs, by simp [hx]⟩
          have hres := resLinNeqSeq_snoc hl1
            ((resLinNeqStep_iff _ _ _).mpr
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨e.coeff, Cs, fun b ↦ by
                by_cases hb : b = e.rhs
                · subst hb
                  simpa [Cs] using List.mem_append_left l1 hcur
                · simpa [Cs, hb] using hmem1 b (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩),
                hbiU.symm⟩)))))
          obtain ⟨l2, hl2, hem2, hlen2⟩ :=
            ihR ((Finset.subset_insert _ _).trans hsub) ((lcur ++ l1) ++ [R']) hres
              (List.mem_append_right _ (List.mem_singleton_self _))
          have herase_card : (Finset.univ.erase e.rhs).card + 1 = p := by
            rw [Finset.card_erase_add_one (Finset.mem_univ e.rhs), Finset.card_univ, ZMod.card]
          refine ⟨l1 ++ [R'] ++ l2, by simpa [List.append_assoc] using hl2,
            by simpa [List.append_assoc] using hem2, ?_⟩
          simp only [List.length_append, List.length_singleton, Finset.card_insert_of_notMem he,
            Nat.add_mul, one_mul]
          omega
      obtain ⟨ladd, hladd, hem, hlen_add⟩ := helimF F (Finset.Subset.refl F) l hl hF_mem
      refine ⟨l ++ ladd, hladd, hem, ?_⟩
      rw [List.length_append]
      have : (Finset.univ.filter fun v : Fin T.numNodes ↦ T.topo v < Kmax).card * Bstep ≤
          T.size * Bstep := Nat.mul_le_mul_right Bstep hcard_le_size
      omega
  obtain ⟨l', hl', hem', hlen'⟩ := hfin
  obtain ⟨i₀, hi₀⟩ := List.mem_iff_get.mp hem'
  let lfin := l'.take (i₀.1 + 1)
  have hlfin_ne : lfin ≠ [] := by
    intro h0
    have : lfin.length = 0 := by simp [h0]
    simp only [lfin, List.length_take] at this
    omega
  have hlfin_valid : ResLinNeqSeq Φ lfin := by
    rw [resLinNeqSeq_iff]
    intro ⟨j, hj⟩
    have hj_l : j < l'.length := by simp only [lfin, List.length_take] at hj; omega
    have htake : lfin.take j = l'.take j := by
      simp only [lfin, List.take_take]
      congr 1; simp only [lfin, List.length_take] at hj; omega
    have hget : lfin.get ⟨j, hj⟩ = l'.get ⟨j, hj_l⟩ := by simp [lfin, List.get_eq_getElem]
    rw [htake, hget]
    exact (resLinNeqSeq_iff _ _).mp hl' ⟨j, hj_l⟩
  have hlfin_last : lfin.getLast hlfin_ne = ∅ := by
    rw [List.getLast_eq_getElem]
    have hlen_fin : lfin.length = i₀.1 + 1 := by simp only [lfin, List.length_take]; omega
    simpa [lfin, hlen_fin, List.get_eq_getElem] using hi₀
  refine ⟨⟨lfin, hlfin_ne, hlfin_valid, hlfin_last⟩, ?_⟩
  rw [ResLinNeqDeriv.size_eq]
  exact ((List.length_take_le' (i₀.1 + 1) l').trans hlen').trans (Nat.le_succ _)

end Papers.arxiv_2202_08214
