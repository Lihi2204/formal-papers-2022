module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Sankar, "Homotopy and the Homomorphism
   Threshold of Odd Cycles", arXiv:2206.07525v1, https://arxiv.org/abs/2206.07525.
   Copyright © 2022 Maya Sankar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2206_07525.BorsukCap
public import Papers.arxiv_2206_07525.Homotopy
public import Papers.arxiv_2206_07525.Invariants

import PaperLib.Geometry.Sphere.Slerp

/-!
# Complete-Graph Simple Connectedness, Piecewise SLERP Paths, and Walk Grid Homotopies

Formalization under standard Lean axioms of the geometric and combinatorial homotopy building
blocks for §5 (`\label{prop:approx-simp-conn}`) of Maya Sankar, *Homotopy and the Homomorphism
Threshold of Odd Cycles* (`arXiv:2206.07525v1`): discrete simple connectedness of complete graphs
on `≠ 3` vertices (`isSimplyConnected_top_of_card_ne_three`, `isSimplyConnected_top_of_even_card`),
piecewise spherical geodesic paths (`piecewiseSlerp`), cross-adjacency ladder homotopies
(`walk_homotopic_of_getVert_cross`), parity-preserving contractions, and refined `I`-grids
(`exists_refined_unitInterval_grid`).

## Source correspondence

* `main.tex`, Section 5 (proof of Proposition 5.6,
  `\label{prop:approx-simp-conn}`, lines 817–866): `isSimplyConnected_top_of_card_ne_three`,
  `isSimplyConnected_top_of_even_card`, `piecewiseSlerp`, `sphereAngle_piecewiseSlerp_add`,
  `walk_homotopic_of_getVert_cross`, `borsukApproxWalk_contract_even`,
  `borsukApproxWalk_contract_odd`, `exists_refined_unitInterval_grid`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_07525

open SimpleGraph
open scoped unitInterval

noncomputable section
/-! ### 3. Complete Graphs and Simple Connectedness (`prop:approx-simp-conn`) -/
private lemma exists_ne_three_of_enatCard_ne_three {V : Type*} (hV : ENat.card V ≠ 3)
    {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : ∃ z : V, z ≠ a ∧ z ≠ b ∧ z ≠ c := by
  by_contra hnot; push Not at hnot; let f : Fin 3 → V := ![a, b, c]
  have hinj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f, Ne.symm]
  have hsurj : Function.Surjective f := fun z ↦ by
    rcases eq_or_ne z a with rfl | hza; · exact ⟨0, rfl⟩
    · rcases eq_or_ne z b with rfl | hzb; · exact ⟨1, rfl⟩
      · exact ⟨2, by simp [f, (hnot z hza hzb).symm]⟩
  exact hV (by simpa using (ENat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm)
private lemma top_walk_homotopic_shorten {V : Type*} (hV : ENat.card V ≠ 3) :
    ∀ {u v : V} (P : (⊤ : SimpleGraph V).Walk u v), 4 ≤ P.length →
      ∃ P' : (⊤ : SimpleGraph V).Walk u v, P'.length + 2 = P.length ∧ Homotopic P P' := by
  intro u v P hlen
  cases P with | nil => simp at hlen | @cons u a _ h₁ P₁ =>
  cases P₁ with | nil => simp at hlen | @cons _ b _ h₂ P₂ =>
  cases P₂ with | nil => simp at hlen | @cons _ c _ h₃ P₃ =>
  cases P₃ with | nil => simp at hlen | @cons _ d _ h₄ rest =>
  have ha : u ≠ a := (SimpleGraph.top_adj u a).mp h₁
  have hb : a ≠ b := (SimpleGraph.top_adj a b).mp h₂
  have hc : b ≠ c := (SimpleGraph.top_adj b c).mp h₃
  have hd : c ≠ d := (SimpleGraph.top_adj c d).mp h₄
  by_cases hbu : b = u
  · subst b; obtain rfl : h₂ = h₁.symm := Subsingleton.elim _ _
    exact ⟨.cons h₃ (.cons h₄ rest), by simp,
      (HomotopicStep.del Walk.nil (.cons h₃ (.cons h₄ rest)) h₁).to_homotopic⟩
  · by_cases hca : c = a
    · subst c; obtain rfl : h₃ = h₂.symm := Subsingleton.elim _ _
      exact ⟨.cons h₁ (.cons h₄ rest), by simp, by simpa [Walk.cons_append] using
        (HomotopicStep.del (.cons h₁ Walk.nil) (.cons h₄ rest) h₂).to_homotopic⟩
    · by_cases hdb : d = b
      · subst d; obtain rfl : h₄ = h₃.symm := Subsingleton.elim _ _
        exact ⟨.cons h₁ (.cons h₂ rest), by simp, by simpa [Walk.cons_append] using
          (HomotopicStep.del (.cons h₁ (.cons h₂ Walk.nil)) rest h₃).to_homotopic⟩
      · by_cases hcu : c = u
        · subst c; by_cases hda : d = a
          · subst d
            obtain ⟨z, hzu, hza, hzb⟩ := exists_ne_three_of_enatCard_ne_three hV ha hb hc
            have hbz : (⊤ : SimpleGraph V).Adj b z := (SimpleGraph.top_adj b z).mpr hzb.symm
            have hza' : (⊤ : SimpleGraph V).Adj z a := (SimpleGraph.top_adj z a).mpr hza
            have huz : (⊤ : SimpleGraph V).Adj u z := (SimpleGraph.top_adj u z).mpr hzu.symm
            have s₁ := HomotopicStep.sub (.cons h₁ (.cons h₂ Walk.nil)) rest h₃ h₄ hbz hza'
            have s₂ := HomotopicStep.sub (.cons h₁ Walk.nil) (.cons hza' rest) h₂ hbz h₁.symm huz
            have s₃ := HomotopicStep.del Walk.nil (.cons huz (.cons hza' rest)) h₁
            exact ⟨.cons huz (.cons hza' rest), by simp,
              Homotopic.trans (P₂ := .cons h₁ (.cons h₂ (.cons hbz (.cons hza' rest))))
                (by simpa [Walk.cons_append] using s₁.to_homotopic)
                (Homotopic.trans (P₂ := .cons h₁ (.cons h₁.symm (.cons huz (.cons hza' rest))))
                  (by simpa [Walk.cons_append] using s₂.to_homotopic)
                  (by simpa [Walk.cons_append] using s₃.to_homotopic))⟩
          · have had : (⊤ : SimpleGraph V).Adj a d := (SimpleGraph.top_adj a d).mpr (Ne.symm hda)
            have s₁ := HomotopicStep.sub (.cons h₁ Walk.nil) (.cons h₄ rest) h₂ h₃ had h₄.symm
            have s₂ := HomotopicStep.del (.cons h₁ (.cons had Walk.nil)) rest h₄.symm
            exact ⟨.cons h₁ (.cons had rest), by simp,
              Homotopic.trans (P₂ := .cons h₁ (.cons had (.cons h₄.symm (.cons h₄ rest))))
                (by simpa [Walk.cons_append] using s₁.to_homotopic)
                (by simpa [Walk.cons_append] using s₂.to_homotopic)⟩
        · have huc : (⊤ : SimpleGraph V).Adj u c := (SimpleGraph.top_adj u c).mpr (Ne.symm hcu)
          have s₁ := HomotopicStep.sub Walk.nil (.cons h₃ (.cons h₄ rest)) h₁ h₂ huc h₃.symm
          have s₂ := HomotopicStep.del (.cons huc Walk.nil) (.cons h₄ rest) h₃.symm
          exact ⟨.cons huc (.cons h₄ rest), by simp,
            Homotopic.trans (P₂ := .cons huc (.cons h₃.symm (.cons h₃ (.cons h₄ rest))))
              (by simpa [Walk.cons_append] using s₁.to_homotopic)
              (by simpa [Walk.cons_append] using s₂.to_homotopic)⟩
private lemma top_even_closedWalk_homotopic_nil {V : Type*} (hV : ENat.card V ≠ 3) :
    ∀ (m : ℕ) {u : V} (C : (⊤ : SimpleGraph V).Walk u u),
      C.length = m → Even C.length → Homotopic C Walk.nil := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro u C hlen heven; rcases lt_or_ge m 4 with hlt | hge
    · cases C with
      | nil => exact Homotopic.refl _
      | @cons _ a _ h₁ C₁ =>
        cases C₁ with
        | nil => simp at heven
        | @cons _ b _ h₂ C₂ =>
          cases C₂ with
          | nil =>
            obtain rfl : h₂ = h₁.symm := Subsingleton.elim _ _
            simpa using
              (HomotopicStep.del (Walk.nil : (⊤ : SimpleGraph V).Walk u u) Walk.nil h₁).to_homotopic
          | @cons _ c _ h₃ C₃ =>
            simp only [Walk.length_cons] at heven hlen; obtain ⟨k, hk⟩ := heven; omega
    · obtain ⟨C', hC'len, hhom⟩ := top_walk_homotopic_shorten hV C (hlen ▸ hge)
      have hC'even : Even C'.length := by rw [Nat.even_iff] at heven ⊢; omega
      exact hhom.trans (ih C'.length (by omega) C' rfl hC'even)
/-- Any nonempty complete graph on `ENat.card V ≠ 3` vertices is discretely simply connected. -/
theorem isSimplyConnected_top_of_card_ne_three {V : Type*} [Nonempty V] (hV : ENat.card V ≠ 3) :
    IsSimplyConnected (⊤ : SimpleGraph V) := by
  rw [isSimplyConnected_def]; refine ⟨⟨fun u v ↦ ?_⟩, fun u v P P' hmod ↦ ?_⟩
  · rcases eq_or_ne u v with rfl | huv
    · exact ⟨Walk.nil⟩
    · exact ⟨Walk.cons ((SimpleGraph.top_adj u v).mpr huv) Walk.nil⟩
  · have heven : Even (P.append P'.reverse).length := by
      rw [Walk.length_append, Walk.length_reverse, Nat.even_iff]; omega
    have hnil := top_even_closedWalk_homotopic_nil hV _ (P.append P'.reverse) rfl heven
    have h1 : Homotopic P (P.append (P'.reverse.append P')) := by
      simpa only [Walk.append_nil] using (Homotopic.reverse_append P').symm.append_left P
    have h2 : Homotopic ((P.append P'.reverse).append P') P' := by
      simpa only [Walk.nil_append] using hnil.append_right P'
    exact h1.trans (by simpa only [Walk.append_assoc] using h2)
/-- Finite-type wrapper for `isSimplyConnected_top_of_card_ne_three`. -/
theorem isSimplyConnected_top_of_fintype_card_ne_three {V : Type*} [Nonempty V] [Fintype V]
    (hV : Fintype.card V ≠ 3) : IsSimplyConnected (⊤ : SimpleGraph V) :=
  isSimplyConnected_top_of_card_ne_three (by simpa using ENat.natCast_inj.not.mpr hV)
/-- Any nonempty complete graph on an even number of vertices is discretely simply connected. -/
theorem isSimplyConnected_top_of_even_card {V : Type*} [Nonempty V] [Fintype V]
    (hV : Even (Fintype.card V)) : IsSimplyConnected (⊤ : SimpleGraph V) :=
  isSimplyConnected_top_of_fintype_card_ne_three fun h3 ↦ by
    rw [h3] at hV; exact Nat.not_even_iff_odd.mpr (by decide) hV
/-- A finite set admitting a fixed-point-free involution has even cardinality. -/
lemma even_card_of_involutive_ne {α : Type*} (S : Finset α)
    (inv : α → α) (hmem : ∀ x ∈ S, inv x ∈ S) (hinv : ∀ x ∈ S, inv (inv x) = x)
    (hne : ∀ x ∈ S, inv x ≠ x) : Even S.card := by
  classical
  induction S using Finset.strongInduction with | H S ih =>
  rcases Finset.eq_empty_or_nonempty S with hS | ⟨a, ha⟩
  · simp [hS]
  · let S' := (S.erase a).erase (inv a)
    have hev : Even S'.card := ih S'
      ((Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset ha))
      (fun x hx ↦ by
        have hx1 := Finset.mem_erase.mp hx
        have hx2 := Finset.mem_erase.mp hx1.2
        exact Finset.mem_erase.mpr ⟨fun h ↦ hx2.1 (by rw [← hinv x hx2.2, h, hinv a ha]),
          Finset.mem_erase.mpr ⟨fun h ↦ hx1.1 (by rw [← hinv x hx2.2, h]), hmem x hx2.2⟩⟩)
      (fun x hx ↦ hinv x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
      (fun x hx ↦ hne x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
    have hcard : S.card = S'.card + 2 := by
      dsimp [S']; rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne a ha, hmem a ha⟩),
        Finset.card_erase_of_mem ha]
      have : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨a, ha, inv a, hmem a ha, (hne a ha).symm⟩; omega
    rw [hcard]; exact hev.add ⟨1, rfl⟩
private lemma ne_neg_of_sphereAngle_lt_pi {n : ℕ} {x y : Sphere n} (h : sphereAngle x y < Real.pi) :
    x ≠ -y := fun heq ↦ by subst heq; rw [sphereAngle_neg_self] at h; exact lt_irrefl _ h
/-- `borsukAlt k x` depends only on `k % 2`. -/
lemma borsukAlt_eq_of_mod_eq {n : ℕ} {k m : ℕ} (h : k % 2 = m % 2) (x : Sphere n) :
    borsukAlt k x = borsukAlt m x := by rw [borsukAlt_def, borsukAlt_def, h]
private def piecewiseSlerpFun {n : ℕ} (k : ℕ) (v : Fin (k + 1) → Sphere n) (t : I) : Sphere n :=
  if hk : k = 0 then v 0 else if ht : (t : ℝ) = 1 then v (Fin.last k) else
    let i : ℕ := min ⌊(k : ℝ) * (t : ℝ)⌋₊ (k - 1)
    Metric.slerp (v ⟨i, by omega⟩) (v ⟨i + 1, by omega⟩) ((k : ℝ) * (t : ℝ) - (i : ℝ))
private lemma piecewiseSlerpFun_eq_on_piece {n : ℕ} {k : ℕ} (hk : 0 < k)
    (v : Fin (k + 1) → Sphere n) (hv : ∀ i : Fin k, sphereAngle (v i.castSucc) (v i.succ) < Real.pi)
    (i : Fin k) {t : I} (ht : (t : ℝ) ∈ Set.Icc ((i.1 : ℝ) / k) (((i.1 : ℝ) + 1) / k)) :
    piecewiseSlerpFun k v t =
      Metric.slerp (v i.castSucc) (v i.succ) ((k : ℝ) * (t : ℝ) - (i.1 : ℝ)) := by
  have hk_ne : k ≠ 0 := hk.ne'; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hne_neg : v i.castSucc ≠ -(v i.succ) := ne_neg_of_sphereAngle_lt_pi (hv i)
  rcases ht.2.eq_or_lt with heq | hlt
  · have harg : (k : ℝ) * (t : ℝ) - (i.1 : ℝ) = 1 := by rw [heq]; field_simp; ring
    rw [harg, Metric.slerp_one hne_neg]
    by_cases ht1 : (t : ℝ) = 1
    · simp only [piecewiseSlerpFun, hk_ne, ↓reduceDIte, ht1]; congr 1
      exact Fin.ext
        (by exact_mod_cast ((div_eq_one_iff_eq hk_pos.ne').mp (heq.symm.trans ht1)).symm)
    · have hik_lt : i.1 + 1 < k := by
        by_contra! hge
        have hi_cast : (i.1 : ℝ) + 1 = k := by exact_mod_cast (show i.1 + 1 = k by omega)
        exact ht1 (by rw [heq, hi_cast, div_self hk_pos.ne'])
      have hfloor : ⌊(k : ℝ) * (t : ℝ)⌋₊ = i.1 + 1 := by
        rw [heq, mul_div_cancel₀ _ hk_pos.ne', ← Nat.cast_one, ← Nat.cast_add, Nat.floor_natCast]
      have hmin : min ⌊(k : ℝ) * (t : ℝ)⌋₊ (k - 1) = i.1 + 1 := by rw [hfloor]; omega
      simp only [piecewiseSlerpFun, hk_ne, ↓reduceDIte, ht1, hmin]
      have h0 : (k : ℝ) * (t : ℝ) - ((i.1 + 1 : ℕ) : ℝ) = 0 := by
        rw [heq, mul_div_cancel₀ _ hk_pos.ne']; push_cast; ring
      rw [h0, Metric.slerp_zero]; rfl
  · have ht1 : (t : ℝ) ≠ 1 := fun h1 ↦ by
      rw [h1] at hlt
      have : ((i.1 : ℝ) + 1) / k ≤ 1 :=
        (div_le_one hk_pos).mpr (by exact_mod_cast (i.isLt : i.1 + 1 ≤ k))
      linarith
    have hfloor : ⌊(k : ℝ) * (t : ℝ)⌋₊ = i.1 := by
      rw [Nat.floor_eq_iff (mul_nonneg hk_pos.le (unitInterval.nonneg t))]
      exact ⟨(div_le_iff₀' hk_pos).mp ht.1, (lt_div_iff₀' hk_pos).mp hlt⟩
    have hmin : min ⌊(k : ℝ) * (t : ℝ)⌋₊ (k - 1) = i.1 := by rw [hfloor]; omega
    simp only [piecewiseSlerpFun, hk_ne, ↓reduceDIte, ht1, hmin]; rfl
private lemma continuous_piecewiseSlerpFun {n : ℕ} (k : ℕ) (v : Fin (k + 1) → Sphere n)
    (hv : ∀ i : Fin k, sphereAngle (v i.castSucc) (v i.succ) < Real.pi) :
    Continuous (piecewiseSlerpFun k v) := by
  rcases eq_or_ne k 0 with rfl | hk_ne
  · exact (show piecewiseSlerpFun 0 v = fun _ ↦ v 0 by ext; simp [piecewiseSlerpFun]) ▸
      continuous_const
  have hk : 0 < k := Nat.pos_of_ne_zero hk_ne
  let S : Fin k → Set I := fun i ↦ {t : I | (t : ℝ) ∈ Set.Icc ((i.1 : ℝ) / k) (((i.1 : ℝ) + 1) / k)}
  have hS_cont : ∀ i : Fin k, ContinuousOn (piecewiseSlerpFun k v) (S i) := fun i ↦ by
    let g_i : I → Sphere n × Sphere n × ℝ :=
      fun t ↦ (v i.castSucc, v i.succ, (k : ℝ) * (t : ℝ) - (i.1 : ℝ))
    have hg_i : Continuous g_i := by fun_prop
    have hf_i : Continuous (fun t : I ↦ Metric.slerp (g_i t).1 (g_i t).2.1 (g_i t).2.2) :=
      continuous_iff_continuousAt.mpr fun t ↦ ContinuousAt.comp (f := g_i) (x := t)
        (Metric.continuousAt_slerp (ne_neg_of_sphereAngle_lt_pi (hv i)) _) hg_i.continuousAt
    exact hf_i.continuousOn.congr fun t ht ↦ piecewiseSlerpFun_eq_on_piece hk v hv i ht
  have hF : ∀ F : Finset (Fin k),
      ContinuousOn (piecewiseSlerpFun k v) (⋃ i ∈ F, S i) ∧ IsClosed (⋃ i ∈ F, S i) := fun F ↦ by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert i F _ ih =>
      have heq : (⋃ j ∈ insert i F, S j) = S i ∪ (⋃ j ∈ F, S j) := by ext x; simp
      rw [heq]; exact ⟨(hS_cont i).union_of_isClosed ih.1
        (isClosed_Icc.preimage continuous_subtype_val) ih.2,
        (isClosed_Icc.preimage continuous_subtype_val).union ih.2⟩
  have hUniv : (⋃ i ∈ (Finset.univ : Finset (Fin k)), S i) = Set.univ := by
    ext t; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_ofPred,
      Set.mem_univ, iff_true, S]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rcases eq_or_lt_of_le (unitInterval.le_one t) with h1 | hlt1
    · have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; norm_num
      refine ⟨⟨k - 1, Nat.sub_lt hk zero_lt_one⟩, ?_, ?_⟩
      · rw [h1, div_le_one hk_pos]; exact_mod_cast Nat.sub_le k 1
      · rw [h1, le_div_iff₀ hk_pos, one_mul]; simp [hsub]
    · have hm_lt : ⌊(k : ℝ) * (t : ℝ)⌋₊ < k := by
        rw [Nat.floor_lt (mul_nonneg hk_pos.le (unitInterval.nonneg t))]
        exact (mul_lt_mul_of_pos_left hlt1 hk_pos).trans_eq (mul_one _)
      exact ⟨⟨⌊(k : ℝ) * (t : ℝ)⌋₊, hm_lt⟩,
        (div_le_iff₀' hk_pos).mpr (Nat.floor_le (mul_nonneg hk_pos.le (unitInterval.nonneg t))),
        ((lt_div_iff₀' hk_pos).mpr (Nat.lt_floor_add_one _)).le⟩
  rw [← continuousOn_univ, ← hUniv]; exact (hF Finset.univ).1
private lemma piecewiseSlerpFun_eval {n : ℕ} (k : ℕ) (v : Fin (k + 1) → Sphere n)
    (hv : ∀ i : Fin k, sphereAngle (v i.castSucc) (v i.succ) < Real.pi)
    (j : Fin (k + 1)) (t : I) (ht : (t : ℝ) = (j.1 : ℝ) / (max k 1 : ℕ)) :
    piecewiseSlerpFun k v t = v j := by
  rcases eq_or_ne k 0 with rfl | hk_ne
  · simp [piecewiseSlerpFun, Fin.eq_zero j]
  have hk : 0 < k := Nat.pos_of_ne_zero hk_ne; rw [max_eq_left hk] at ht
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ j.isLt) with hj_eq | hj_lt
  · have ht1 : (t : ℝ) = 1 := by rw [ht, hj_eq, div_self (Nat.cast_ne_zero.mpr hk_ne)]
    simp only [piecewiseSlerpFun, hk_ne, ↓reduceDIte, ht1]; congr 1; exact Fin.ext hj_eq.symm
  · have ht_mem : (t : ℝ) ∈ Set.Icc (((j.1 : ℝ)) / k) (((j.1 : ℝ) + 1) / k) := by
      rw [ht]; exact ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg k)⟩
    rw [piecewiseSlerpFun_eq_on_piece hk v hv ⟨j.1, hj_lt⟩ ht_mem, ht]
    have h0 : (k : ℝ) * ((j.1 : ℝ) / k) - (j.1 : ℝ) = 0 := by
      field_simp [Nat.cast_ne_zero.mpr hk_ne]; ring
    rw [h0, Metric.slerp_zero]; rfl
/-- Piecewise geodesic SLERP path on `Sphere n` through vertices `v 0, ..., v k`. -/
def piecewiseSlerp {n : ℕ} (k : ℕ) (v : Fin (k + 1) → Sphere n)
    (hv : ∀ i : Fin k, sphereAngle (v i.castSucc) (v i.succ) < Real.pi) :
    Path (v 0) (v (Fin.last k)) where
  toFun := piecewiseSlerpFun k v
  continuous_toFun := continuous_piecewiseSlerpFun k v hv
  source' := piecewiseSlerpFun_eval k v hv 0 0 (by simp)
  target' := by
    rcases eq_or_ne k 0 with rfl | hk_ne
    · simp [piecewiseSlerpFun]
    · exact piecewiseSlerpFun_eval k v hv (Fin.last k) 1 (by
        rw [max_eq_left (Nat.pos_of_ne_zero hk_ne)]
        simp [div_self (Nat.cast_ne_zero.mpr hk_ne : (k : ℝ) ≠ 0)])
/-- Evaluation of `piecewiseSlerp` at grid point `j / max k 1`. -/
lemma piecewiseSlerp_eval {n : ℕ} (k : ℕ) (v : Fin (k + 1) → Sphere n)
    (hv : ∀ i : Fin k, sphereAngle (v i.castSucc) (v i.succ) < Real.pi)
    (j : Fin (k + 1)) (t : I) (ht : (t : ℝ) = (j.1 : ℝ) / (max k 1 : ℕ)) :
    piecewiseSlerp k v hv t = v j :=
  piecewiseSlerpFun_eval k v hv j t ht

/-- When `k = 0`, `piecewiseSlerp k v hv` is constantly `v 0`. -/
lemma piecewiseSlerp_eq_of_eq_zero {n k : ℕ} (hk : k = 0) (v : Fin (k + 1) → Sphere n)
    (hv : ∀ i : Fin k, sphereAngle (v i.castSucc) (v i.succ) < Real.pi) (t : I) :
    piecewiseSlerp k v hv t = v 0 := by subst hk; rfl

/-- Geodesic angle additivity along each SLERP segment of `piecewiseSlerp`. -/
lemma sphereAngle_piecewiseSlerp_add {n : ℕ} {k : ℕ} (hk : 0 < k)
    (v : Fin (k + 1) → Sphere n) (hv : ∀ i : Fin k, sphereAngle (v i.castSucc) (v i.succ) < Real.pi)
    (i : Fin k) {t : I} (ht : (t : ℝ) ∈ Set.Icc ((i.1 : ℝ) / k) (((i.1 : ℝ) + 1) / k)) :
    sphereAngle (v i.castSucc) (piecewiseSlerp k v hv t) +
      sphereAngle (piecewiseSlerp k v hv t) (v i.succ) =
        sphereAngle (v i.castSucc) (v i.succ) := by
  change sphereAngle (v i.castSucc) (piecewiseSlerpFun k v t) +
    sphereAngle (piecewiseSlerpFun k v t) (v i.succ) = sphereAngle (v i.castSucc) (v i.succ)
  rw [piecewiseSlerpFun_eq_on_piece hk v hv i ht]
  set lam : ℝ := (k : ℝ) * (t : ℝ) - (i.1 : ℝ); set θ : ℝ := sphereAngle (v i.castSucc) (v i.succ)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlam0 : 0 ≤ lam := by have := (div_le_iff₀' hk_pos).mp ht.1; simp only [lam]; linarith
  have hlam1 : lam ≤ 1 := by have := (le_div_iff₀' hk_pos).mp ht.2; simp only [lam]; linarith
  have hθ0 : 0 ≤ θ := sphereAngle_nonneg _ _; have hθpi : θ ≤ Real.pi := (hv i).le
  have hneg : v i.castSucc ≠ -(v i.succ) := ne_neg_of_sphereAngle_lt_pi (hv i)
  have hL : sphereAngle (v i.castSucc) (Metric.slerp (v i.castSucc) (v i.succ) lam) = lam * θ := by
    rw [sphereAngle_comm, sphereAngle_eq_arccos_inner, Metric.inner_slerp_left hneg lam,
      ← sphereAngle_eq_arccos_inner]
    exact Real.arccos_cos (mul_nonneg hlam0 hθ0) ((mul_le_of_le_one_left hθ0 hlam1).trans hθpi)
  have hR : sphereAngle (Metric.slerp (v i.castSucc) (v i.succ) lam) (v i.succ) =
      (1 - lam) * θ := by
    rw [sphereAngle_eq_arccos_inner, Metric.inner_slerp_right hneg lam,
      ← sphereAngle_eq_arccos_inner]
    exact Real.arccos_cos (mul_nonneg (sub_nonneg.mpr hlam1) hθ0)
      ((mul_le_of_le_one_left hθ0 (sub_le_self 1 hlam0)).trans hθpi)
  rw [hL, hR]; ring
/-- Build a walk of length `t` from `f : Fin (t + 1) → α` and step adjacencies. -/
def walkOfFn {α : Type*} {G : SimpleGraph α} :
    ∀ (t : ℕ) (f : Fin (t + 1) → α), (∀ i : Fin t, G.Adj (f i.castSucc) (f i.succ)) →
      G.Walk (f 0) (f (Fin.last t))
  | 0, _, _ => Walk.nil
  | t + 1, f, h => Walk.cons (h 0) (walkOfFn t (fun i ↦ f i.succ) fun i ↦ by simpa using h i.succ)
/-- Length of `walkOfFn t f h` equals `t`. -/
lemma walkOfFn_length {α : Type*} {G : SimpleGraph α} :
    ∀ (t : ℕ) (f : Fin (t + 1) → α) (h : ∀ i : Fin t, G.Adj (f i.castSucc) (f i.succ)),
      (walkOfFn t f h).length = t
  | 0, _, _ => by rfl
  | t + 1, f, h => by rw [walkOfFn]; exact congrArg (· + 1) (walkOfFn_length t _ _)
/-- `j`-th vertex of `walkOfFn t f h` for `j ≤ t`. -/
lemma walkOfFn_getVert {α : Type*} {G : SimpleGraph α} :
    ∀ (t : ℕ) (f : Fin (t + 1) → α) (h : ∀ i : Fin t, G.Adj (f i.castSucc) (f i.succ))
      {j : ℕ} (hj : j ≤ t), (walkOfFn t f h).getVert j = f ⟨j, Nat.lt_succ_of_le hj⟩
  | 0, _, _, 0, _ | _ + 1, _, _, 0, _ => by rfl
  | t + 1, f, h, j + 1, hj => by
    rw [walkOfFn]; exact walkOfFn_getVert t (fun i ↦ f i.succ) _ (Nat.le_of_succ_le_succ hj)
private lemma walk_homotopicStep_of_getVert_diff_one {α : Type*} {G : SimpleGraph α} :
    ∀ {a b : α} (P Q : G.Walk a b) (j : ℕ), P.length = Q.length → 0 < j → j < P.length →
      (∀ i ≤ P.length, i ≠ j → P.getVert i = Q.getVert i) → HomotopicStep P Q
  | _, _, .cons h₁ (.cons h₂ p₂), .cons g₁ (.cons g₂ q₂), 1, hlen, _, _, hget => by
    have h2 : p₂.getVert 0 = q₂.getVert 0 := by simpa using hget 2 (by simp) (by omega)
    simp only [Walk.getVert_zero] at h2; subst h2
    have hpq : p₂ = q₂ := walk_eq_of_length_eq_of_getVert_eq (by simpa using hlen)
      fun i hi ↦ by simpa using hget (i + 2) (by simp; omega) (by omega)
    subst hpq; exact HomotopicStep.sub Walk.nil p₂ h₁ h₂ g₁ g₂
  | _, _, .cons h₁ p₁, .cons g₁ q₁, j + 2, hlen, _, hlt, hget => by
    have h1 : p₁.getVert 0 = q₁.getVert 0 := by simpa using hget 1 (by simp) (by omega)
    simp only [Walk.getVert_zero] at h1; subst h1
    have hlt' : j + 1 < p₁.length := by simp only [Walk.length_cons] at hlt; omega
    cases walk_homotopicStep_of_getVert_diff_one p₁ q₁ (j + 1) (by simpa using hlen)
      (by omega) hlt' fun i hi hij ↦ by simpa using hget (i + 1) (by simp; omega) (by omega) with
    | sub P₁ P₂ ha hb ha' hb' =>
      simpa [Walk.cons_append] using HomotopicStep.sub (Walk.cons h₁ P₁) P₂ ha hb ha' hb'
    | ins P₁ P₂ hw => simpa [Walk.cons_append] using HomotopicStep.ins (Walk.cons h₁ P₁) P₂ hw
    | del P₁ P₂ hw => simpa [Walk.cons_append] using HomotopicStep.del (Walk.cons h₁ P₁) P₂ hw
  | _, _, .nil, _, _, _, _, hlt, _ | _, _, .cons _ .nil, _, 1, _, _, hlt, _ => by simp at hlt
  | _, _, _, .nil, _, hlen, _, hlt, _ => by rw [Walk.length_nil] at hlen; omega
  | _, _, _, .cons _ .nil, 1, hlen, _, hlt, _ => by
    simp only [Walk.length_cons, Walk.length_nil] at hlen; omega
/-- Two walks of equal length with cross-step adjacencies `Adj (Q_j) (P_{j+1})` are homotopic. -/
lemma walk_homotopic_of_getVert_cross {α : Type*} {G : SimpleGraph α} {a b : α}
    (P Q : G.Walk a b) (hlen : P.length = Q.length)
    (hcross : ∀ j : ℕ, 0 < j → j < P.length → G.Adj (Q.getVert j) (P.getVert (j + 1))) :
    Homotopic P Q := by
  let t := P.length
  let seq : ℕ → Fin (t + 1) → α := fun m i ↦ if i.1 ≤ m then Q.getVert i.1 else P.getVert i.1
  have hseq_adj : ∀ m : ℕ, ∀ i : Fin t, G.Adj (seq m i.castSucc) (seq m i.succ) := fun m i ↦ by
    dsimp only [seq, Fin.val_castSucc, Fin.val_succ]; split_ifs with h0 h1 h1
    · exact Q.adj_getVert_succ (by rw [← hlen]; omega)
    · have hm : i.1 = m := by omega
      rcases eq_or_ne m 0 with rfl | hm0
      · have h0 := P.adj_getVert_succ (i := 0) (hm ▸ i.isLt)
        rw [Walk.getVert_zero] at h0; simpa [hm] using h0
      · exact hm ▸ hcross m (Nat.pos_of_ne_zero hm0) (hm ▸ i.isLt)
    · omega
    · exact P.adj_getVert_succ i.isLt
  have hlast : ∀ m, seq m (Fin.last t) = b := fun m ↦ by
    dsimp [seq, t]; split_ifs
    · rw [hlen]; exact Walk.getVert_length Q
    · exact Walk.getVert_length P
  let W : ℕ → G.Walk a b := fun m ↦ (walkOfFn t (seq m) (hseq_adj m)).copy (by simp [seq]) (hlast m)
  have hW_len : ∀ m, (W m).length = t := fun m ↦ by simp [W, walkOfFn_length]
  have hW_get : ∀ m {j : ℕ} (hj : j ≤ t), (W m).getVert j = seq m ⟨j, Nat.lt_succ_of_le hj⟩ :=
    fun m j hj ↦ by simp [W, walkOfFn_getVert t (seq m) (hseq_adj m) hj]
  have hW0 : W 0 = P := walk_eq_of_length_eq_of_getVert_eq (hW_len 0) fun j hj ↦ by
    have hj' : j ≤ t := by simpa [hW_len] using hj
    rw [hW_get 0 hj']; dsimp [seq]; split_ifs with h
    · obtain rfl := Nat.eq_zero_of_le_zero h; simp
    · rfl
  have hWt : W t = Q := walk_eq_of_length_eq_of_getVert_eq ((hW_len t).trans hlen) fun j hj ↦ by
    have hj' : j ≤ t := by simpa [hW_len] using hj
    rw [hW_get t hj']; simp [seq, hj']
  have hstep : ∀ m, m < t → Homotopic (W m) (W (m + 1)) := fun m hm ↦ by
    rcases eq_or_ne (m + 1) t with hmt | hmt
    · rw [walk_eq_of_length_eq_of_getVert_eq ((hW_len m).trans (hW_len (m + 1)).symm) fun j hj ↦ by
        have hj' : j ≤ t := by simpa [hW_len] using hj
        rw [hW_get m hj', hW_get (m + 1) hj']; dsimp [seq]; split_ifs with h1 h2
        · rfl
        · omega
        · have hjt : j = P.length := by dsimp [t] at hmt hj'; omega
          subst hjt; rw [Walk.getVert_length P, hlen, Walk.getVert_length Q]
        · rfl]
    · refine (walk_homotopicStep_of_getVert_diff_one (W m) (W (m + 1)) (m + 1)
        ((hW_len m).trans (hW_len (m + 1)).symm) (by omega) (by rw [hW_len]; omega)
        fun i hi hij ↦ ?_).to_homotopic
      have hi' : i ≤ t := by simpa [hW_len] using hi
      rw [hW_get m hi', hW_get (m + 1) hi']; dsimp [seq]
      by_cases him : i ≤ m <;> simp [him, show i ≤ m + 1 ↔ i ≤ m by omega]
  have hchain : ∀ m ≤ t, Homotopic (W 0) (W m) := fun m hm ↦ by
    induction m with
    | zero => exact Homotopic.refl _
    | succ m ih => exact (ih (Nat.le_of_succ_le hm)).trans (hstep m hm)
  rw [← hW0, ← hWt]; exact hchain t le_rfl
private lemma borsukApproxWalk_peel_two {n : ℕ} {ε : ℝ} {V : Set (Sphere n)}
    (hV : ∀ v ∈ V, -v ∈ V) {u₀ a b : V}
    (S : ((borsukGraph n ε).induce V).Walk a b) (hlen : 2 ≤ S.length)
    (hget : ∀ h ≤ 2, S.getVert h = borsukAltSub hV h u₀) :
    ∃ S' : ((borsukGraph n ε).induce V).Walk a b, S'.length + 2 = S.length ∧ Homotopic S S' ∧
      ∀ h ≤ S'.length,
        S'.getVert h = borsukAltSub hV (h + 2) u₀ ∨ S'.getVert h = S.getVert (h + 2) := by
  cases S with
  | nil => simp at hlen
  | @cons _ x _ h₀₁ rest =>
    cases rest with
    | nil => simp at hlen
    | @cons _ c _ h₁₂ rest' =>
      have hac : c = a := by
        have ha0 := hget 0 (by omega); have hc2 := hget 2 (by omega)
        simp only [Walk.getVert_zero, Walk.getVert_cons_succ, borsukAltSub_zero] at ha0 hc2
        exact hc2.trans ((Subtype.ext (by
          rw [coe_borsukAltSub]; exact borsukAlt_even ⟨1, rfl⟩ u₀.1)).trans ha0.symm)
      subst hac; obtain rfl : h₁₂ = h₀₁.symm := Subsingleton.elim _ _
      exact ⟨rest', by simp, (HomotopicStep.del Walk.nil rest' h₀₁).to_homotopic,
        fun h _ ↦ Or.inr rfl⟩
/-- Even-length alternating walk on `{u₀, -u₀}` contracts homotopically to `Walk.nil`. -/
lemma borsukApproxWalk_contract_even {n : ℕ} {ε : ℝ} {V : Set (Sphere n)}
    (hV : ∀ v ∈ V, -v ∈ V) {u₀ : V} :
    ∀ (s : ℕ) {a : V} (S : ((borsukGraph n ε).induce V).Walk a a),
      S.length = 2 * s → (∀ h ≤ 2 * s, S.getVert h = borsukAltSub hV h u₀) → Homotopic S Walk.nil
  | 0, _, S, hlen, _ => by cases S with | nil => exact Homotopic.refl _ | cons _ _ => simp at hlen
  | s + 1, a, S, hlen, hget => by
    obtain ⟨S', hlen', hhom, hget'⟩ :=
      borsukApproxWalk_peel_two hV S (by omega) fun h hh ↦ hget h (by omega)
    refine hhom.trans (borsukApproxWalk_contract_even hV (u₀ := u₀) s S' (by omega) fun h hh ↦ ?_)
    have hsub : borsukAltSub hV (h + 2) u₀ = borsukAltSub hV h u₀ := Subtype.ext
      (by rw [coe_borsukAltSub, coe_borsukAltSub, borsukAlt_add, borsukAlt_even ⟨1, rfl⟩])
    rcases hget' h (by omega) with h1 | h2
    · exact h1.trans hsub
    · exact h2.trans ((hget (h + 2) (by omega)).trans hsub)
/-- Odd-length alternating prefix walk contracts homotopically to a single edge. -/
lemma borsukApproxWalk_contract_odd {n : ℕ} {ε : ℝ} {V : Set (Sphere n)}
    (hV : ∀ v ∈ V, -v ∈ V) {u₀ : V} :
    ∀ (s : ℕ) {a b : V} (S : ((borsukGraph n ε).induce V).Walk a b)
      (hadj : ((borsukGraph n ε).induce V).Adj a b),
      S.length = 2 * s + 1 → (∀ h < 2 * s + 1, S.getVert h = borsukAltSub hV h u₀) →
      Homotopic S (Walk.cons hadj Walk.nil)
  | 0, _, _, S, hadj, hlen, _ => by
    cases S with
    | nil => simp at hlen
    | cons h₀ rest =>
      cases rest with
      | nil => obtain rfl : h₀ = hadj := Subsingleton.elim _ _; exact Homotopic.refl _
      | cons _ _ => simp at hlen
  | s + 1, a, b, S, hadj, hlen, hget => by
    obtain ⟨S', hlen', hhom, hget'⟩ :=
      borsukApproxWalk_peel_two hV S (by omega) fun h hh ↦ hget h (by omega)
    refine hhom.trans
      (borsukApproxWalk_contract_odd hV (u₀ := u₀) s S' hadj (by omega) fun h hh ↦ ?_)
    have hsub : borsukAltSub hV (h + 2) u₀ = borsukAltSub hV h u₀ := Subtype.ext
      (by rw [coe_borsukAltSub, coe_borsukAltSub, borsukAlt_add, borsukAlt_even ⟨1, rfl⟩])
    rcases hget' h (by omega) with h1 | h2
    · exact h1.trans hsub
    · exact h2.trans ((hget (h + 2) (by omega)).trans hsub)
private lemma dupList_pairwise {L : List ℝ} (hL : L.Pairwise (· ≤ ·)) :
    (L.flatMap (fun x ↦ [x, x])).Pairwise (· ≤ ·) := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.pairwise_cons] at hL
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.pairwise_cons]
    have hrest : ∀ z ∈ as.flatMap (fun x ↦ [x, x]), a ≤ z := fun z hz ↦ by
      rcases List.mem_flatMap.mp hz with ⟨w, hw, hzw⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hzw; exact hzw ▸ hL.1 w hw
    exact ⟨fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ h.symm.le) (hrest z), hrest, ih hL.2⟩
private lemma dupList_length (L : List ℝ) :
    (L.flatMap (fun x ↦ [x, x])).length = 2 * L.length := by
  induction L with | nil => rfl | cons _ as ih => simp [List.flatMap_cons, ih]; omega
private lemma dupList_getElem : ∀ (L : List ℝ) (p r : ℕ) (hp : p < L.length) (hr : r < 2),
    (L.flatMap (fun x ↦ [x, x]))[2 * p + r]'(by rw [dupList_length]; omega) = L[p]'hp
  | a :: _, 0, 0, _, _ | a :: _, 0, 1, _, _ => rfl
  | a :: as, p + 1, r, hp, hr => by
    have hidx : 2 * (p + 1) + r = (2 * p + r) + 2 := by omega
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, hidx, List.getElem_cons_succ]
    exact dupList_getElem as p r (Nat.lt_of_succ_lt_succ hp) hr
/-- Refined monotone grid on `I` containing all `k`- and `ℓ`-subdivision points with matching
parities. -/
lemma exists_refined_unitInterval_grid (k ℓ : ℕ) {γ : ℝ} (hγ : 0 < γ)
    (hkl : k % 2 = ℓ % 2) :
    ∃ (t : ℕ) (y : Fin (t + 1) → I) (jk : Fin (k + 1) → Fin (t + 1))
      (jl : Fin (ℓ + 1) → Fin (t + 1)),
      t % 2 = k % 2 ∧ Monotone y ∧ y 0 = 0 ∧ y (Fin.last t) = 1 ∧
      (∀ j : Fin t, (y j.succ : ℝ) - (y j.castSucc : ℝ) < γ) ∧
      jk 0 = 0 ∧ (0 < k → jk (Fin.last k) = Fin.last t) ∧
      (∀ i : Fin (k + 1), (jk i).1 % 2 = i.1 % 2) ∧ Monotone jk ∧
      (∀ i : Fin (k + 1), (y (jk i) : ℝ) = (i.1 : ℝ) / (max k 1 : ℕ)) ∧
      jl 0 = 0 ∧ (0 < ℓ → jl (Fin.last ℓ) = Fin.last t) ∧
      (∀ i : Fin (ℓ + 1), (jl i).1 % 2 = i.1 % 2) ∧ Monotone jl ∧
      (∀ i : Fin (ℓ + 1), (y (jl i) : ℝ) = (i.1 : ℝ) / (max ℓ 1 : ℕ)) := by
  classical
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hγ
  set M : ℕ := M₀ + 1; have hM_pos : 0 < M := Nat.succ_pos M₀
  have hM_lt : 1 / (M : ℝ) < γ := by simpa [M] using hM₀
  let grid : List ℝ := List.ofFn (fun j : Fin (M + 1) ↦ (j.1 : ℝ) / M)
  let pts (n₀ : ℕ) : List ℝ := List.ofFn (fun i : Fin (n₀ + 1) ↦ (i.1 : ℝ) / (max n₀ 1 : ℕ))
  let L₀ : List ℝ := (grid ++ pts k ++ pts ℓ).mergeSort (· ≤ ·)
  have hperm : L₀.Perm (grid ++ pts k ++ pts ℓ) := List.mergeSort_perm _ _
  have hL₀_sorted : L₀.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) _
  have hL₀_mem : ∀ z ∈ L₀, z ∈ Set.Icc (0 : ℝ) 1 := fun z hz ↦ by
    have hz' := hperm.subset hz; simp only [List.mem_append, List.mem_ofFn, grid, pts] at hz'
    rcases hz' with (⟨j, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ <;>
      exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega))⟩
  let L₁ : List ℝ := L₀.flatMap (fun x ↦ [x, x])
  have hL₁_len : L₁.length = 2 * L₀.length := dupList_length L₀
  let ys : List ℝ := if k % 2 = 0 then L₁ ++ [1] else L₁
  have hys_sorted : ys.Pairwise (· ≤ ·) := by
    dsimp [ys]; split_ifs
    · exact List.pairwise_append.mpr ⟨dupList_pairwise hL₀_sorted, List.pairwise_singleton _ _,
        fun a ha _ hb ↦ by
          rcases List.mem_flatMap.mp ha with ⟨w, hw, haw⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at haw
          rw [haw, List.mem_singleton.mp hb]; exact (hL₀_mem w hw).2⟩
    · exact dupList_pairwise hL₀_sorted
  have hys_mem : ∀ z ∈ ys, z ∈ Set.Icc (0 : ℝ) 1 := fun z hz ↦ by
    dsimp [ys] at hz; split_ifs at hz
    · rcases List.mem_append.mp hz with h | h
      · rcases List.mem_flatMap.mp h with ⟨w, hw, hzw⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hzw
        exact hzw ▸ hL₀_mem w hw
      · rw [List.mem_singleton.mp h]; exact ⟨zero_le_one, le_rfl⟩
    · rcases List.mem_flatMap.mp hz with ⟨w, hw, hzw⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hzw
      exact hzw ▸ hL₀_mem w hw
  have hL₀_len : 1 ≤ L₀.length := by
    have := hperm.length_eq; simp only [List.length_append, List.length_ofFn, grid] at this; omega
  have hys_len : ys.length = if k % 2 = 0 then 2 * L₀.length + 1 else 2 * L₀.length := by
    dsimp [ys]; split_ifs <;> simp [hL₁_len]
  set t : ℕ := ys.length - 1
  have ht_eq : t = if k % 2 = 0 then 2 * L₀.length else 2 * L₀.length - 1 := by
    dsimp [t]; rw [hys_len]; split_ifs <;> omega
  have ht_lt : t < ys.length := by rw [hys_len]; split_ifs at ht_eq ⊢ <;> omega
  have ht_mod : t % 2 = k % 2 := by split_ifs at ht_eq with hk0 <;> omega
  let y : Fin (t + 1) → I := fun j ↦ ⟨ys[j.1]'(by omega), hys_mem _ (List.getElem_mem _)⟩
  have hy_mono : Monotone y := fun _ _ hij ↦ Subtype.coe_le_coe.mp (hys_sorted.rel_get_of_le hij)
  have hmem_ys : ∀ z ∈ L₀, z ∈ ys := fun z hz ↦ by
    have hz' : z ∈ L₁ := List.mem_flatMap.mpr ⟨z, hz, by simp⟩
    by_cases hk0 : k % 2 = 0 <;> simp [ys, hk0, hz']
  have hy0 : y 0 = 0 := Subtype.ext <| by
    have h0 : (0 : ℝ) ∈ L₀ := hperm.mem_iff.mpr (by
      simp only [List.mem_append, List.mem_ofFn, grid]; left; left; exact ⟨0, by simp⟩)
    obtain ⟨p, hp, hpeq⟩ := List.mem_iff_getElem.mp (hmem_ys 0 h0)
    have hle := hys_sorted.rel_get_of_le (show (⟨0, by omega⟩ : Fin ys.length) ≤ ⟨p, hp⟩ from
      Fin.mk_le_mk.mpr (Nat.zero_le p))
    change (y 0 : ℝ) ≤ ys[p]'hp at hle; rw [hpeq] at hle; exact le_antisymm hle (y 0).2.1
  have hyt : y (Fin.last t) = 1 := Subtype.ext <| by
    have h1 : (1 : ℝ) ∈ L₀ := hperm.mem_iff.mpr (by
      simp only [List.mem_append, List.mem_ofFn, grid]; left; left
      exact ⟨Fin.last M, by simp [hM_pos.ne']⟩)
    obtain ⟨p, hp, hpeq⟩ := List.mem_iff_getElem.mp (hmem_ys 1 h1)
    have hle := hys_sorted.rel_get_of_le (show (⟨p, hp⟩ : Fin ys.length) ≤ ⟨t, ht_lt⟩ from
      Fin.mk_le_mk.mpr (by omega))
    change ys[p]'hp ≤ (y (Fin.last t) : ℝ) at hle; rw [hpeq] at hle
    exact le_antisymm (y (Fin.last t)).2.2 hle
  have hy_step : ∀ j : Fin t, (y j.succ : ℝ) - (y j.castSucc : ℝ) < γ := fun j ↦ by
    set a := (y j.castSucc : ℝ); set b := (y j.succ : ℝ); set m : ℕ := ⌊(M : ℝ) * a⌋₊
    have hm_le : (m : ℝ) / M ≤ a := (div_le_iff₀' (by positivity : (0 : ℝ) < M)).mpr
      (Nat.floor_le (mul_nonneg (by positivity) (y j.castSucc).2.1))
    have ha_lt : a < ((m : ℝ) + 1) / M := (lt_div_iff₀' (by positivity : (0 : ℝ) < M)).mpr
      (Nat.lt_floor_add_one _)
    have hb_le : b ≤ ((m : ℝ) + 1) / M := by
      by_contra! hgt
      have hm1_lt : m + 1 < M := by
        exact_mod_cast (div_lt_one (by positivity : (0 : ℝ) < M)).mp (hgt.trans_le (y j.succ).2.2)
      have h0 : (((m + 1 : ℕ) : ℝ) / M) ∈ L₀ := hperm.mem_iff.mpr (by
        simp only [List.mem_append, List.mem_ofFn, grid]; left; left
        exact ⟨⟨m + 1, by omega⟩, rfl⟩)
      obtain ⟨p, hp, hpeq⟩ := List.mem_iff_getElem.mp (hmem_ys _ h0)
      rcases le_or_gt p j.1 with hpj | hpj
      · have hle := hys_sorted.rel_get_of_le (show (⟨p, hp⟩ : Fin ys.length) ≤ ⟨j.1, by omega⟩ from
          Fin.mk_le_mk.mpr hpj)
        change ys[p]'hp ≤ a at hle; rw [hpeq] at hle; push_cast at hle; linarith
      · have hle := hys_sorted.rel_get_of_le (show (⟨j.succ.1, by omega⟩ : Fin ys.length) ≤ ⟨p, hp⟩
          from Fin.mk_le_mk.mpr (by simp [Fin.val_succ]; omega))
        change b ≤ ys[p]'hp at hle; rw [hpeq] at hle; push_cast at hle; linarith
    have : ((m : ℝ) + 1) / M - (m : ℝ) / M = 1 / (M : ℝ) := by ring
    linarith
  have hbuild : ∀ (n₀ : ℕ), (∀ z ∈ pts n₀, z ∈ L₀) → n₀ % 2 = t % 2 →
      ∃ jn : Fin (n₀ + 1) → Fin (t + 1),
        jn 0 = 0 ∧ (0 < n₀ → jn (Fin.last n₀) = Fin.last t) ∧
        (∀ i : Fin (n₀ + 1), (jn i).1 % 2 = i.1 % 2) ∧ Monotone jn ∧
        (∀ i : Fin (n₀ + 1), (y (jn i) : ℝ) = (i.1 : ℝ) / (max n₀ 1 : ℕ)) := by
    intro n₀ hsub hn₀
    have hex : ∀ i : Fin (n₀ + 1),
        ∃ p : Fin L₀.length, L₀[p.1] = (i.1 : ℝ) / (max n₀ 1 : ℕ) := fun i ↦ by
      obtain ⟨p, hp, hpeq⟩ := List.mem_iff_getElem.mp (hsub _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
      exact ⟨⟨p, hp⟩, hpeq⟩
    have hidx_lt : ∀ i : Fin (n₀ + 1), 2 * (Classical.choose (hex i)).1 + i.1 % 2 < t + 1 :=
      fun i ↦ by have := (Classical.choose (hex i)).isLt; split_ifs at ht_eq <;> omega
    let pick : Fin (n₀ + 1) → Fin (t + 1) := fun i ↦
      if hi0 : i.1 = 0 then 0 else if hin : i.1 = n₀ then Fin.last t
      else ⟨2 * (Classical.choose (hex i)).1 + i.1 % 2, hidx_lt i⟩
    have hpick0 : pick 0 = 0 := by simp [pick]
    have hpick_last : 0 < n₀ → pick (Fin.last n₀) = Fin.last t := fun hn0 ↦ by simp [pick, hn0.ne']
    have hpick_mod : ∀ i : Fin (n₀ + 1), (pick i).1 % 2 = i.1 % 2 := fun i ↦ by
      dsimp [pick]; split_ifs with hi0 hin
      · simp [hi0]
      · simp only [Fin.val_last, hin, hn₀]
      · simp [Nat.mul_add_mod_self_left]
    have hpick_val : ∀ i : Fin (n₀ + 1), (y (pick i) : ℝ) = (i.1 : ℝ) / (max n₀ 1 : ℕ) := fun i ↦ by
      rcases eq_or_ne n₀ 0 with rfl | hn0
      · have hi0 := Fin.eq_zero i; subst hi0; simp [hpick0, hy0]
      · rw [max_eq_left (Nat.pos_of_ne_zero hn0)]; dsimp [pick]; split_ifs with hi0 hin
        · simp [hi0, hy0]
        · rw [hin, hyt, Set.Icc.coe_one, div_self (Nat.cast_ne_zero.mpr hn0)]
        · dsimp [y]
          have hidx1 : 2 * (Classical.choose (hex i)).1 + i.1 % 2 < L₁.length := by
            have := (Classical.choose (hex i)).isLt; omega
          have hget1 : ys[2 * (Classical.choose (hex i)).1 + i.1 % 2]'(by
              have := hidx_lt i; omega) = L₁[2 * (Classical.choose (hex i)).1 + i.1 % 2]'hidx1 := by
            dsimp [ys]; split_ifs with hk2
            · exact List.getElem_append_left hidx1
            · rfl
          rw [hget1, dupList_getElem L₀ _ _ (Classical.choose (hex i)).isLt (by omega),
            Classical.choose_spec (hex i), max_eq_left (Nat.pos_of_ne_zero hn0)]
    have hpick_mono : Monotone pick := fun i j hij ↦ by
      rcases eq_or_lt_of_le hij with rfl | hlt; · exact le_rfl
      · by_contra! hgt
        have hylt : (y (pick i) : ℝ) < (y (pick j) : ℝ) := by
          rw [hpick_val i, hpick_val j]
          exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) (by positivity)
        exact not_lt_of_ge (hy_mono hgt.le) hylt
    exact ⟨pick, hpick0, hpick_last, hpick_mod, hpick_mono, hpick_val⟩
  obtain ⟨jk, hjk0, hjkl, hjk_mod, hjk_mono, hjk_val⟩ := hbuild k
    (fun z hz ↦ hperm.mem_iff.mpr (by simp [hz])) ht_mod.symm
  obtain ⟨jl, hjl0, hjll, hjl_mod, hjl_mono, hjl_val⟩ := hbuild ℓ
    (fun z hz ↦ hperm.mem_iff.mpr (by simp [hz])) (hkl.symm.trans ht_mod.symm)
  exact ⟨t, y, jk, jl, ht_mod, hy_mono, hy0, hyt, hy_step,
    hjk0, hjkl, hjk_mod, hjk_mono, hjk_val, hjl0, hjll, hjl_mod, hjl_mono, hjl_val⟩
end
end Papers.arxiv_2206_07525
