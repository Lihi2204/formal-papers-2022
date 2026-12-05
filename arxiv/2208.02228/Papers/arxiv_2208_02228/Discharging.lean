module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Reem Mahmoud,
   "5‐Coloring reconfiguration of planar graphs with no short odd cycles", arXiv:2208.02228,
   https://arxiv.org/abs/2208.02228, DOI: https://doi.org/10.1002/jgt.23064. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02228.DischargingBase
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarFace

/-!
# Degree-2 Boundary Paths and the Discharging Key Lemma

Formalizes the boundary `2`-vertex path lemma and the Type 1 / Type 2 discharging Key Lemma of
Cranston and Mahmoud, *5-Coloring Reconfiguration of Planar Graphs with No Short Odd Cycles*
(`arXiv:2208.02228`), proved under standard Lean axioms:

- **Boundary paths of `2`-vertices**: `claim_deg2_pair` and `claim_deg2_pair_with_len`, showing
  that any path of $m \ge 2$ degree-`2` vertices along the outer `7`-face $f_0$ of a connected
  short-odd-cycle-free Type 2 plane graph shares a second face $f \ne f_0$ of length at least `6`
  (and at least $m + 1$, hence at least `7` when $m = 6$) together with its outer-face boundary
  neighbors.
- **Discharging Key Lemma**: `key_lemma_type1_of_no_jordanSeparatingSevenCycle`,
  `key_lemma_type2_of_no_jordanSeparatingSevenCycle`, `key_lemma_type1`, `key_lemma_type2`, and
  `key_lemma`, establishing the existence of a good vertex $v \notin T$ and a good neighbor
  $w \notin T$ whenever there are no separating `7`-cycles.

## Source correspondence

Corresponds to `main7.tex` lines 227–446 (`\hypertarget{key-lemma}`,
, Figure , and Cases 1–5 of the Type 2 discharging analysis).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_02228

open SimpleGraph

section OuterSevenFace

variable {V : Type*}

private lemma align_deg2_path_on_sevenFace [Finite V] [Nonempty V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hconn : G.Connected) (hmin : 2 ≤ minDeg G) (hodd : NoShortOddCycles G)
    {d₀ : G.Dart} (hd0 : R.faceLen d₀ = 7) (hssub : faceVertexSet R ⟦d₀⟧ ⊂ Set.univ)
    {W : List V} (hW_len : 2 ≤ W.length) (hW_nd : W.Nodup) (hW_chain : W.IsChain G.Adj)
    (hW_deg2 : ∀ w ∈ W, w ∈ faceVertexSet R ⟦d₀⟧ ∧ (G.neighborSet w).ncard = 2) :
    W.length ≤ 6 ∧ ∃ s : ℕ,
      (∀ r < W.length, (G.neighborSet (sevenFaceVertex R d₀ (s + 1 + r))).ncard = 2) ∧
      (∀ v : V, v ∈ W ↔ ∃ r < W.length, v = sevenFaceVertex R d₀ (s + 1 + r)) ∧
      ((W.head (List.ne_nil_of_length_pos (by omega)) = sevenFaceVertex R d₀ (s + 1) ∧
          W.getLast (List.ne_nil_of_length_pos (by omega)) = sevenFaceVertex R d₀ (s + W.length)) ∨
       (W.head (List.ne_nil_of_length_pos (by omega)) = sevenFaceVertex R d₀ (s + W.length) ∧
          W.getLast (List.ne_nil_of_length_pos (by omega)) = sevenFaceVertex R d₀ (s + 1))) := by
  classical
  have h3 : NoThreeCycle G := ((noShortOddCycles_iff G).mp hodd).1
  have hW_ne : W ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hm_le6 : W.length ≤ 6 := by
    obtain ⟨k₀, hk0_lt, hk0_ne⟩ := exists_non_deg2_on_sevenFace hconn hmin h3 hd0 hssub
    let idxOf : Fin W.length → Fin 7 := fun j ↦
      have hw := (hW_deg2 (W[j.1]'j.2) (List.getElem_mem _)).1
      ⟨Classical.choose ((mem_faceVertexSet_seven_iff R hd0 _).mp hw),
        (Classical.choose_spec ((mem_faceVertexSet_seven_iff R hd0 _).mp hw)).1⟩
    have hidx_eq : ∀ j : Fin W.length, sevenFaceVertex R d₀ (idxOf j).1 = W[j.1]'j.2 := fun j ↦
      (Classical.choose_spec ((mem_faceVertexSet_seven_iff R hd0 _).mp
        (hW_deg2 (W[j.1]'j.2) (List.getElem_mem _)).1)).2.symm
    have hinj : Function.Injective idxOf := fun j₁ j₂ h ↦ Fin.ext <| hW_nd.getElem_inj_iff.mp <| by
      rw [← hidx_eq j₁, ← hidx_eq j₂, h]
    have himg_sub : Finset.univ.image idxOf ⊆ Finset.univ.erase ⟨k₀, hk0_lt⟩ := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_erase.mpr ⟨fun hx_eq ↦ ?_, Finset.mem_univ _⟩
      have hd2 := (hW_deg2 (W[j.1]'j.2) (List.getElem_mem _)).2
      rw [← hidx_eq j, show (idxOf j).1 = k₀ from congrArg Fin.val hx_eq] at hd2
      exact hk0_ne hd2
    have hc1 := Finset.card_le_card himg_sub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hc1
    omega
  refine ⟨hm_le6, ?_⟩
  obtain ⟨i₀, hi0_lt, hi0_eq⟩ := (mem_faceVertexSet_seven_iff R hd0 _).mp
    (hW_deg2 (W[0]'(by omega)) (List.getElem_mem _)).1
  obtain ⟨i₁, hi1_lt, hi1_eq⟩ := (mem_faceVertexSet_seven_iff R hd0 _).mp
    (hW_deg2 (W[1]'(by omega)) (List.getElem_mem _)).1
  have hadj01 : G.Adj (W[0]'(by omega)) (W[1]'(by omega)) :=
    (List.isChain_iff_getElem.mp hW_chain) 0 (by omega)
  rw [hi0_eq, hi1_eq] at hadj01
  have hstep_gen : ∀ step : ℕ, (step = 1 ∨ step = 6) → (i₀ + step) % 7 = i₁ % 7 →
      ∀ j (hj : j < W.length), W[j]'hj = sevenFaceVertex R d₀ (i₀ + step * j) := by
    intro step hst h01 j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      match j with
      | 0 => simpa using hi0_eq
      | 1 => exact hi1_eq.trans (sevenFaceVertex_eq_of_mod_eq R hd0 (by simpa using h01.symm))
      | k + 2 =>
        have hadj_k : G.Adj (W[k + 1]'(by omega)) (W[k + 2]'hj) :=
          (List.isChain_iff_getElem.mp hW_chain) (k + 1) hj
        obtain ⟨it, hit_lt, hit_eq⟩ := (mem_faceVertexSet_seven_iff R hd0 _).mp
          (hW_deg2 (W[k + 2]'hj) (List.getElem_mem _)).1
        rw [ih (k + 1) (by omega) (by omega), hit_eq] at hadj_k
        have hm := (sevenFace_adj_iff R hmin hodd hd0).mp hadj_k
        by_cases hgood : it % 7 = (i₀ + step * (k + 2)) % 7
        · exact hit_eq.trans (sevenFaceVertex_eq_of_mod_eq R hd0 hgood)
        · exfalso
          have hprev_mod : it % 7 = (i₀ + step * k) % 7 := by
            rcases hst with rfl | rfl <;> omega
          have hprev_eq : W[k + 2]'hj = W[k]'(by omega) :=
            (hit_eq.trans (sevenFaceVertex_eq_of_mod_eq R hd0 hprev_mod)).trans
              (ih k (by omega) (by omega)).symm
          have hinj := hW_nd.getElem_inj_iff.mp hprev_eq
          omega
  rcases (sevenFace_adj_iff R hmin hodd hd0).mp hadj01 with hfwd | hbwd
  · have hstep := hstep_gen 1 (Or.inl rfl) hfwd
    let s := i₀ + 6
    have hs_eq : ∀ (r : ℕ) (hr : r < W.length),
        sevenFaceVertex R d₀ (s + 1 + r) = W[r]'hr := fun r hr ↦ by
      rw [hstep r hr]; exact sevenFaceVertex_eq_of_mod_eq R hd0 (by dsimp [s]; omega)
    refine ⟨s, fun r hr ↦ hs_eq r hr ▸ (hW_deg2 _ (List.getElem_mem _)).2, fun v ↦ ?_,
      Or.inl ⟨?_, ?_⟩⟩
    · refine ⟨fun hv ↦ ?_, fun ⟨r, hr, hv⟩ ↦ hv ▸ hs_eq r hr ▸ List.getElem_mem _⟩
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hv
      exact ⟨r, hr, (hs_eq r hr).symm⟩
    · rw [← List.getElem_zero (by omega), ← hs_eq 0 (by omega)]
    · rw [List.getLast_eq_getElem hW_ne, ← hs_eq (W.length - 1) (by omega)]
      congr 1; omega
  · have hstep := hstep_gen 6 (Or.inr rfl) (by omega)
    let s := i₀ + 6 * W.length
    have hs_eq : ∀ (r : ℕ) (hr : r < W.length),
        sevenFaceVertex R d₀ (s + 1 + r) = W[W.length - 1 - r]'(by omega) := fun r hr ↦ by
      rw [hstep (W.length - 1 - r) (by omega)]
      exact sevenFaceVertex_eq_of_mod_eq R hd0 (by dsimp [s]; omega)
    refine ⟨s, fun r hr ↦ hs_eq r hr ▸ (hW_deg2 _ (List.getElem_mem _)).2, fun v ↦ ?_,
      Or.inr ⟨?_, ?_⟩⟩
    · refine ⟨fun hv ↦ ?_, fun ⟨r, hr, hv⟩ ↦ hv ▸ hs_eq r hr ▸ List.getElem_mem _⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      refine ⟨W.length - 1 - j, by omega, ?_⟩
      rw [hs_eq (W.length - 1 - j) (by omega)]; congr 1; omega
    · rw [← List.getElem_zero (by omega)]
      have h0 : W[0]'(by omega) = W[W.length - 1 - (W.length - 1)]'(by omega) := by
        congr 1; omega
      rw [h0, ← hs_eq (W.length - 1) (by omega)]
      congr 1; omega
    · rw [List.getLast_eq_getElem hW_ne]
      have hl : W[W.length - 1]'(by omega) = W[W.length - 1 - 0]'(by omega) := rfl
      rw [hl, ← hs_eq 0 (by omega)]

/-- Any simple path `W` of at least `2` degree-`2` vertices on the outer `7`-face `f₀` of a
connected short-odd-cycle-free Type 2 plane graph shares a `6⁺`-face `f ≠ f₀` of length at least
`W.length + 1` together with its outer-face boundary neighbors outside `W`. -/
theorem claim_deg2_pair_with_len [Finite V] [Nonempty V] {G : SimpleGraph V}
    {R : G.RotationScheme} {f₀ : Face R}
    (hconn : G.Connected) (hodd : NoShortOddCycles G)
    (ht2 : IsTypeTwoPlaneGraph R f₀)
    {W : List V} (hW_len : 2 ≤ W.length) (hW_nd : W.Nodup) (hW_chain : W.IsChain G.Adj)
    (hW_deg2 : ∀ w ∈ W, w ∈ faceVertexSet R f₀ ∧ (G.neighborSet w).ncard = 2) :
    ∃ f : Face R, f ≠ f₀ ∧ W.length + 1 ≤ faceLength R f ∧ 6 ≤ faceLength R f ∧
      (∀ w ∈ W, w ∈ faceVertexSet R f ∧
        ((faceLength R f : ℚ) - 4) / (faceLength R f : ℚ) ≤ faceToVertexCharge R f w) ∧
      (∀ u ∈ faceVertexSet R f₀, u ∉ W →
        (G.Adj u (W.head (List.ne_nil_of_length_pos (by omega))) ∨
          G.Adj u (W.getLast (List.ne_nil_of_length_pos (by omega)))) →
        u ∈ faceVertexSet R f ∧
          ((faceLength R f : ℚ) - 4) / (faceLength R f : ℚ) ≤ faceToVertexCharge R f u) := by
  rcases (isTypeTwoPlaneGraph_iff R f₀).mp ht2 with ⟨hP, hmin, hf0_len, hf0_ssub, -⟩
  obtain ⟨d₀, rfl⟩ := Quotient.exists_rep f₀
  rw [faceLength_mk] at hf0_len
  obtain ⟨hm_le6, s, hdeg_s, hmem_W, hends⟩ :=
    align_deg2_path_on_sevenFace hconn hmin hodd hf0_len hf0_ssub hW_len hW_nd hW_chain hW_deg2
  obtain ⟨hne_f0, hm1_le, h6_fn, hmem_arc⟩ :=
    sevenFace_deg2_arc_props hP hmin hodd hf0_len (by omega : 1 ≤ W.length) hm_le6 hdeg_s
  let f : Face R := ⟦sevenFaceBackDart R d₀ (s + W.length)⟧
  have h6 : 6 ≤ faceLength R f := h6_fn hW_len
  refine ⟨f, hne_f0, hm1_le, h6, fun w hw ↦ ?_, fun u hu_f0 hu_notW hadj_end ↦ ?_⟩
  · obtain ⟨r, hr, rfl⟩ := (hmem_W w).mp hw
    have hm : sevenFaceVertex R d₀ (s + 1 + r) ∈ faceVertexSet R f := by
      rw [show s + 1 + r = s + (r + 1) by omega]; exact hmem_arc (r + 1) (by omega)
    exact ⟨hm, div_le_faceToVertexCharge_of_mem_faceVertexSet R h6 hm⟩
  · have hadj_s : G.Adj u (sevenFaceVertex R d₀ (s + 1)) ∨
        G.Adj u (sevenFaceVertex R d₀ (s + W.length)) := by
      rcases hends with ⟨hh, hl⟩ | ⟨hh, hl⟩
      · rwa [hh, hl] at hadj_end
      · rw [hh, hl] at hadj_end; exact hadj_end.symm
    obtain ⟨t, _, rfl⟩ := (mem_faceVertexSet_seven_iff R hf0_len u).mp hu_f0
    have humem : sevenFaceVertex R d₀ t ∈ faceVertexSet R f := by
      rcases hadj_s with ha1 | ha2
      · rcases (sevenFace_adj_iff R hmin hodd hf0_len).mp ha1 with h1 | h2
        · rw [sevenFaceVertex_eq_of_mod_eq R hf0_len (show t % 7 = (s + 0) % 7 by omega)]
          exact hmem_arc 0 (by omega)
        · exact (hu_notW ((hmem_W _).mpr ⟨1, by omega,
            sevenFaceVertex_eq_of_mod_eq R hf0_len (show t % 7 = (s + 1 + 1) % 7 by omega)⟩)).elim
      · rcases (sevenFace_adj_iff R hmin hodd hf0_len).mp ha2 with h1 | h2
        · exact (hu_notW ((hmem_W _).mpr ⟨W.length - 2, by omega,
            sevenFaceVertex_eq_of_mod_eq R hf0_len
              (show t % 7 = (s + 1 + (W.length - 2)) % 7 by omega)⟩)).elim
        · rw [sevenFaceVertex_eq_of_mod_eq R hf0_len
            (show t % 7 = (s + (W.length + 1)) % 7 by omega)]
          exact hmem_arc (W.length + 1) (by omega)
    exact ⟨humem, div_le_faceToVertexCharge_of_mem_faceVertexSet R h6 humem⟩

/-- Any simple path `W` of at least `2` degree-`2` vertices on the outer `7`-face `f₀` of a
connected short-odd-cycle-free Type 2 plane graph is incident to a second face `f ≠ f₀` of length
at least `6`, from which every vertex of `W` and every outer-face neighbor of the endpoints of `W`
outside `W` receives at least $(d(f) - 4) / d(f)$. -/
theorem claim_deg2_pair [Finite V] [Nonempty V] {G : SimpleGraph V}
    {R : G.RotationScheme} {f₀ : Face R}
    (hconn : G.Connected) (hodd : NoShortOddCycles G)
    (ht2 : IsTypeTwoPlaneGraph R f₀)
    {W : List V} (hW_len : 2 ≤ W.length) (hW_nd : W.Nodup) (hW_chain : W.IsChain G.Adj)
    (hW_deg2 : ∀ w ∈ W, w ∈ faceVertexSet R f₀ ∧ (G.neighborSet w).ncard = 2) :
    ∃ f : Face R, f ≠ f₀ ∧ 6 ≤ faceLength R f ∧
      (∀ w ∈ W, w ∈ faceVertexSet R f ∧
        ((faceLength R f : ℚ) - 4) / (faceLength R f : ℚ) ≤ faceToVertexCharge R f w) ∧
      (∀ u ∈ faceVertexSet R f₀, u ∉ W →
        (G.Adj u (W.head (by rintro rfl; simp at hW_len)) ∨
          G.Adj u (W.getLast (by rintro rfl; simp at hW_len))) →
        u ∈ faceVertexSet R f ∧
          ((faceLength R f : ℚ) - 4) / (faceLength R f : ℚ) ≤ faceToVertexCharge R f u) := by
  obtain ⟨f, hne, _, h6, hw, hu⟩ :=
    claim_deg2_pair_with_len hconn hodd ht2 hW_len hW_nd hW_chain hW_deg2
  exact ⟨f, hne, h6, hw, hu⟩

end OuterSevenFace

section FinSevenCombinatorics

private def cardTrue7 (P : Fin 7 → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin 7)).filter fun i ↦ P i = true).card

private def mkP7 (b0 b1 b2 b3 b4 b5 b6 : Bool) (i : Fin 7) : Bool :=
  match i.1 with
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => b6

private lemma eq_mkP7 (P : Fin 7 → Bool) :
    P = mkP7 (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) := by
  funext ⟨i, hi⟩; interval_cases i <;> rfl

private lemma fin7_card_three_cases (P : Fin 7 → Bool) (hc : cardTrue7 P = 3) :
    (∃ k : Fin 7, P k = true ∧ P (k + 1) = true) ∨
      ∃ k : Fin 7, P k = true ∧ P (k + 2) = true ∧ P (k + 4) = true := by
  rw [eq_mkP7 P] at hc ⊢; revert hc
  generalize P 0 = b0, P 1 = b1, P 2 = b2, P 3 = b3, P 4 = b4, P 5 = b5, P 6 = b6
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide

private lemma fin7_card_four_adj (P : Fin 7 → Bool) (hc : cardTrue7 P = 4) :
    ∃ k : Fin 7, P k = true ∧ P (k + 1) = true := by
  rw [eq_mkP7 P] at hc ⊢; revert hc
  generalize P 0 = b0, P 1 = b1, P 2 = b2, P 3 = b3, P 4 = b4, P 5 = b5, P 6 = b6
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide

private lemma fin7_card_five_cases (P : Fin 7 → Bool) (hc : cardTrue7 P = 5) :
    (∃ k : Fin 7, P (k + 1) = true ∧ P (k + 2) = true ∧ P (k + 3) = true ∧ P (k + 4) = true) ∨
      ∃ k : Fin 7, P (k + 1) = true ∧ P (k + 2) = true ∧ P (k + 3) = true ∧
        P (k + 5) = true ∧ P (k + 6) = true := by
  rw [eq_mkP7 P] at hc ⊢; revert hc
  generalize P 0 = b0, P 1 = b1, P 2 = b2, P 3 = b3, P 4 = b4, P 5 = b5, P 6 = b6
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide

private lemma fin7_card_six_run (P : Fin 7 → Bool) (hc : cardTrue7 P = 6) :
    ∃ k : Fin 7, P (k + 1) = true ∧ P (k + 2) = true ∧ P (k + 3) = true ∧
      P (k + 4) = true ∧ P (k + 5) = true ∧ P (k + 6) = true := by
  rw [eq_mkP7 P] at hc ⊢; revert hc
  generalize P 0 = b0, P 1 = b1, P 2 = b2, P 3 = b3, P 4 = b4, P 5 = b5, P 6 = b6
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide

end FinSevenCombinatorics

section TypeTwoCases

variable {V : Type*}

private noncomputable def otherFaceGain {G : SimpleGraph V} (R : G.RotationScheme)
    [Fintype (Face R)] (f₀ : Face R) (v : V) : ℚ := by
  classical
  exact ∑ f ∈ Finset.univ.erase f₀, faceToVertexCharge R f v

private noncomputable def isDeg2At (G : SimpleGraph V) (v : V) : Bool := by
  classical
  exact decide ((G.neighborSet v).ncard = 2)

private lemma isDeg2At_eq_true_iff (G : SimpleGraph V) (v : V) :
    isDeg2At G v = true ↔ (G.neighborSet v).ncard = 2 := by
  classical
  unfold isDeg2At
  exact decide_eq_true_iff

private lemma otherFaceGain_nonneg {G : SimpleGraph V} (R : G.RotationScheme)
    [Fintype (Face R)] (f₀ : Face R) (v : V) :
    0 ≤ otherFaceGain R f₀ v := by
  classical
  unfold otherFaceGain
  exact Finset.sum_nonneg fun f _ ↦ faceToVertexCharge_nonneg R f v

private lemma le_otherFaceGain_of_ne {G : SimpleGraph V} (R : G.RotationScheme)
    [Fintype (Face R)] {f f₀ : Face R} {v : V} {c : ℚ} (hne : f ≠ f₀)
    (hc : c ≤ faceToVertexCharge R f v) :
    c ≤ otherFaceGain R f₀ v := by
  classical
  unfold otherFaceGain
  exact le_trans hc (Finset.single_le_sum (fun f' _ ↦ faceToVertexCharge_nonneg R f' v)
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ f⟩))

private lemma four_face_at_deg2_on_sevenFace [Finite V] [Nonempty V] {G : SimpleGraph V}
    (R : G.RotationScheme) (hmin : 2 ≤ minDeg G) (hodd : NoShortOddCycles G)
    {d₀ : G.Dart} (hd0 : R.faceLen d₀ = 7) {k : ℕ}
    (hdeg2 : (G.neighborSet (sevenFaceVertex R d₀ (k + 1))).ncard = 2)
    (hlen4 : R.faceLen (sevenFaceBackDart R d₀ (k + 1)) = 4) :
    ∃ w : V, w ∉ R.faceWalk d₀ ∧
      G.Adj (sevenFaceVertex R d₀ k) w ∧ G.Adj w (sevenFaceVertex R d₀ (k + 2)) ∧
      (∃ d_fwd : G.Dart, R.facePerm (sevenFaceBackDart R d₀ k) = d_fwd ∧
        d_fwd.toProd = (sevenFaceVertex R d₀ k, w)) ∧
      (∃ d_out : G.Dart, d_out.fst = w ∧ R.facePerm d_out = sevenFaceBackDart R d₀ (k + 1) ∧
        d_out.toProd = (w, sevenFaceVertex R d₀ (k + 2))) := by
  have h3 : NoThreeCycle G := ((noShortOddCycles_iff G).mp hodd).1
  let a₀ := sevenFaceBackDart R d₀ (k + 1)
  have hfin : R.HasFiniteFace a₀ := R.hasFiniteFace_of_finite a₀
  have ha1 : R.facePerm a₀ = sevenFaceBackDart R d₀ k :=
    facePerm_sevenFaceBackDart_of_deg2 R hmin h3 hd0 hdeg2
  have ha2_eq : R.facePerm (sevenFaceBackDart R d₀ k) = (R.facePerm ^ 2) a₀ := by
    rw [pow_two, Equiv.Perm.mul_apply, ha1]
  have ha2_fst : ((R.facePerm ^ 2) a₀).fst = sevenFaceVertex R d₀ k := by
    rw [← ha2_eq, R.fst_facePerm]; rfl
  have ha2_snd : ((R.facePerm ^ 2) a₀).snd = ((R.facePerm ^ 3) a₀).fst := by
    rw [← R.fst_facePerm ((R.facePerm ^ 2) a₀)]
    simp [pow_succ', Equiv.Perm.mul_apply]
  have ha4 : R.facePerm ((R.facePerm ^ 3) a₀) = a₀ := by
    have h4 : R.facePerm ((R.facePerm ^ 3) a₀) = (R.facePerm ^ 4) a₀ := by
      simp [pow_succ', Equiv.Perm.mul_apply]
    rw [h4, ← hlen4]; exact R.pow_faceLen_facePerm hfin
  have ha3_snd : ((R.facePerm ^ 3) a₀).snd = sevenFaceVertex R d₀ (k + 2) := by
    rw [← R.fst_facePerm ((R.facePerm ^ 3) a₀), ha4, sevenFaceBackDart_fst]
  let w := ((R.facePerm ^ 3) a₀).fst
  have hadj_kw : G.Adj (sevenFaceVertex R d₀ k) w := by
    rw [← ha2_fst, show w = ((R.facePerm ^ 2) a₀).snd from ha2_snd.symm]
    exact ((R.facePerm ^ 2) a₀).adj
  have hadj_wk2 : G.Adj w (sevenFaceVertex R d₀ (k + 2)) := by
    dsimp [w]; rw [← ha3_snd]; exact ((R.facePerm ^ 3) a₀).adj
  have hw_not_walk : w ∉ R.faceWalk d₀ := by
    intro hw_mem
    obtain ⟨t, ht7, hwt⟩ := (mem_faceWalk_seven_iff R hd0 w).mp hw_mem
    have hadj1 := hadj_kw; have hadj2 := hadj_wk2
    rw [hwt] at hadj1 hadj2
    have hm1 := (sevenFace_adj_iff R hmin hodd hd0).mp hadj1
    have hm2 := (sevenFace_adj_iff R hmin hodd hd0).mp hadj2
    have hw_eq_k1 : w = sevenFaceVertex R d₀ (k + 1) :=
      hwt.trans (sevenFaceVertex_eq_of_mod_eq R hd0 (show t % 7 = (k + 1) % 7 by omega))
    have hnd4 := faceWalk_nodup_of_faceLength_eq_four R hmin a₀ hlen4
    have hg1 : (R.faceWalk a₀)[1]'(by rw [R.length_faceWalk, hlen4]; omega) =
        sevenFaceVertex R d₀ (k + 1) := by
      rw [R.getElem_faceWalk a₀, pow_one, ha1, sevenFaceBackDart_fst]
    have hg3 : (R.faceWalk a₀)[3]'(by rw [R.length_faceWalk, hlen4]; omega) = w :=
      R.getElem_faceWalk a₀ _
    have hinj := hnd4.getElem_inj_iff.mp (hg3.trans (hw_eq_k1.trans hg1.symm))
    omega
  exact ⟨w, hw_not_walk, hadj_kw, hadj_wk2,
    ⟨(R.facePerm ^ 2) a₀, ha2_eq, Prod.ext ha2_fst ha2_snd⟩,
    ⟨(R.facePerm ^ 3) a₀, rfl, ha4, Prod.ext rfl ha3_snd⟩⟩

private lemma exists_six_le_face_case2_indep [Finite V] [Nonempty V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (hmin : 2 ≤ minDeg G) (hodd : NoShortOddCycles G)
    (hnosep : ¬ ∃ (C : List V) (χ : G.Dart → Bool), IsJordanSeparatingSevenCycle R C χ)
    {d₀ : G.Dart} (hd0 : R.faceLen d₀ = 7) {s : ℕ}
    (hdeg0 : (G.neighborSet (sevenFaceVertex R d₀ s)).ncard = 2)
    (hdeg2 : (G.neighborSet (sevenFaceVertex R d₀ (s + 2))).ncard = 2)
    (hdeg4 : (G.neighborSet (sevenFaceVertex R d₀ (s + 4))).ncard = 2) :
    ∃ f : Face R, f ≠ ⟦d₀⟧ ∧ 6 ≤ faceLength R f ∧
      ∃ r : ℕ, ∀ t < 3, sevenFaceVertex R d₀ (r + t) ∈ faceVertexSet R f := by
  have h3 : NoThreeCycle G := ((noShortOddCycles_iff G).mp hodd).1
  have h5 : NoFiveCycle G := ((noShortOddCycles_iff G).mp hodd).2
  have hdeg_s7 : (G.neighborSet (sevenFaceVertex R d₀ (s + 6 + 1))).ncard = 2 := by
    rwa [sevenFaceVertex_eq_of_mod_eq R hd0 (show (s + 6 + 1) % 7 = s % 7 by omega)]
  obtain ⟨hf1_ne, -, -, hf1_arc⟩ :=
    sevenFace_deg2_arc_props hP hmin hodd hd0 (s := s + 6) (m := 1) le_rfl (by omega)
      (fun j hj ↦ by interval_cases j; exact hdeg_s7)
  obtain ⟨hf3_ne, -, -, hf3_arc⟩ :=
    sevenFace_deg2_arc_props hP hmin hodd hd0 (s := s + 1) (m := 1) le_rfl (by omega)
      (fun j hj ↦ by interval_cases j; exact hdeg2)
  obtain ⟨hf5_ne, -, -, hf5_arc⟩ :=
    sevenFace_deg2_arc_props hP hmin hodd hd0 (s := s + 3) (m := 1) le_rfl (by omega)
      (fun j hj ↦ by interval_cases j; exact hdeg4)
  let f₁ : Face R := ⟦sevenFaceBackDart R d₀ (s + 6 + 1)⟧
  let f₃ : Face R := ⟦sevenFaceBackDart R d₀ (s + 1 + 1)⟧
  let f₅ : Face R := ⟦sevenFaceBackDart R d₀ (s + 3 + 1)⟧
  by_cases h6_1 : 6 ≤ faceLength R f₁
  · exact ⟨f₁, hf1_ne, h6_1, s + 6, hf1_arc⟩
  · by_cases h6_3 : 6 ≤ faceLength R f₃
    · exact ⟨f₃, hf3_ne, h6_3, s + 1, hf3_arc⟩
    · by_cases h6_5 : 6 ≤ faceLength R f₅
      · exact ⟨f₅, hf5_ne, h6_5, s + 3, hf5_arc⟩
      · exfalso
        have hlen4_1 : R.faceLen (sevenFaceBackDart R d₀ (s + 6 + 1)) = 4 := by
          rw [← faceLength_mk]
          exact ((faceLength_ne_five_of_noShortOddCycles R hmin hodd f₁).2).resolve_right h6_1
        have hlen4_3 : R.faceLen (sevenFaceBackDart R d₀ (s + 1 + 1)) = 4 := by
          rw [← faceLength_mk]
          exact ((faceLength_ne_five_of_noShortOddCycles R hmin hodd f₃).2).resolve_right h6_3
        have hlen4_5 : R.faceLen (sevenFaceBackDart R d₀ (s + 3 + 1)) = 4 := by
          rw [← faceLength_mk]
          exact ((faceLength_ne_five_of_noShortOddCycles R hmin hodd f₅).2).resolve_right h6_5
        obtain ⟨w₁, hw1_out, hw1_v7, hw1_v2, -, -⟩ :=
          four_face_at_deg2_on_sevenFace R hmin hodd hd0 hdeg_s7 hlen4_1
        obtain ⟨w₃, hw3_out, hw3_v2, hw3_v4, ⟨d_fwd3, hd_fwd3_eq, hd_fwd3_prod⟩, -⟩ :=
          four_face_at_deg2_on_sevenFace R hmin hodd hd0 hdeg2 hlen4_3
        obtain ⟨w₅, hw5_out, hw5_v4, hw5_v6, -, ⟨d_out5, hd_out5_fst, hd_out5_fp, _⟩⟩ :=
          four_face_at_deg2_on_sevenFace R hmin hodd hd0 hdeg4 hlen4_5
        have hw1_v2' : G.Adj w₁ (sevenFaceVertex R d₀ (s + 1)) := by
          rwa [sevenFaceVertex_eq_of_mod_eq R hd0
            (show (s + 6 + 2) % 7 = (s + 1) % 7 by omega)] at hw1_v2
        have hc_ne : ∀ {x y : ℕ}, x % 7 ≠ y % 7 → sevenFaceVertex R d₀ x ≠ sevenFaceVertex R d₀ y :=
          fun h heq ↦ h ((sevenFaceVertex_inj_iff R hmin h3 hd0).mp heq)
        have hc_in_walk : ∀ x : ℕ, sevenFaceVertex R d₀ x ∈ R.faceWalk d₀ := fun x ↦ by
          rw [sevenFaceVertex_eq_of_mod_eq R hd0 (Nat.mod_mod x 7).symm]
          exact (mem_faceWalk_seven_iff R hd0 _).mpr ⟨x % 7, Nat.mod_lt x (by omega), rfl⟩
        have hw1_ne_c : ∀ x : ℕ, w₁ ≠ sevenFaceVertex R d₀ x := fun x h ↦ hw1_out (h ▸ hc_in_walk x)
        have hw3_ne_c : ∀ x : ℕ, w₃ ≠ sevenFaceVertex R d₀ x := fun x h ↦ hw3_out (h ▸ hc_in_walk x)
        have hw5_ne_c : ∀ x : ℕ, w₅ ≠ sevenFaceVertex R d₀ x := fun x h ↦ hw5_out (h ▸ hc_in_walk x)
        have hw1_ne_w3 : w₁ ≠ w₃ := fun heq ↦ by
          have hnd5 : [w₁, sevenFaceVertex R d₀ (s + 3), sevenFaceVertex R d₀ (s + 4),
              sevenFaceVertex R d₀ (s + 5), sevenFaceVertex R d₀ (s + 6)].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
              not_false_eq_true, List.nodup_nil, and_true, not_or]
            exact ⟨⟨hw1_ne_c _, hw1_ne_c _, hw1_ne_c _, hw1_ne_c _⟩,
              ⟨hc_ne (by omega), hc_ne (by omega), hc_ne (by omega)⟩,
              ⟨hc_ne (by omega), hc_ne (by omega)⟩, hc_ne (by omega)⟩
          exact (noFiveCycle_iff_not_exists_vertices G).mp h5
            ⟨w₁, sevenFaceVertex R d₀ (s + 3), sevenFaceVertex R d₀ (s + 4),
              sevenFaceVertex R d₀ (s + 5), sevenFaceVertex R d₀ (s + 6), hnd5,
              heq ▸ hw3_v4, sevenFaceVertex_adj_succ R d₀ (s + 3),
              sevenFaceVertex_adj_succ R d₀ (s + 4),
              sevenFaceVertex_adj_succ R d₀ (s + 5), hw1_v7⟩
        have hw1_ne_w5 : w₁ ≠ w₅ := fun heq ↦ by
          rw [← heq] at hw5_v6
          exact h3.not_adj_of_adj hw5_v6.symm hw1_v7.symm (sevenFaceVertex_adj_succ R d₀ (s + 5))
        have hw3_ne_w5 : w₃ ≠ w₅ := fun heq ↦ by
          rw [← heq] at hw5_v6
          have hv7_v1 : G.Adj (sevenFaceVertex R d₀ (s + 6)) (sevenFaceVertex R d₀ s) := by
            have ha := sevenFaceVertex_adj_succ R d₀ (s + 6)
            rwa [sevenFaceVertex_eq_of_mod_eq R hd0 (show (s + 6 + 1) % 7 = s % 7 by omega)] at ha
          have hnd5 : [w₃, sevenFaceVertex R d₀ (s + 5), sevenFaceVertex R d₀ (s + 6),
              sevenFaceVertex R d₀ s, sevenFaceVertex R d₀ (s + 1)].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
              not_false_eq_true, List.nodup_nil, and_true, not_or]
            exact ⟨⟨hw3_ne_c _, hw3_ne_c _, hw3_ne_c _, hw3_ne_c _⟩,
              ⟨hc_ne (by omega), hc_ne (by omega), hc_ne (by omega)⟩,
              ⟨hc_ne (by omega), hc_ne (by omega)⟩, hc_ne (by omega)⟩
          exact (noFiveCycle_iff_not_exists_vertices G).mp h5
            ⟨w₃, sevenFaceVertex R d₀ (s + 5), sevenFaceVertex R d₀ (s + 6),
              sevenFaceVertex R d₀ s, sevenFaceVertex R d₀ (s + 1), hnd5,
              hw5_v6, sevenFaceVertex_adj_succ R d₀ (s + 5), hv7_v1,
              sevenFaceVertex_adj_succ R d₀ s, hw3_v2⟩
        let Q : List V :=
          [w₁, sevenFaceVertex R d₀ (s + 1), w₃, sevenFaceVertex R d₀ (s + 3),
            sevenFaceVertex R d₀ (s + 4), sevenFaceVertex R d₀ (s + 5),
            sevenFaceVertex R d₀ (s + 6)]
        have hQ_nd : Q.Nodup := by
          simp only [Q, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            not_false_eq_true, List.nodup_nil, and_true, not_or]
          exact ⟨⟨hw1_ne_c _, hw1_ne_w3, hw1_ne_c _, hw1_ne_c _, hw1_ne_c _, hw1_ne_c _⟩,
            ⟨(hw3_ne_c _).symm, hc_ne (by omega), hc_ne (by omega), hc_ne (by omega),
              hc_ne (by omega)⟩,
            ⟨hw3_ne_c _, hw3_ne_c _, hw3_ne_c _, hw3_ne_c _⟩,
            ⟨hc_ne (by omega), hc_ne (by omega), hc_ne (by omega)⟩,
            ⟨hc_ne (by omega), hc_ne (by omega)⟩, hc_ne (by omega)⟩
        have hQ_cl : G.IsClosedSeqWalk Q := by
          rw [isClosedSeqWalk_iff]
          refine ⟨List.cons_ne_nil _ _, ?_, Or.inr hw1_v7.symm⟩
          simp only [Q, List.isChain_cons_cons, List.isChain_singleton, and_true, walkStep_iff]
          exact ⟨Or.inr hw1_v2', Or.inr hw3_v2, Or.inr hw3_v4,
            Or.inr (sevenFaceVertex_adj_succ R d₀ (s + 3)),
            Or.inr (sevenFaceVertex_adj_succ R d₀ (s + 4)),
            Or.inr (sevenFaceVertex_adj_succ R d₀ (s + 5))⟩
        obtain ⟨χ, hχ⟩ := hP.exists_cycle_side hQ_cl hQ_nd (by simp [Q])
        let d_u := sevenFaceBackDart R d₀ (s + 1)
        have hdu_fst : d_u.fst = sevenFaceVertex R d₀ (s + 2) := sevenFaceBackDart_fst R d₀ (s + 1)
        have hv3_notQ : sevenFaceVertex R d₀ (s + 2) ∉ Q := by
          simp only [Q, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨(hw1_ne_c _).symm, hc_ne (by omega), (hw3_ne_c _).symm, hc_ne (by omega),
            hc_ne (by omega), hc_ne (by omega), hc_ne (by omega)⟩
        have hdu_true : χ d_u = true := by
          rw [← hχ.1 d_u, hd_fwd3_eq]
          exact hχ.2.2.2 d_fwd3 ⟨1, by simp [Q], hd_fwd3_prod⟩
        have hw5_notQ : w₅ ∉ Q := by
          simp only [Q, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨hw1_ne_w5.symm, hw5_ne_c _, hw3_ne_w5.symm, hw5_ne_c _,
            hw5_ne_c _, hw5_ne_c _, hw5_ne_c _⟩
        have hdw_false : χ d_out5 = false := by
          rw [← hχ.1 d_out5, hd_out5_fp]
          refine hχ.eq_false_of_bwd ⟨4, by simp [Q], ?_⟩
          change (sevenFaceDart R d₀ (s + 4)).toProd =
            (sevenFaceVertex R d₀ (s + 4), sevenFaceVertex R d₀ (s + 5))
          exact Prod.ext rfl (sevenFaceDart_snd R d₀ (s + 4))
        exact hnosep ⟨Q, χ, (isJordanSeparatingSevenCycle_iff R Q χ).mpr
          ⟨hQ_cl, hQ_nd, rfl, hχ,
            ⟨sevenFaceVertex R d₀ (s + 2), hv3_notQ, d_u, hdu_fst,
              fun hm ↦ hv3_notQ (hdu_fst ▸ (mem_of_mem_cycleEdgeSet hm).1), hdu_true⟩,
            ⟨w₅, hw5_notQ, d_out5, hd_out5_fst,
              fun hm ↦ hw5_notQ (hd_out5_fst ▸ (mem_of_mem_cycleEdgeSet hm).1), hdw_false⟩⟩⟩

private lemma sevenFace_outer_inc_eq_one [Finite V] [Nonempty V] {G : SimpleGraph V}
    (R : G.RotationScheme) (hmin : 2 ≤ minDeg G) (h3 : NoThreeCycle G)
    {d₀ : G.Dart} (hd0 : R.faceLen d₀ = 7) {i : ℕ} (hi : i < 7) :
    faceIncidenceCount R ⟦d₀⟧ (sevenFaceVertex R d₀ i) = 1 := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  rw [faceIncidenceCount_def]
  have hset :
      {d : G.Dart | (⟦d⟧ : Face R) = ⟦d₀⟧ ∧ d.fst = sevenFaceVertex R d₀ i} =
        {sevenFaceDart R d₀ i} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hd, hfst⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hfin : R.HasFiniteFace d₀ := R.hasFiniteFace_of_finite d₀
      obtain ⟨n, hn⟩ := (Quotient.exact hd).symm.exists_nat_pow_eq
      have hm := R.pow_facePerm_mod_faceLen hfin n
      rw [hd0] at hm
      have hd_eq : sevenFaceDart R d₀ (n % 7) = d := hm.trans hn
      have hmod := (sevenFaceVertex_inj_iff R hmin h3 hd0).mp
        ((congrArg (fun x : G.Dart ↦ x.fst) hd_eq).trans hfst)
      have hlt : n % 7 < 7 := Nat.mod_lt n (by omega)
      rw [← hd_eq, show n % 7 = i by omega]
    · subst h
      have hsc : R.facePerm.SameCycle d₀ (sevenFaceDart R d₀ i) := ⟨(i : ℤ), by rw [zpow_natCast]⟩
      exact ⟨(Quotient.sound hsc).symm, rfl⟩
  rw [hset, Set.ncard_singleton]

private lemma vertex_on_sevenFace_charge_lb [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (R : G.RotationScheme) [Fintype (Face R)] (hmin : 2 ≤ minDeg G) (h3 : NoThreeCycle G)
    {d₀ : G.Dart} (hd0 : R.faceLen d₀ = 7) (i : Fin 7) :
    (-4 / 3 : ℚ) - (2 / 3 : ℚ) * (if isDeg2At G (sevenFaceVertex R d₀ i.1) = true then 1 else 0) +
        (3 / 7 : ℚ) + otherFaceGain R ⟦d₀⟧ (sevenFaceVertex R d₀ i.1) ≤
      finalVertexCharge R (faceVertexSet R ⟦d₀⟧) (sevenFaceVertex R d₀ i.1) := by
  classical
  let V₀ := faceVertexSet R ⟦d₀⟧
  let v := sevenFaceVertex R d₀ i.1
  have hv_mem : v ∈ V₀ := (mem_faceVertexSet_seven_iff R hd0 v).mpr ⟨i.1, i.2, rfl⟩
  have hin_zero : ∑ u : V, vertexToVertexCharge G V₀ u v = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ vertexToVertexCharge_eq_zero ?_
    rintro ⟨_, _, hv_not, _⟩; exact hv_not hv_mem
  have hf0_charge : faceToVertexCharge R ⟦d₀⟧ v = 3 / 7 := by
    have h6 : 6 ≤ faceLength R ⟦d₀⟧ := by rw [faceLength_mk, hd0]; omega
    rw [faceToVertexCharge_of_six_le R v h6, faceLength_mk, hd0,
      sevenFace_outer_inc_eq_one R hmin h3 hd0 i.2]
    norm_num
  have hf_split : (∑ f : Face R, faceToVertexCharge R f v) =
      (3 / 7 : ℚ) + otherFaceGain R ⟦d₀⟧ v := by
    unfold otherFaceGain
    rw [← hf0_charge]
    exact (Finset.add_sum_erase Finset.univ (fun f ↦ faceToVertexCharge R f v)
      (Finset.mem_univ _)).symm
  let Out_v : Finset V := Finset.univ.filter fun w : V ↦ G.Adj v w ∧ w ∉ V₀
  let In_v : Finset V := Finset.univ.filter fun w : V ↦ G.Adj v w ∧ w ∈ V₀
  have hdisj : Disjoint Out_v In_v := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Out_v, In_v, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1.2 h2.2
  have hunion : Out_v ∪ In_v = (G.neighborSet v).toFinset := by
    ext w
    simp only [Out_v, In_v, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_toFinset, mem_neighborSet]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
      fun h ↦ if hm : w ∈ V₀ then Or.inr ⟨h, hm⟩ else Or.inl ⟨h, hm⟩⟩
  have hcard_part : Out_v.card + In_v.card = (G.neighborSet v).ncard := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, ← Set.ncard_eq_toFinset_card']
  have hIn_ge2 : 2 ≤ In_v.card := by
    let u₁ := sevenFaceVertex R d₀ ((i.1 + 6) % 7)
    let u₂ := sevenFaceVertex R d₀ ((i.1 + 1) % 7)
    have hne12 : u₁ ≠ u₂ := fun h ↦ by
      have hm := (sevenFaceVertex_inj_iff R hmin h3 hd0).mp h; omega
    have hsub : ({u₁, u₂} : Finset V) ⊆ In_v := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [In_v, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hw with rfl | rfl
      · refine ⟨?_, (mem_faceVertexSet_seven_iff R hd0 _).mpr ⟨_, Nat.mod_lt _ (by omega), rfl⟩⟩
        dsimp [u₁, v]; rw [sevenFaceVertex_eq_of_mod_eq R hd0 (Nat.mod_mod _ 7)]
        have ha := (sevenFaceVertex_adj_succ R d₀ (i.1 + 6)).symm
        rwa [sevenFaceVertex_eq_of_mod_eq R hd0 (show (i.1 + 6 + 1) % 7 = i.1 % 7 by omega)] at ha
      · refine ⟨?_, (mem_faceVertexSet_seven_iff R hd0 _).mpr ⟨_, Nat.mod_lt _ (by omega), rfl⟩⟩
        dsimp [u₂, v]; rw [sevenFaceVertex_eq_of_mod_eq R hd0 (Nat.mod_mod _ 7)]
        exact sevenFaceVertex_adj_succ R d₀ i.1
    exact (Finset.card_pair hne12) ▸ Finset.card_le_card hsub
  have hout_le : ∑ w : V, vertexToVertexCharge G V₀ v w ≤ (Out_v.card : ℚ) * (1 / 3) := by
    have hsupp : ∑ w : V, vertexToVertexCharge G V₀ v w =
        ∑ w ∈ Out_v, vertexToVertexCharge G V₀ v w := by
      symm
      refine Finset.sum_subset (Finset.subset_univ Out_v) fun w _ hw_not ↦
        vertexToVertexCharge_eq_zero ?_
      rintro ⟨hadj, _, hw_out, _⟩
      exact hw_not (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj, hw_out⟩)
    calc ∑ w : V, vertexToVertexCharge G V₀ v w
        = ∑ w ∈ Out_v, vertexToVertexCharge G V₀ v w := hsupp
      _ ≤ ∑ _w ∈ Out_v, (1 / 3 : ℚ) :=
          Finset.sum_le_sum fun w _ ↦ vertexToVertexCharge_le_one_third G V₀ v w
      _ = (Out_v.card : ℚ) * (1 / 3) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hdeg_ge2 : 2 ≤ (G.neighborSet v).ncard := (le_minDeg_iff G 2).mp hmin v
  have hnet_lb :
      (-4 / 3 : ℚ) - (2 / 3 : ℚ) * (if isDeg2At G v = true then 1 else 0) ≤
        initialVertexCharge G v - ∑ w : V, vertexToVertexCharge G V₀ v w := by
    by_cases hd2 : (G.neighborSet v).ncard = 2
    · have hd2_b : isDeg2At G v = true := (isDeg2At_eq_true_iff G v).mpr hd2
      have hOut0 : Out_v.card = 0 := by omega
      rw [hOut0] at hout_le
      rw [ite_eq_left_iff.mpr fun h ↦ (h hd2_b).elim, initialVertexCharge_apply, hd2]
      linarith
    · have hd2_b : ¬ isDeg2At G v = true := fun h ↦ hd2 ((isDeg2At_eq_true_iff G v).mp h)
      have hOut_rat : (Out_v.card : ℚ) ≤ ((G.neighborSet v).ncard : ℚ) - 2 := by
        have h1 : (Out_v.card : ℚ) ≤ (((G.neighborSet v).ncard - 2 : ℕ) : ℚ) := by
          exact_mod_cast (show Out_v.card ≤ (G.neighborSet v).ncard - 2 by omega)
        rwa [Nat.cast_sub hdeg_ge2] at h1
      have hd3_rat : (3 : ℚ) ≤ ((G.neighborSet v).ncard : ℚ) := by
        exact_mod_cast (show 3 ≤ (G.neighborSet v).ncard by omega)
      rw [ite_eq_right_iff.mpr fun h ↦ (hd2_b h).elim, initialVertexCharge_apply]
      linarith
  rw [finalVertexCharge_apply, hin_zero, hf_split]
  linarith

private lemma arc_otherFaceGain_sum_lb [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) [Fintype (Face R)] {d₀ : G.Dart} (hd0 : R.faceLen d₀ = 7)
    {s r : ℕ} (hr7 : r ≤ 7) {c : ℚ} (hc_nn : 0 ≤ c)
    (harc : ∀ t < r, c ≤ otherFaceGain R ⟦d₀⟧ (sevenFaceVertex R d₀ (s + t))) :
    (r : ℚ) * c ≤ ∑ i : Fin 7, otherFaceGain R ⟦d₀⟧ (sevenFaceVertex R d₀ i.1) := by
  let emb : Fin r → Fin 7 := fun t ↦ ⟨(s + t.1) % 7, Nat.mod_lt _ (by omega)⟩
  have hemb_inj : Function.Injective emb := fun t₁ t₂ h ↦ by
    have hm : (s + t₁.1) % 7 = (s + t₂.1) % 7 := congrArg Fin.val h
    have h1 := t₁.2; have h2 := t₂.2
    exact Fin.ext (by omega)
  let S : Finset (Fin 7) := Finset.univ.image emb
  have hS_card : S.card = r := by
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]
  have hS_mem : ∀ i ∈ S, c ≤ otherFaceGain R ⟦d₀⟧ (sevenFaceVertex R d₀ i.1) := by
    intro i hi
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hi
    dsimp [emb]
    rw [sevenFaceVertex_eq_of_mod_eq R hd0 (Nat.mod_mod _ 7)]
    exact harc t.1 t.2
  have hnn := hc_nn
  calc (r : ℚ) * c = ∑ _i ∈ S, c := by rw [← hS_card]; simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, otherFaceGain R ⟦d₀⟧ (sevenFaceVertex R d₀ i.1) := Finset.sum_le_sum hS_mem
    _ ≤ ∑ i : Fin 7, otherFaceGain R ⟦d₀⟧ (sevenFaceVertex R d₀ i.1) :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦
          otherFaceGain_nonneg R ⟦d₀⟧ (sevenFaceVertex R d₀ i.1)

private lemma gain_gt_of_type2 [Finite V] [Nonempty V] {G : SimpleGraph V}
    {R : G.RotationScheme} [Fintype (Face R)]
    (hconn : G.Connected) (hodd : NoShortOddCycles G)
    (hnosep : ¬ ∃ (C : List V) (χ : G.Dart → Bool), IsJordanSeparatingSevenCycle R C χ)
    {d₀ : G.Dart} (ht2 : IsTypeTwoPlaneGraph R ⟦d₀⟧) :
    ((2 / 3 : ℚ) * (cardTrue7 (fun i ↦ isDeg2At G (sevenFaceVertex R d₀ i.1)) : ℚ) - 5 / 3) <
      ∑ i : Fin 7, otherFaceGain R ⟦d₀⟧ (sevenFaceVertex R d₀ i.1) := by
  classical
  rcases (isTypeTwoPlaneGraph_iff R ⟦d₀⟧).mp ht2 with ⟨hP, hmin, hd0, hssub, -⟩
  rw [faceLength_mk] at hd0
  have h3 : NoThreeCycle G := ((noShortOddCycles_iff G).mp hodd).1
  let P : Fin 7 → Bool := fun i ↦ isDeg2At G (sevenFaceVertex R d₀ i.1)
  have hP_deg2 : ∀ (k : Fin 7) (m : ℕ), P (k + Fin.ofNat 7 m) = true →
      (G.neighborSet (sevenFaceVertex R d₀ (k.1 + m))).ncard = 2 := by
    intro k m hPm
    have hidx : (k + Fin.ofNat 7 m).1 = (k.1 + m) % 7 := by
      simp [Fin.val_add, Fin.ofNat_eq_cast, Nat.add_mod]
    have hd := (isDeg2At_eq_true_iff G _).mp hPm
    rwa [hidx, sevenFaceVertex_eq_of_mod_eq R hd0 (Nat.mod_mod _ 7)] at hd
  have hn2_le6 : cardTrue7 P ≤ 6 := by
    obtain ⟨k₀, hk0_lt, hk0_ne⟩ := exists_non_deg2_on_sevenFace hconn hmin h3 hd0 hssub
    have hsub : (Finset.univ.filter fun i : Fin 7 ↦ P i = true) ⊆
        Finset.univ.erase ⟨k₀, hk0_lt⟩ := by
      intro i hi
      have hPi := (isDeg2At_eq_true_iff G _).mp (Finset.mem_filter.mp hi).2
      refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ i⟩
      rw [show i.1 = k₀ from congrArg Fin.val heq] at hPi
      exact hk0_ne hPi
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem (Finset.mem_univ _)] at hc
  have hpair_lb : (∃ k : Fin 7, P k = true ∧ P (k + 1) = true) →
      (4 / 3 : ℚ) ≤ ∑ i : Fin 7, otherFaceGain R ⟦d₀⟧ (sevenFaceVertex R d₀ i.1) := by
    rintro ⟨k, hk0, hk1⟩
    have hd_0 : (G.neighborSet (sevenFaceVertex R d₀ (k.1 + 6 + 1))).ncard = 2 := by
      rw [sevenFaceVertex_eq_of_mod_eq R hd0 (show (k.1 + 6 + 1) % 7 = k.1 % 7 by omega)]
      exact (isDeg2At_eq_true_iff G _).mp hk0
    have hd_1 : (G.neighborSet (sevenFaceVertex R d₀ (k.1 + 6 + 2))).ncard = 2 := by
      rw [sevenFaceVertex_eq_of_mod_eq R hd0 (show (k.1 + 6 + 2) % 7 = (k.1 + 1) % 7 by omega)]
      exact hP_deg2 k 1 hk1
    obtain ⟨hne_f0, -, h6_fn, harc⟩ :=
      sevenFace_deg2_arc_props hP hmin hodd hd0 (m := 2) (by omega) (by omega) (s := k.1 + 6)
        (fun j hj ↦ by interval_cases j <;> [exact hd_0; exact hd_1])
    have hlb := arc_otherFaceGain_sum_lb R hd0 (s := k.1 + 6) (r := 4) (by omega)
      (c := 1 / 3) (by norm_num) fun t ht ↦
        le_otherFaceGain_of_ne R hne_f0
          (one_third_le_faceToVertexCharge_of_six_le R (h6_fn le_rfl) (harc t ht))
    linarith
  by_cases hn2_le2 : cardTrue7 P ≤ 2
  · have hsum_nn : 0 ≤ ∑ i : Fin 7, otherFaceGain R ⟦d₀⟧ (sevenFaceVertex R d₀ i.1) :=
      Finset.sum_nonneg fun i _ ↦ otherFaceGain_nonneg R ⟦d₀⟧ (sevenFaceVertex R d₀ i.1)
    have hn2_rat : (cardTrue7 P : ℚ) ≤ 2 := by exact_mod_cast hn2_le2
    change (2 / 3 : ℚ) * (cardTrue7 P : ℚ) - 5 / 3 < _
    linarith
  · change (2 / 3 : ℚ) * (cardTrue7 P : ℚ) - 5 / 3 < _
    rcases (show cardTrue7 P = 3 ∨ cardTrue7 P = 4 ∨ cardTrue7 P = 5 ∨ cardTrue7 P = 6 by
        omega) with hc3 | hc4 | hc5 | hc6
    · rw [hc3]
      rcases fin7_card_three_cases P hc3 with hadj | ⟨k, hk0, hk2, hk4⟩
      · have hlb := hpair_lb hadj; linarith
      · obtain ⟨f, hf_ne, h6, r, harc⟩ :=
          exists_six_le_face_case2_indep hP hmin hodd hnosep hd0
            ((isDeg2At_eq_true_iff G _).mp hk0) (hP_deg2 k 2 hk2) (hP_deg2 k 4 hk4)
        have hlb := arc_otherFaceGain_sum_lb R hd0 (s := r) (r := 3) (by omega)
          (c := 1 / 3) (by norm_num) fun t ht ↦
            le_otherFaceGain_of_ne R hf_ne
              (one_third_le_faceToVertexCharge_of_six_le R h6 (harc t ht))
        linarith
    · rw [hc4]; have hlb := hpair_lb (fin7_card_four_adj P hc4); linarith
    · rw [hc5]
      rcases fin7_card_five_cases P hc5 with ⟨k, h1, h2, h3', h4⟩ | ⟨k, h1, h2, h3', h5', h6'⟩
      · obtain ⟨hne_f0, -, h6_fn, harc⟩ :=
          sevenFace_deg2_arc_props hP hmin hodd hd0 (m := 4) (by omega) (by omega) (s := k.1)
            (fun j hj ↦ by
              interval_cases j
              · exact hP_deg2 k 1 h1
              · exact hP_deg2 k 2 h2
              · exact hP_deg2 k 3 h3'
              · exact hP_deg2 k 4 h4)
        have hlb := arc_otherFaceGain_sum_lb R hd0 (s := k.1) (r := 6) (by omega)
          (c := 1 / 3) (by norm_num) fun t ht ↦
            le_otherFaceGain_of_ne R hne_f0
              (one_third_le_faceToVertexCharge_of_six_le R (h6_fn (by omega)) (harc t ht))
        linarith
      · obtain ⟨hne_1, -, h6_1_fn, harc1⟩ :=
          sevenFace_deg2_arc_props hP hmin hodd hd0 (m := 3) (by omega) (by omega) (s := k.1)
            (fun j hj ↦ by
              interval_cases j
              · exact hP_deg2 k 1 h1
              · exact hP_deg2 k 2 h2
              · exact hP_deg2 k 3 h3')
        obtain ⟨hne_2, -, h6_2_fn, harc2⟩ :=
          sevenFace_deg2_arc_props hP hmin hodd hd0 (m := 2) (by omega) (by omega) (s := k.1 + 4)
            (fun j hj ↦ by
              interval_cases j
              · exact hP_deg2 k 5 h5'
              · exact hP_deg2 k 6 h6')
        have hlb := arc_otherFaceGain_sum_lb R hd0 (s := k.1) (r := 7) le_rfl
          (c := 1 / 3) (by norm_num) fun t ht ↦ by
            by_cases ht5 : t < 5
            · exact le_otherFaceGain_of_ne R hne_1
                (one_third_le_faceToVertexCharge_of_six_le R (h6_1_fn (by omega)) (harc1 t ht5))
            · rw [show k.1 + t = (k.1 + 4) + (t - 4) by omega]
              exact le_otherFaceGain_of_ne R hne_2
                (one_third_le_faceToVertexCharge_of_six_le R (h6_2_fn (by omega))
                  (harc2 (t - 4) (by omega)))
        linarith
    · rw [hc6]
      obtain ⟨k, h1, h2, h3', h4, h5', h6'⟩ := fin7_card_six_run P hc6
      obtain ⟨hne_f0, h7_len, h6_fn, harc⟩ :=
        sevenFace_deg2_arc_props hP hmin hodd hd0 (m := 6) (by omega) le_rfl (s := k.1)
          (fun j hj ↦ by
            interval_cases j
            · exact hP_deg2 k 1 h1
            · exact hP_deg2 k 2 h2
            · exact hP_deg2 k 3 h3'
            · exact hP_deg2 k 4 h4
            · exact hP_deg2 k 5 h5'
            · exact hP_deg2 k 6 h6')
      let f : Face R := ⟦sevenFaceBackDart R d₀ (k.1 + 6)⟧
      have h37_div : (3 / 7 : ℚ) ≤ ((faceLength R f : ℚ) - 4) / (faceLength R f : ℚ) := by
        have hL7 : (7 : ℚ) ≤ (faceLength R f : ℚ) := by exact_mod_cast h7_len
        have hL0 : (0 : ℚ) < (faceLength R f : ℚ) := by linarith
        rw [div_le_div_iff₀ (by norm_num) hL0]; linarith
      have hlb := arc_otherFaceGain_sum_lb R hd0 (s := k.1) (r := 7) le_rfl
        (c := 3 / 7) (by norm_num) fun t ht ↦
          le_otherFaceGain_of_ne R hne_f0 (le_trans h37_div
            (div_le_faceToVertexCharge_of_mem_faceVertexSet R (h6_fn (by omega))
              (harc t (by omega))))
      linarith

end TypeTwoCases

section KeyLemma

variable {V : Type*}

/-- Type 1 discharging Key Lemma under the absence of Jordan-separating `7`-cycles: every connected
finite nonempty Type 1 plane graph with no short odd cycles contains a good vertex-neighbor pair. -/
theorem key_lemma_type1_of_no_jordanSeparatingSevenCycle [Finite V] [Nonempty V]
    {G : SimpleGraph V} {R : G.RotationScheme}
    (hconn : G.Connected) (hodd : NoShortOddCycles G)
    (_hnosep : ¬ ∃ (C : List V) (χ : G.Dart → Bool), IsJordanSeparatingSevenCycle R C χ)
    (ht1 : IsTypeOnePlaneGraph R) :
    ∃ v w : V, v ∉ (∅ : Set V) ∧ w ∉ (∅ : Set V) ∧ IsGoodNeighbor R ∅ v w := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (Face R) := Fintype.ofFinite (Face R)
  rcases (isTypeOnePlaneGraph_iff R).mp ht1 with ⟨hP, hmin3⟩
  have hmin2 : 2 ≤ minDeg G := by omega
  by_contra hnogood
  have hv_nn : ∀ v : V, 0 ≤ finalVertexCharge R ∅ v := fun v ↦
    finalVertexCharge_nonneg_of_notMem R hmin2 hodd
      (fun u _ ↦ (le_minDeg_iff G 3).mp hmin3 u) hnogood (Set.notMem_empty v)
  have hf_zero : ∀ f : Face R, finalFaceCharge R f = 0 :=
    finalFaceCharge_eq_zero R hmin2 hodd
  have hsum_v : 0 ≤ ∑ v : V, finalVertexCharge R ∅ v := Finset.sum_nonneg fun v _ ↦ hv_nn v
  have hsum_f : ∑ f : Face R, finalFaceCharge R f = 0 := by simp [hf_zero]
  have htot := sum_finalCharge_eq_neg_eight R ∅ hconn hP hmin2
  linarith

/-- Type 2 discharging Key Lemma under the absence of Jordan-separating `7`-cycles: every connected
finite nonempty Type 2 plane graph `(G, R, f₀)` with no short odd cycles and no Jordan-separating
`7`-cycles contains a good vertex `v` and good neighbor `w` both lying outside `V(f₀)`. -/
theorem key_lemma_type2_of_no_jordanSeparatingSevenCycle [Finite V] [Nonempty V]
    {G : SimpleGraph V} {R : G.RotationScheme} {f₀ : Face R}
    (hconn : G.Connected) (hodd : NoShortOddCycles G)
    (hnosep : ¬ ∃ (C : List V) (χ : G.Dart → Bool), IsJordanSeparatingSevenCycle R C χ)
    (ht2 : IsTypeTwoPlaneGraph R f₀) :
    ∃ v w : V, v ∉ faceVertexSet R f₀ ∧ w ∉ faceVertexSet R f₀ ∧
      IsGoodNeighbor R (faceVertexSet R f₀) v w := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (Face R) := Fintype.ofFinite (Face R)
  obtain ⟨d₀, rfl⟩ := Quotient.exists_rep f₀
  rcases (isTypeTwoPlaneGraph_iff R ⟦d₀⟧).mp ht2 with ⟨hP, hmin, hd0, -, hdeg2_on⟩
  rw [faceLength_mk] at hd0
  have h3 : NoThreeCycle G := ((noShortOddCycles_iff G).mp hodd).1
  by_contra hnogood
  let V₀ := faceVertexSet R ⟦d₀⟧
  have hdeg3_out : ∀ u ∉ V₀, 3 ≤ (G.neighborSet u).ncard := by
    intro u hu
    have hge2 := (le_minDeg_iff G 2).mp hmin u
    have hne2 : (G.neighborSet u).ncard ≠ 2 := fun h2 ↦ hu (hdeg2_on u h2)
    omega
  have hv_out_nn : ∀ v : V, v ∉ V₀ → 0 ≤ finalVertexCharge R V₀ v := fun v hv ↦
    finalVertexCharge_nonneg_of_notMem R hmin hodd hdeg3_out hnogood hv
  have hf_zero : ∀ f : Face R, finalFaceCharge R f = 0 := finalFaceCharge_eq_zero R hmin hodd
  let φ : Fin 7 → V := fun i ↦ sevenFaceVertex R d₀ i.1
  have hφ_inj : Function.Injective φ := fun i₁ i₂ heq ↦ by
    have hm := (sevenFaceVertex_inj_iff R hmin h3 hd0).mp heq
    have h1 := i₁.2; have h2 := i₂.2
    exact Fin.ext (by omega)
  have himg_eq : Finset.univ.image φ = V₀.toFinset := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_toFinset, V₀,
      mem_faceVertexSet_seven_iff R hd0, φ]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi.symm⟩, fun ⟨i, hi, hv⟩ ↦ ⟨⟨i, hi⟩, hv.symm⟩⟩
  have hsum_split : (∑ v : V, finalVertexCharge R V₀ v) =
      (∑ i : Fin 7, finalVertexCharge R V₀ (φ i)) +
        ∑ v ∈ Finset.univ \ V₀.toFinset, finalVertexCharge R V₀ v := by
    rw [← Finset.sum_image (fun _ _ _ _ h ↦ hφ_inj h), himg_eq]
    rw [← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hsum_compl_nn : 0 ≤ ∑ v ∈ Finset.univ \ V₀.toFinset, finalVertexCharge R V₀ v := by
    refine Finset.sum_nonneg fun v hv ↦ hv_out_nn v ?_
    simpa [Set.mem_toFinset] using (Finset.mem_sdiff.mp hv).2
  let P : Fin 7 → Bool := fun i ↦ isDeg2At G (sevenFaceVertex R d₀ i.1)
  have hV0_lb : -(2 / 3 : ℚ) * (cardTrue7 P : ℚ) - 19 / 3 +
      (∑ i : Fin 7, otherFaceGain R ⟦d₀⟧ (φ i)) ≤
        ∑ i : Fin 7, finalVertexCharge R V₀ (φ i) := by
    have hpt := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 7)))
      fun i _ ↦ vertex_on_sevenFace_charge_lb R hmin h3 hd0 i
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hpt
    have hboole :
        (∑ x : Fin 7, (if isDeg2At G (sevenFaceVertex R d₀ x.1) = true then (1 : ℚ) else 0)) =
          (cardTrue7 P : ℚ) := by
      change (∑ x : Fin 7, (if P x = true then (1 : ℚ) else 0)) = (cardTrue7 P : ℚ)
      rw [Finset.sum_boole]; rfl
    rw [hboole] at hpt
    linarith
  have hgain_gt : ((2 / 3 : ℚ) * (cardTrue7 P : ℚ) - 5 / 3) <
      ∑ i : Fin 7, otherFaceGain R ⟦d₀⟧ (φ i) :=
    gain_gt_of_type2 hconn hodd hnosep ht2
  have hsum_f : ∑ f : Face R, finalFaceCharge R f = 0 := by simp [hf_zero]
  have htot := sum_finalCharge_eq_neg_eight R V₀ hconn hP hmin
  linarith

/-- Type 1 discharging Key Lemma: every connected finite nonempty Type 1 plane graph with no short
odd cycles and no separating `7`-cycles contains a good vertex-neighbor pair. -/
theorem key_lemma_type1 [Finite V] [Nonempty V]
    {G : SimpleGraph V} {R : G.RotationScheme}
    (hconn : G.Connected) (hodd : NoShortOddCycles G)
    (hnosep : ¬ ∃ C : List V, C.length = 7 ∧ IsSeparatingCycle G C)
    (ht1 : IsTypeOnePlaneGraph R) :
    ∃ v w : V, v ∉ (∅ : Set V) ∧ w ∉ (∅ : Set V) ∧ IsGoodNeighbor R ∅ v w :=
  key_lemma_type1_of_no_jordanSeparatingSevenCycle hconn hodd
    (fun ⟨C, _, hJ⟩ ↦ hnosep ⟨C, (isJordanSeparatingSevenCycle_iff R C _).mp hJ |>.2.2.1,
      hJ.isSeparatingCycle⟩) ht1

/-- Type 2 discharging Key Lemma: every connected finite nonempty Type 2 plane graph `(G, R, f₀)`
with no short odd cycles and no separating `7`-cycles contains a good vertex `v` and good neighbor
`w` both lying outside `V(f₀)`. -/
theorem key_lemma_type2 [Finite V] [Nonempty V]
    {G : SimpleGraph V} {R : G.RotationScheme} {f₀ : Face R}
    (hconn : G.Connected) (hodd : NoShortOddCycles G)
    (hnosep : ¬ ∃ C : List V, C.length = 7 ∧ IsSeparatingCycle G C)
    (ht2 : IsTypeTwoPlaneGraph R f₀) :
    ∃ v w : V, v ∉ faceVertexSet R f₀ ∧ w ∉ faceVertexSet R f₀ ∧
      IsGoodNeighbor R (faceVertexSet R f₀) v w :=
  key_lemma_type2_of_no_jordanSeparatingSevenCycle hconn hodd
    (fun ⟨C, _, hJ⟩ ↦ hnosep ⟨C, (isJordanSeparatingSevenCycle_iff R C _).mp hJ |>.2.2.1,
      hJ.isSeparatingCycle⟩) ht2

/-- Unified discharging Key Lemma: in any connected finite nonempty plane graph with no `3`-cycles,
no `5`-cycles, and no separating `7`-cycles that is either Type 1 ($T = \emptyset$) or Type 2 with
outer `7`-face $f_0$ ($T = V(f_0)$), there exist a good vertex `v` and a good neighbor `w` of `v`
with $v, w \notin T$. -/
theorem key_lemma [Finite V] [Nonempty V] {G : SimpleGraph V} {R : G.RotationScheme}
    {T : Set V} (hconn : G.Connected) (hodd : NoShortOddCycles G)
    (hnosep : ¬ ∃ C : List V, C.length = 7 ∧ IsSeparatingCycle G C)
    (htype : (IsTypeOnePlaneGraph R ∧ T = ∅) ∨
      ∃ f₀ : Face R, IsTypeTwoPlaneGraph R f₀ ∧ T = faceVertexSet R f₀) :
    ∃ v w : V, v ∉ T ∧ w ∉ T ∧ IsGoodNeighbor R T v w := by
  rcases htype with ⟨ht1, rfl⟩ | ⟨f₀, ht2, rfl⟩
  · exact key_lemma_type1 hconn hodd hnosep ht1
  · exact key_lemma_type2 hconn hodd hnosep ht2

end KeyLemma

end Papers.arxiv_2208_02228
