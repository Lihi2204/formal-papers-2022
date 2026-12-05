module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Kiss, Dávid Matolcsi, Máté
   Matolcsi, Gábor Somlai, "Tiling and weak tiling in $(\mathbb{Z}_p)^d$", arXiv:2212.05513,
   https://arxiv.org/abs/2212.05513. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05513.DavidExample

/-!
# Section 3 (Part 3b): Dispersiveness and Non-Averaging for Example `David` ($p \ne 2$)

Formalization of the odd-prime dispersiveness theorem, the explicit line-sum representation
`\eqref{disp}`, and the non-averaging proof (`main.tex`, lines 506–531) for Example `David` in
Kiss–Matolcsi–Matolcsi–Somlai, *Tiling and weak tiling in $(\mathbb{Z}_p)^d$* (`arXiv:2212.05513`),
built on `Papers.arxiv_2212_05513.DavidExample` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_05513.isDispersive_davidF_of_ne_two`,
  `Papers.arxiv_2212_05513.isDispersive_davidH_of_ne_two`,
  `Papers.arxiv_2212_05513.isDispersive_davidFHat_of_ne_two`,
  `Papers.arxiv_2212_05513.isDispersive_davidHHat_of_ne_two`,
  `Papers.arxiv_2212_05513.isDispersive_david_of_ne_two`: dispersiveness of all four functions in
  Example `David` for every odd prime $p$ and any three non-concurrent planes $S_1, S_2, S_3$.
* `Papers.arxiv_2212_05513.hasDispersiveLineDecomp_david_of_ne_two`,
  `Papers.arxiv_2212_05513.davidF_eq_disp_sum`,
  `Papers.arxiv_2212_05513.davidH_eq_disp_sum`: abstract and explicit line-sum normal forms
  (`\eqref{disp}`) for Example `David` when $p \ne 2$.
* `Papers.arxiv_2212_05513.davidF_ne_aveLeft`,
  `Papers.arxiv_2212_05513.davidH_ne_aveLeft`: neither $f$ nor $h$ equals `aveLeft p A` for any
  subset $A \subseteq (\mathbb{Z}/p\mathbb{Z})^3$ when $p \ne 2$.

## Source correspondence (`main.tex`, `arXiv:2212.05513`)

* Lines 502, 506–521 (, repaired odd-prime dispersiveness):
  `Papers.arxiv_2212_05513.isDispersive_davidF_of_ne_two`,
  `Papers.arxiv_2212_05513.isDispersive_davidH_of_ne_two`,
  `Papers.arxiv_2212_05513.isDispersive_davidFHat_of_ne_two`,
  `Papers.arxiv_2212_05513.isDispersive_davidHHat_of_ne_two`,
  `Papers.arxiv_2212_05513.isDispersive_david_of_ne_two`.
* Line 507 (explicit rewrite into `\eqref{disp}`):
  `Papers.arxiv_2212_05513.hasDispersiveLineDecomp_david_of_ne_two`,
  `Papers.arxiv_2212_05513.davidF_eq_disp_sum`,
  `Papers.arxiv_2212_05513.davidH_eq_disp_sum`.
* Line 530 (repaired non-averaging for odd primes $p \ne 2$):
  `Papers.arxiv_2212_05513.davidF_ne_aveLeft`,
  `Papers.arxiv_2212_05513.davidH_ne_aveLeft`.

## Formalization Notes

* **Lines 506–521 (, missing $p \ne 2$ hypothesis and "none" vs. "all")**: The
  text requires $p \ne 2$ (as well as non-concurrency $S_1 \sqcap S_2 \sqcap S_3 = \bot$) for the
  four functions to be dispersive, and line 521 writes "none of the appearing functions have the
  dispersive property" instead of "all". Adding `p ≠ 2` repairs dispersiveness for all four
  functions (`Papers.arxiv_2212_05513.isDispersive_david_of_ne_two`).
* **Line 530 (non-averaging at $p = 2$)**: Non-averaging fails at $p = 2$ (shown in
  `Papers.arxiv_2212_05513.DavidCounterexamples`), and holds for all odd primes $p \ne 2$
  (`Papers.arxiv_2212_05513.davidF_ne_aveLeft`,
  `Papers.arxiv_2212_05513.davidH_ne_aveLeft`).
-/

public section

namespace Papers.arxiv_2212_05513

open scoped BigOperators Pointwise

/-! ### Plane-Intersection Witnesses and Odd-Prime Dispersiveness -/

section DispersiveDavid

private lemma card_toFinset_submod {p : ℕ} [NeZero p]
    (W : Submodule (ZMod p) (Fin 3 → ZMod p)) :
    (W : Set (Fin 3 → ZMod p)).toFinite.toFinset.card = Nat.card W := by
  classical
  rw [← Fintype.card_of_subtype (W : Set (Fin 3 → ZMod p)).toFinite.toFinset
    (p := (· ∈ W)) fun x ↦ by simp, Nat.card_eq_fintype_card]

private lemma span_singleton_eq_line {p : ℕ} [Fact p.Prime]
    {L : Submodule (ZMod p) (Fin 3 → ZMod p)} (hL : L ∈ linesThree p)
    {x : Fin 3 → ZMod p} (hxL : x ∈ L) (hx0 : x ≠ 0) :
    Submodule.span (ZMod p) {x} = L :=
  Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem x L).mpr hxL)
    ((Submodule.finrank_span_singleton hx0).trans ((mem_linesThree_iff L).mp hL).symm)

private lemma eq_of_mem_linesThree {p : ℕ} [Fact p.Prime]
    {L₁ L₂ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hL₁ : L₁ ∈ linesThree p) (hL₂ : L₂ ∈ linesThree p)
    {x : Fin 3 → ZMod p} (hx₁ : x ∈ L₁) (hx₂ : x ∈ L₂) (hx0 : x ≠ 0) : L₁ = L₂ :=
  (span_singleton_eq_line hL₁ hx₁ hx0).symm.trans (span_singleton_eq_line hL₂ hx₂ hx0)

private lemma inf_mem_linesThree_of_ne {p : ℕ} [Fact p.Prime]
    {S T : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS : S ∈ planesThree p) (hT : T ∈ planesThree p) (hne : S ≠ T) :
    S ⊓ T ∈ linesThree p := by
  rw [mem_linesThree_iff]
  obtain ⟨x, hx, hx0⟩ := exists_ne_zero_mem_inf_of_mem_planesThree hS hT
  have hge1 : 1 ≤ Module.finrank (ZMod p) ↥(S ⊓ T) := by
    rw [← Submodule.finrank_span_singleton hx0]
    exact Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem x _).mpr hx)
  have hle2 : Module.finrank (ZMod p) ↥(S ⊓ T) ≤ 2 :=
    (Submodule.finrank_mono inf_le_left).trans ((mem_planesThree_iff S).mp hS).le
  have hne2 : Module.finrank (ZMod p) ↥(S ⊓ T) ≠ 2 := fun h2 ↦ by
    have hs : S ⊓ T = S := Submodule.eq_of_le_of_finrank_eq inf_le_left
      (h2.trans ((mem_planesThree_iff S).mp hS).symm)
    have ht : S ⊓ T = T := Submodule.eq_of_le_of_finrank_eq inf_le_right
      (h2.trans ((mem_planesThree_iff T).mp hT).symm)
    exact hne (hs.symm.trans ht)
  omega

private lemma exists_mem_plane_notMem_other_planes {p : ℕ} [Fact p.Prime]
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) (hS₃ : S₃ ∈ planesThree p)
    (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥) : ∃ x ∈ S₁, x ∉ S₂ ∧ x ∉ S₃ := by
  obtain ⟨x₂, hx₂, hx₂_ne⟩ := exists_ne_zero_mem_inf_of_mem_planesThree hS₁ hS₂
  obtain ⟨x₃, hx₃, hx₃_ne⟩ := exists_ne_zero_mem_inf_of_mem_planesThree hS₁ hS₃
  refine ⟨x₂ + x₃, S₁.add_mem hx₂.1 hx₃.1, ?_, ?_⟩
  · intro hxS₂
    have hx₃S₂ : x₃ ∈ S₂ := by simpa using S₂.sub_mem hxS₂ hx₂.2
    have hx₃_bot : x₃ ∈ S₁ ⊓ S₂ ⊓ S₃ := ⟨⟨hx₃.1, hx₃S₂⟩, hx₃.2⟩
    rw [hinf, Submodule.mem_bot] at hx₃_bot
    exact hx₃_ne hx₃_bot
  · intro hxS₃
    have hx₂S₃ : x₂ ∈ S₃ := by simpa using S₃.sub_mem hxS₃ hx₃.2
    have hx₂_bot : x₂ ∈ S₁ ⊓ S₂ ⊓ S₃ := ⟨⟨hx₂.1, hx₂.2⟩, hx₂S₃⟩
    rw [hinf, Submodule.mem_bot] at hx₂_bot
    exact hx₂_ne hx₂_bot

private lemma davidF0_H0_of_unique_plane {p : ℕ} [Fact p.Prime]
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)} (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥)
    {x : Fin 3 → ZMod p} (hx0 : x ≠ 0)
    (huniq : (x ∈ S₁ ∧ x ∉ S₂ ∧ x ∉ S₃) ∨ (x ∈ S₂ ∧ x ∉ S₁ ∧ x ∉ S₃) ∨
      (x ∈ S₃ ∧ x ∉ S₁ ∧ x ∉ S₂)) :
    davidF0 S₁ S₂ S₃ x = 0 ∧ davidH0 S₁ S₂ S₃ x = 1 := by
  rcases davidF0_mem_branch hinf hx0 with ⟨hor, _⟩ | ⟨_, hF, hH⟩ | ⟨hnot, _⟩
  · exfalso
    rcases huniq with ⟨h1, h2, h3⟩ | ⟨h2, h1, h3⟩ | ⟨h3, h1, h2⟩ <;>
      rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> tauto
  · exact ⟨hF, hH⟩
  · exfalso
    rcases huniq with ⟨h1, _, _⟩ | ⟨h2, _, _⟩ | ⟨h3, _, _⟩
    · exact hnot.1 h1
    · exact hnot.2.1 h2
    · exact hnot.2.2 h3

private lemma davidF0_H0_of_pair_inter {p : ℕ} [Fact p.Prime]
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)} (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥)
    {x : Fin 3 → ZMod p} (hx0 : x ≠ 0)
    (hinter : x ∈ S₂ ⊓ S₃ ∨ x ∈ S₁ ⊓ S₃ ∨ x ∈ S₁ ⊓ S₂) :
    davidF0 S₁ S₂ S₃ x = (p : ℝ) - 2 ∧ davidH0 S₁ S₂ S₃ x = 0 := by
  rcases davidF0_mem_branch hinf hx0 with ⟨_, hF, hH⟩ | ⟨hu, _⟩ | ⟨hn, _⟩
  · exact ⟨hF, hH⟩
  · exfalso
    rcases hinter with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rcases hu with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> tauto
  · exfalso
    rcases hinter with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> tauto

private lemma davidF0_H0_of_outside_planes {p : ℕ} [Fact p.Prime]
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)} (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥)
    {x : Fin 3 → ZMod p} (hx0 : x ≠ 0) (hx1 : x ∉ S₁) (hx2 : x ∉ S₂) (hx3 : x ∉ S₃) :
    davidF0 S₁ S₂ S₃ x = 2 ∧ davidH0 S₁ S₂ S₃ x = 0 := by
  rcases davidF0_mem_branch hinf hx0 with ⟨hor, _⟩ | ⟨hu, _⟩ | ⟨_, hF, hH⟩
  · exfalso
    rcases hor with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
    · exact hx2 ha
    · exact hx1 ha
    · exact hx1 ha
  · exfalso
    rcases hu with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
    · exact hx1 ha
    · exact hx2 ha
    · exact hx3 ha
  · exact ⟨hF, hH⟩

private lemma pick_from_plane_avoiding {p : ℕ} [Fact p.Prime]
    {S A B C : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS : S ∈ planesThree p) (hA : A ∈ planesThree p)
    (hAB_line : A ⊓ B ∈ linesThree p) (hAC_line : A ⊓ C ∈ linesThree p)
    (hAB : ¬ (A ⊓ B ≤ S)) (hAC : ¬ (A ⊓ C ≤ S)) :
    ∃ x ∈ S, x ≠ 0 ∧ x ∈ A ∧ x ∉ B ∧ x ∉ C := by
  obtain ⟨x, hxSA, hx0⟩ := exists_ne_zero_mem_inf_of_mem_planesThree hS hA
  refine ⟨x, hxSA.1, hx0, hxSA.2, ?_, ?_⟩
  · intro hxB
    have hsp := span_singleton_eq_line hAB_line ⟨hxSA.2, hxB⟩ hx0
    exact hAB (hsp ▸ (Submodule.span_singleton_le_iff_mem x S).mpr hxSA.1)
  · intro hxC
    have hsp := span_singleton_eq_line hAC_line ⟨hxSA.2, hxC⟩ hx0
    exact hAC (hsp ▸ (Submodule.span_singleton_le_iff_mem x S).mpr hxSA.1)

private lemma not_le_both_of_ne {p : ℕ} [Fact p.Prime]
    {S S₀ Lₐ Lᵦ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS : S ∈ planesThree p) (hS₀ : S₀ ∈ planesThree p) (hne : S ≠ S₀)
    (hLₐ : Lₐ ∈ linesThree p) (hLᵦ : Lᵦ ∈ linesThree p) (hbot : Lₐ ⊓ Lᵦ = ⊥)
    (ha₀ : Lₐ ≤ S₀) (hb₀ : Lᵦ ≤ S₀) : ¬ (Lₐ ≤ S ∧ Lᵦ ≤ S) := fun ⟨ha, hb⟩ ↦ by
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq Lₐ Lᵦ
  rw [(mem_linesThree_iff Lₐ).mp hLₐ, (mem_linesThree_iff Lᵦ).mp hLᵦ, hbot,
    finrank_bot, add_zero] at hadd
  have hsup₀ : Lₐ ⊔ Lᵦ = S₀ := Submodule.eq_of_le_of_finrank_eq (sup_le ha₀ hb₀)
    (hadd.trans ((mem_planesThree_iff S₀).mp hS₀).symm)
  have hsup : Lₐ ⊔ Lᵦ = S := Submodule.eq_of_le_of_finrank_eq (sup_le ha hb)
    (hadd.trans ((mem_planesThree_iff S).mp hS).symm)
  exact hne (hsup.symm.trans hsup₀)

private lemma exists_mem_plane_davidH0_ne_zero {p : ℕ} [Fact p.Prime]
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) (hS₃ : S₃ ∈ planesThree p)
    (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥) {S : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS : S ∈ planesThree p) :
    ∃ x ∈ S, x ≠ 0 ∧ davidF0 S₁ S₂ S₃ x = 0 ∧ davidH0 S₁ S₂ S₃ x = 1 := by
  by_cases h1 : S = S₁
  · subst h1
    obtain ⟨x, hx₁, hx₂, hx₃⟩ := exists_mem_plane_notMem_other_planes hS₁ hS₂ hS₃ hinf
    have hx0 : x ≠ 0 := fun h0 ↦ hx₂ (h0 ▸ S₂.zero_mem)
    exact ⟨x, hx₁, hx0, davidF0_H0_of_unique_plane hinf hx0 (Or.inl ⟨hx₁, hx₂, hx₃⟩)⟩
  · by_cases h2 : S = S₂
    · subst h2
      have hinf' : S ⊓ S₁ ⊓ S₃ = ⊥ := by rwa [inf_comm S S₁]
      obtain ⟨x, hx₂, hx₁, hx₃⟩ := exists_mem_plane_notMem_other_planes hS₂ hS₁ hS₃ hinf'
      have hx0 : x ≠ 0 := fun h0 ↦ hx₁ (h0 ▸ S₁.zero_mem)
      exact ⟨x, hx₂, hx0, davidF0_H0_of_unique_plane hinf hx0 (Or.inr (Or.inl ⟨hx₂, hx₁, hx₃⟩))⟩
    · by_cases h3 : S = S₃
      · subst h3
        have hinf' : S ⊓ S₁ ⊓ S₂ = ⊥ := by rw [inf_assoc, inf_comm S]; exact hinf
        obtain ⟨x, hx₃, hx₁, hx₂⟩ := exists_mem_plane_notMem_other_planes hS₃ hS₁ hS₂ hinf'
        have hx0 : x ≠ 0 := fun h0 ↦ hx₁ (h0 ▸ S₁.zero_mem)
        exact ⟨x, hx₃, hx0,
          davidF0_H0_of_unique_plane hinf hx0 (Or.inr (Or.inr ⟨hx₃, hx₁, hx₂⟩))⟩
      · obtain ⟨⟨hL₁, hL₂, hL₃⟩, _⟩ := david_triangle_lines hS₁ hS₂ hS₃ hinf
        have hbot12 : (S₂ ⊓ S₃) ⊓ (S₁ ⊓ S₃) = ⊥ := by
          ext y; simp only [Submodule.mem_inf, Submodule.mem_bot]
          refine ⟨fun ⟨⟨hy2, hy3⟩, hy1, _⟩ ↦ ?_, fun hy ↦ hy ▸ ⟨⟨S₂.zero_mem, S₃.zero_mem⟩,
            ⟨S₁.zero_mem, S₃.zero_mem⟩⟩⟩
          have hy' : y ∈ S₁ ⊓ S₂ ⊓ S₃ := ⟨⟨hy1, hy2⟩, hy3⟩
          rwa [hinf, Submodule.mem_bot] at hy'
        have hbot13 : (S₂ ⊓ S₃) ⊓ (S₁ ⊓ S₂) = ⊥ := by
          ext y; simp only [Submodule.mem_inf, Submodule.mem_bot]
          refine ⟨fun ⟨⟨hy2, hy3⟩, hy1, _⟩ ↦ ?_, fun hy ↦ hy ▸ ⟨⟨S₂.zero_mem, S₃.zero_mem⟩,
            ⟨S₁.zero_mem, S₂.zero_mem⟩⟩⟩
          have hy' : y ∈ S₁ ⊓ S₂ ⊓ S₃ := ⟨⟨hy1, hy2⟩, hy3⟩
          rwa [hinf, Submodule.mem_bot] at hy'
        have hbot23 : (S₁ ⊓ S₃) ⊓ (S₁ ⊓ S₂) = ⊥ := by
          ext y; simp only [Submodule.mem_inf, Submodule.mem_bot]
          refine ⟨fun ⟨⟨hy1, hy3⟩, _, hy2⟩ ↦ ?_, fun hy ↦ hy ▸ ⟨⟨S₁.zero_mem, S₃.zero_mem⟩,
            ⟨S₁.zero_mem, S₂.zero_mem⟩⟩⟩
          have hy' : y ∈ S₁ ⊓ S₂ ⊓ S₃ := ⟨⟨hy1, hy2⟩, hy3⟩
          rwa [hinf, Submodule.mem_bot] at hy'
        have hnot23 := not_le_both_of_ne hS hS₁ h1 hL₂ hL₃ hbot23 inf_le_left inf_le_left
        have hnot13 := not_le_both_of_ne hS hS₂ h2 hL₁ hL₃ hbot13 inf_le_left inf_le_right
        have hnot12 := not_le_both_of_ne hS hS₃ h3 hL₁ hL₂ hbot12 inf_le_right inf_le_right
        by_cases hle2 : S₁ ⊓ S₃ ≤ S
        · have hn21 : ¬ (S₂ ⊓ S₁ ≤ S) := by
            rw [inf_comm]; exact fun h ↦ hnot23 ⟨hle2, h⟩
          have hn23 : ¬ (S₂ ⊓ S₃ ≤ S) := fun h ↦ hnot12 ⟨h, hle2⟩
          obtain ⟨x, hxS, hx0, hx₂, hx₁, hx₃⟩ := pick_from_plane_avoiding hS hS₂
            (inf_comm S₁ S₂ ▸ hL₃) hL₁ hn21 hn23
          exact ⟨x, hxS, hx0,
            davidF0_H0_of_unique_plane hinf hx0 (Or.inr (Or.inl ⟨hx₂, hx₁, hx₃⟩))⟩
        · by_cases hle3 : S₁ ⊓ S₂ ≤ S
          · have hn31 : ¬ (S₃ ⊓ S₁ ≤ S) := by rw [inf_comm]; exact hle2
            have hn32 : ¬ (S₃ ⊓ S₂ ≤ S) := by
              rw [inf_comm]; exact fun h ↦ hnot13 ⟨h, hle3⟩
            obtain ⟨x, hxS, hx0, hx₃, hx₁, hx₂⟩ := pick_from_plane_avoiding hS hS₃
              (inf_comm S₁ S₃ ▸ hL₂) (inf_comm S₂ S₃ ▸ hL₁) hn31 hn32
            exact ⟨x, hxS, hx0,
              davidF0_H0_of_unique_plane hinf hx0 (Or.inr (Or.inr ⟨hx₃, hx₁, hx₂⟩))⟩
          · obtain ⟨x, hxS, hx0, hx₁, hx₂, hx₃⟩ :=
              pick_from_plane_avoiding hS hS₁ hL₃ hL₂ hle3 hle2
            exact ⟨x, hxS, hx0,
              davidF0_H0_of_unique_plane hinf hx0 (Or.inl ⟨hx₁, hx₂, hx₃⟩)⟩

private lemma exists_mem_plane_davidH0_eq_zero_of_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) (hS₃ : S₃ ∈ planesThree p)
    (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥) {S : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS : S ∈ planesThree p) :
    ∃ x ∈ S, x ≠ 0 ∧ davidF0 S₁ S₂ S₃ x ≠ 0 ∧ davidH0 S₁ S₂ S₃ x = 0 := by
  classical
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hp2_real : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp3
  by_cases h1 : S = S₁
  · subst h1
    obtain ⟨x, hx, hx0⟩ := exists_ne_zero_mem_inf_of_mem_planesThree hS₁ hS₂
    obtain ⟨hF, hH⟩ := davidF0_H0_of_pair_inter hinf hx0 (Or.inr (Or.inr hx))
    exact ⟨x, hx.1, hx0, by rw [hF]; linarith, hH⟩
  · by_cases h2 : S = S₂
    · subst h2
      obtain ⟨x, hx, hx0⟩ := exists_ne_zero_mem_inf_of_mem_planesThree hS₂ hS₃
      obtain ⟨hF, hH⟩ := davidF0_H0_of_pair_inter hinf hx0 (Or.inl hx)
      exact ⟨x, hx.1, hx0, by rw [hF]; linarith, hH⟩
    · by_cases h3 : S = S₃
      · subst h3
        obtain ⟨x, hx, hx0⟩ := exists_ne_zero_mem_inf_of_mem_planesThree hS₁ hS₃
        obtain ⟨hF, hH⟩ := davidF0_H0_of_pair_inter hinf hx0 (Or.inr (Or.inl hx))
        exact ⟨x, hx.2, hx0, by rw [hF]; linarith, hH⟩
      · let F : Finset (Fin 3 → ZMod p) := (S : Set (Fin 3 → ZMod p)).toFinite.toFinset
        let Fi : Submodule (ZMod p) (Fin 3 → ZMod p) → Finset (Fin 3 → ZMod p) :=
          fun T ↦ ((S ⊓ T : Submodule (ZMod p) (Fin 3 → ZMod p)) : Set _).toFinite.toFinset
        have hFi_card (T : Submodule (ZMod p) (Fin 3 → ZMod p)) (hT : T ∈ planesThree p)
            (hne : S ≠ T) : ((Fi T).erase 0).card = p - 1 := by
          have h0 : 0 ∈ Fi T := (Set.Finite.mem_toFinset _).mpr (S ⊓ T).zero_mem
          have hST := inf_mem_linesThree_of_ne hS hT hne
          rw [Finset.card_erase_of_mem h0, card_toFinset_submod (S ⊓ T),
            Submodule.card_submodule_eq_pow_finrank, (mem_linesThree_iff _).mp hST, pow_one]
        have hsub : Fi S₁ ∪ Fi S₂ ∪ Fi S₃ ⊆
            insert 0 ((Fi S₁).erase 0 ∪ (Fi S₂).erase 0 ∪ (Fi S₃).erase 0) := by
          intro y hy
          by_cases hy0 : y = 0
          · subst hy0; exact Finset.mem_insert_self 0 _
          · refine Finset.mem_insert_of_mem ?_
            rcases Finset.mem_union.mp hy with hy12 | hy3
            · rcases Finset.mem_union.mp hy12 with hy1 | hy2
              · exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_erase.mpr ⟨hy0, hy1⟩))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_erase.mpr ⟨hy0, hy2⟩))
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hy0, hy3⟩)
        have hle_u : (Fi S₁ ∪ Fi S₂ ∪ Fi S₃).card ≤ 1 + 3 * (p - 1) := by
          calc (Fi S₁ ∪ Fi S₂ ∪ Fi S₃).card
              ≤ (insert 0 ((Fi S₁).erase 0 ∪ (Fi S₂).erase 0 ∪ (Fi S₃).erase 0)).card :=
                Finset.card_le_card hsub
            _ ≤ ((Fi S₁).erase 0 ∪ (Fi S₂).erase 0 ∪ (Fi S₃).erase 0).card + 1 :=
                Finset.card_insert_le _ _
            _ ≤ ((Fi S₁).erase 0 ∪ (Fi S₂).erase 0).card + ((Fi S₃).erase 0).card + 1 := by
                gcongr; exact Finset.card_union_le _ _
            _ ≤ (((Fi S₁).erase 0).card + ((Fi S₂).erase 0).card) + ((Fi S₃).erase 0).card + 1 :=
                by gcongr; exact Finset.card_union_le _ _
            _ = 1 + 3 * (p - 1) := by
                rw [hFi_card S₁ hS₁ h1, hFi_card S₂ hS₂ h2, hFi_card S₃ hS₃ h3]; omega
        have hF_card : F.card = p ^ 2 := by
          rw [card_toFinset_submod S, Submodule.card_submodule_eq_pow_finrank,
            (mem_planesThree_iff S).mp hS]
        have hlt_card : 1 + 3 * (p - 1) < p ^ 2 := by
          zify [show 1 ≤ p by omega]; nlinarith
        have hex : ∃ x ∈ F, x ∉ Fi S₁ ∪ Fi S₂ ∪ Fi S₃ := by
          by_contra hall; push Not at hall
          have hle := Finset.card_le_card (fun x hx ↦ hall x hx)
          omega
        obtain ⟨x, hxF, hxnot⟩ := hex
        have hxS : x ∈ S := (Set.Finite.mem_toFinset _).mp hxF
        have hnx (T : Submodule (ZMod p) (Fin 3 → ZMod p)) (hn : x ∉ Fi T) : x ∉ T := fun hxT ↦
          hn ((Set.Finite.mem_toFinset _).mpr ⟨hxS, hxT⟩)
        have hx1 : x ∉ S₁ := hnx S₁ fun h ↦ hxnot (Finset.mem_union_left _
          (Finset.mem_union_left _ h))
        have hx2 : x ∉ S₂ := hnx S₂ fun h ↦ hxnot (Finset.mem_union_left _
          (Finset.mem_union_right _ h))
        have hx3 : x ∉ S₃ := hnx S₃ fun h ↦ hxnot (Finset.mem_union_right _ h)
        have hx0 : x ≠ 0 := fun h0 ↦ hx1 (h0 ▸ S₁.zero_mem)
        obtain ⟨hF, hH⟩ := davidF0_H0_of_outside_planes hinf hx0 hx1 hx2 hx3
        exact ⟨x, hxS, hx0, by rw [hF]; norm_num, hH⟩

/-- For any odd prime $p \ne 2$ and non-concurrent planes $S_1, S_2, S_3$, `davidF S₁ S₂ S₃` is
dispersive. -/
theorem isDispersive_davidF_of_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) (hS₃ : S₃ ∈ planesThree p)
    (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥) : IsDispersive (davidF S₁ S₂ S₃) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hden_pos : 0 < 3 * (p : ℝ) - 4 := by linarith
  have h0 : davidF S₁ S₂ S₃ 0 ≠ 0 := by
    rw [davidF_apply, davidF0_apply_zero, inv_mul_cancel₀ hden_pos.ne']
    exact one_ne_zero
  rw [isDispersive_iff_of_apply_zero_ne_zero h0]
  intro S hS
  have hS' : S ∈ planesThree p := (mem_planesThree_iff S).mpr hS
  obtain ⟨x₁, hx₁S, hx₁0, hF₁, _⟩ :=
    exists_mem_plane_davidH0_eq_zero_of_ne_two hp hS₁ hS₂ hS₃ hinf hS'
  obtain ⟨x₂, hx₂S, _, hF₂, _⟩ := exists_mem_plane_davidH0_ne_zero hS₁ hS₂ hS₃ hinf hS'
  exact ⟨⟨x₁, hx₁S, hx₁0, by rw [davidF_apply]; exact mul_ne_zero (inv_ne_zero hden_pos.ne') hF₁⟩,
    ⟨x₂, hx₂S, by rw [davidF_apply, hF₂, mul_zero]⟩⟩

/-- For any odd prime $p \ne 2$ and non-concurrent planes $S_1, S_2, S_3$, `davidH S₁ S₂ S₃` is
dispersive. -/
theorem isDispersive_davidH_of_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) (hS₃ : S₃ ∈ planesThree p)
    (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥) : IsDispersive (davidH S₁ S₂ S₃) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hden_pos : 0 < 2 * (p : ℝ) - 3 := by linarith
  have h0 : davidH S₁ S₂ S₃ 0 ≠ 0 := by
    rw [davidH_apply, davidH0_apply_zero, inv_mul_cancel₀ hden_pos.ne']
    exact one_ne_zero
  rw [isDispersive_iff_of_apply_zero_ne_zero h0]
  intro S hS
  have hS' : S ∈ planesThree p := (mem_planesThree_iff S).mpr hS
  obtain ⟨x₁, hx₁S, hx₁0, _, hH₁⟩ := exists_mem_plane_davidH0_ne_zero hS₁ hS₂ hS₃ hinf hS'
  obtain ⟨x₂, hx₂S, _, _, hH₂⟩ :=
    exists_mem_plane_davidH0_eq_zero_of_ne_two hp hS₁ hS₂ hS₃ hinf hS'
  exact ⟨⟨x₁, hx₁S, hx₁0, by rw [davidH_apply, hH₁, mul_one]; exact inv_ne_zero hden_pos.ne'⟩,
    ⟨x₂, hx₂S, by rw [davidH_apply, hH₂, mul_zero]⟩⟩

/-- For any odd prime $p \ne 2$ and non-concurrent planes $S_1, S_2, S_3$, `davidFHat S₁ S₂ S₃`
is dispersive. -/
theorem isDispersive_davidFHat_of_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) (hS₃ : S₃ ∈ planesThree p)
    (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥) : IsDispersive (davidFHat S₁ S₂ S₃) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hdenF_ne : 3 * (p : ℝ) - 4 ≠ 0 := by linarith
  have hdenH_ne : 2 * (p : ℝ) - 3 ≠ 0 := by linarith
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  obtain ⟨hp1, hp2', hp3, _, _, _, hp_bot⟩ := david_triangle_dual_planes hS₁ hS₂ hS₃ hinf
  rw [davidFHat_def, isDispersive_smul_iff (inv_ne_zero hdenF_ne),
    davidFHat0_eq_dual_davidH0 hS₁ hS₂ hS₃ hinf, isDispersive_smul_iff (pow_ne_zero 2 hp_ne),
    ← isDispersive_smul_iff (inv_ne_zero hdenH_ne), ← davidH_def]
  exact isDispersive_davidH_of_ne_two hp hp1 hp2' hp3 hp_bot

/-- For any odd prime $p \ne 2$ and non-concurrent planes $S_1, S_2, S_3$, `davidHHat S₁ S₂ S₃`
is dispersive. -/
theorem isDispersive_davidHHat_of_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) (hS₃ : S₃ ∈ planesThree p)
    (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥) : IsDispersive (davidHHat S₁ S₂ S₃) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hdenF_ne : 3 * (p : ℝ) - 4 ≠ 0 := by linarith
  have hdenH_ne : 2 * (p : ℝ) - 3 ≠ 0 := by linarith
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  obtain ⟨hp1, hp2', hp3, _, _, _, hp_bot⟩ := david_triangle_dual_planes hS₁ hS₂ hS₃ hinf
  rw [davidHHat_def, isDispersive_smul_iff (inv_ne_zero hdenH_ne),
    davidHHat0_eq_dual_davidF0 hS₁ hS₂ hS₃ hinf, isDispersive_smul_iff hp_ne,
    ← isDispersive_smul_iff (inv_ne_zero hdenF_ne), ← davidF_def]
  exact isDispersive_davidF_of_ne_two hp hp1 hp2' hp3 hp_bot

/-- Repaired dispersiveness theorem for Example `David`: for every odd prime $p \ne 2$ and any
three non-concurrent planes $S_1, S_2, S_3$, all four components $(f, h, \widehat{f}, \widehat{h})$
are dispersive. -/
theorem isDispersive_david_of_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) (hS₃ : S₃ ∈ planesThree p)
    (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥) :
    IsDispersive (davidF S₁ S₂ S₃) ∧ IsDispersive (davidH S₁ S₂ S₃) ∧
      IsDispersive (davidFHat S₁ S₂ S₃) ∧ IsDispersive (davidHHat S₁ S₂ S₃) :=
  ⟨isDispersive_davidF_of_ne_two hp hS₁ hS₂ hS₃ hinf,
    isDispersive_davidH_of_ne_two hp hS₁ hS₂ hS₃ hinf,
    isDispersive_davidFHat_of_ne_two hp hS₁ hS₂ hS₃ hinf,
    isDispersive_davidHHat_of_ne_two hp hS₁ hS₂ hS₃ hinf⟩

end DispersiveDavid

/-! ### Line-Sum Decomposition `\eqref{disp}` for Example `David` -/

section ExplicitDispForm

/-- For every odd prime $p \ne 2$ and any three non-concurrent planes $S_1, S_2, S_3$, all four
functions of Example `David` admit the dispersive line-sum normal form `\eqref{disp}`. -/
theorem hasDispersiveLineDecomp_david_of_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) (hS₃ : S₃ ∈ planesThree p)
    (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥) :
    HasDispersiveLineDecomp (davidF S₁ S₂ S₃) ∧ HasDispersiveLineDecomp (davidH S₁ S₂ S₃) ∧
      HasDispersiveLineDecomp (davidFHat S₁ S₂ S₃) ∧
      HasDispersiveLineDecomp (davidHHat S₁ S₂ S₃) := by
  obtain ⟨hf, hh, hfh, hhh⟩ := isDispersive_david_of_ne_two hp hS₁ hS₂ hS₃ hinf
  exact dispersive_complementaryQuadruple_line_decomp
    (isComplementaryQuadruple_david hS₁ hS₂ hS₃ hinf) hf hh hfh hhh

private lemma card_linesThree_le_plane {p : ℕ} [Fact p.Prime]
    {S : Submodule (ZMod p) (Fin 3 → ZMod p)} [DecidablePred (· ≤ S)]
    (hS : S ∈ planesThree p) :
    ((linesThree p).filter (· ≤ S)).card = p + 1 := by
  classical
  let puncS : Finset (Fin 3 → ZMod p) := (S : Set (Fin 3 → ZMod p)).toFinite.toFinset.erase 0
  let punc : Submodule (ZMod p) (Fin 3 → ZMod p) → Finset (Fin 3 → ZMod p) :=
    fun L ↦ Finset.univ.filter (fun x ↦ x ∈ L ∧ x ≠ 0)
  have hpuncS_eq : puncS = ((linesThree p).filter (· ≤ S)).biUnion punc := by
    ext x
    simp only [puncS, punc, Finset.mem_erase, Set.Finite.mem_toFinset, SetLike.mem_coe,
      Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hx0, hxS⟩ ↦ ⟨Submodule.span (ZMod p) {x},
        ⟨(mem_linesThree_iff _).mpr (Submodule.finrank_span_singleton hx0),
          (Submodule.span_singleton_le_iff_mem x S).mpr hxS⟩,
        Submodule.mem_span_singleton_self x, hx0⟩,
      fun ⟨L, ⟨_, hLS⟩, hxL, hx0⟩ ↦ ⟨hx0, hLS hxL⟩⟩
  have hdisj :
      (((linesThree p).filter (· ≤ S) : Finset (Submodule (ZMod p) (Fin 3 → ZMod p))) :
        Set (Submodule (ZMod p) (Fin 3 → ZMod p))).PairwiseDisjoint punc := by
    intro L₁ hL₁ L₂ hL₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    simp only [punc, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    exact hne (eq_of_mem_linesThree (Finset.mem_filter.mp hL₁).1 (Finset.mem_filter.mp hL₂).1
      hx₁.1 hx₂.1 hx₁.2)
  have hpunc_card : ∀ L ∈ (linesThree p).filter (· ≤ S), (punc L).card = p - 1 := fun L hL ↦ by
    have herase : punc L = (L : Set (Fin 3 → ZMod p)).toFinite.toFinset.erase 0 := by
      ext x; simp [punc, and_comm]
    rw [herase, Finset.card_erase_of_mem (by simp [L.zero_mem]), card_toFinset_submod L,
      Submodule.card_submodule_eq_pow_finrank,
      (mem_linesThree_iff L).mp (Finset.mem_filter.mp hL).1, pow_one]
  have hpuncS_card : puncS.card = p ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (by simp [S.zero_mem]), card_toFinset_submod S,
      Submodule.card_submodule_eq_pow_finrank, (mem_planesThree_iff S).mp hS]
  have hmul : p ^ 2 - 1 = ((linesThree p).filter (· ≤ S)).card * (p - 1) := by
    rw [← hpuncS_card, hpuncS_eq, Finset.card_biUnion hdisj, Finset.sum_congr rfl hpunc_card,
      Finset.sum_const, smul_eq_mul]
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hz : ((p ^ 2 - 1 : ℕ) : ℤ) =
      ((((linesThree p).filter (· ≤ S)).card * (p - 1) : ℕ) : ℤ) := congrArg Nat.cast hmul
  rw [Nat.cast_sub (Nat.one_le_pow 2 p (by omega)), Nat.cast_pow, Nat.cast_one, Nat.cast_mul,
    Nat.cast_sub hp1.le, Nat.cast_one,
    (by ring : (p : ℤ) ^ 2 - 1 = ((p : ℤ) + 1) * ((p : ℤ) - 1))] at hz
  exact_mod_cast mul_right_cancel₀ (by omega : (p : ℤ) - 1 ≠ 0) hz.symm

private lemma triangle_line_counts {p : ℕ} [Fact p.Prime]
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    [DecidablePred (· ≤ S₁)] [DecidablePred (· ≤ S₂)] [DecidablePred (· ≤ S₃)]
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) (hS₃ : S₃ ∈ planesThree p)
    (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥) :
    let L₁ := S₂ ⊓ S₃
    let L₂ := S₁ ⊓ S₃
    let L₃ := S₁ ⊓ S₂
    ((linesThree p).filter (fun L ↦ L = L₁ ∨ L = L₂ ∨ L = L₃)).card = 3 ∧
      ((linesThree p).filter (fun L ↦ (L ≤ S₁ ∨ L ≤ S₂ ∨ L ≤ S₃) ∧
        ¬ (L = L₁ ∨ L = L₂ ∨ L = L₃))).card = 3 * (p - 1) ∧
      ((linesThree p).filter (fun L ↦ ¬ (L ≤ S₁ ∨ L ≤ S₂ ∨ L ≤ S₃))).card = p ^ 2 - 2 * p + 1 := by
  classical
  intro L₁ L₂ L₃
  obtain ⟨⟨hL₁, hL₂, hL₃⟩, _⟩ := david_triangle_lines hS₁ hS₂ hS₃ hinf
  have h12 : L₁ ≠ L₂ := fun heq ↦ by
    have hbot : L₁ ≤ ⊥ := hinf ▸ le_inf (le_inf (heq ▸ inf_le_left) inf_le_left) inf_le_right
    have hfr := Submodule.finrank_mono hbot
    rw [finrank_bot, (mem_linesThree_iff L₁).mp hL₁] at hfr; omega
  have h13 : L₁ ≠ L₃ := fun heq ↦ by
    have hbot : L₁ ≤ ⊥ := hinf ▸ le_inf (le_inf (heq ▸ inf_le_left) inf_le_left) inf_le_right
    have hfr := Submodule.finrank_mono hbot
    rw [finrank_bot, (mem_linesThree_iff L₁).mp hL₁] at hfr; omega
  have h23 : L₂ ≠ L₃ := fun heq ↦ by
    have hbot : L₂ ≤ ⊥ := hinf ▸ le_inf (le_inf inf_le_left (heq ▸ inf_le_right)) inf_le_right
    have hfr := Submodule.finrank_mono hbot
    rw [finrank_bot, (mem_linesThree_iff L₂).mp hL₂] at hfr; omega
  have htri : (linesThree p).filter (fun L ↦ L = L₁ ∨ L = L₂ ∨ L = L₃) = {L₁, L₂, L₃} := by
    ext L; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    rcases h with rfl | rfl | rfl <;> assumption
  have hcard3 : ((linesThree p).filter (fun L ↦ L = L₁ ∨ L = L₂ ∨ L = L₃)).card = 3 := by
    rw [htri, Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have line_le_pair {A B L : Submodule (ZMod p) (Fin 3 → ZMod p)}
      (hAB : A ⊓ B ∈ linesThree p) (hL : L ∈ linesThree p) (hA : L ≤ A) (hB : L ≤ B) :
      L = A ⊓ B :=
    Submodule.eq_of_le_of_finrank_eq (le_inf hA hB)
      (((mem_linesThree_iff L).mp hL).trans ((mem_linesThree_iff _).mp hAB).symm)
  let P₁ := (((linesThree p).filter (· ≤ S₁)).erase L₂).erase L₃
  let P₂ := (((linesThree p).filter (· ≤ S₂)).erase L₁).erase L₃
  let P₃ := (((linesThree p).filter (· ≤ S₃)).erase L₁).erase L₂
  have hP₁_card : P₁.card = p - 1 := by
    have hmem2 : L₂ ∈ (linesThree p).filter (· ≤ S₁) := Finset.mem_filter.mpr ⟨hL₂, inf_le_left⟩
    have hmem3 : L₃ ∈ ((linesThree p).filter (· ≤ S₁)).erase L₂ :=
      Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_filter.mpr ⟨hL₃, inf_le_left⟩⟩
    rw [Finset.card_erase_of_mem hmem3, Finset.card_erase_of_mem hmem2,
      card_linesThree_le_plane hS₁]; omega
  have hP₂_card : P₂.card = p - 1 := by
    have hmem1 : L₁ ∈ (linesThree p).filter (· ≤ S₂) := Finset.mem_filter.mpr ⟨hL₁, inf_le_left⟩
    have hmem3 : L₃ ∈ ((linesThree p).filter (· ≤ S₂)).erase L₁ :=
      Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_filter.mpr ⟨hL₃, inf_le_right⟩⟩
    rw [Finset.card_erase_of_mem hmem3, Finset.card_erase_of_mem hmem1,
      card_linesThree_le_plane hS₂]; omega
  have hP₃_card : P₃.card = p - 1 := by
    have hmem1 : L₁ ∈ (linesThree p).filter (· ≤ S₃) := Finset.mem_filter.mpr ⟨hL₁, inf_le_right⟩
    have hmem2 : L₂ ∈ ((linesThree p).filter (· ≤ S₃)).erase L₁ :=
      Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_filter.mpr ⟨hL₂, inf_le_right⟩⟩
    rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1,
      card_linesThree_le_plane hS₃]; omega
  have hP₁_ne1 : ∀ L ∈ P₁, L ≠ L₁ := fun L hL he ↦ by
    simp only [P₁, Finset.mem_erase, Finset.mem_filter] at hL
    have hbot : L ≤ ⊥ := hinf ▸ le_inf (le_inf hL.2.2.2 (he ▸ inf_le_left)) (he ▸ inf_le_right)
    have hfr := Submodule.finrank_mono hbot
    rw [finrank_bot, (mem_linesThree_iff L).mp hL.2.2.1] at hfr; omega
  have hP₂_ne2 : ∀ L ∈ P₂, L ≠ L₂ := fun L hL he ↦ by
    simp only [P₂, Finset.mem_erase, Finset.mem_filter] at hL
    have hbot : L ≤ ⊥ := hinf ▸ le_inf (le_inf (he ▸ inf_le_left) hL.2.2.2) (he ▸ inf_le_right)
    have hfr := Submodule.finrank_mono hbot
    rw [finrank_bot, (mem_linesThree_iff L).mp hL.2.2.1] at hfr; omega
  have hP₃_ne3 : ∀ L ∈ P₃, L ≠ L₃ := fun L hL he ↦ by
    simp only [P₃, Finset.mem_erase, Finset.mem_filter] at hL
    have hbot : L ≤ ⊥ := hinf ▸ le_inf (le_inf (he ▸ inf_le_left) (he ▸ inf_le_right)) hL.2.2.2
    have hfr := Submodule.finrank_mono hbot
    rw [finrank_bot, (mem_linesThree_iff L).mp hL.2.2.1] at hfr; omega
  have hP_eq : (linesThree p).filter (fun L ↦ (L ≤ S₁ ∨ L ≤ S₂ ∨ L ≤ S₃) ∧
      ¬ (L = L₁ ∨ L = L₂ ∨ L = L₃)) = P₁ ∪ P₂ ∪ P₃ := by
    ext L
    refine ⟨fun hL ↦ ?_, fun hL ↦ ?_⟩
    · rcases Finset.mem_filter.mp hL with ⟨hL3, h123, hnot⟩
      have hne1 : L ≠ L₁ := fun he ↦ hnot (Or.inl he)
      have hne2 : L ≠ L₂ := fun he ↦ hnot (Or.inr (Or.inl he))
      have hne3 : L ≠ L₃ := fun he ↦ hnot (Or.inr (Or.inr he))
      rcases h123 with hS1 | hS2 | hS3
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨hne3, Finset.mem_erase.mpr ⟨hne2,
            Finset.mem_filter.mpr ⟨hL3, hS1⟩⟩⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_erase.mpr ⟨hne3, Finset.mem_erase.mpr ⟨hne1,
            Finset.mem_filter.mpr ⟨hL3, hS2⟩⟩⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1,
            Finset.mem_filter.mpr ⟨hL3, hS3⟩⟩⟩)
    · rcases Finset.mem_union.mp hL with h12 | hP3
      · rcases Finset.mem_union.mp h12 with hP1 | hP2
        · have hne1 := hP₁_ne1 L hP1
          simp only [P₁, Finset.mem_erase, Finset.mem_filter] at hP1
          exact Finset.mem_filter.mpr ⟨hP1.2.2.1, Or.inl hP1.2.2.2, by tauto⟩
        · have hne2 := hP₂_ne2 L hP2
          simp only [P₂, Finset.mem_erase, Finset.mem_filter] at hP2
          exact Finset.mem_filter.mpr ⟨hP2.2.2.1, Or.inr (Or.inl hP2.2.2.2), by tauto⟩
      · have hne3 := hP₃_ne3 L hP3
        simp only [P₃, Finset.mem_erase, Finset.mem_filter] at hP3
        exact Finset.mem_filter.mpr ⟨hP3.2.2.1, Or.inr (Or.inr hP3.2.2.2), by tauto⟩
  have hdisj12 : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun L hL1 hL2 ↦ by
    simp only [P₁, P₂, Finset.mem_erase, Finset.mem_filter] at hL1 hL2
    exact hL1.1 (line_le_pair hL₃ hL1.2.2.1 hL1.2.2.2 hL2.2.2.2)
  have hdisj13 : Disjoint P₁ P₃ := Finset.disjoint_left.mpr fun L hL1 hL3' ↦ by
    simp only [P₁, P₃, Finset.mem_erase, Finset.mem_filter] at hL1 hL3'
    exact hL1.2.1 (line_le_pair hL₂ hL1.2.2.1 hL1.2.2.2 hL3'.2.2.2)
  have hdisj23 : Disjoint P₂ P₃ := Finset.disjoint_left.mpr fun L hL2 hL3' ↦ by
    simp only [P₂, P₃, Finset.mem_erase, Finset.mem_filter] at hL2 hL3'
    exact hL2.2.1 (line_le_pair hL₁ hL2.2.2.1 hL2.2.2.2 hL3'.2.2.2)
  have hcard_mid : ((linesThree p).filter (fun L ↦ (L ≤ S₁ ∨ L ≤ S₂ ∨ L ≤ S₃) ∧
      ¬ (L = L₁ ∨ L = L₂ ∨ L = L₃))).card = 3 * (p - 1) := by
    rw [hP_eq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
      Finset.card_union_of_disjoint hdisj12, hP₁_card, hP₂_card, hP₃_card]; omega
  have hle_tri : ∀ L, (L = L₁ ∨ L = L₂ ∨ L = L₃) → (L ≤ S₁ ∨ L ≤ S₂ ∨ L ≤ S₃) := by
    rintro L (rfl | rfl | rfl)
    · exact Or.inr (Or.inl inf_le_left)
    · exact Or.inl inf_le_left
    · exact Or.inl inf_le_left
  have hsplit : ((linesThree p).filter (fun L ↦ L ≤ S₁ ∨ L ≤ S₂ ∨ L ≤ S₃)).card +
      ((linesThree p).filter (fun L ↦ ¬ (L ≤ S₁ ∨ L ≤ S₂ ∨ L ≤ S₃))).card =
      (linesThree p).card :=
    Finset.card_filter_add_card_filter_not _
  have hin_eq : (linesThree p).filter (fun L ↦ L ≤ S₁ ∨ L ≤ S₂ ∨ L ≤ S₃) =
      (linesThree p).filter (fun L ↦ L = L₁ ∨ L = L₂ ∨ L = L₃) ∪
      (linesThree p).filter (fun L ↦ (L ≤ S₁ ∨ L ≤ S₂ ∨ L ≤ S₃) ∧
        ¬ (L = L₁ ∨ L = L₂ ∨ L = L₃)) := by
    ext L; simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨hL, h⟩ ↦ if ht : L = L₁ ∨ L = L₂ ∨ L = L₃ then Or.inl ⟨hL, ht⟩
        else Or.inr ⟨hL, h, ht⟩,
      fun h ↦ by
        rcases h with ⟨hL, ht⟩ | ⟨hL, h, _⟩
        · exact ⟨hL, hle_tri L ht⟩
        · exact ⟨hL, h⟩⟩
  have hdisj_tri : Disjoint ((linesThree p).filter (fun L ↦ L = L₁ ∨ L = L₂ ∨ L = L₃))
      ((linesThree p).filter (fun L ↦ (L ≤ S₁ ∨ L ≤ S₂ ∨ L ≤ S₃) ∧
        ¬ (L = L₁ ∨ L = L₂ ∨ L = L₃))) :=
    Finset.disjoint_left.mpr fun L h1 h2 ↦ (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  have hcard_in : ((linesThree p).filter (fun L ↦ L ≤ S₁ ∨ L ≤ S₂ ∨ L ≤ S₃)).card = 3 * p := by
    rw [hin_eq, Finset.card_union_of_disjoint hdisj_tri, hcard3, hcard_mid]
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
    omega
  rw [hcard_in, card_linesThree] at hsplit
  have hcard_out : ((linesThree p).filter (fun L ↦ ¬ (L ≤ S₁ ∨ L ≤ S₂ ∨ L ≤ S₃))).card =
      p ^ 2 - 2 * p + 1 := by
    have hp2 : 2 * p ≤ p ^ 2 := by nlinarith [(Fact.out : p.Prime).two_le]
    omega
  exact ⟨hcard3, hcard_mid, hcard_out⟩

/-- Explicit `\eqref{disp}` line-sum normal form for `davidF` (requested in `main.tex`, line 507):
when $p \ne 2$ and $S_1 \sqcap S_2 \sqcap S_3 = \bot$, `davidF S₁ S₂ S₃` equals a positive linear
combination of line indicators plus $m_f \delta_0$ with $m_f = -2p(p-2)/(3p-4) < 0$, and the
positive-weight lines cover no plane. -/
theorem davidF_eq_disp_sum {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) (hS₃ : S₃ ∈ planesThree p)
    (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥) :
    let d : Submodule (ZMod p) (Fin 3 → ZMod p) → ℝ := fun L ↦
      if L = S₂ ⊓ S₃ ∨ L = S₁ ⊓ S₃ ∨ L = S₁ ⊓ S₂ then ((p : ℝ) - 2) / (3 * (p : ℝ) - 4)
      else @ite ℝ (L ≤ S₁ ∨ L ≤ S₂ ∨ L ≤ S₃) (Classical.propDecidable _) 0
        (2 / (3 * (p : ℝ) - 4))
    let m : ℝ := -(2 * (p : ℝ) * ((p : ℝ) - 2)) / (3 * (p : ℝ) - 4)
    (∀ L ∈ linesThree p, 0 ≤ d L) ∧ (∃ L ∈ linesThree p, 0 < d L) ∧ m < 0 ∧
      (∀ S ∈ planesThree p,
        ¬ ((S : Set (Fin 3 → ZMod p)) ⊆
          ⋃ L ∈ (linesThree p).filter (fun L ↦ 0 < d L), (L : Set (Fin 3 → ZMod p)))) ∧
      davidF S₁ S₂ S₃ = (∑ L ∈ linesThree p, d L • Set.indicator (L : Set (Fin 3 → ZMod p)) 1) +
        m • Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1 := by
  classical
  intro d m
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hp2_r : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp3
  have hden_pos : 0 < 3 * (p : ℝ) - 4 := by linarith
  obtain ⟨⟨hL₁, _, _⟩, _⟩ := david_triangle_lines hS₁ hS₂ hS₃ hinf
  have hd_nn : ∀ L ∈ linesThree p, 0 ≤ d L := fun L _ ↦ by
    dsimp only [d]; split_ifs
    · exact div_nonneg (by linarith) hden_pos.le
    · exact le_rfl
    · exact div_nonneg (by norm_num) hden_pos.le
  have hex_pos : ∃ L ∈ linesThree p, 0 < d L := ⟨S₂ ⊓ S₃, hL₁, by
    dsimp only [d]; simp only [true_or, ↓reduceIte]
    exact div_pos (by linarith) hden_pos⟩
  have hm_neg : m < 0 := by
    dsimp only [m]; exact div_neg_of_neg_of_pos (by nlinarith) hden_pos
  have heq : davidF S₁ S₂ S₃ =
      (∑ L ∈ linesThree p, d L • Set.indicator (L : Set (Fin 3 → ZMod p)) 1) +
        m • Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1 := by
    ext x
    by_cases hx0 : x = 0
    · subst hx0
      have h0_sum : (∑ L ∈ linesThree p, d L • Set.indicator (L : Set (Fin 3 → ZMod p))
          (1 : (Fin 3 → ZMod p) → ℝ)) 0 = ∑ L ∈ linesThree p, d L := by
        rw [Finset.sum_apply]
        exact Finset.sum_congr rfl fun L _ ↦ by
          rw [Pi.smul_apply, smul_eq_mul,
            Set.indicator_of_mem (show (0 : Fin 3 → ZMod p) ∈ (L : Set _) from L.zero_mem),
            Pi.one_apply, mul_one]
      obtain ⟨hc1, _, hc3⟩ := triangle_line_counts hS₁ hS₂ hS₃ hinf
      let Ptri : Submodule (ZMod p) (Fin 3 → ZMod p) → Prop :=
        fun L ↦ L = S₂ ⊓ S₃ ∨ L = S₁ ⊓ S₃ ∨ L = S₁ ⊓ S₂
      let Pin : Submodule (ZMod p) (Fin 3 → ZMod p) → Prop := fun L ↦ L ≤ S₁ ∨ L ≤ S₂ ∨ L ≤ S₃
      have hsplit1 : ∑ L ∈ linesThree p, d L =
          (∑ L ∈ (linesThree p).filter Ptri, d L) +
            ∑ L ∈ (linesThree p).filter (fun L ↦ ¬ Ptri L), d L :=
        (Finset.sum_filter_add_sum_filter_not (linesThree p) Ptri d).symm
      have hsplit2 : ∑ L ∈ (linesThree p).filter (fun L ↦ ¬ Ptri L), d L =
          (∑ L ∈ ((linesThree p).filter (fun L ↦ ¬ Ptri L)).filter Pin, d L) +
            ∑ L ∈ ((linesThree p).filter (fun L ↦ ¬ Ptri L)).filter (fun L ↦ ¬ Pin L), d L :=
        (Finset.sum_filter_add_sum_filter_not _ Pin d).symm
      have hsum_tri : ∑ L ∈ (linesThree p).filter Ptri, d L =
          3 * (((p : ℝ) - 2) / (3 * (p : ℝ) - 4)) := by
        have hconst : ∀ L ∈ (linesThree p).filter Ptri,
            d L = ((p : ℝ) - 2) / (3 * (p : ℝ) - 4) := fun L hL ↦ by
          have hmem : L = S₂ ⊓ S₃ ∨ L = S₁ ⊓ S₃ ∨ L = S₁ ⊓ S₂ := (Finset.mem_filter.mp hL).2
          dsimp only [d]; simp only [hmem, ↓reduceIte]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hc1]
        norm_num
      have hsum_mid : ∑ L ∈ ((linesThree p).filter (fun L ↦ ¬ Ptri L)).filter Pin, d L = 0 :=
        Finset.sum_eq_zero fun L hL ↦ by
          rcases Finset.mem_filter.mp hL with ⟨hLn, hPin⟩
          have hnot : ¬ (L = S₂ ⊓ S₃ ∨ L = S₁ ⊓ S₃ ∨ L = S₁ ⊓ S₂) := (Finset.mem_filter.mp hLn).2
          have hpin' : L ≤ S₁ ∨ L ≤ S₂ ∨ L ≤ S₃ := hPin
          dsimp only [d]
          simp only [hnot, hpin', ↓reduceIte]
      have hfilt_out : ((linesThree p).filter (fun L ↦ ¬ Ptri L)).filter (fun L ↦ ¬ Pin L) =
          (linesThree p).filter (fun L ↦ ¬ Pin L) := by
        ext L; simp only [Finset.mem_filter]
        refine ⟨fun ⟨⟨hL, _⟩, hn⟩ ↦ ⟨hL, hn⟩, fun ⟨hL, hn⟩ ↦ ⟨⟨hL, fun ht ↦ hn ?_⟩, hn⟩⟩
        rcases ht with rfl | rfl | rfl
        · exact Or.inr (Or.inl inf_le_left)
        · exact Or.inl inf_le_left
        · exact Or.inl inf_le_left
      have hsum_out : ∑ L ∈ ((linesThree p).filter (fun L ↦ ¬ Ptri L)).filter (fun L ↦ ¬ Pin L),
          d L = ((p : ℝ) ^ 2 - 2 * (p : ℝ) + 1) * (2 / (3 * (p : ℝ) - 4)) := by
        rw [hfilt_out]
        have hconst : ∀ L ∈ (linesThree p).filter (fun L ↦ ¬ Pin L),
            d L = 2 / (3 * (p : ℝ) - 4) := fun L hL ↦ by
          have hL' : ¬ (L ≤ S₁ ∨ L ≤ S₂ ∨ L ≤ S₃) := (Finset.mem_filter.mp hL).2
          have hnPtri : ¬ (L = S₂ ⊓ S₃ ∨ L = S₁ ⊓ S₃ ∨ L = S₁ ⊓ S₂) := fun ht ↦ hL' (by
            rcases ht with rfl | rfl | rfl
            · exact Or.inr (Or.inl inf_le_left)
            · exact Or.inl inf_le_left
            · exact Or.inl inf_le_left)
          dsimp only [d]
          simp only [hnPtri, hL', ↓reduceIte]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hc3]
        have hp2_nat : 2 * p ≤ p ^ 2 := by nlinarith
        rw [Nat.cast_add, Nat.cast_sub hp2_nat, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one]
      simp only [davidF_apply, davidF0_apply_zero, inv_mul_cancel₀ hden_pos.ne',
        Pi.add_apply, h0_sum, hsplit1, hsplit2, hsum_tri, hsum_mid, zero_add, hsum_out,
        Pi.smul_apply, smul_eq_mul, Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply,
        mul_one]
      dsimp only [m]
      calc (1 : ℝ) = (3 * (p : ℝ) - 4) * (3 * (p : ℝ) - 4)⁻¹ :=
            (mul_inv_cancel₀ hden_pos.ne').symm
        _ = 3 * (((p : ℝ) - 2) / (3 * (p : ℝ) - 4)) +
            ((p : ℝ) ^ 2 - 2 * (p : ℝ) + 1) * (2 / (3 * (p : ℝ) - 4)) +
            -(2 * (p : ℝ) * ((p : ℝ) - 2)) / (3 * (p : ℝ) - 4) := by
          simp only [div_eq_mul_inv]; ring
    · let L₀ := Submodule.span (ZMod p) {x}
      have hL₀ : L₀ ∈ linesThree p :=
        (mem_linesThree_iff L₀).mpr (Submodule.finrank_span_singleton hx0)
      have hxL₀ : x ∈ L₀ := Submodule.mem_span_singleton_self x
      have hsum_x : (∑ L ∈ linesThree p,
          d L • Set.indicator (L : Set (Fin 3 → ZMod p)) (1 : (Fin 3 → ZMod p) → ℝ)) x =
          d L₀ := by
        rw [Finset.sum_apply, Finset.sum_eq_single L₀
          (fun L hL hne ↦ by
            have hnot : x ∉ (L : Set (Fin 3 → ZMod p)) := fun hxL ↦
              hne (eq_of_mem_linesThree hL hL₀ hxL hxL₀ hx0)
            rw [Pi.smul_apply, smul_eq_mul, Set.indicator_of_notMem hnot, mul_zero])
          (fun h ↦ absurd hL₀ h)]
        rw [Pi.smul_apply, smul_eq_mul,
          Set.indicator_of_mem (show x ∈ (L₀ : Set _) from hxL₀), Pi.one_apply, mul_one]
      have hdel : Set.indicator ({0} : Set (Fin 3 → ZMod p)) (1 : (Fin 3 → ZMod p) → ℝ) x = 0 :=
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx0) _
      rw [Pi.add_apply, hsum_x, Pi.smul_apply, smul_eq_mul, hdel, mul_zero, add_zero, davidF_apply]
      have hmem_tri : (L₀ = S₂ ⊓ S₃ ∨ L₀ = S₁ ⊓ S₃ ∨ L₀ = S₁ ⊓ S₂) ↔
          (x ∈ S₂ ⊓ S₃ ∨ x ∈ S₁ ⊓ S₃ ∨ x ∈ S₁ ⊓ S₂) := by
        obtain ⟨⟨hL₁', hL₂', hL₃'⟩, _⟩ := david_triangle_lines hS₁ hS₂ hS₃ hinf
        constructor
        · rintro (h | h | h)
          · exact Or.inl (h ▸ hxL₀)
          · exact Or.inr (Or.inl (h ▸ hxL₀))
          · exact Or.inr (Or.inr (h ▸ hxL₀))
        · rintro (h | h | h)
          · exact Or.inl (eq_of_mem_linesThree hL₀ hL₁' hxL₀ h hx0)
          · exact Or.inr (Or.inl (eq_of_mem_linesThree hL₀ hL₂' hxL₀ h hx0))
          · exact Or.inr (Or.inr (eq_of_mem_linesThree hL₀ hL₃' hxL₀ h hx0))
      have hmem_pl : (L₀ ≤ S₁ ∨ L₀ ≤ S₂ ∨ L₀ ≤ S₃) ↔ (x ∈ S₁ ∨ x ∈ S₂ ∨ x ∈ S₃) := by
        simp only [L₀, Submodule.span_singleton_le_iff_mem]
      rcases davidF0_mem_branch hinf hx0 with ⟨hor, hF, _⟩ | ⟨hu, hF, _⟩ | ⟨hn, hF, _⟩
      · have ht : L₀ = S₂ ⊓ S₃ ∨ L₀ = S₁ ⊓ S₃ ∨ L₀ = S₁ ⊓ S₂ := hmem_tri.mpr hor
        dsimp only [d]; simp only [ht, ↓reduceIte, hF]; ring
      · have hnot_hor : ¬ (x ∈ S₂ ⊓ S₃ ∨ x ∈ S₁ ⊓ S₃ ∨ x ∈ S₁ ⊓ S₂) := fun hor ↦ by
          rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
            rcases hu with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> tauto
        have hf1 : ¬ (L₀ = S₂ ⊓ S₃ ∨ L₀ = S₁ ⊓ S₃ ∨ L₀ = S₁ ⊓ S₂) := mt hmem_tri.mp hnot_hor
        have hx_pl : x ∈ S₁ ∨ x ∈ S₂ ∨ x ∈ S₃ := by
          rcases hu with ⟨h1, _, _⟩ | ⟨h2, _, _⟩ | ⟨h3, _, _⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        have ht2 : L₀ ≤ S₁ ∨ L₀ ≤ S₂ ∨ L₀ ≤ S₃ := hmem_pl.mpr hx_pl
        dsimp only [d]
        simp only [hf1, ht2, ↓reduceIte, hF, mul_zero]
      · have hnot_hor : ¬ (x ∈ S₂ ⊓ S₃ ∨ x ∈ S₁ ⊓ S₃ ∨ x ∈ S₁ ⊓ S₂) := fun hor ↦ by
          rcases hn with ⟨h1, h2, h3⟩
          rcases hor with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
          · exact h2 ha
          · exact h1 ha
          · exact h1 ha
        have hnot_pl : ¬ (x ∈ S₁ ∨ x ∈ S₂ ∨ x ∈ S₃) := fun hpl ↦ by
          rcases hn with ⟨h1, h2, h3⟩
          rcases hpl with ha | ha | ha
          · exact h1 ha
          · exact h2 ha
          · exact h3 ha
        have hf1 : ¬ (L₀ = S₂ ⊓ S₃ ∨ L₀ = S₁ ⊓ S₃ ∨ L₀ = S₁ ⊓ S₂) := mt hmem_tri.mp hnot_hor
        have hf2 : ¬ (L₀ ≤ S₁ ∨ L₀ ≤ S₂ ∨ L₀ ≤ S₃) := mt hmem_pl.mp hnot_pl
        dsimp only [d]
        simp only [hf1, hf2, ↓reduceIte, hF]; ring
  have hnocov : ∀ S ∈ planesThree p,
      ¬ ((S : Set (Fin 3 → ZMod p)) ⊆
        ⋃ L ∈ (linesThree p).filter (fun L ↦ 0 < d L), (L : Set (Fin 3 → ZMod p))) :=
    fun S hS hcov ↦ by
      obtain ⟨x, hxS, hx0, hF0, _⟩ := exists_mem_plane_davidH0_ne_zero hS₁ hS₂ hS₃ hinf hS
      obtain ⟨L₀, hL₀_filt, hxL₀⟩ := Set.mem_iUnion₂.mp (hcov hxS)
      rcases Finset.mem_filter.mp hL₀_filt with ⟨hL₀, hd_pos⟩
      have hfx := congrFun heq x
      rw [davidF_apply, hF0, mul_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx0), mul_zero, add_zero,
        Finset.sum_apply, Finset.sum_eq_single L₀
          (fun L hL hne ↦ by
            have hnot : x ∉ (L : Set (Fin 3 → ZMod p)) := fun hxL ↦
              hne (eq_of_mem_linesThree hL hL₀ hxL hxL₀ hx0)
            rw [Pi.smul_apply, smul_eq_mul, Set.indicator_of_notMem hnot, mul_zero])
          (fun h ↦ absurd hL₀ h),
        Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem hxL₀, Pi.one_apply, mul_one] at hfx
      linarith
  exact ⟨hd_nn, hex_pos, hm_neg, hnocov, heq⟩

/-- Explicit `\eqref{disp}` line-sum normal form for `davidH` (requested in `main.tex`, line 507):
when $p \ne 2$ and $S_1 \sqcap S_2 \sqcap S_3 = \bot$, `davidH S₁ S₂ S₃` equals the uniform
combination of the $3(p-1)$ plane lines avoiding $L_1, L_2, L_3$ minus $p(2p-3)^{-1}\delta_0$. -/
theorem davidH_eq_disp_sum {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) (hS₃ : S₃ ∈ planesThree p)
    (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥) :
    let d : Submodule (ZMod p) (Fin 3 → ZMod p) → ℝ := fun L ↦
      if L = S₂ ⊓ S₃ ∨ L = S₁ ⊓ S₃ ∨ L = S₁ ⊓ S₂ then 0
      else @ite ℝ (L ≤ S₁ ∨ L ≤ S₂ ∨ L ≤ S₃) (Classical.propDecidable _)
        ((2 * (p : ℝ) - 3)⁻¹) 0
    let m : ℝ := -(p : ℝ) / (2 * (p : ℝ) - 3)
    (∀ L ∈ linesThree p, 0 ≤ d L) ∧ (∃ L ∈ linesThree p, 0 < d L) ∧ m < 0 ∧
      (∀ S ∈ planesThree p,
        ¬ ((S : Set (Fin 3 → ZMod p)) ⊆
          ⋃ L ∈ (linesThree p).filter (fun L ↦ 0 < d L), (L : Set (Fin 3 → ZMod p)))) ∧
      davidH S₁ S₂ S₃ = (∑ L ∈ linesThree p, d L • Set.indicator (L : Set (Fin 3 → ZMod p)) 1) +
        m • Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1 := by
  classical
  intro d m
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hp2_r : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp3
  have hden_pos : 0 < 2 * (p : ℝ) - 3 := by linarith
  have hd_nn : ∀ L ∈ linesThree p, 0 ≤ d L := fun L _ ↦ by
    dsimp only [d]; split_ifs
    · exact le_rfl
    · exact inv_nonneg.mpr hden_pos.le
    · exact le_rfl
  obtain ⟨x₁, hx₁S₁, hx₁S₂, hx₁S₃⟩ := exists_mem_plane_notMem_other_planes hS₁ hS₂ hS₃ hinf
  have hx₁0 : x₁ ≠ 0 := fun h0 ↦ hx₁S₂ (h0 ▸ S₂.zero_mem)
  let L₁₀ := Submodule.span (ZMod p) {x₁}
  have hL₁₀ : L₁₀ ∈ linesThree p :=
    (mem_linesThree_iff L₁₀).mpr (Submodule.finrank_span_singleton hx₁0)
  have hL₁₀_le : L₁₀ ≤ S₁ := (Submodule.span_singleton_le_iff_mem x₁ S₁).mpr hx₁S₁
  have hL₁₀_not : ¬ (L₁₀ = S₂ ⊓ S₃ ∨ L₁₀ = S₁ ⊓ S₃ ∨ L₁₀ = S₁ ⊓ S₂) := fun h ↦ by
    have hxmem : x₁ ∈ L₁₀ := Submodule.mem_span_singleton_self x₁
    rcases h with h | h | h
    · exact hx₁S₂ (h ▸ hxmem).1
    · exact hx₁S₃ (h ▸ hxmem).2
    · exact hx₁S₂ (h ▸ hxmem).2
  have hex_pos : ∃ L ∈ linesThree p, 0 < d L := ⟨L₁₀, hL₁₀, by
    dsimp only [d]
    simp only [hL₁₀_not, hL₁₀_le, true_or, ↓reduceIte]
    exact inv_pos.mpr hden_pos⟩
  have hm_neg : m < 0 := by
    dsimp only [m]; exact div_neg_of_neg_of_pos (by linarith) hden_pos
  have heq : davidH S₁ S₂ S₃ =
      (∑ L ∈ linesThree p, d L • Set.indicator (L : Set (Fin 3 → ZMod p)) 1) +
        m • Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1 := by
    ext x
    by_cases hx0 : x = 0
    · subst hx0
      have h0_sum : (∑ L ∈ linesThree p, d L • Set.indicator (L : Set (Fin 3 → ZMod p))
          (1 : (Fin 3 → ZMod p) → ℝ)) 0 = ∑ L ∈ linesThree p, d L := by
        rw [Finset.sum_apply]
        exact Finset.sum_congr rfl fun L _ ↦ by
          rw [Pi.smul_apply, smul_eq_mul,
            Set.indicator_of_mem (show (0 : Fin 3 → ZMod p) ∈ (L : Set _) from L.zero_mem),
            Pi.one_apply, mul_one]
      obtain ⟨_, hc2, _⟩ := triangle_line_counts hS₁ hS₂ hS₃ hinf
      let Pmid : Submodule (ZMod p) (Fin 3 → ZMod p) → Prop :=
        fun L ↦ (L ≤ S₁ ∨ L ≤ S₂ ∨ L ≤ S₃) ∧ ¬ (L = S₂ ⊓ S₃ ∨ L = S₁ ⊓ S₃ ∨ L = S₁ ⊓ S₂)
      rw [← Finset.sum_filter_add_sum_filter_not (linesThree p) Pmid d] at h0_sum
      have hsum_mid : ∑ L ∈ (linesThree p).filter Pmid, d L =
          3 * ((p : ℝ) - 1) * (2 * (p : ℝ) - 3)⁻¹ := by
        have hconst : ∀ L ∈ (linesThree p).filter Pmid, d L = (2 * (p : ℝ) - 3)⁻¹ := fun L hL ↦ by
          rcases (Finset.mem_filter.mp hL).2 with ⟨h1, h2⟩
          dsimp only [d]
          simp only [h2, h1, ↓reduceIte]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hc2]
        have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hp1, Nat.cast_one]
      have hsum_rest : ∑ L ∈ (linesThree p).filter (fun L ↦ ¬ Pmid L), d L = 0 :=
        Finset.sum_eq_zero fun L hL ↦ by
          have hn := (Finset.mem_filter.mp hL).2
          dsimp only [d]
          by_cases ht : L = S₂ ⊓ S₃ ∨ L = S₁ ⊓ S₃ ∨ L = S₁ ⊓ S₂
          · simp only [ht, ↓reduceIte]
          · have hni : ¬ (L ≤ S₁ ∨ L ≤ S₂ ∨ L ≤ S₃) := fun h ↦ hn ⟨h, ht⟩
            simp only [ht, hni, ↓reduceIte]
      simp only [davidH_apply, davidH0_apply_zero, inv_mul_cancel₀ hden_pos.ne',
        Pi.add_apply, h0_sum, hsum_mid, hsum_rest, add_zero, Pi.smul_apply, smul_eq_mul,
        Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, mul_one]
      dsimp only [m]
      calc (1 : ℝ) = (2 * (p : ℝ) - 3) * (2 * (p : ℝ) - 3)⁻¹ :=
            (mul_inv_cancel₀ hden_pos.ne').symm
        _ = 3 * ((p : ℝ) - 1) * (2 * (p : ℝ) - 3)⁻¹ + -(p : ℝ) / (2 * (p : ℝ) - 3) := by
          simp only [div_eq_mul_inv]; ring
    · let L₀ := Submodule.span (ZMod p) {x}
      have hL₀ : L₀ ∈ linesThree p :=
        (mem_linesThree_iff L₀).mpr (Submodule.finrank_span_singleton hx0)
      have hxL₀ : x ∈ L₀ := Submodule.mem_span_singleton_self x
      have hsum_x : (∑ L ∈ linesThree p,
          d L • Set.indicator (L : Set (Fin 3 → ZMod p)) (1 : (Fin 3 → ZMod p) → ℝ)) x =
          d L₀ := by
        rw [Finset.sum_apply, Finset.sum_eq_single L₀
          (fun L hL hne ↦ by
            have hnot : x ∉ (L : Set (Fin 3 → ZMod p)) := fun hxL ↦
              hne (eq_of_mem_linesThree hL hL₀ hxL hxL₀ hx0)
            rw [Pi.smul_apply, smul_eq_mul, Set.indicator_of_notMem hnot, mul_zero])
          (fun h ↦ absurd hL₀ h)]
        rw [Pi.smul_apply, smul_eq_mul,
          Set.indicator_of_mem (show x ∈ (L₀ : Set _) from hxL₀), Pi.one_apply, mul_one]
      have hdel : Set.indicator ({0} : Set (Fin 3 → ZMod p)) (1 : (Fin 3 → ZMod p) → ℝ) x = 0 :=
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx0) _
      rw [Pi.add_apply, hsum_x, Pi.smul_apply, smul_eq_mul, hdel, mul_zero, add_zero, davidH_apply]
      have hmem_tri : (L₀ = S₂ ⊓ S₃ ∨ L₀ = S₁ ⊓ S₃ ∨ L₀ = S₁ ⊓ S₂) ↔
          (x ∈ S₂ ⊓ S₃ ∨ x ∈ S₁ ⊓ S₃ ∨ x ∈ S₁ ⊓ S₂) := by
        obtain ⟨⟨hL₁', hL₂', hL₃'⟩, _⟩ := david_triangle_lines hS₁ hS₂ hS₃ hinf
        constructor
        · rintro (h | h | h)
          · exact Or.inl (h ▸ hxL₀)
          · exact Or.inr (Or.inl (h ▸ hxL₀))
          · exact Or.inr (Or.inr (h ▸ hxL₀))
        · rintro (h | h | h)
          · exact Or.inl (eq_of_mem_linesThree hL₀ hL₁' hxL₀ h hx0)
          · exact Or.inr (Or.inl (eq_of_mem_linesThree hL₀ hL₂' hxL₀ h hx0))
          · exact Or.inr (Or.inr (eq_of_mem_linesThree hL₀ hL₃' hxL₀ h hx0))
      have hmem_pl : (L₀ ≤ S₁ ∨ L₀ ≤ S₂ ∨ L₀ ≤ S₃) ↔ (x ∈ S₁ ∨ x ∈ S₂ ∨ x ∈ S₃) := by
        simp only [L₀, Submodule.span_singleton_le_iff_mem]
      rcases davidF0_mem_branch hinf hx0 with ⟨hor, _, hH⟩ | ⟨hu, _, hH⟩ | ⟨hn, _, hH⟩
      · have ht : L₀ = S₂ ⊓ S₃ ∨ L₀ = S₁ ⊓ S₃ ∨ L₀ = S₁ ⊓ S₂ := hmem_tri.mpr hor
        dsimp only [d]; simp only [ht, ↓reduceIte, hH, mul_zero]
      · have hnot_hor : ¬ (x ∈ S₂ ⊓ S₃ ∨ x ∈ S₁ ⊓ S₃ ∨ x ∈ S₁ ⊓ S₂) := fun hor ↦ by
          rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
            rcases hu with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> tauto
        have hf1 : ¬ (L₀ = S₂ ⊓ S₃ ∨ L₀ = S₁ ⊓ S₃ ∨ L₀ = S₁ ⊓ S₂) := mt hmem_tri.mp hnot_hor
        have hx_pl : x ∈ S₁ ∨ x ∈ S₂ ∨ x ∈ S₃ := by
          rcases hu with ⟨h1, _, _⟩ | ⟨h2, _, _⟩ | ⟨h3, _, _⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        have ht2 : L₀ ≤ S₁ ∨ L₀ ≤ S₂ ∨ L₀ ≤ S₃ := hmem_pl.mpr hx_pl
        dsimp only [d]
        simp only [hf1, ht2, ↓reduceIte, hH, mul_one]
      · have hnot_hor : ¬ (x ∈ S₂ ⊓ S₃ ∨ x ∈ S₁ ⊓ S₃ ∨ x ∈ S₁ ⊓ S₂) := fun hor ↦ by
          rcases hn with ⟨h1, h2, h3⟩
          rcases hor with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
          · exact h2 ha
          · exact h1 ha
          · exact h1 ha
        have hnot_pl : ¬ (x ∈ S₁ ∨ x ∈ S₂ ∨ x ∈ S₃) := fun hpl ↦ by
          rcases hn with ⟨h1, h2, h3⟩
          rcases hpl with ha | ha | ha
          · exact h1 ha
          · exact h2 ha
          · exact h3 ha
        have hf1 : ¬ (L₀ = S₂ ⊓ S₃ ∨ L₀ = S₁ ⊓ S₃ ∨ L₀ = S₁ ⊓ S₂) := mt hmem_tri.mp hnot_hor
        have hf2 : ¬ (L₀ ≤ S₁ ∨ L₀ ≤ S₂ ∨ L₀ ≤ S₃) := mt hmem_pl.mp hnot_pl
        dsimp only [d]
        simp only [hf1, hf2, ↓reduceIte, hH, mul_zero]
  have hnocov : ∀ S ∈ planesThree p,
      ¬ ((S : Set (Fin 3 → ZMod p)) ⊆
        ⋃ L ∈ (linesThree p).filter (fun L ↦ 0 < d L), (L : Set (Fin 3 → ZMod p))) :=
    fun S hS hcov ↦ by
      obtain ⟨x, hxS, hx0, _, hH0⟩ :=
        exists_mem_plane_davidH0_eq_zero_of_ne_two hp hS₁ hS₂ hS₃ hinf hS
      obtain ⟨L₀, hL₀_filt, hxL₀⟩ := Set.mem_iUnion₂.mp (hcov hxS)
      rcases Finset.mem_filter.mp hL₀_filt with ⟨hL₀, hd_pos⟩
      have hhx := congrFun heq x
      rw [davidH_apply, hH0, mul_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx0), mul_zero, add_zero,
        Finset.sum_apply, Finset.sum_eq_single L₀
          (fun L hL hne ↦ by
            have hnot : x ∉ (L : Set (Fin 3 → ZMod p)) := fun hxL ↦
              hne (eq_of_mem_linesThree hL hL₀ hxL hxL₀ hx0)
            rw [Pi.smul_apply, smul_eq_mul, Set.indicator_of_notMem hnot, mul_zero])
          (fun h ↦ absurd hL₀ h),
        Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem hxL₀, Pi.one_apply, mul_one] at hhx
      linarith
  exact ⟨hd_nn, hex_pos, hm_neg, hnocov, heq⟩

end ExplicitDispForm

/-! ### Non-Averaging for Odd Primes (`main.tex`, Line 530) -/

section NonAveraging

private lemma nonempty_of_eq_aveLeft_apply_zero {p : ℕ} [NeZero p]
    {f : (Fin 3 → ZMod p) → ℝ} (hf0 : f 0 = 1)
    {A : Finset (Fin 3 → ZMod p)} (heq : f = aveLeft p A) : A.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  subst hne
  have h0 := congrFun heq 0
  simp [hf0, aveLeft_apply] at h0

/-- For every odd prime $p \ne 2$ and any non-concurrent planes $S_1, S_2, S_3$, `davidF S₁ S₂ S₃`
cannot equal `aveLeft p A` for any subset $A \subseteq (\mathbb{Z}/p\mathbb{Z})^3$. -/
theorem davidF_ne_aveLeft {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) (hS₃ : S₃ ∈ planesThree p)
    (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥) (A : Finset (Fin 3 → ZMod p)) :
    davidF S₁ S₂ S₃ ≠ aveLeft p A := by
  intro heq
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hp2_r : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp3
  have hdenF_pos : 0 < 3 * (p : ℝ) - 4 := by linarith
  have h0 : davidF S₁ S₂ S₃ 0 = 1 := by
    rw [davidF_apply, davidF0_apply_zero, inv_mul_cancel₀ hdenF_pos.ne']
  have hA : A.Nonempty := nonempty_of_eq_aveLeft_apply_zero h0 heq
  have hsum : ∑ x : Fin 3 → ZMod p, davidF S₁ S₂ S₃ x =
      (p : ℝ) ^ 2 * (2 * (p : ℝ) - 3) / (3 * (p : ℝ) - 4) := by
    rw [← AddChar.realDftRe_apply_zero_char (davidF S₁ S₂ S₃), ← ZMod.stdAddCharVec_zero (p := p),
      congrFun (realDftRe_davidF hS₁ hS₂ hS₃ hinf) 0]
    exact (david_dft_zero_eq hS₁ hS₂ hS₃ hinf).1
  have hcard_r : (A.card : ℝ) = (p : ℝ) ^ 2 * (2 * (p : ℝ) - 3) / (3 * (p : ℝ) - 4) := by
    rw [← sum_aveLeft_eq_card hA, ← heq, hsum]
  have hmul_r : (3 * (p : ℝ) - 4) * (A.card : ℝ) = (p : ℝ) ^ 2 * (2 * (p : ℝ) - 3) := by
    rw [hcard_r]; field_simp [hdenF_pos.ne']
  have hmul_z : (((3 * p - 4) * A.card : ℕ) : ℝ) = ((p ^ 2 * (2 * p - 3) : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (by omega : 4 ≤ 3 * p), Nat.cast_sub (by omega : 3 ≤ 2 * p)]
    exact hmul_r
  have hmul_n : (3 * p - 4) * A.card = p ^ 2 * (2 * p - 3) := by exact_mod_cast hmul_z
  have hgt1 : 3 * p - 4 ≠ 1 := by omega
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hgt1
  have hq_prod : q ∣ p ^ 2 * (2 * p - 3) := hmul_n ▸ dvd_mul_of_dvd_left hq_dvd A.card
  rcases hq_prime.dvd_mul.mp hq_prod with hqp2 | hq23
  · have hqp : q ∣ p := hq_prime.dvd_of_dvd_pow hqp2
    have hq_eq : q = p := ((Nat.dvd_prime (Fact.out : p.Prime)).mp hqp).resolve_left hq_prime.ne_one
    rw [hq_eq] at hq_dvd
    have hp4 : p ∣ 4 := by
      have hp34 : (p : ℤ) ∣ 3 * (p : ℤ) - 4 := by
        have hz : (p : ℤ) ∣ ((3 * p - 4 : ℕ) : ℤ) := Int.ofNat_dvd.mpr hq_dvd
        push_cast [Nat.cast_sub (by omega : 4 ≤ 3 * p)] at hz; exact hz
      have hz4 : (p : ℤ) ∣ 4 := by
        have hsub : (4 : ℤ) = 3 * (p : ℤ) - (3 * (p : ℤ) - 4) := by ring
        rw [hsub]; exact dvd_sub (dvd_mul_left (p : ℤ) 3) hp34
      exact_mod_cast hz4
    have hp_le4 := Nat.le_of_dvd (by decide) hp4
    have hp34 : p = 3 ∨ p = 4 := by omega
    have hp_pr : p.Prime := Fact.out
    rcases hp34 with rfl | rfl
    · exact absurd hp4 (by decide)
    · exact (hp_pr.eq_one_or_self_of_dvd 2 (by decide)).elim (by decide) (by decide)
  · have hq1 : (q : ℤ) ∣ 1 := by
      have h1 : (q : ℤ) ∣ 3 * (p : ℤ) - 4 := by
        have hz : (q : ℤ) ∣ ((3 * p - 4 : ℕ) : ℤ) := Int.ofNat_dvd.mpr hq_dvd
        push_cast [Nat.cast_sub (by omega : 4 ≤ 3 * p)] at hz; exact hz
      have h2 : (q : ℤ) ∣ 2 * (p : ℤ) - 3 := by
        have hz : (q : ℤ) ∣ ((2 * p - 3 : ℕ) : ℤ) := Int.ofNat_dvd.mpr hq23
        push_cast [Nat.cast_sub (by omega : 3 ≤ 2 * p)] at hz; exact hz
      have hcomb : (1 : ℤ) = 2 * (3 * (p : ℤ) - 4) - 3 * (2 * (p : ℤ) - 3) := by ring
      rw [hcomb]; exact dvd_sub (dvd_mul_of_dvd_right h1 2) (dvd_mul_of_dvd_right h2 3)
    have hq1_nat : q ∣ 1 := by exact_mod_cast hq1
    exact hq_prime.ne_one (Nat.dvd_one.mp hq1_nat)

/-- For every odd prime $p \ne 2$ and any non-concurrent planes $S_1, S_2, S_3$, `davidH S₁ S₂ S₃`
cannot equal `aveLeft p A` for any subset $A \subseteq (\mathbb{Z}/p\mathbb{Z})^3$. -/
theorem davidH_ne_aveLeft {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p)}
    (hS₁ : S₁ ∈ planesThree p) (hS₂ : S₂ ∈ planesThree p) (hS₃ : S₃ ∈ planesThree p)
    (hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥) (A : Finset (Fin 3 → ZMod p)) :
    davidH S₁ S₂ S₃ ≠ aveLeft p A := by
  intro heq
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hp2_r : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp3
  have hdenH_pos : 0 < 2 * (p : ℝ) - 3 := by linarith
  have h0 : davidH S₁ S₂ S₃ 0 = 1 := by
    rw [davidH_apply, davidH0_apply_zero, inv_mul_cancel₀ hdenH_pos.ne']
  have hA : A.Nonempty := nonempty_of_eq_aveLeft_apply_zero h0 heq
  have hsum : ∑ x : Fin 3 → ZMod p, davidH S₁ S₂ S₃ x =
      (p : ℝ) * (3 * (p : ℝ) - 4) / (2 * (p : ℝ) - 3) := by
    rw [← AddChar.realDftRe_apply_zero_char (davidH S₁ S₂ S₃), ← ZMod.stdAddCharVec_zero (p := p),
      congrFun (realDftRe_davidH hS₁ hS₂ hS₃ hinf) 0]
    exact (david_dft_zero_eq hS₁ hS₂ hS₃ hinf).2
  have hcard_r : (A.card : ℝ) = (p : ℝ) * (3 * (p : ℝ) - 4) / (2 * (p : ℝ) - 3) := by
    rw [← sum_aveLeft_eq_card hA, ← heq, hsum]
  have hmul_r : (2 * (p : ℝ) - 3) * (A.card : ℝ) = (p : ℝ) * (3 * (p : ℝ) - 4) := by
    rw [hcard_r]; field_simp [hdenH_pos.ne']
  have hmul_z : (((2 * p - 3) * A.card : ℕ) : ℝ) = ((p * (3 * p - 4) : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (by omega : 3 ≤ 2 * p), Nat.cast_sub (by omega : 4 ≤ 3 * p)]
    exact hmul_r
  have hmul_n : (2 * p - 3) * A.card = p * (3 * p - 4) := by exact_mod_cast hmul_z
  by_cases hp3_eq : p = 3
  · subst hp3_eq
    have hA_card : A.card = 5 := by omega
    obtain ⟨x, hx₁, hx₂, hx₃⟩ := exists_mem_plane_notMem_other_planes hS₁ hS₂ hS₃ hinf
    have hx0 : x ≠ 0 := fun h0' ↦ hx₂ (h0' ▸ S₂.zero_mem)
    obtain ⟨_, hH0⟩ := davidF0_H0_of_unique_plane hinf hx0 (Or.inl ⟨hx₁, hx₂, hx₃⟩)
    have hx_lhs : davidH S₁ S₂ S₃ x = 1 / 3 := by
      rw [davidH_apply, hH0, mul_one]; norm_num
    let count : ZMod 3 → ℕ := fun k ↦
      ∑ a ∈ A.image (k • ·),
        if a - x ∈ (A.image (k • ·) : Finset (Fin 3 → ZMod 3)) then 1 else 0
    have hconv_nat (k : ZMod 3) :
        AddChar.realConv
          (Set.indicator ((A.image (k • ·) : Finset (Fin 3 → ZMod 3)) : Set _) 1)
          (fun y ↦ Set.indicator ((A.image (k • ·) : Finset (Fin 3 → ZMod 3)) : Set _) 1 (-y))
          x = (count k : ℝ) := by
      rw [AddChar.realConv_indicator_left]
      dsimp only [count]; rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [neg_sub]
      by_cases hm : a - x ∈ (A.image (k • ·) : Finset (Fin 3 → ZMod 3))
      · have hm' : a - x ∈ ((A.image (k • ·) : Finset (Fin 3 → ZMod 3)) : Set _) := hm
        rw [Set.indicator_of_mem hm', Pi.one_apply]
        simp only [hm, ↓reduceIte, Nat.cast_one]
      · have hm' : a - x ∉ ((A.image (k • ·) : Finset (Fin 3 → ZMod 3)) : Set _) := hm
        rw [Set.indicator_of_notMem hm']
        simp only [hm, ↓reduceIte, Nat.cast_zero]
    have hx_rhs : aveLeft 3 A x =
        ((∑ k ∈ Finset.univ.filter (fun k : ZMod 3 ↦ k ≠ 0), count k : ℕ) : ℝ) / 10 := by
      rw [aveLeft_apply, hA_card]
      simp_rw [hconv_nat]
      rw [← Finset.mul_sum, Nat.cast_sum]
      norm_num; ring
    have hx_eq := congrFun heq x
    rw [hx_lhs, hx_rhs] at hx_eq
    have hnat_eq : 10 = 3 * ∑ k ∈ Finset.univ.filter (fun k : ZMod 3 ↦ k ≠ 0), count k := by
      have hr : (10 : ℝ) =
          3 * ((∑ k ∈ Finset.univ.filter (fun k : ZMod 3 ↦ k ≠ 0), count k : ℕ) : ℝ) := by
        linarith
      exact_mod_cast hr
    omega
  · have hgt1 : 2 * p - 3 ≠ 1 := by omega
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hgt1
    have hq_prod : q ∣ p * (3 * p - 4) := hmul_n ▸ dvd_mul_of_dvd_left hq_dvd A.card
    rcases hq_prime.dvd_mul.mp hq_prod with hqp | hq34
    · have hq_eq : q = p :=
        ((Nat.dvd_prime (Fact.out : p.Prime)).mp hqp).resolve_left hq_prime.ne_one
      rw [hq_eq] at hq_dvd
      have hp3' : p ∣ 3 := by
        have h1 : (p : ℤ) ∣ 2 * (p : ℤ) - 3 := by
          have hz : (p : ℤ) ∣ ((2 * p - 3 : ℕ) : ℤ) := Int.ofNat_dvd.mpr hq_dvd
          push_cast [Nat.cast_sub (by omega : 3 ≤ 2 * p)] at hz; exact hz
        have h3z : (p : ℤ) ∣ 3 := by
          have hsub : (3 : ℤ) = 2 * (p : ℤ) - (2 * (p : ℤ) - 3) := by ring
          rw [hsub]; exact dvd_sub (dvd_mul_left (p : ℤ) 2) h1
        exact_mod_cast h3z
      have hp_eq3 :=
        ((Nat.dvd_prime Nat.prime_three).mp hp3').resolve_left (Fact.out : p.Prime).ne_one
      exact hp3_eq hp_eq3
    · have hq1 : (q : ℤ) ∣ 1 := by
        have h1 : (q : ℤ) ∣ 2 * (p : ℤ) - 3 := by
          have hz : (q : ℤ) ∣ ((2 * p - 3 : ℕ) : ℤ) := Int.ofNat_dvd.mpr hq_dvd
          push_cast [Nat.cast_sub (by omega : 3 ≤ 2 * p)] at hz; exact hz
        have h2 : (q : ℤ) ∣ 3 * (p : ℤ) - 4 := by
          have hz : (q : ℤ) ∣ ((3 * p - 4 : ℕ) : ℤ) := Int.ofNat_dvd.mpr hq34
          push_cast [Nat.cast_sub (by omega : 4 ≤ 3 * p)] at hz; exact hz
        have hcomb : (1 : ℤ) = 2 * (3 * (p : ℤ) - 4) - 3 * (2 * (p : ℤ) - 3) := by ring
        rw [hcomb]; exact dvd_sub (dvd_mul_of_dvd_right h2 2) (dvd_mul_of_dvd_right h1 3)
      have hq1_nat : q ∣ 1 := by exact_mod_cast hq1
      exact hq_prime.ne_one (Nat.dvd_one.mp hq1_nat)

end NonAveraging

end Papers.arxiv_2212_05513
