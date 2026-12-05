module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badriah Al Juaid, Marcel Jackson, James
   Koussas, Tomasz Kowalski, "Qualitative representations of chromatic algebras",
   arXiv:2201.03098, https://arxiv.org/abs/2201.03098. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03098.DichromaticOrder

import Mathlib.Data.ZMod.Basic

/-!
# Dichromatic Impossibility for `E_{n+1}^{\{2\}}` (`arxiv-2201.03098`, Section 6, Part 2)

Formalizes Section 6 Part 2 (`main.tex` L628–633, L984–1145) of
Al Juaid–Jackson–Koussas–Kowalski (`arXiv:2201.03098`): the five forbidden-configuration lemmas
(`one-out-1-1`, `all-out`, `two-out-n`, `two-out-1`, `one-out-1-n`) for a `[1, 1, n]` triangle
relative to a naturally ordered subgraph, the main impossibility theorem for qualitative
representations of `E_{n+1}^{\{2\}}` when `n > 2`, associativity of `ChromaticAlg C {2}`,
sharp strong/qualitative representability for `n = 1` (`K_2`) and `n = 2` (`K_5` pentagon, unique
up to isomorphism), and non-existence of strong representations whenever `3 ≤ #C` or `n > 2`.

## Main declarations

- `Papers.arxiv_2201_03098.one_out_1_1`: Lemma `one-out-1-1` (`c ∉ G`, `a, b ∈ G`).
- `Papers.arxiv_2201_03098.all_out`: Lemma `all-out` (`a, b, c ∉ G`).
- `Papers.arxiv_2201_03098.two_out_n`: Lemma `two-out-n` (`a, b ∉ G`, `c ∈ G`).
- `Papers.arxiv_2201_03098.two_out_1`: Lemma `two-out-1` (`b, c ∉ G`, `a ∈ G`).
- `Papers.arxiv_2201_03098.one_out_1_n`: Lemma `one-out-1-n` (`b ∉ G`, `a, c ∈ G`).
- `Papers.arxiv_2201_03098.not_isQualColoring_dichromatic`,
  `Papers.arxiv_2201_03098.not_isQualitativelyRepresentable_dichromatic`: Section 6 main
  qualitative non-representability theorem for `n > 2`.
- `Papers.arxiv_2201_03098.pentagonColoring`,
  `Papers.arxiv_2201_03098.isStrongColoring_dichromatic_two_unique`,
  `Papers.arxiv_2201_03098.isStrongSquareRep_dichromatic_two_unique`: uniqueness of the
  `5`-vertex pentagon strong representation of `E_3^{\{2\}}`.
- `Papers.arxiv_2201_03098.chromaticAlg_dichromatic_comp_assoc`,
  `Papers.arxiv_2201_03098.relAlgDichromatic`,
  `Papers.arxiv_2201_03098.relationAlgebraDichromatic`: associativity of `ChromaticAlg C {2}` and
  bridges to `RelAlg` and `_root_.RelationAlgebra`.
- `Papers.arxiv_2201_03098.not_isStronglyRepresentable_dichromatic_of_three_colors`,
  `Papers.arxiv_2201_03098.not_isStronglyRepresentable_dichromatic`,
  `Papers.arxiv_2201_03098.isStronglyRepresentable_dichromatic_iff`,
  `Papers.arxiv_2201_03098.isQualitativelyRepresentable_dichromatic_iff`: strong and
  qualitative representability classifications for `E_{n+1}^{\{2\}}`.

## Source correspondence

- : `one_out_1_1`.
- : `all_out`.
- : `two_out_n`.
- : `two_out_1`.
- : `one_out_1_n`.
- Section 6 prose (`main.tex` L630–633): `chromaticAlg_dichromatic_comp_assoc`,
  `isStrongColoring_dichromatic_two_unique`, `not_isStronglyRepresentable_dichromatic`,
  `not_isStronglyRepresentable_dichromatic_of_three_colors`.
- Main Theorem (Section 6, L1143–1145): `not_isQualColoring_dichromatic`,
  `not_isQualitativelyRepresentable_dichromatic`, `isStronglyRepresentable_dichromatic_one`,
  `isStronglyRepresentable_dichromatic_two`, `isQualitativelyRepresentable_dichromatic_iff`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2201_03098

public section

section Helpers

private lemma get_symm {V C : Type*} (col : SimpleGraph.TopEdgeLabeling V C) {x y : V}
    (h : x ≠ y) : col.get x y h = col.get y x h.symm :=
  SimpleGraph.EdgeLabeling.get_comm y x h

private lemma fin_mk_ne {n a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ :=
  fun h ↦ hab (Fin.mk.inj h)

private lemma monochromatic_contra {V C : Type*} {col : SimpleGraph.TopEdgeLabeling V C}
    (hc : HasOnlyDichromaticTriangles col) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {α : C} (h1 : col.get x y hxy = α) (h2 : col.get x z hxz = α) (h3 : col.get y z hyz = α) :
    False :=
  hc.ne_of_eq hxy hxz hyz (h2.trans h3.symm) (h1.trans h2.symm)

private lemma trichromatic_contra {V C : Type*} {col : SimpleGraph.TopEdgeLabeling V C}
    (hc : HasOnlyDichromaticTriangles col) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {α β γ : C} (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (h1 : col.get x y hxy = α) (h2 : col.get x z hxz = β) (h3 : col.get y z hyz = γ) : False := by
  rcases hc.mem_pair_of_ne hxy hxz hyz (by rw [h2, h3]; exact hβγ) with h | h
  · exact hαβ (h1.symm.trans (h.trans h2))
  · exact hαγ (h1.symm.trans (h.trans h3))

private lemma all_lt_last_eq_of_last_eq_zero {V : Type*} {n : ℕ} (hn : 2 < n)
    {col : SimpleGraph.TopEdgeLabeling V (Fin n)} (hc : HasOnlyDichromaticTriangles col)
    (G : NaturallyOrderedSubgraph col) {u : V} (hu : u ∉ Set.range G.v)
    (hlast : col.get u (G.v (Fin.last n)) (G.ne_of_notMem hu _) = ⟨0, by omega⟩) :
    ∀ i : Fin (n + 1), i.val < n →
      col.get u (G.v i) (G.ne_of_notMem hu i) = ⟨n - 1, by omega⟩ := by
  have hne : col.get u (G.v (Fin.last n)) (G.ne_of_notMem hu _) ≠ ⟨n - 1, by omega⟩ := by
    rw [hlast]; exact fin_mk_ne (by omega) (by omega) (by omega)
  rcases (three_cases_n (by omega) hc G hu hne).1 with ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, _, h3⟩
  · exact h1
  · have h2last := h2 (Fin.last n) (Or.inr rfl)
    rw [hlast] at h2last
    exact False.elim (fin_mk_ne (by omega) (by omega) (by omega) h2last)
  · rw [hlast] at h3
    exact False.elim (fin_mk_ne (by omega) (by omega) (by omega) h3)

private lemma contra_one_forces_n_three {V : Type*} {n : ℕ} (hn : 2 < n)
    {col : SimpleGraph.TopEdgeLabeling V (Fin n)} (hc : HasOnlyDichromaticTriangles col)
    (G : NaturallyOrderedSubgraph col) {u : V} (hu : u ∉ Set.range G.v)
    (h : (col.get u (G.v 0) (G.ne_of_notMem hu 0) = ⟨0, by omega⟩ ∧
        col.get u (G.v ⟨1, by omega⟩) (G.ne_of_notMem hu _) = ⟨n - 1, by omega⟩) ∨
      (col.get u (G.v 0) (G.ne_of_notMem hu 0) = ⟨n - 1, by omega⟩ ∧
        col.get u (G.v ⟨1, by omega⟩) (G.ne_of_notMem hu _) = ⟨0, by omega⟩)) : False := by
  have hbound := one_forces_n_three (by omega) hc G hu
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] at hbound <;> dsimp only at hbound
  · rw [abs_of_neg (by omega)] at hbound; omega
  · rw [abs_of_nonneg (by omega)] at hbound; omega

private lemma range_eq_zero_one_of_get_zero {V : Type*} {n : ℕ} (hn : 2 < n)
    {col : SimpleGraph.TopEdgeLabeling V (Fin n)} (G : NaturallyOrderedSubgraph col)
    {i k : Fin (n + 1)} (hik : i ≠ k)
    (hcol : col.get (G.v i) (G.v k) (G.ne hik) = ⟨0, by omega⟩) :
    (i.val = 0 ∧ k.val = 1) ∨ (i.val = 1 ∧ k.val = 0) := by
  rcases lt_or_gt_of_ne hik with hlt | hgt
  · have hlt_v : i.val < k.val := hlt
    rw [G.get_of_lt hlt] at hcol
    have hval := Fin.mk.inj hcol
    left; omega
  · have hgt_v : k.val < i.val := hgt
    rw [G.get_of_gt hgt] at hcol
    have hval := Fin.mk.inj hcol
    right; omega

end Helpers

section ForbiddenConfigurations

/-- Lemma `one-out-1-1`: for `n > 2`, a `[1, 1, n]` triangle `(a, b, c)` with `a, b ∈ G` and
`c ∉ G` is inconsistent with having only dichromatic triangles. -/
theorem one_out_1_1 {V : Type*} {n : ℕ} (hn : 2 < n)
    {col : SimpleGraph.TopEdgeLabeling V (Fin n)} (hc : HasOnlyDichromaticTriangles col)
    (G : NaturallyOrderedSubgraph col) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h_ab : col.get a b hab = ⟨n - 1, by omega⟩) (h_ac : col.get a c hac = ⟨0, by omega⟩)
    (h_bc : col.get b c hbc = ⟨0, by omega⟩)
    (ha : a ∈ Set.range G.v) (hb : b ∈ Set.range G.v) (hc_out : c ∉ Set.range G.v) : False := by
  obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb
  have hij : i ≠ j := fun h ↦ hab (congrArg G.v h)
  have hsub : ∀ {p q : Fin (n + 1)} (hpq : p < q) (hp : G.v p ≠ c) (hq : G.v q ≠ c),
      col.get (G.v p) (G.v q) (G.ne hpq.ne) = ⟨n - 1, by omega⟩ →
      col.get (G.v p) c hp = ⟨0, by omega⟩ → col.get (G.v q) c hq = ⟨0, by omega⟩ →
      False := by
    intro p q hpq hp hq hpq_c hpc hqc
    have hpq_v : p.val < q.val := hpq
    rw [G.get_of_lt hpq] at hpq_c
    have hq_val : q.val = n := by have := Fin.mk.inj hpq_c; have := q.isLt; omega
    have hq_eq : q = Fin.last n := Fin.ext hq_val
    have hp_lt : p.val < n := by omega
    subst hq_eq
    have hlast : col.get c (G.v (Fin.last n)) (G.ne_of_notMem hc_out _) = ⟨0, by omega⟩ := by
      rw [get_symm]; exact hqc
    have hp_col := all_lt_last_eq_of_last_eq_zero hn hc G hc_out hlast p hp_lt
    rw [get_symm, hpc] at hp_col
    exact fin_mk_ne (by omega) (by omega) (by omega) hp_col
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hsub hlt hac hbc h_ab h_ac h_bc
  · exact hsub hgt hbc hac (by rw [get_symm]; exact h_ab) h_bc h_ac

private lemma all_out_aux {V : Type*} {n : ℕ} (hn : 2 < n)
    {col : SimpleGraph.TopEdgeLabeling V (Fin n)} (hc : HasOnlyDichromaticTriangles col)
    (G : NaturallyOrderedSubgraph col) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h_ab : col.get a b hab = ⟨n - 1, by omega⟩) (h_ac : col.get a c hac = ⟨0, by omega⟩)
    (h_bc : col.get b c hbc = ⟨0, by omega⟩)
    (ha : a ∉ Set.range G.v) (hb : b ∉ Set.range G.v) (hc_out : c ∉ Set.range G.v)
    (han : col.get a (G.v (Fin.last n)) (G.ne_of_notMem ha _) ≠ ⟨n - 1, by omega⟩) : False := by
  have hca : col.get c a hac.symm = ⟨0, by omega⟩ := by rw [get_symm]; exact h_ac
  have hcb : col.get c b hbc.symm = ⟨0, by omega⟩ := by rw [get_symm]; exact h_bc
  have hba : col.get b a hab.symm = ⟨n - 1, by omega⟩ := by rw [get_symm]; exact h_ab
  have hn13 : col.get a (G.v 0) (G.ne_of_notMem ha 0) = ⟨n - 1, by omega⟩ →
      col.get a (G.v ⟨1, by omega⟩) (G.ne_of_notMem ha _) = ⟨n - 1, by omega⟩ → False := by
    intro ha0 ha1
    have hsplit : ∀ {i : Fin (n + 1)},
        col.get a (G.v i) (G.ne_of_notMem ha i) = ⟨n - 1, by omega⟩ →
        (col.get b (G.v i) (G.ne_of_notMem hb i) = ⟨0, by omega⟩ ∧
          col.get c (G.v i) (G.ne_of_notMem hc_out i) = ⟨n - 1, by omega⟩) ∨
        (col.get b (G.v i) (G.ne_of_notMem hb i) ≠ ⟨0, by omega⟩ ∧
          col.get c (G.v i) (G.ne_of_notMem hc_out i) = ⟨0, by omega⟩) := by
      intro i hai
      have hbi_ne : col.get b (G.v i) (G.ne_of_notMem hb i) ≠ ⟨n - 1, by omega⟩ := by
        intro heq
        exact hc.ne_of_eq hab.symm (G.ne_of_notMem hb i) (G.ne_of_notMem ha i)
          (heq.trans hai.symm) (hba.trans heq.symm)
      by_cases hbi0 : col.get b (G.v i) (G.ne_of_notMem hb i) = ⟨0, by omega⟩
      · refine Or.inl ⟨hbi0, ?_⟩
        have hmem := hc.mem_pair_of_ne (G.ne_of_notMem hc_out i) hac.symm
          (G.ne_of_notMem ha i).symm
          (by rw [hca, get_symm col (G.ne_of_notMem ha i).symm, hai]
              exact fin_mk_ne (by omega) (by omega) (by omega))
        rw [hca, get_symm col (G.ne_of_notMem ha i).symm, hai] at hmem
        have hne0 := hc.ne_of_eq (G.ne_of_notMem hc_out i) hbc.symm
          (G.ne_of_notMem hb i).symm (by rw [hcb, get_symm, hbi0])
        exact hmem.resolve_left (by rw [hcb] at hne0; exact hne0)
      · refine Or.inr ⟨hbi0, ?_⟩
        exact hc.eq_of_inter (G.ne_of_notMem hc_out i) hac.symm (G.ne_of_notMem ha i).symm
          hbc.symm (G.ne_of_notMem hb i).symm hbi_ne.symm
          (fin_mk_ne (by omega) (by omega) (by omega)) (Ne.symm hbi0) hca
          (by rw [get_symm]; exact hai) hcb (by rw [get_symm])
    let v1 : Fin (n + 1) := ⟨1, by omega⟩
    have hv01 : col.get (G.v 0) (G.v v1) (G.ne (by simp [v1, Fin.ext_iff])) = ⟨0, by omega⟩ := by
      rw [G.get_of_lt (by simp [v1, Fin.lt_def])]; rfl
    rcases hsplit ha0 with ⟨hb0, hc0⟩ | ⟨_, hc0⟩ <;>
      rcases hsplit ha1 with ⟨hb1, hc1⟩ | ⟨_, hc1⟩
    · exact monochromatic_contra hc (G.ne_of_notMem hb 0) (G.ne_of_notMem hb v1)
        (G.ne (by simp [v1, Fin.ext_iff])) hb0 hb1 hv01
    · exact contra_one_forces_n_three hn hc G hc_out (Or.inr ⟨hc0, hc1⟩)
    · exact contra_one_forces_n_three hn hc G hc_out (Or.inl ⟨hc0, hc1⟩)
    · exact monochromatic_contra hc (G.ne_of_notMem hc_out 0) (G.ne_of_notMem hc_out v1)
        (G.ne (by simp [v1, Fin.ext_iff])) hc0 hc1 hv01
  rcases (three_cases_n (by omega) hc G ha han).1 with ⟨hN1, _⟩ | ⟨_, hN2_all, hN2_top⟩ |
    ⟨_, hN3_all, _, _⟩
  · exact hn13 (hN1 0 (by dsimp; omega)) (hN1 ⟨1, by omega⟩ (by dsimp; omega))
  · let vtop : Fin (n + 1) := ⟨n - 1, by omega⟩
    let vlast : Fin (n + 1) := Fin.last n
    let vn2 : Fin (n + 1) := ⟨n - 2, by omega⟩
    have havtop : col.get a (G.v vtop) (G.ne_of_notMem ha vtop) = ⟨n - 1, by omega⟩ := hN2_top
    have havlast : col.get a (G.v vlast) (G.ne_of_notMem ha vlast) = ⟨n - 2, by omega⟩ :=
      hN2_all vlast (Or.inr rfl)
    have havn2 : col.get a (G.v vn2) (G.ne_of_notMem ha vn2) = ⟨n - 2, by omega⟩ :=
      hN2_all vn2 (Or.inl (by dsimp [vn2]; omega))
    have hbvtop_ne : col.get b (G.v vtop) (G.ne_of_notMem hb vtop) ≠ ⟨n - 1, by omega⟩ := by
      intro heq
      exact hc.ne_of_eq hab.symm (G.ne_of_notMem hb vtop) (G.ne_of_notMem ha vtop)
        (heq.trans havtop.symm) (hba.trans heq.symm)
    have hk_lt : (col.get b (G.v vtop) (G.ne_of_notMem hb vtop)).val < n :=
      (col.get b (G.v vtop) (G.ne_of_notMem hb vtop)).isLt
    have hk_ne : (col.get b (G.v vtop) (G.ne_of_notMem hb vtop)).val ≠ n - 1 :=
      fun h ↦ hbvtop_ne (Fin.ext h)
    have h0n2 : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ :=
      fin_mk_ne (by omega) (by omega) (by omega)
    have h0n1 : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ :=
      fin_mk_ne (by omega) (by omega) (by omega)
    have hn2n1 : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ :=
      fin_mk_ne (by omega) (by omega) (by omega)
    have hvtop_lt : vtop < vlast := Fin.lt_def.mpr (by dsimp [vtop, vlast]; omega)
    by_cases hk : (col.get b (G.v vtop) (G.ne_of_notMem hb vtop)).val + 1 < n - 1
    · have hbvlast : col.get b (G.v vlast) (G.ne_of_notMem hb vlast) = ⟨n - 1, by omega⟩ :=
        one_forces_n_one hc G hb (i := vtop) (j := vlast) (by change _ + 1 < n - 1; exact hk)
          hvtop_lt
      have hcvlast : col.get c (G.v vlast) (G.ne_of_notMem hc_out vlast) = ⟨0, by omega⟩ :=
        hc.eq_of_inter (G.ne_of_notMem hc_out vlast) hac.symm (G.ne_of_notMem ha vlast).symm
          hbc.symm (G.ne_of_notMem hb vlast).symm hn2n1 h0n2 h0n1
          hca (by rw [get_symm]; exact havlast) hcb (by rw [get_symm]; exact hbvlast)
      have hcvn2 : col.get c (G.v vn2) (G.ne_of_notMem hc_out vn2) = ⟨n - 1, by omega⟩ :=
        all_lt_last_eq_of_last_eq_zero hn hc G hc_out hcvlast vn2 (by change n - 2 < n; omega)
      exact trichromatic_contra hc hac (G.ne_of_notMem ha vn2) (G.ne_of_notMem hc_out vn2)
        h0n2 h0n1 hn2n1 h_ac havn2 hcvn2
    · have hbvtop_eq : col.get b (G.v vtop) (G.ne_of_notMem hb vtop) = ⟨n - 2, by omega⟩ :=
        Fin.ext (by change _ = n - 2; omega)
      have hcvtop : col.get c (G.v vtop) (G.ne_of_notMem hc_out vtop) = ⟨0, by omega⟩ :=
        hc.eq_of_inter (G.ne_of_notMem hc_out vtop) hac.symm (G.ne_of_notMem ha vtop).symm
          hbc.symm (G.ne_of_notMem hb vtop).symm hn2n1.symm h0n1 h0n2
          hca (by rw [get_symm]; exact havtop) hcb (by rw [get_symm]; exact hbvtop_eq)
      have hcvlast : col.get c (G.v vlast) (G.ne_of_notMem hc_out vlast) = ⟨n - 1, by omega⟩ :=
        one_forces_n_one hc G hc_out (i := vtop) (j := vlast)
          (by rw [hcvtop]; change 0 + 1 < n - 1; omega) hvtop_lt
      exact trichromatic_contra hc hac (G.ne_of_notMem ha vlast) (G.ne_of_notMem hc_out vlast)
        h0n2 h0n1 hn2n1 h_ac havlast hcvlast
  · exact hn13 (hN3_all 0 (by dsimp; omega)) (hN3_all ⟨1, by omega⟩ (by dsimp; omega))

/-- Lemma `all-out`: for `n > 2`, a `[1, 1, n]` triangle `(a, b, c)` with `a, b, c ∉ G` is
inconsistent with having only dichromatic triangles. -/
theorem all_out {V : Type*} {n : ℕ} (hn : 2 < n)
    {col : SimpleGraph.TopEdgeLabeling V (Fin n)} (hc : HasOnlyDichromaticTriangles col)
    (G : NaturallyOrderedSubgraph col) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h_ab : col.get a b hab = ⟨n - 1, by omega⟩) (h_ac : col.get a c hac = ⟨0, by omega⟩)
    (h_bc : col.get b c hbc = ⟨0, by omega⟩)
    (ha : a ∉ Set.range G.v) (hb : b ∉ Set.range G.v) (hc_out : c ∉ Set.range G.v) : False := by
  by_cases han : col.get a (G.v (Fin.last n)) (G.ne_of_notMem ha _) = ⟨n - 1, by omega⟩
  · have hbn : col.get b (G.v (Fin.last n)) (G.ne_of_notMem hb _) ≠ ⟨n - 1, by omega⟩ := by
      intro hbn'
      exact hc.ne_of_eq hab (G.ne_of_notMem ha _) (G.ne_of_notMem hb _)
        (han.trans hbn'.symm) (h_ab.trans han.symm)
    exact all_out_aux hn hc G hab.symm hbc hac (by rw [get_symm]; exact h_ab) h_bc h_ac
      hb ha hc_out hbn
  · exact all_out_aux hn hc G hab hac hbc h_ab h_ac h_bc ha hb hc_out han

private lemma two_out_n_aux {V : Type*} {n : ℕ} (hn : 2 < n)
    {col : SimpleGraph.TopEdgeLabeling V (Fin n)} (hc : HasOnlyDichromaticTriangles col)
    (G : NaturallyOrderedSubgraph col) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h_ab : col.get a b hab = ⟨n - 1, by omega⟩) (h_ac : col.get a c hac = ⟨0, by omega⟩)
    (h_bc : col.get b c hbc = ⟨0, by omega⟩)
    (ha : a ∉ Set.range G.v) (hb : b ∉ Set.range G.v) (hc_in : c ∈ Set.range G.v)
    (han : col.get a (G.v (Fin.last n)) (G.ne_of_notMem ha _) ≠ ⟨n - 1, by omega⟩) : False := by
  obtain ⟨j, rfl⟩ := hc_in
  have h0n1 : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ :=
    fin_mk_ne (by omega) (by omega) (by omega)
  have h0n2 : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ :=
    fin_mk_ne (by omega) (by omega) (by omega)
  rcases (three_cases_n (by omega) hc G ha han).1 with ⟨hN1, _⟩ | ⟨_, hN2_all, hN2_top⟩ |
    ⟨_, hN3_all, hN3_pen, hN3_last⟩
  · have hj_last : j = Fin.last n := by
      by_contra hne
      have hj_lt : j.val < n :=
        lt_of_le_of_ne (Fin.is_le j) (fun h ↦ hne (Fin.ext (h.trans (Fin.val_last n).symm)))
      have h1 := hN1 j hj_lt
      rw [h_ac] at h1
      exact h0n1 h1
    subst hj_last
    have hbn1 : col.get b (G.v ⟨n - 1, by omega⟩) (G.ne_of_notMem hb _) = ⟨n - 1, by omega⟩ :=
      all_lt_last_eq_of_last_eq_zero hn hc G hb h_bc ⟨n - 1, by omega⟩ (by dsimp; omega)
    have han1 : col.get a (G.v ⟨n - 1, by omega⟩) (G.ne_of_notMem ha _) = ⟨n - 1, by omega⟩ :=
      hN1 ⟨n - 1, by omega⟩ (by dsimp; omega)
    exact monochromatic_contra hc hab (G.ne_of_notMem ha _) (G.ne_of_notMem hb _) h_ab han1 hbn1
  · by_cases hj : j.val + 2 ≤ n ∨ j = Fin.last n
    · exact h0n2 (h_ac.symm.trans (hN2_all j hj))
    · have hj_le : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
      have hj_val : j.val ≠ n := fun h ↦ hj (Or.inr (Fin.ext (h.trans (Fin.val_last n).symm)))
      have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hN2_top' : col.get a (G.v j) hac = ⟨n - 1, by omega⟩ := by
        simpa [hj_eq] using hN2_top
      exact h0n1 (h_ac.symm.trans hN2_top')
  · by_cases hj1 : j.val + 2 ≤ n
    · exact h0n1 (h_ac.symm.trans (hN3_all j hj1))
    · by_cases hj2 : j = Fin.last n
      · have hN3_last' : col.get a (G.v j) hac = ⟨n - 2, by omega⟩ := by
          simpa [hj2] using hN3_last
        exact h0n2 (h_ac.symm.trans hN3_last')
      · have hj_le : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
        have hj_val : j.val ≠ n := fun h ↦ hj2 (Fin.ext (h.trans (Fin.val_last n).symm))
        have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hN3_pen' : col.get a (G.v j) hac = ⟨n - 2, by omega⟩ := by
          simpa [hj_eq] using hN3_pen
        exact h0n2 (h_ac.symm.trans hN3_pen')

/-- Lemma `two-out-n`: for `n > 2`, a `[1, 1, n]` triangle `(a, b, c)` with `a, b ∉ G` and
`c ∈ G` is inconsistent with having only dichromatic triangles. -/
theorem two_out_n {V : Type*} {n : ℕ} (hn : 2 < n)
    {col : SimpleGraph.TopEdgeLabeling V (Fin n)} (hc : HasOnlyDichromaticTriangles col)
    (G : NaturallyOrderedSubgraph col) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h_ab : col.get a b hab = ⟨n - 1, by omega⟩) (h_ac : col.get a c hac = ⟨0, by omega⟩)
    (h_bc : col.get b c hbc = ⟨0, by omega⟩)
    (ha : a ∉ Set.range G.v) (hb : b ∉ Set.range G.v) (hc_in : c ∈ Set.range G.v) : False := by
  by_cases han : col.get a (G.v (Fin.last n)) (G.ne_of_notMem ha _) = ⟨n - 1, by omega⟩
  · have hbn : col.get b (G.v (Fin.last n)) (G.ne_of_notMem hb _) ≠ ⟨n - 1, by omega⟩ := by
      intro hbn'
      exact hc.ne_of_eq hab (G.ne_of_notMem ha _) (G.ne_of_notMem hb _)
        (han.trans hbn'.symm) (h_ab.trans han.symm)
    exact two_out_n_aux hn hc G hab.symm hbc hac (by rw [get_symm]; exact h_ab) h_bc h_ac
      hb ha hc_in hbn
  · exact two_out_n_aux hn hc G hab hac hbc h_ab h_ac h_bc ha hb hc_in han

private lemma two_out_1_of_ne_last {V : Type*} {n : ℕ} (hn : 2 < n)
    {col : SimpleGraph.TopEdgeLabeling V (Fin n)} (hc : HasOnlyDichromaticTriangles col)
    (G : NaturallyOrderedSubgraph col) {j : Fin (n + 1)} (hj : j.val < n) {b c : V}
    (hjb : G.v j ≠ b) (hjc : G.v j ≠ c) (hbc : b ≠ c)
    (h_ab : col.get (G.v j) b hjb = ⟨n - 1, by omega⟩)
    (h_ac : col.get (G.v j) c hjc = ⟨0, by omega⟩)
    (h_bc : col.get b c hbc = ⟨0, by omega⟩)
    (hb : b ∉ Set.range G.v) (hc_out : c ∉ Set.range G.v) : False := by
  have hj_lt : j < Fin.last n := Fin.lt_def.mpr (by rw [Fin.val_last]; exact hj)
  have hj_last : col.get (G.v j) (G.v (Fin.last n)) (G.ne hj_lt.ne) = ⟨n - 1, by omega⟩ := by
    rw [G.get_of_lt hj_lt]; rfl
  have hmem := hc.mem_pair_of_ne (G.ne_of_notMem hc_out (Fin.last n)) hjc.symm
    (G.ne (LT.lt.ne hj_lt).symm) (by
      rw [get_symm col hjc.symm, h_ac, get_symm col (G.ne (LT.lt.ne hj_lt).symm), hj_last]
      exact fin_mk_ne (by omega) (by omega) (by omega))
  rw [get_symm col hjc.symm, h_ac, get_symm col (G.ne (LT.lt.ne hj_lt).symm), hj_last] at hmem
  rcases hmem with hcn0 | hcn_top
  · exact one_out_1_1 hn hc G (G.ne hj_lt.ne) hjc (G.ne_of_notMem hc_out (Fin.last n)).symm
      hj_last h_ac (by rw [get_symm]; exact hcn0) ⟨j, rfl⟩ ⟨Fin.last n, rfl⟩ hc_out
  · have hbn_ne : col.get b (G.v (Fin.last n)) (G.ne_of_notMem hb _) ≠ ⟨n - 1, by omega⟩ := by
      have hneq := hc.ne_of_eq (G.ne_of_notMem hb (Fin.last n)) hjb.symm
        (G.ne hj_lt.ne.symm)
        (by rw [get_symm col hjb.symm, h_ab, get_symm col (G.ne hj_lt.ne.symm), hj_last])
      rwa [get_symm col hjb.symm, h_ab] at hneq
    have hbn_mem := hc.mem_pair_of_ne (G.ne_of_notMem hb (Fin.last n)) hbc
      (G.ne_of_notMem hc_out (Fin.last n)).symm (by
        rw [h_bc, get_symm col (G.ne_of_notMem hc_out (Fin.last n)).symm, hcn_top]
        exact fin_mk_ne (by omega) (by omega) (by omega))
    rw [h_bc, get_symm col (G.ne_of_notMem hc_out (Fin.last n)).symm, hcn_top] at hbn_mem
    have hbn0 : col.get b (G.v (Fin.last n)) (G.ne_of_notMem hb _) = ⟨0, by omega⟩ :=
      hbn_mem.resolve_right hbn_ne
    have hball := all_lt_last_eq_of_last_eq_zero hn hc G hb hbn0
    let v1 : Fin (n + 1) := ⟨1, by omega⟩
    have h01 : col.get (G.v 0) (G.v v1) (G.ne (by simp [v1, Fin.ext_iff])) = ⟨0, by omega⟩ := by
      rw [G.get_of_lt (by simp [v1, Fin.lt_def])]; rfl
    by_cases hj0 : j = 0
    · subst hj0
      have hb1 : col.get (G.v v1) b (G.ne_of_notMem hb v1).symm = ⟨n - 1, by omega⟩ := by
        rw [get_symm]; exact hball v1 (by dsimp [v1]; omega)
      have hcmem := hc.mem_pair_of_ne (G.ne_of_notMem hc_out v1) hbc.symm
        (G.ne_of_notMem hb v1).symm
        (by rw [get_symm col hbc.symm, h_bc, hb1]; exact fin_mk_ne (by omega) (by omega) (by omega))
      rw [get_symm col hbc.symm, h_bc, hb1] at hcmem
      have hc1_ne : col.get c (G.v v1) (G.ne_of_notMem hc_out v1) ≠ ⟨0, by omega⟩ := by
        have hv10 : v1 ≠ 0 := by simp [v1, Fin.ext_iff]
        have hneq := hc.ne_of_eq (G.ne_of_notMem hc_out v1) hjc.symm (G.ne hv10)
          (by rw [get_symm col hjc.symm, h_ac, get_symm col (G.ne hv10), h01])
        rwa [get_symm col hjc.symm, h_ac] at hneq
      have hc1 : col.get c (G.v v1) (G.ne_of_notMem hc_out v1) = ⟨n - 1, by omega⟩ :=
        hcmem.resolve_left hc1_ne
      exact contra_one_forces_n_three hn hc G hc_out
        (Or.inl ⟨by rw [get_symm]; exact h_ac, hc1⟩)
    · by_cases hj1 : j = v1
      · have h_ac' : col.get (G.v v1) c (G.ne_of_notMem hc_out v1).symm = ⟨0, by omega⟩ := by
          simpa [hj1] using h_ac
        have hb0 : col.get (G.v 0) b (G.ne_of_notMem hb 0).symm = ⟨n - 1, by omega⟩ := by
          rw [get_symm]; exact hball 0 (by dsimp; omega)
        have hcmem := hc.mem_pair_of_ne (G.ne_of_notMem hc_out 0) hbc.symm
          (G.ne_of_notMem hb 0).symm (by
            rw [get_symm col hbc.symm, h_bc, hb0]
            exact fin_mk_ne (by omega) (by omega) (by omega))
        rw [get_symm col hbc.symm, h_bc, hb0] at hcmem
        have hc0_ne : col.get c (G.v 0) (G.ne_of_notMem hc_out 0) ≠ ⟨0, by omega⟩ := by
          have hneq := hc.ne_of_eq (G.ne_of_notMem hc_out 0) (G.ne_of_notMem hc_out v1)
            (G.ne (by simp [v1, Fin.ext_iff]))
            (by rw [get_symm col (G.ne_of_notMem hc_out v1), h_ac', h01])
          rwa [get_symm col (G.ne_of_notMem hc_out v1), h_ac'] at hneq
        have hc0 : col.get c (G.v 0) (G.ne_of_notMem hc_out 0) = ⟨n - 1, by omega⟩ :=
          hcmem.resolve_left hc0_ne
        exact contra_one_forces_n_three hn hc G hc_out
          (Or.inr ⟨hc0, by rw [get_symm]; exact h_ac'⟩)
      · have hj2 : 2 ≤ j.val := by
          have h1 : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
          have h2 : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
          omega
        have hc_of_lt2 : ∀ (k : Fin (n + 1)) (hk : k.val < 2),
            col.get c (G.v k) (G.ne_of_notMem hc_out k) = ⟨0, by omega⟩ := by
          intro k hk
          have hkj : k < j := Fin.lt_def.mpr (by omega)
          have hjk_col : col.get (G.v j) (G.v k) (G.ne hkj.ne') = ⟨j.val - 1, by omega⟩ :=
            G.get_of_gt hkj
          have hbk : col.get b (G.v k) (G.ne_of_notMem hb k) = ⟨n - 1, by omega⟩ :=
            hball k (by omega)
          exact hc.eq_of_inter (G.ne_of_notMem hc_out k) hjc.symm (G.ne hkj.ne)
            hbc.symm (G.ne_of_notMem hb k).symm
            (fin_mk_ne (a := j.val - 1) (b := n - 1) (by omega) (by omega) (by omega))
            (fin_mk_ne (a := 0) (b := j.val - 1) (by omega) (by omega) (by omega))
            (fin_mk_ne (a := 0) (b := n - 1) (by omega) (by omega) (by omega))
            (by rw [get_symm]; exact h_ac) (by rw [get_symm]; exact hjk_col)
            (by rw [get_symm]; exact h_bc) (by rw [get_symm]; exact hbk)
        exact monochromatic_contra hc (G.ne_of_notMem hc_out 0) (G.ne_of_notMem hc_out v1)
          (G.ne (by simp [v1, Fin.ext_iff])) (hc_of_lt2 0 (by dsimp; omega))
          (hc_of_lt2 v1 (by dsimp [v1]; omega)) h01

/-- Lemma `two-out-1`: for `n > 2`, a `[1, 1, n]` triangle `(a, b, c)` with `a ∈ G` and
`b, c ∉ G` is inconsistent with having only dichromatic triangles. -/
theorem two_out_1 {V : Type*} {n : ℕ} (hn : 2 < n)
    {col : SimpleGraph.TopEdgeLabeling V (Fin n)} (hc : HasOnlyDichromaticTriangles col)
    (G : NaturallyOrderedSubgraph col) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h_ab : col.get a b hab = ⟨n - 1, by omega⟩) (h_ac : col.get a c hac = ⟨0, by omega⟩)
    (h_bc : col.get b c hbc = ⟨0, by omega⟩)
    (ha : a ∈ Set.range G.v) (hb : b ∉ Set.range G.v) (hc_out : c ∉ Set.range G.v) : False := by
  obtain ⟨j, rfl⟩ := ha
  by_cases hj : j.val < n
  · exact two_out_1_of_ne_last hn hc G hj hab hac hbc h_ab h_ac h_bc hb hc_out
  · have hj_le := Fin.is_le j
    have hj_last : j = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
    subst hj_last
    have hcn0 : col.get c (G.v (Fin.last n)) (G.ne_of_notMem hc_out _) = ⟨0, by omega⟩ := by
      rw [get_symm]; exact h_ac
    have hcall := all_lt_last_eq_of_last_eq_zero hn hc G hc_out hcn0
    let vn1 : Fin (n + 1) := ⟨n - 1, by omega⟩
    have hcn1 : col.get c (G.v vn1) (G.ne_of_notMem hc_out vn1) = ⟨n - 1, by omega⟩ :=
      hcall vn1 (by dsimp [vn1]; omega)
    have hvn1_lt : vn1 < Fin.last n := Fin.lt_def.mpr (by dsimp [vn1]; simp; omega)
    have hvn1_last : col.get (G.v vn1) (G.v (Fin.last n)) (G.ne hvn1_lt.ne) =
        ⟨n - 1, by omega⟩ := by
      rw [G.get_of_lt hvn1_lt]; rfl
    have hbn1_ne : col.get b (G.v vn1) (G.ne_of_notMem hb vn1) ≠ ⟨n - 1, by omega⟩ := by
      have hneq := hc.ne_of_eq (G.ne_of_notMem hb vn1) hab.symm (G.ne hvn1_lt.ne)
        (by rw [get_symm col hab.symm, h_ab, hvn1_last])
      rwa [get_symm col hab.symm, h_ab] at hneq
    have hbn1_mem := hc.mem_pair_of_ne (G.ne_of_notMem hb vn1) hbc (G.ne_of_notMem hc_out vn1).symm
      (by rw [h_bc, get_symm col (G.ne_of_notMem hc_out vn1).symm, hcn1]
          exact fin_mk_ne (by omega) (by omega) (by omega))
    rw [h_bc, get_symm col (G.ne_of_notMem hc_out vn1).symm, hcn1] at hbn1_mem
    have hbn1 : col.get b (G.v vn1) (G.ne_of_notMem hb vn1) = ⟨0, by omega⟩ :=
      hbn1_mem.resolve_right hbn1_ne
    exact two_out_1_of_ne_last hn hc G (j := vn1) (by dsimp [vn1]; omega)
      (G.ne_of_notMem hc_out vn1).symm (G.ne_of_notMem hb vn1).symm hbc.symm
      (by rw [get_symm]; exact hcn1) (by rw [get_symm]; exact hbn1)
      (by rw [get_symm]; exact h_bc) hc_out hb

/-- Lemma `one-out-1-n`: for `n > 2`, a `[1, 1, n]` triangle `(a, b, c)` with `a, c ∈ G` and
`b ∉ G` is inconsistent with having only dichromatic triangles. -/
theorem one_out_1_n {V : Type*} {n : ℕ} (hn : 2 < n)
    {col : SimpleGraph.TopEdgeLabeling V (Fin n)} (hc : HasOnlyDichromaticTriangles col)
    (G : NaturallyOrderedSubgraph col) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h_ab : col.get a b hab = ⟨n - 1, by omega⟩) (h_ac : col.get a c hac = ⟨0, by omega⟩)
    (h_bc : col.get b c hbc = ⟨0, by omega⟩)
    (ha : a ∈ Set.range G.v) (hb : b ∉ Set.range G.v) (hc_in : c ∈ Set.range G.v) : False := by
  obtain ⟨i, rfl⟩ := ha; obtain ⟨k, rfl⟩ := hc_in
  have hik : i ≠ k := fun h ↦ hac (congrArg G.v h)
  rcases range_eq_zero_one_of_get_zero hn G hik h_ac with ⟨hi0, hk1⟩ | ⟨hi1, hk0⟩
  · have hgi : G.v i = G.v 0 := congrArg G.v (Fin.ext hi0)
    have hgk : G.v k = G.v ⟨1, by omega⟩ := congrArg G.v (Fin.ext hk1)
    have hb0 : col.get b (G.v 0) (G.ne_of_notMem hb 0) = ⟨n - 1, by omega⟩ := by
      have h1 : col.get b (G.v i) hab.symm = ⟨n - 1, by omega⟩ := by rw [get_symm]; exact h_ab
      simpa [hgi] using h1
    have hb1 : col.get b (G.v ⟨1, by omega⟩) (G.ne_of_notMem hb _) = ⟨0, by omega⟩ := by
      simpa [hgk] using h_bc
    exact contra_one_forces_n_three hn hc G hb (Or.inr ⟨hb0, hb1⟩)
  · have hgi : G.v i = G.v ⟨1, by omega⟩ := congrArg G.v (Fin.ext hi1)
    have hgk : G.v k = G.v 0 := congrArg G.v (Fin.ext hk0)
    have hb0 : col.get b (G.v 0) (G.ne_of_notMem hb 0) = ⟨0, by omega⟩ := by
      simpa [hgk] using h_bc
    have hb1 : col.get b (G.v ⟨1, by omega⟩) (G.ne_of_notMem hb _) = ⟨n - 1, by omega⟩ := by
      have h1 : col.get b (G.v i) hab.symm = ⟨n - 1, by omega⟩ := by rw [get_symm]; exact h_ab
      simpa [hgi] using h1
    exact contra_one_forces_n_three hn hc G hb (Or.inl ⟨hb0, hb1⟩)

end ForbiddenConfigurations

section MainTheorem

/-- For any `n > 2`, no complete-graph edge coloring `col : TopEdgeLabeling V (Fin n)` is a
qualitative `{2}`-coloring. -/
theorem not_isQualColoring_dichromatic {V : Type*} {n : ℕ} (hn : 2 < n)
    (col : SimpleGraph.TopEdgeLabeling V (Fin n)) : ¬ IsQualColoring ({2} : Set ℕ) col := by
  intro hqual
  obtain ⟨v₀⟩ := ((isSurjectiveColoring_iff col).mp ((isQualColoring_iff col).mp hqual).1).1
  obtain ⟨V', _, col', _, _, hqual', hsat'⟩ :=
    exists_saturated_qualColoring (by simp : (2 : ℕ) ∈ ({2} : Set ℕ)) col hqual v₀
  obtain ⟨σ, ⟨G⟩⟩ :=
    exists_naturallyOrderedSubgraph col' hqual'.hasOnlyDichromaticTriangles hsat'
  let col'' := col'.compRight σ
  have hqual'' : IsQualColoring ({2} : Set ℕ) col'' := isQualColoring_compRight hqual' σ
  have hc'' : HasOnlyDichromaticTriangles col'' := hqual''.hasOnlyDichromaticTriangles
  let c0 : Fin n := ⟨0, by omega⟩
  let cn : Fin n := ⟨n - 1, by omega⟩
  have hcard : ({cn, c0, c0} : Set (Fin n)).ncard ∈ ({2} : Set ℕ) := by
    rw [Set.mem_singleton_iff, ncard_triple_eq_two]
    exact Or.inr (Or.inr ⟨rfl, fin_mk_ne (by omega) (by omega) (by omega)⟩)
  obtain ⟨a, c, b, hab, hbc, hac, h_ab, h_bc, h_ac⟩ :=
    (((isQualColoring_iff col'').mp hqual'').2 cn c0 c0).mp hcard
  by_cases ha : a ∈ Set.range G.v <;> by_cases hb : b ∈ Set.range G.v <;>
    by_cases hc_in : c ∈ Set.range G.v
  · obtain ⟨i, rfl⟩ := ha; obtain ⟨j, rfl⟩ := hb; obtain ⟨k, rfl⟩ := hc_in
    have hik : i ≠ k := fun h ↦ hac (congrArg G.v h)
    have hjk : j ≠ k := fun h ↦ hbc (congrArg G.v h)
    have hij : i ≠ j := fun h ↦ hab (congrArg G.v h)
    have h1 := range_eq_zero_one_of_get_zero hn G hik h_ac
    have h2 := range_eq_zero_one_of_get_zero hn G hjk h_bc
    have hi_ne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    have hik_ne : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
    have hjk_ne : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
    omega
  · exact one_out_1_1 hn hc'' G hab hac hbc h_ab h_ac h_bc ha hb hc_in
  · exact one_out_1_n hn hc'' G hab hac hbc h_ab h_ac h_bc ha hb hc_in
  · exact two_out_1 hn hc'' G hab hac hbc h_ab h_ac h_bc ha hb hc_in
  · exact one_out_1_n hn hc'' G hab.symm hbc hac (by rw [get_symm]; exact h_ab) h_bc h_ac
      hb ha hc_in
  · exact two_out_1 hn hc'' G hab.symm hbc hac (by rw [get_symm]; exact h_ab) h_bc h_ac
      hb ha hc_in
  · exact two_out_n hn hc'' G hab hac hbc h_ab h_ac h_bc ha hb hc_in
  · exact all_out hn hc'' G hab hac hbc h_ab h_ac h_bc ha hb hc_in

/-- Section 6 Main Theorem: `ChromaticAlg (Fin n) {2}` (`E_{n+1}^{\{2\}}`) is not qualitatively
representable for any `n > 2`. -/
theorem not_isQualitativelyRepresentable_dichromatic {n : ℕ} (hn : 2 < n) :
    ¬ RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin n) {2}) := by
  rw [isQualitativelyRepresentable_iff_coloring]
  rintro ⟨V, col, hcol⟩
  exact not_isQualColoring_dichromatic hn col hcol

end MainTheorem

section SharpSmallCases

private lemma isStrongColoring_constant_finTwo :
    IsStrongColoring ({2} : Set ℕ) (constantColoring (Fin 2) (0 : Fin 1)) := by
  rw [isStrongColoring_iff, isSurjectiveColoring_iff]
  refine ⟨⟨⟨0⟩, fun a ↦ ⟨0, 1, by decide, ?_⟩⟩, fun x y z hxz hzy hxy ↦ ?_,
    fun a b d hmem ↦ ?_⟩
  · simp [Fin.eq_zero a]
  · have h1 := Fin.val_ne_of_ne hxz; have h2 := Fin.val_ne_of_ne hzy
    have h3 := Fin.val_ne_of_ne hxy
    have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
    omega
  · rw [Set.mem_singleton_iff,
      (ncard_triple_eq_one a b d).mpr ⟨(Fin.eq_zero a).trans (Fin.eq_zero b).symm,
        (Fin.eq_zero b).trans (Fin.eq_zero d).symm⟩] at hmem
    omega

/-- For `n = 1`, `ChromaticAlg (Fin 1) {2}` (`E_2^{\{2\}}`) is strongly representable via the
monochromatic coloring of `K_2`. -/
theorem isStronglyRepresentable_dichromatic_one :
    RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin 1) {2}) :=
  (isStronglyRepresentable_iff_coloring {2}).mpr
    ⟨Fin 2, constantColoring (Fin 2) (0 : Fin 1), isStrongColoring_constant_finTwo⟩

/-- Pentagon `2`-coloring predicate on `ZMod 5`: `0` on cycle edges (`±1`) and `1` on diagonals. -/
def pentagonEdge (x y : ZMod 5) : Fin 2 :=
  if y - x = 1 ∨ y - x = 4 then 0 else 1

private lemma pentagonEdge_symm (x y : ZMod 5) : pentagonEdge x y = pentagonEdge y x := by
  have hdec : ∀ a b : ZMod 5, pentagonEdge a b = pentagonEdge b a := by decide
  exact hdec x y

private lemma pentagonEdge_sub (x y : ZMod 5) : pentagonEdge 0 (y - x) = pentagonEdge x y := by
  simp [pentagonEdge]

private lemma pentagonEdge_add_left (x a b : ZMod 5) :
    pentagonEdge (x + a) (x + b) = pentagonEdge a b := by
  have hdec : ∀ t u v : ZMod 5, pentagonEdge (t + u) (t + v) = pentagonEdge u v := by decide
  exact hdec x a b

/-- The `5`-vertex pentagon `2`-coloring on `ZMod 5`. -/
def pentagonColoring : SimpleGraph.TopEdgeLabeling (ZMod 5) (Fin 2) :=
  SimpleGraph.EdgeLabeling.mk (fun x y _ ↦ pentagonEdge x y)
    (fun x y _ ↦ pentagonEdge_symm y x)

@[simp] lemma pentagonColoring_get {x y : ZMod 5} (h : x ≠ y) :
    pentagonColoring.get x y h = pentagonEdge x y := by
  unfold pentagonColoring; exact SimpleGraph.EdgeLabeling.get_mk _ _ x y h

private lemma finTwo_ncard_eq_two_iff (a b d : Fin 2) :
    ({a, b, d} : Set (Fin 2)).ncard = 2 ↔ ¬(a = b ∧ b = d) := by
  rw [ncard_triple_eq_two]
  have hdec : ∀ x y z : Fin 2,
      ((x = y ∧ y ≠ z) ∨ (x = z ∧ x ≠ y) ∨ (y = z ∧ x ≠ y)) ↔ ¬(x = y ∧ y = z) := by
    decide
  exact hdec a b d

private lemma isStrongColoring_pentagonColoring :
    IsStrongColoring ({2} : Set ℕ) pentagonColoring := by
  rw [isStrongColoring_iff, isSurjectiveColoring_iff]
  refine ⟨⟨⟨0⟩, fun a ↦ ?_⟩, fun x y z hxz hzy hxy ↦ ?_, fun a b d hmem x y hxy hd ↦ ?_⟩
  · have hdec : ∀ c : Fin 2, ∃ x y : ZMod 5, x ≠ y ∧ pentagonEdge x y = c := by decide
    obtain ⟨x, y, hxy, heq⟩ := hdec a
    exact ⟨x, y, hxy, (pentagonColoring_get hxy).trans heq⟩
  · simp only [Set.mem_singleton_iff, pentagonColoring_get, finTwo_ncard_eq_two_iff]
    have htri : ∀ p q r : ZMod 5, p ≠ r → r ≠ q → p ≠ q →
        ¬(pentagonEdge p r = pentagonEdge r q ∧ pentagonEdge r q = pentagonEdge p q) := by
      decide
    exact htri x y z hxz hzy hxy
  · have hext : ∀ c₁ c₂ c₃ : Fin 2, ¬(c₁ = c₂ ∧ c₂ = c₃) → ∀ w : ZMod 5, 0 ≠ w →
        pentagonEdge 0 w = c₃ →
        ∃ z : ZMod 5, 0 ≠ z ∧ z ≠ w ∧ pentagonEdge 0 z = c₁ ∧ pentagonEdge z w = c₂ := by
      decide
    rw [Set.mem_singleton_iff, finTwo_ncard_eq_two_iff] at hmem
    have hne : (0 : ZMod 5) ≠ y - x := fun h ↦ hxy (sub_eq_zero.mp h.symm).symm
    have hd' : pentagonEdge 0 (y - x) = d := by
      rw [pentagonEdge_sub, ← pentagonColoring_get hxy, hd]
    obtain ⟨z', hz0, hzw, h1, h2⟩ := hext a b d hmem (y - x) hne hd'
    refine ⟨x + z', fun h ↦ hz0 (by rw [← add_sub_cancel_left x z', ← h, sub_self]),
      fun h ↦ hzw (eq_sub_of_add_eq' h), ?_, ?_⟩
    · rw [pentagonColoring_get, ← h1]; simpa using pentagonEdge_add_left x 0 z'
    · rw [pentagonColoring_get, ← h2]
      calc pentagonEdge (x + z') y
        _ = pentagonEdge (x + z') (x + (y - x)) := by simp
        _ = pentagonEdge z' (y - x) := pentagonEdge_add_left x z' (y - x)

/-- For `n = 2`, `ChromaticAlg (Fin 2) {2}` (`E_3^{\{2\}}`) is strongly representable via the
`2`-colored pentagon `K_5`. -/
theorem isStronglyRepresentable_dichromatic_two :
    RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin 2) {2}) :=
  (isStronglyRepresentable_iff_coloring {2}).mpr
    ⟨ZMod 5, pentagonColoring, isStrongColoring_pentagonColoring⟩

/-- Sharp classification of qualitative representability for `ChromaticAlg (Fin n) {2}`
(`E_{n+1}^{\{2\}}`) when `1 ≤ n`: qualitatively (and strongly) representable iff `n ≤ 2`. -/
theorem isQualitativelyRepresentable_dichromatic_iff {n : ℕ} (hn : 1 ≤ n) :
    RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin n) {2}) ↔ n ≤ 2 := by
  constructor
  · intro h
    by_contra hgt
    exact not_isQualitativelyRepresentable_dichromatic (by omega) h
  · intro hn2
    have h12 : n = 1 ∨ n = 2 := by omega
    rcases h12 with rfl | rfl
    · exact isQualitativelyRepresentable_of_isStronglyRepresentable
        isStronglyRepresentable_dichromatic_one
    · exact isQualitativelyRepresentable_of_isStronglyRepresentable
        isStronglyRepresentable_dichromatic_two

end SharpSmallCases

section AssociativityAndStrongRep

universe u

open scoped RelationAlgebra SetRel

private lemma triple_id_left_iff {C : Type u} {S : Set ℕ} {x y : ChromaticAtom C} :
    (ChromaticAtom.id, x, y) ∈ (chromaticAtomStructure C S).triples ↔ x = y := by
  have hP := chromaticAtomStructure_isPeircean C S
  exact ⟨fun h ↦ (hP.id_iff x y).mpr ⟨.id, by simp, h⟩,
    fun h ↦ by subst h; simp [mem_chromaticAtomStructure_triples_iff]⟩

private lemma triple_id_mid_iff {C : Type u} {S : Set ℕ} {x y : ChromaticAtom C} :
    (x, ChromaticAtom.id, y) ∈ (chromaticAtomStructure C S).triples ↔ x = y := by
  have hP := chromaticAtomStructure_isPeircean C S
  constructor
  · intro h
    have hrot := (hP.peirce_all h).2.2.1
    simp only [chromaticAtomStructure_conv] at hrot
    exact ((hP.id_iff y x).mpr ⟨.id, by simp, hrot⟩).symm
  · rintro rfl
    simp [mem_chromaticAtomStructure_triples_iff]

private lemma triple_id_right_iff {C : Type u} {S : Set ℕ} {x y : ChromaticAtom C} :
    (x, y, ChromaticAtom.id) ∈ (chromaticAtomStructure C S).triples ↔ x = y := by
  have hP := chromaticAtomStructure_isPeircean C S
  constructor
  · intro h
    have hrot := (hP.peirce_all h).2.2.2.1
    simp only [chromaticAtomStructure_conv] at hrot
    exact (hP.id_iff x y).mpr ⟨.id, by simp, hrot⟩
  · rintro rfl
    simp [mem_chromaticAtomStructure_triples_iff]

private lemma dichromatic_triples_assoc {C : Type u} (x y z u : ChromaticAtom C) :
    (∃ s : ChromaticAtom C,
      (x, y, s) ∈ (chromaticAtomStructure C {2}).triples ∧
      (s, z, u) ∈ (chromaticAtomStructure C {2}).triples) ↔
    (∃ t : ChromaticAtom C,
      (y, z, t) ∈ (chromaticAtomStructure C {2}).triples ∧
      (x, t, u) ∈ (chromaticAtomStructure C {2}).triples) := by
  have hP := chromaticAtomStructure_isPeircean C {2}
  cases x with
  | id =>
    simp only [triple_id_left_iff]
    exact ⟨fun ⟨_, rfl, h⟩ ↦ ⟨u, h, rfl⟩, fun ⟨_, h1, rfl⟩ ↦ ⟨y, rfl, h1⟩⟩
  | color a =>
    cases y with
    | id =>
      simp only [triple_id_mid_iff, triple_id_left_iff]
      exact ⟨fun ⟨_, rfl, h⟩ ↦ ⟨z, rfl, h⟩, fun ⟨_, rfl, h⟩ ↦ ⟨.color a, rfl, h⟩⟩
    | color b =>
      cases z with
      | id =>
        simp only [triple_id_mid_iff]
        exact ⟨fun ⟨_, h, rfl⟩ ↦ ⟨.color b, rfl, h⟩, fun ⟨_, rfl, h⟩ ↦ ⟨u, h, rfl⟩⟩
      | color c =>
        cases u with
        | id =>
          simp only [triple_id_right_iff]
          constructor
          · rintro ⟨_, hs1, rfl⟩
            refine ⟨.color a, ?_, rfl⟩
            rw [mem_chromaticAtomStructure_triples_color] at hs1 ⊢
            convert hs1 using 2; ext x; simp [or_comm, or_left_comm]
          · rintro ⟨_, ht1, rfl⟩
            refine ⟨.color c, ?_, rfl⟩
            rw [mem_chromaticAtomStructure_triples_color] at ht1 ⊢
            convert ht1 using 2; ext x; simp [or_comm, or_left_comm]
        | color d =>
          have habc_cases : ∀ x y z w : C,
              (∃ s : ChromaticAtom C,
                (.color x, .color y, s) ∈ (chromaticAtomStructure C {2}).triples ∧
                (s, .color z, .color w) ∈ (chromaticAtomStructure C {2}).triples) ↔
              ((x = y ∧ y = z) ∨ (x = y ∧ y ≠ z) ∨ (x ≠ y ∧ y = z) ∨
                (x = z ∧ x ≠ y) ∨ (x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ (w = x ∨ w = y ∨ w = z))) := by
            intro x y z w
            by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z
            · subst hxy hyz
              refine iff_of_true ?_ (Or.inl ⟨rfl, rfl⟩)
              by_cases hwx : w = x
              · subst hwx
                exact ⟨.id, by simp [triple_id_right_iff], by simp [triple_id_left_iff]⟩
              · exact ⟨.color w,
                  by rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff,
                    ncard_triple_eq_two]; exact Or.inl ⟨rfl, Ne.symm hwx⟩,
                  by rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff,
                    ncard_triple_eq_two]; exact Or.inr (Or.inl ⟨rfl, hwx⟩)⟩
            · exact absurd (hxy.trans hyz) hxz
            · exact absurd (hxy.symm.trans hxz) hyz
            · subst hxy
              refine iff_of_true ?_ (Or.inr (Or.inl ⟨rfl, hyz⟩))
              by_cases hwz : w = z
              · subst hwz
                exact ⟨.id, by simp [triple_id_right_iff], by simp [triple_id_left_iff]⟩
              · exact ⟨.color z,
                  by rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff,
                    ncard_triple_eq_two]; exact Or.inl ⟨rfl, hxz⟩,
                  by rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff,
                    ncard_triple_eq_two]; exact Or.inl ⟨rfl, Ne.symm hwz⟩⟩
            · exact absurd (hxz.trans hyz.symm) hxy
            · subst hyz
              refine iff_of_true ?_ (Or.inr (Or.inr (Or.inl ⟨hxy, rfl⟩)))
              by_cases hwy : w = y
              · subst hwy
                exact ⟨.color x,
                  by rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff,
                    ncard_triple_eq_two]; exact Or.inr (Or.inl ⟨rfl, hxy⟩),
                  by rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff,
                    ncard_triple_eq_two]; exact Or.inr (Or.inr ⟨rfl, hxy⟩)⟩
              · exact ⟨.color y,
                  by rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff,
                    ncard_triple_eq_two]; exact Or.inr (Or.inr ⟨rfl, hxy⟩),
                  by rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff,
                    ncard_triple_eq_two]; exact Or.inl ⟨rfl, Ne.symm hwy⟩⟩
            · subst hxz
              refine iff_of_true ?_ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hxy⟩))))
              by_cases hwx : w = x
              · subst hwx
                exact ⟨.color y,
                  by rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff,
                    ncard_triple_eq_two]; exact Or.inr (Or.inr ⟨rfl, hxy⟩),
                  by rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff,
                    ncard_triple_eq_two]; exact Or.inr (Or.inr ⟨rfl, Ne.symm hxy⟩)⟩
              · exact ⟨.color x,
                  by rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff,
                    ncard_triple_eq_two]; exact Or.inr (Or.inl ⟨rfl, hxy⟩),
                  by rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff,
                    ncard_triple_eq_two]; exact Or.inl ⟨rfl, Ne.symm hwx⟩⟩
            · simp only [ne_eq, hxy, not_false_eq_true, false_and, hxz, hyz, and_false,
                true_and, false_or]
              constructor
              · rintro ⟨s, hs1, hs2⟩
                cases s with
                | id =>
                  rw [triple_id_right_iff] at hs1
                  exact absurd (ChromaticAtom.color.inj hs1) hxy
                | color s =>
                  simp only [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff,
                    ncard_triple_eq_two] at hs1 hs2
                  rcases hs1 with ⟨heq, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact absurd heq hxy
                  · rcases hs2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
                  · rcases hs2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto
              · rintro (hwx | hwy | hwz)
                · rw [hwx]
                  exact ⟨.color x,
                    by rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff,
                      ncard_triple_eq_two]; exact Or.inr (Or.inl ⟨rfl, hxy⟩),
                    by rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff,
                      ncard_triple_eq_two]; exact Or.inr (Or.inl ⟨rfl, hxz⟩)⟩
                · rw [hwy]
                  exact ⟨.color y,
                    by rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff,
                      ncard_triple_eq_two]; exact Or.inr (Or.inr ⟨rfl, hxy⟩),
                    by rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff,
                      ncard_triple_eq_two]; exact Or.inr (Or.inl ⟨rfl, hyz⟩)⟩
                · rw [hwz]
                  exact ⟨.color x,
                    by rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff,
                      ncard_triple_eq_two]; exact Or.inr (Or.inl ⟨rfl, hxy⟩),
                    by rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff,
                      ncard_triple_eq_two]; exact Or.inr (Or.inr ⟨rfl, hxz⟩)⟩
          have hsym : ∀ x y z w : C,
              (∃ t : ChromaticAtom C,
                (.color y, .color z, t) ∈ (chromaticAtomStructure C {2}).triples ∧
                (.color x, t, .color w) ∈ (chromaticAtomStructure C {2}).triples) ↔
              (∃ s : ChromaticAtom C,
                (.color z, .color y, s) ∈ (chromaticAtomStructure C {2}).triples ∧
                (s, .color x, .color w) ∈ (chromaticAtomStructure C {2}).triples) := by
            intro x y z w
            constructor
            · rintro ⟨t, ht1, ht2⟩
              have ht1' := (hP.peirce_all ht1).2.2.2.2
              have ht2' := (hP.peirce_all ht2).2.2.2.2
              simp only [chromaticAtomStructure_conv] at ht1' ht2'
              exact ⟨t, ht1', ht2'⟩
            · rintro ⟨s, hs1, hs2⟩
              have hs1' := (hP.peirce_all hs1).2.2.2.2
              have hs2' := (hP.peirce_all hs2).2.2.2.2
              simp only [chromaticAtomStructure_conv] at hs1' hs2'
              exact ⟨s, hs1', hs2'⟩
          rw [habc_cases a b c d, hsym a b c d, habc_cases c b a d]
          by_cases hab : a = b <;> by_cases hbc : b = c <;> by_cases hac : a = c <;>
            simp [hab, hbc, hac, or_comm, or_left_comm, and_comm] <;>
            tauto

/-- Every dichromatic algebra `ChromaticAlg C {2}` (`E_{n+1}^{\{2\}}`) has associative relative
composition (Section 6 prose). -/
theorem chromaticAlg_dichromatic_comp_assoc (C : Type u) (X Y Z : ChromaticAlg C {2}) :
    (X ;ᵣ Y) ;ᵣ Z = X ;ᵣ (Y ;ᵣ Z) := by
  simp only [ChromaticAlg.relComp_eq]
  ext u
  simp only [RelationAlgebra.ComplexAlgebra.mem_carrier,
    RelationAlgebra.ComplexAlgebra.mem_relComp]
  constructor
  · rintro ⟨s, ⟨x, hx, y, hy, hxy⟩, z, hz, hsz⟩
    obtain ⟨t, hyt, hxt⟩ := (dichromatic_triples_assoc x y z u).mp ⟨s, hxy, hsz⟩
    exact ⟨x, hx, t, ⟨y, hy, z, hz, hyt⟩, hxt⟩
  · rintro ⟨x, hx, t, ⟨y, hy, z, hz, hyt⟩, hxt⟩
    obtain ⟨s, hxy, hsz⟩ := (dichromatic_triples_assoc x y z u).mpr ⟨t, hyt, hxt⟩
    exact ⟨s, ⟨x, hx, y, hy, hxy⟩, z, hz, hsz⟩

/-- Canonical `RelationAlgebra.RelAlg` structure on `ChromaticAlg C {2}` (declared as a `def`
to avoid competing `NonAssocRelAlg` instances). -/
@[instance_reducible] noncomputable def relAlgDichromatic (C : Type u) :
    RelationAlgebra.RelAlg (ChromaticAlg C {2}) :=
  { instNonAssocRelAlgChromaticAlg C {2} with
    comp_assoc := chromaticAlg_dichromatic_comp_assoc C }

/-- Canonical upstream `_root_.RelationAlgebra` structure on `ChromaticAlg C {2}` via
`RelationAlgebra.RelAlg.toRelationAlgebra`. -/
@[instance_reducible] noncomputable def relationAlgebraDichromatic (C : Type u) :
    PaperLib.RelationAlgebra (ChromaticAlg C {2}) :=
  (relAlgDichromatic C).toRelationAlgebra

private lemma colorAtom_le_colorAtom_comp_self_two {C : Type u} {a d : C} (had : a ≠ d) :
    ChromaticAlg.colorAtom (S := {2}) d ≤
      ChromaticAlg.colorAtom a ;ᵣ ChromaticAlg.colorAtom a := by
  rw [ChromaticAlg.relComp_eq]
  intro t ht
  rw [RelationAlgebra.ComplexAlgebra.mem_carrier, ChromaticAlg.mem_colorAtom] at ht
  subst ht
  refine RelationAlgebra.ComplexAlgebra.mem_relComp.mpr
    ⟨.color a, ChromaticAlg.mem_colorAtom.mpr rfl,
     .color a, ChromaticAlg.mem_colorAtom.mpr rfl, ?_⟩
  rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff, ncard_triple_eq_two]
  exact Or.inl ⟨rfl, had⟩

private lemma colorAtom_le_colorAtom_comp_diff_two {C : Type u} {a b : C} (hab : a ≠ b) :
    ChromaticAlg.colorAtom (S := {2}) a ≤
      ChromaticAlg.colorAtom a ;ᵣ ChromaticAlg.colorAtom b := by
  rw [ChromaticAlg.relComp_eq]
  intro t ht
  rw [RelationAlgebra.ComplexAlgebra.mem_carrier, ChromaticAlg.mem_colorAtom] at ht
  subst ht
  refine RelationAlgebra.ComplexAlgebra.mem_relComp.mpr
    ⟨.color a, ChromaticAlg.mem_colorAtom.mpr rfl,
     .color b, ChromaticAlg.mem_colorAtom.mpr rfl, ?_⟩
  rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff, ncard_triple_eq_two]
  exact Or.inr (Or.inl ⟨rfl, hab⟩)

private lemma colorAtom_comp_self_inf_self_two {C : Type u} (a : C) :
    (ChromaticAlg.colorAtom (S := {2}) a ;ᵣ ChromaticAlg.colorAtom a) ⊓
      ChromaticAlg.colorAtom a = ⊥ := by
  ext t
  simp only [RelationAlgebra.ComplexAlgebra.mem_carrier, RelationAlgebra.ComplexAlgebra.mem_inf,
    ChromaticAlg.relComp_eq, RelationAlgebra.ComplexAlgebra.mem_relComp,
    ChromaticAlg.mem_colorAtom, RelationAlgebra.ComplexAlgebra.mem_bot, iff_false, not_and]
  rintro ⟨_, rfl, _, rfl, htri⟩ rfl
  rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff,
    (ncard_triple_eq_one a a a).mpr ⟨rfl, rfl⟩] at htri
  omega

private lemma colorAtom_comp_colorAtom_two {C : Type u} {a b : C} (hab : a ≠ b) :
    ChromaticAlg.colorAtom (S := {2}) a ;ᵣ ChromaticAlg.colorAtom b =
      ChromaticAlg.colorAtom a ⊔ ChromaticAlg.colorAtom b := by
  rw [ChromaticAlg.relComp_eq]
  ext t
  simp only [RelationAlgebra.ComplexAlgebra.mem_carrier, RelationAlgebra.ComplexAlgebra.mem_relComp,
    ChromaticAlg.mem_colorAtom, RelationAlgebra.ComplexAlgebra.mem_sup]
  constructor
  · rintro ⟨_, rfl, _, rfl, htri⟩
    cases t with
    | id =>
      rw [triple_id_right_iff] at htri
      exact absurd (ChromaticAtom.color.inj htri) hab
    | color d =>
      rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff,
        ncard_triple_eq_two] at htri
      rcases htri with ⟨heq, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact absurd heq hab
      · exact Or.inl rfl
      · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨.color a, rfl, .color b, rfl, ?_⟩
      rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff, ncard_triple_eq_two]
      exact Or.inr (Or.inl ⟨rfl, hab⟩)
    · refine ⟨.color a, rfl, .color b, rfl, ?_⟩
      rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff, ncard_triple_eq_two]
      exact Or.inr (Or.inr ⟨rfl, hab⟩)

private lemma colorAtom_inf_colorAtom_eq_bot {C : Type u} {a b : C} (hab : a ≠ b) :
    ChromaticAlg.colorAtom (S := {2}) a ⊓ ChromaticAlg.colorAtom b = ⊥ := by
  ext t
  simp only [RelationAlgebra.ComplexAlgebra.mem_carrier, RelationAlgebra.ComplexAlgebra.mem_inf,
    ChromaticAlg.mem_colorAtom, RelationAlgebra.ComplexAlgebra.mem_bot, iff_false, not_and]
  rintro rfl heq
  exact hab (ChromaticAtom.color.inj heq)

private lemma strong_dichromatic_three_aux {C : Type u} {U : Type*}
    {φ : ChromaticAlg C {2} → SetRel U U} (hφ : RelationAlgebra.IsStrongSquareRep φ)
    {c₀ c₁ c₂ : C} (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂)
    {u v a b : U} (huv : (u, v) ∈ φ (ChromaticAlg.colorAtom c₀))
    (hua : (u, a) ∈ φ (ChromaticAlg.colorAtom c₁))
    (hav : (a, v) ∈ φ (ChromaticAlg.colorAtom c₁))
    (hub : (u, b) ∈ φ (ChromaticAlg.colorAtom c₂))
    (hbv : (b, v) ∈ φ (ChromaticAlg.colorAtom c₂))
    (hab : (a, b) ∈ φ (ChromaticAlg.colorAtom c₁)) : False := by
  obtain ⟨hHerd, hcomp⟩ := RelationAlgebra.isStrongSquareRep_iff.mp hφ
  have h0_le : ChromaticAlg.colorAtom (S := {2}) c₀ ≤
      ChromaticAlg.colorAtom c₀ ;ᵣ ChromaticAlg.colorAtom c₁ :=
    colorAtom_le_colorAtom_comp_diff_two h01
  have huv_comp : (u, v) ∈ φ (ChromaticAlg.colorAtom c₀) ○ φ (ChromaticAlg.colorAtom c₁) := by
    rw [← hcomp]
    exact hHerd.le_iff.mpr h0_le huv
  obtain ⟨p, hup, hpv⟩ := huv_comp
  have hpu : (p, u) ∈ φ (ChromaticAlg.colorAtom c₀) := by
    have hinv : (p, u) ∈ (φ (ChromaticAlg.colorAtom c₀)).inv := hup
    rwa [← hHerd.map_conv, ChromaticAlg.conv_colorAtom] at hinv
  have hva : (v, a) ∈ φ (ChromaticAlg.colorAtom c₁) := by
    have hinv : (v, a) ∈ (φ (ChromaticAlg.colorAtom c₁)).inv := hav
    rwa [← hHerd.map_conv, ChromaticAlg.conv_colorAtom] at hinv
  have hpa01 : (p, a) ∈ φ (ChromaticAlg.colorAtom c₀) ∪ φ (ChromaticAlg.colorAtom c₁) := by
    rw [← hHerd.map_sup, ← colorAtom_comp_colorAtom_two h01, hcomp]
    exact ⟨u, hpu, hua⟩
  have hpa_not1 : (p, a) ∉ φ (ChromaticAlg.colorAtom c₁) := fun hmem ↦ by
    have hcp : (p, a) ∈ φ (ChromaticAlg.colorAtom c₁ ;ᵣ ChromaticAlg.colorAtom c₁) := by
      rw [hcomp]; exact ⟨v, hpv, hva⟩
    have hinter : (p, a) ∈ φ ((ChromaticAlg.colorAtom (S := {2}) c₁ ;ᵣ
        ChromaticAlg.colorAtom c₁) ⊓ ChromaticAlg.colorAtom c₁) := by
      rw [hHerd.map_inf]; exact ⟨hcp, hmem⟩
    rw [colorAtom_comp_self_inf_self_two, hHerd.map_bot] at hinter
    exact hinter
  have hpa0 : (p, a) ∈ φ (ChromaticAlg.colorAtom c₀) := hpa01.resolve_right hpa_not1
  have hpb02 : (p, b) ∈ φ (ChromaticAlg.colorAtom c₀) ∪ φ (ChromaticAlg.colorAtom c₂) := by
    rw [← hHerd.map_sup, ← colorAtom_comp_colorAtom_two h02, hcomp]
    exact ⟨u, hpu, hub⟩
  have hpb12 : (p, b) ∈ φ (ChromaticAlg.colorAtom c₁) ∪ φ (ChromaticAlg.colorAtom c₂) := by
    rw [← hHerd.map_sup, ← colorAtom_comp_colorAtom_two h12, hcomp]
    have hvb : (v, b) ∈ φ (ChromaticAlg.colorAtom c₂) := by
      have hinv : (v, b) ∈ (φ (ChromaticAlg.colorAtom c₂)).inv := hbv
      rwa [← hHerd.map_conv, ChromaticAlg.conv_colorAtom] at hinv
    exact ⟨v, hpv, hvb⟩
  have hpb2 : (p, b) ∈ φ (ChromaticAlg.colorAtom c₂) := by
    rcases hpb02 with h0 | h2
    · rcases hpb12 with h1 | h2
      · exfalso
        have hinter : (p, b) ∈ φ (ChromaticAlg.colorAtom (S := {2}) c₀ ⊓
            ChromaticAlg.colorAtom c₁) := by
          rw [hHerd.map_inf]; exact ⟨h0, h1⟩
        rw [colorAtom_inf_colorAtom_eq_bot h01, hHerd.map_bot] at hinter
        exact hinter
      · exact h2
    · exact h2
  have hap : (a, p) ∈ φ (ChromaticAlg.colorAtom c₀) := by
    have hinv : (a, p) ∈ (φ (ChromaticAlg.colorAtom c₀)).inv := hpa0
    rwa [← hHerd.map_conv, ChromaticAlg.conv_colorAtom] at hinv
  have hab02 : (a, b) ∈ φ (ChromaticAlg.colorAtom c₀) ∪ φ (ChromaticAlg.colorAtom c₂) := by
    rw [← hHerd.map_sup, ← colorAtom_comp_colorAtom_two h02, hcomp]
    exact ⟨p, hap, hpb2⟩
  rcases hab02 with h0 | h2
  · have hinter : (a, b) ∈ φ (ChromaticAlg.colorAtom (S := {2}) c₁ ⊓
        ChromaticAlg.colorAtom c₀) := by
      rw [hHerd.map_inf]; exact ⟨hab, h0⟩
    rw [colorAtom_inf_colorAtom_eq_bot h01.symm, hHerd.map_bot] at hinter
    exact hinter
  · have hinter : (a, b) ∈ φ (ChromaticAlg.colorAtom (S := {2}) c₁ ⊓
        ChromaticAlg.colorAtom c₂) := by
      rw [hHerd.map_inf]; exact ⟨hab, h2⟩
    rw [colorAtom_inf_colorAtom_eq_bot h12, hHerd.map_bot] at hinter
    exact hinter

/-- Whenever `C` has at least three distinct colors (in particular when `C` is infinite or
`C = Fin n` with `n > 2`), `ChromaticAlg C {2}` has no strong representation (Sections 6, 9). -/
theorem not_isStronglyRepresentable_dichromatic_of_three_colors {C : Type u}
    {c₀ c₁ c₂ : C} (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂) :
    ¬ RelationAlgebra.IsStronglyRepresentable (ChromaticAlg C {2}) := by
  intro hrep
  rw [chromaticAlg_isStronglyRepresentable_iff_square,
    RelationAlgebra.isStronglySquareRepresentable_iff] at hrep
  obtain ⟨U, φ, hφ⟩ := hrep
  obtain ⟨hHerd, hcomp⟩ := RelationAlgebra.isStrongSquareRep_iff.mp hφ
  have hne_bot : φ (ChromaticAlg.colorAtom (S := {2}) c₀) ≠ ∅ := by
    intro h
    apply (ChromaticAlg.isAtom_colorAtom (S := {2}) c₀).ne_bot
    apply hHerd.injective
    rwa [hHerd.map_bot]
  obtain ⟨⟨u, v⟩, huv⟩ := Set.nonempty_iff_ne_empty.mpr hne_bot
  have huv1 : (u, v) ∈ φ (ChromaticAlg.colorAtom c₁) ○ φ (ChromaticAlg.colorAtom c₁) := by
    rw [← hcomp]
    exact hHerd.le_iff.mpr (colorAtom_le_colorAtom_comp_self_two h01.symm) huv
  obtain ⟨a, hua, hav⟩ := huv1
  have huv2 : (u, v) ∈ φ (ChromaticAlg.colorAtom c₂) ○ φ (ChromaticAlg.colorAtom c₂) := by
    rw [← hcomp]
    exact hHerd.le_iff.mpr (colorAtom_le_colorAtom_comp_self_two h02.symm) huv
  obtain ⟨b, hub, hbv⟩ := huv2
  have hau : (a, u) ∈ φ (ChromaticAlg.colorAtom c₁) := by
    have hinv : (a, u) ∈ (φ (ChromaticAlg.colorAtom c₁)).inv := hua
    rwa [← hHerd.map_conv, ChromaticAlg.conv_colorAtom] at hinv
  have hab12 : (a, b) ∈ φ (ChromaticAlg.colorAtom c₁) ∪ φ (ChromaticAlg.colorAtom c₂) := by
    rw [← hHerd.map_sup, ← colorAtom_comp_colorAtom_two h12, hcomp]
    exact ⟨u, hau, hub⟩
  rcases hab12 with hab1 | hab2
  · exact strong_dichromatic_three_aux hφ h01 h02 h12 huv hua hav hub hbv hab1
  · have hba2 : (b, a) ∈ φ (ChromaticAlg.colorAtom c₂) := by
      have hinv : (b, a) ∈ (φ (ChromaticAlg.colorAtom c₂)).inv := hab2
      rwa [← hHerd.map_conv, ChromaticAlg.conv_colorAtom] at hinv
    exact strong_dichromatic_three_aux hφ h02 h01 h12.symm huv hub hbv hua hav hba2

/-- For `n > 2`, `ChromaticAlg (Fin n) {2}` (`E_{n+1}^{\{2\}}`) is not strongly representable
(Section 6 prose). -/
theorem not_isStronglyRepresentable_dichromatic {n : ℕ} (hn : 2 < n) :
    ¬ RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin n) {2}) :=
  not_isStronglyRepresentable_dichromatic_of_three_colors
    (c₀ := ⟨0, by omega⟩) (c₁ := ⟨1, by omega⟩) (c₂ := ⟨2, by omega⟩)
    (fin_mk_ne (by omega) (by omega) (by decide))
    (fin_mk_ne (by omega) (by omega) (by decide))
    (fin_mk_ne (by omega) (by omega) (by decide))

/-- Sharp classification of strong representability for `ChromaticAlg (Fin n) {2}` (`1 ≤ n`):
strongly representable if and only if `n ≤ 2` (Section 6 prose). -/
theorem isStronglyRepresentable_dichromatic_iff {n : ℕ} (hn : 1 ≤ n) :
    RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin n) {2}) ↔ n ≤ 2 := by
  refine ⟨fun h ↦ ?_, fun hn2 ↦ ?_⟩
  · by_contra hgt
    exact not_isStronglyRepresentable_dichromatic (by omega) h
  · rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
    · exact isStronglyRepresentable_dichromatic_one
    · exact isStronglyRepresentable_dichromatic_two

private lemma dichromatic_two_nbr_le_two {V : Type*}
    {col : SimpleGraph.TopEdgeLabeling V (Fin 2)} (hc : IsStrongColoring ({2} : Set ℕ) col)
    {v w₁ w₂ w₃ : V} (hv1 : v ≠ w₁) (hv2 : v ≠ w₂) (hv3 : v ≠ w₃)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃) (a : Fin 2)
    (hc1 : col.get v w₁ hv1 = a) (hc2 : col.get v w₂ hv2 = a) (hc3 : col.get v w₃ hv3 = a) :
    False := by
  have hfeeble := ((isStrongColoring_iff col).mp hc).2.1
  have hno_mono : ∀ {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {c : Fin 2},
      col.get x y hxy = c → col.get x z hxz = c → col.get y z hyz = c → False := by
    intro x y z hxy hxz hyz c h1 h2 h3
    have hmem := hfeeble x y z hxz hyz.symm hxy
    rw [Set.mem_singleton_iff, finTwo_ncard_eq_two_iff] at hmem
    rw [h2, get_symm col hyz.symm, h3, h1] at hmem
    exact hmem ⟨rfl, rfl⟩
  have hother : ∀ {x y : V} (hx : v ≠ x) (hy : v ≠ y) (hxy : x ≠ y),
      col.get v x hx = a → col.get v y hy = a → col.get x y hxy ≠ a := by
    intro x y hx hy hxy hax hay heq
    exact hno_mono hx hy hxy hax hay heq
  have hd12 : col.get w₁ w₂ h12 ≠ a := hother hv1 hv2 h12 hc1 hc2
  have hd13 : col.get w₁ w₃ h13 ≠ a := hother hv1 hv3 h13 hc1 hc3
  have hd23 : col.get w₂ w₃ h23 ≠ a := hother hv2 hv3 h23 hc2 hc3
  have hb : ∀ x : Fin 2, x ≠ a → x = 1 - a := by
    intro x hxa; fin_cases a <;> fin_cases x <;> first | exact absurd rfl hxa | decide
  exact hno_mono h12 h13 h23 (hb _ hd12) (hb _ hd13) (hb _ hd23)

private lemma pentagon_cycle_eval (i j : ZMod 5) (hij : i ≠ j) :
    pentagonColoring.get i j hij =
      if (j - i = 1 ∨ j - i = 4) then (0 : Fin 2) else 1 := by
  rw [pentagonColoring_get hij]
  rfl

/-- Uniqueness of the strong representation of `ChromaticAlg (Fin 2) {2}` (`E_3^{\{2\}}`, Section
6 prose): every strong `{2}`-coloring on any vertex type `V` with `Fin 2` has `5` vertices and is
isomorphic to `pentagonColoring` on `ZMod 5`. -/
theorem isStrongColoring_dichromatic_two_unique {V : Type*}
    {col : SimpleGraph.TopEdgeLabeling V (Fin 2)} (hc : IsStrongColoring ({2} : Set ℕ) col) :
    ∃ e : V ≃ ZMod 5, ∀ (x y : V) (hxy : x ≠ y),
      col.get x y hxy = pentagonColoring.get (e x) (e y) (e.injective.ne hxy) := by
  classical
  have hc' := (isStrongColoring_iff col).mp hc
  have hsurj := (isSurjectiveColoring_iff col).mp hc'.1
  obtain ⟨v₀⟩ := hsurj.1
  have hset_fin : ∀ a : Fin 2,
      Set.Finite {w : V | ∃ h : v₀ ≠ w, col.get v₀ w h = a} := fun a ↦ by
    by_cases hne : ({w : V | ∃ h : v₀ ≠ w, col.get v₀ w h = a}).Nonempty
    · obtain ⟨w₁, hw₁_ne, hw₁_col⟩ := hne
      have hrest : ({w : V | ∃ h : v₀ ≠ w, col.get v₀ w h = a} \ {w₁}).Subsingleton := by
        rintro x ⟨⟨hx0, hxcol⟩, hxw₁⟩ y ⟨⟨hy0, hycol⟩, hyw₁⟩
        by_contra hxy
        exact dichromatic_two_nbr_le_two hc hw₁_ne hx0 hy0
          (Ne.symm (Set.mem_singleton_iff.not.mp hxw₁))
          (Ne.symm (Set.mem_singleton_iff.not.mp hyw₁)) hxy a hw₁_col hxcol hycol
      have heq : {w : V | ∃ h : v₀ ≠ w, col.get v₀ w h = a} ⊆
          insert w₁ ({w : V | ∃ h : v₀ ≠ w, col.get v₀ w h = a} \ {w₁}) := by
        intro x hx; by_cases hxw : x = w₁
        · exact Or.inl hxw
        · exact Or.inr ⟨hx, hxw⟩
      exact ((hrest.finite).insert w₁).subset heq
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      exact Set.finite_empty
  have huniv_fin : (Set.univ : Set V).Finite := by
    refine ((Set.finite_singleton v₀).union ((hset_fin 0).union (hset_fin 1))).subset ?_
    intro w _
    by_cases hw : v₀ = w
    · exact Or.inl hw.symm
    · right
      by_cases h0 : col.get v₀ w hw = 0
      · exact Or.inl ⟨hw, h0⟩
      · exact Or.inr ⟨hw, Fin.ext (by
          have := (col.get v₀ w hw).isLt
          have hne0 : (col.get v₀ w hw).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
          omega)⟩
  have hfinV : Finite V := Set.finite_univ_iff.mp huniv_fin
  let _ : Fintype V := Fintype.ofFinite V
  let N (v : V) (a : Fin 2) : Finset V :=
    Finset.univ.filter (fun w ↦ ∃ h : v ≠ w, col.get v w h = a)
  have hmemN : ∀ {v w : V} {a : Fin 2},
      w ∈ N v a ↔ ∃ h : v ≠ w, col.get v w h = a := fun {v w a} ↦ by simp [N]
  have hN_le : ∀ v : V, ∀ a : Fin 2, (N v a).card ≤ 2 := fun v a ↦ by
    by_contra hlt
    have hgt : 2 < (N v a).card := by omega
    obtain ⟨w₁, hw₁, w₂, hw₂, w₃, hw₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
    obtain ⟨hv1, hc1⟩ := hmemN.mp hw₁
    obtain ⟨hv2, hc2⟩ := hmemN.mp hw₂
    obtain ⟨hv3, hc3⟩ := hmemN.mp hw₃
    exact dichromatic_two_nbr_le_two hc hv1 hv2 hv3 h12 h13 h23 a hc1 hc2 hc3
  have hN_ne : ∀ v : V, ∀ a : Fin 2, (N v a).Nonempty := fun v a ↦ by
    obtain ⟨x, y, hxy, hcol_xy⟩ := hsurj.2 a
    by_cases hvx : v = x
    · subst hvx; exact ⟨y, hmemN.mpr ⟨hxy, hcol_xy⟩⟩
    · by_cases hv_col : col.get v x hvx = a
      · exact ⟨x, hmemN.mpr ⟨hvx, hv_col⟩⟩
      · have hd1 : col.get v x hvx = 1 - a := by
          generalize hq : col.get v x hvx = q at hv_col ⊢
          fin_cases a <;> fin_cases q <;> first | exact absurd rfl hv_col | rfl
        have hnc : ({a, 1 - a, 1 - a} : Set (Fin 2)).ncard ∈ ({2} : Set ℕ) := by
          rw [Set.mem_singleton_iff, finTwo_ncard_eq_two_iff]; fin_cases a <;> decide
        obtain ⟨z, hvz, _, hza, _⟩ := hc'.2.2 a (1 - a) (1 - a) hnc v x hvx hd1
        exact ⟨z, hmemN.mpr ⟨hvz, hza⟩⟩
  have hN_eq2 : ∀ v : V, ∀ a : Fin 2, (N v a).card = 2 := fun v a ↦ by
    have hle := hN_le v a
    have hpos : 0 < (N v a).card := Finset.card_pos.mpr (hN_ne v a)
    have hne1 : (N v a).card ≠ 1 := fun hcard1 ↦ by
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard1
      obtain ⟨hvw, hc_vw⟩ := hmemN.mp (hw_eq ▸ Finset.mem_singleton_self w)
      have hnc : ({a, 1 - a, a} : Set (Fin 2)).ncard ∈ ({2} : Set ℕ) := by
        rw [Set.mem_singleton_iff, finTwo_ncard_eq_two_iff]; fin_cases a <;> decide
      obtain ⟨z, hvz, hzw, hza, _⟩ := hc'.2.2 a (1 - a) a hnc v w hvw hc_vw
      have hz_mem : z ∈ N v a := hmemN.mpr ⟨hvz, hza⟩
      rw [hw_eq, Finset.mem_singleton] at hz_mem
      exact hzw hz_mem
    omega
  have hcardV : Fintype.card V = 5 := by
    have hpart : Finset.univ \ ({v₀} : Finset V) = N v₀ 0 ∪ N v₀ 1 := by
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and,
        Finset.mem_union, hmemN]
      refine ⟨fun hw ↦ ?_, fun h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.symm⟩
      by_cases h0 : col.get v₀ w (Ne.symm hw) = 0
      · exact Or.inl ⟨Ne.symm hw, h0⟩
      · exact Or.inr ⟨Ne.symm hw, Fin.ext (by
          have := (col.get v₀ w (Ne.symm hw)).isLt
          have hne0 : (col.get v₀ w (Ne.symm hw)).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
          omega)⟩
    have hdisj : Disjoint (N v₀ 0) (N v₀ 1) := by
      rw [Finset.disjoint_left]
      intro w hw0 hw1
      obtain ⟨_, hc0⟩ := hmemN.mp hw0; obtain ⟨_, hc1⟩ := hmemN.mp hw1
      cases hc0.symm.trans hc1
    have hs1 : (Finset.univ \ ({v₀} : Finset V)).card = Fintype.card V - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_singleton]
    have hs2 : (N v₀ 0 ∪ N v₀ 1).card = 4 := by
      rw [Finset.card_union_of_disjoint hdisj, hN_eq2 v₀ 0, hN_eq2 v₀ 1]
    rw [hpart, hs2] at hs1; omega
  have hstep : ∀ {v u : V}, u ∈ N v 0 → ∃ w ∈ N v 0, w ≠ u := fun {v u} _ ↦ by
    have hcard2 := hN_eq2 v 0
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (N v 0).card)
    by_cases hau : a = u
    · exact ⟨b, hb, fun hbu ↦ hab (hau.trans hbu.symm)⟩
    · exact ⟨a, ha, hau⟩
  have hcol_ne0_of_tri : ∀ {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z),
      col.get x y hxy = 0 → col.get y z hyz = 0 → col.get x z hxz = 1 := by
    intro x y z hxy hxz hyz h1 h2
    have hmem := hc'.2.1 x z y hxy hyz hxz
    rw [Set.mem_singleton_iff, finTwo_ncard_eq_two_iff] at hmem
    by_cases h0 : col.get x z hxz = 0
    · exact absurd ⟨h1.trans h2.symm, h2.trans h0.symm⟩ hmem
    · exact Fin.ext (by
        have := (col.get x z hxz).isLt
        have hne0 : (col.get x z hxz).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
        omega)
  have hN_symm : ∀ {x y : V}, y ∈ N x 0 → x ∈ N y 0 := fun hy ↦ by
    obtain ⟨hxy, hcxy⟩ := hmemN.mp hy
    exact hmemN.mpr ⟨hxy.symm, (get_symm col hxy.symm).trans hcxy⟩
  have hN_pair : ∀ {v a b : V}, a ≠ b → a ∈ N v 0 → b ∈ N v 0 → N v 0 = {a, b} := by
    intro v a b hab ha hb
    symm
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
      (by rw [Finset.card_pair hab, hN_eq2 v 0])
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · rw [Finset.mem_singleton] at hx; subst hx; exact hb
  obtain ⟨v₁, hv₁_mem⟩ := hN_ne v₀ 0
  obtain ⟨hv₀₁, hc₀₁⟩ := hmemN.mp hv₁_mem
  obtain ⟨v₂, hv₂_mem, hv₂₀⟩ := hstep (hN_symm hv₁_mem)
  obtain ⟨hv₁₂, hc₁₂⟩ := hmemN.mp hv₂_mem
  have hv₀₂ : v₀ ≠ v₂ := hv₂₀.symm
  have hc₀₂ : col.get v₀ v₂ hv₀₂ = 1 := hcol_ne0_of_tri hv₀₁ hv₀₂ hv₁₂ hc₀₁ hc₁₂
  obtain ⟨v₃, hv₃_mem, hv₃₁⟩ := hstep (hN_symm hv₂_mem)
  obtain ⟨hv₂₃, hc₂₃⟩ := hmemN.mp hv₃_mem
  have hv₀₃ : v₀ ≠ v₃ := fun h ↦ by
    subst h
    have heq : col.get v₀ v₂ hv₂₃.symm = 1 := by simpa using hc₀₂
    rw [get_symm col hv₂₃.symm, hc₂₃] at heq
    cases heq
  have hv₁₃ : v₁ ≠ v₃ := hv₃₁.symm
  have hc₁₃ : col.get v₁ v₃ hv₁₃ = 1 := hcol_ne0_of_tri hv₁₂ hv₁₃ hv₂₃ hc₁₂ hc₂₃
  have hNv₁ : N v₁ 0 = {v₀, v₂} := hN_pair hv₀₂ (hN_symm hv₁_mem) hv₂_mem
  have hNv₂ : N v₂ 0 = {v₁, v₃} := hN_pair hv₁₃ (hN_symm hv₂_mem) hv₃_mem
  have hc₀₃ : col.get v₀ v₃ hv₀₃ = 1 := by
    by_contra hne1
    have hc₀₃_zero : col.get v₀ v₃ hv₀₃ = 0 := Fin.ext (by
      have := (col.get v₀ v₃ hv₀₃).isLt
      have hne1' : (col.get v₀ v₃ hv₀₃).val ≠ 1 := fun h ↦ hne1 (Fin.ext h)
      omega)
    have hNv₀ : N v₀ 0 = {v₁, v₃} := hN_pair hv₁₃ hv₁_mem (hmemN.mpr ⟨hv₀₃, hc₀₃_zero⟩)
    have hNv₃ : N v₃ 0 = {v₀, v₂} :=
      hN_pair hv₀₂ (hN_symm (hmemN.mpr ⟨hv₀₃, hc₀₃_zero⟩)) (hN_symm hv₃_mem)
    let S4 : Finset V := {v₀, v₁, v₂, v₃}
    have hS4_card : S4.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hv₀₁, hv₀₂, hv₀₃]),
        Finset.card_insert_of_notMem (by simp [hv₁₂, hv₁₃]), Finset.card_pair hv₂₃]
    have hex_w : (Finset.univ \ S4).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, hcardV, hS4_card]; decide
    obtain ⟨w, hw⟩ := hex_w
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hw
    have hw_ne : w ≠ v₀ ∧ w ≠ v₁ ∧ w ≠ v₂ ∧ w ≠ v₃ := by simpa [S4] using hw
    obtain ⟨u, hu⟩ := hN_ne w 0
    have hu_w := hN_symm hu
    have hS4_cov : S4 = Finset.univ \ {w} := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
        rintro rfl; exact hw hx
      · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_singleton, hcardV, hS4_card]
    have hu_mem : u ∈ S4 := by
      rw [hS4_cov]; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
      exact (hmemN.mp hu).1.symm
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hu_mem
    rcases hu_mem with h | h | h | h
    · rw [h, hNv₀] at hu_w; simp [hw_ne.2.1, hw_ne.2.2.2] at hu_w
    · rw [h, hNv₁] at hu_w; simp [hw_ne.1, hw_ne.2.2.1] at hu_w
    · rw [h, hNv₂] at hu_w; simp [hw_ne.2.1, hw_ne.2.2.2] at hu_w
    · rw [h, hNv₃] at hu_w; simp [hw_ne.1, hw_ne.2.2.1] at hu_w
  obtain ⟨v₄, hv₄_mem, hv₄₂⟩ := hstep (hN_symm hv₃_mem)
  obtain ⟨hv₃₄, hc₃₄⟩ := hmemN.mp hv₄_mem
  have hv₀₄ : v₀ ≠ v₄ := fun h ↦ by
    subst h
    have heq : col.get v₀ v₃ hv₃₄.symm = 1 := by simpa using hc₀₃
    rw [get_symm col hv₃₄.symm, hc₃₄] at heq; cases heq
  have hv₁₄ : v₁ ≠ v₄ := fun h ↦ by
    subst h
    have heq : col.get v₁ v₃ hv₃₄.symm = 1 := by simpa using hc₁₃
    rw [get_symm col hv₃₄.symm, hc₃₄] at heq; cases heq
  have hv₂₄ : v₂ ≠ v₄ := hv₄₂.symm
  have hNv₃ : N v₃ 0 = {v₂, v₄} := hN_pair hv₂₄ (hN_symm hv₃_mem) hv₄_mem
  have hc₄₀ : col.get v₄ v₀ hv₀₄.symm = 0 := by
    obtain ⟨u, hu, hu3⟩ := hstep (hN_symm hv₄_mem)
    have huv₄ : u ≠ v₄ := (hmemN.mp hu).1.symm
    have hcov : ({v₀, v₁, v₂, v₃, v₄} : Finset V) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_insert_of_notMem (by simp [hv₀₁, hv₀₂, hv₀₃, hv₀₄]),
        Finset.card_insert_of_notMem (by simp [hv₁₂, hv₁₃, hv₁₄]),
        Finset.card_insert_of_notMem (by simp [hv₂₃, hv₂₄]),
        Finset.card_pair hv₃₄, Finset.card_univ, hcardV]
    have hu_mem : u ∈ ({v₀, v₁, v₂, v₃, v₄} : Finset V) := by rw [hcov]; exact Finset.mem_univ u
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
    rcases hu_mem with rfl | h | h | rfl | rfl
    · exact (hmemN.mp hu).2
    · exfalso; have h1 := hN_symm hu; rw [h, hNv₁] at h1; simp [hv₀₄.symm, hv₂₄.symm] at h1
    · exfalso; have h2 := hN_symm hu; rw [h, hNv₂] at h2; simp [hv₁₄.symm, hv₃₄.symm] at h2
    · exact absurd rfl hu3
    · exact absurd rfl huv₄
  have hc₀₄ : col.get v₀ v₄ hv₀₄ = 0 := (get_symm col hv₀₄).trans hc₄₀
  have hc₁₄ : col.get v₁ v₄ hv₁₄ = 1 :=
    hcol_ne0_of_tri hv₀₁.symm hv₁₄ hv₀₄ (get_symm col hv₀₁.symm ▸ hc₀₁) hc₀₄
  have hc₂₄ : col.get v₂ v₄ hv₂₄ = 1 :=
    hcol_ne0_of_tri hv₂₃ hv₂₄ hv₃₄ hc₂₃ hc₃₄
  let f : ZMod 5 → V := fun k ↦
    if k = 0 then v₀ else if k = 1 then v₁ else if k = 2 then v₂ else if k = 3 then v₃ else v₄
  have hf0 : f 0 = v₀ := by simp [f]
  have hf1 : f 1 = v₁ := by simp [f, show (1 : ZMod 5) ≠ 0 by decide]
  have hf2 : f 2 = v₂ := by
    simp [f, show (2 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 1 by decide]
  have hf3 : f 3 = v₃ := by
    simp [f, show (3 : ZMod 5) ≠ 0 by decide, show (3 : ZMod 5) ≠ 1 by decide,
      show (3 : ZMod 5) ≠ 2 by decide]
  have hf4 : f 4 = v₄ := by
    simp [f, show (4 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 1 by decide,
      show (4 : ZMod 5) ≠ 2 by decide, show (4 : ZMod 5) ≠ 3 by decide]
  have hz5 : ∀ x : ZMod 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  have hf_inj : Function.Injective f := by
    intro a b hab
    rcases hz5 a with rfl | rfl | rfl | rfl | rfl <;>
      rcases hz5 b with rfl | rfl | rfl | rfl | rfl <;>
      simp only [hf0, hf1, hf2, hf3, hf4] at hab <;>
      first | rfl | exact absurd hab hv₀₁ | exact absurd hab hv₀₂ | exact absurd hab hv₀₃ |
        exact absurd hab hv₀₄ | exact absurd hab hv₀₁.symm | exact absurd hab hv₁₂ |
        exact absurd hab hv₁₃ | exact absurd hab hv₁₄ | exact absurd hab hv₀₂.symm |
        exact absurd hab hv₁₂.symm | exact absurd hab hv₂₃ | exact absurd hab hv₂₄ |
        exact absurd hab hv₀₃.symm | exact absurd hab hv₁₃.symm | exact absurd hab hv₂₃.symm |
        exact absurd hab hv₃₄ | exact absurd hab hv₀₄.symm | exact absurd hab hv₁₄.symm |
        exact absurd hab hv₂₄.symm | exact absurd hab hv₃₄.symm
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [ZMod.card 5, hcardV]⟩
  let e : V ≃ ZMod 5 := (Equiv.ofBijective f hf_bij).symm
  refine ⟨e, fun x y hxy ↦ ?_⟩
  obtain ⟨i, rfl⟩ := hf_bij.surjective x
  obtain ⟨j, rfl⟩ := hf_bij.surjective y
  have hij : i ≠ j := fun h ↦ hxy (congrArg f h)
  have he_i : e (f i) = i := (Equiv.ofBijective f hf_bij).symm_apply_apply i
  have he_j : e (f j) = j := (Equiv.ofBijective f hf_bij).symm_apply_apply j
  have hget_pe : pentagonColoring.get (e (f i)) (e (f j)) (e.injective.ne hxy) =
      pentagonColoring.get i j hij := by
    congr 1
  rw [hget_pe, pentagon_cycle_eval i j hij]
  have hgo : ∀ {a b : V} (hab : a ≠ b) {c : Fin 2}, f i = a → f j = b →
      col.get a b hab = c → c = (if j - i = 1 ∨ j - i = 4 then 0 else 1) →
      col.get (f i) (f j) hxy = if j - i = 1 ∨ j - i = 4 then 0 else 1 := by
    intro a b hab c hfa hfb hc1 hc2; subst hfa hfb hc2; exact hc1
  have hgo_symm : ∀ {a b : V} (hab : a ≠ b) {c : Fin 2}, f i = b → f j = a →
      col.get a b hab = c → c = (if j - i = 1 ∨ j - i = 4 then 0 else 1) →
      col.get (f i) (f j) hxy = if j - i = 1 ∨ j - i = 4 then 0 else 1 := by
    intro a b hab c hfa hfb hc1 hc2; subst hfa hfb hc2; exact (get_symm col hxy).trans hc1
  rcases hz5 i with rfl | rfl | rfl | rfl | rfl <;>
    rcases hz5 j with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hij
    | exact hgo hv₀₁ hf0 hf1 hc₀₁ (by decide)
    | exact hgo hv₀₂ hf0 hf2 hc₀₂ (by decide)
    | exact hgo hv₀₃ hf0 hf3 hc₀₃ (by decide)
    | exact hgo hv₀₄ hf0 hf4 hc₀₄ (by decide)
    | exact hgo_symm hv₀₁ hf1 hf0 hc₀₁ (by decide)
    | exact hgo hv₁₂ hf1 hf2 hc₁₂ (by decide)
    | exact hgo hv₁₃ hf1 hf3 hc₁₃ (by decide)
    | exact hgo hv₁₄ hf1 hf4 hc₁₄ (by decide)
    | exact hgo_symm hv₀₂ hf2 hf0 hc₀₂ (by decide)
    | exact hgo_symm hv₁₂ hf2 hf1 hc₁₂ (by decide)
    | exact hgo hv₂₃ hf2 hf3 hc₂₃ (by decide)
    | exact hgo hv₂₄ hf2 hf4 hc₂₄ (by decide)
    | exact hgo_symm hv₀₃ hf3 hf0 hc₀₃ (by decide)
    | exact hgo_symm hv₁₃ hf3 hf1 hc₁₃ (by decide)
    | exact hgo_symm hv₂₃ hf3 hf2 hc₂₃ (by decide)
    | exact hgo hv₃₄ hf3 hf4 hc₃₄ (by decide)
    | exact hgo_symm hv₀₄ hf4 hf0 hc₀₄ (by decide)
    | exact hgo_symm hv₁₄ hf4 hf1 hc₁₄ (by decide)
    | exact hgo_symm hv₂₄ hf4 hf2 hc₂₄ (by decide)
    | exact hgo_symm hv₃₄ hf4 hf3 hc₃₄ (by decide)

/-- Algebraic uniqueness of the pentagon strong representation of `ChromaticAlg (Fin 2) {2}`:
every strong square representation `φ` on `U` is induced by a bijection `U ≃ ZMod 5` from
`coloringRep pentagonColoring`. -/
theorem isStrongSquareRep_dichromatic_two_unique {U : Type*}
    {φ : ChromaticAlg (Fin 2) {2} → SetRel U U} (hφ : RelationAlgebra.IsStrongSquareRep φ) :
    ∃ e : U ≃ ZMod 5, ∀ (X : ChromaticAlg (Fin 2) {2}) (x y : U),
      (x, y) ∈ φ X ↔ (e x, e y) ∈ coloringRep pentagonColoring X := by
  have _ : Finite (ChromaticAlg (Fin 2) {2}) :=
    Finite.of_injective (fun X : ChromaticAlg (Fin 2) {2} ↦ X.carrier)
      (fun _ _ h ↦ RelationAlgebra.ComplexAlgebra.ext h)
  have hcov := hφ.isHerdMap.isAtomCovering_of_finite
  have hcol : IsStrongColoring ({2} : Set ℕ) (toEdgeLabeling hφ.isHerdMap hcov) := by
    rw [← coloringRep_isStrongSquareRep_iff (S := {2}) _, coloringRep_toEdgeLabeling]
    exact hφ
  obtain ⟨e, he⟩ := isStrongColoring_dichromatic_two_unique hcol
  refine ⟨e, fun X x y ↦ ?_⟩
  rw [← coloringRep_toEdgeLabeling hφ.isHerdMap hcov]
  by_cases hxy : x = y
  · subst hxy; simp [mem_coloringRep]
  · simp [mem_coloringRep, hxy, e.injective.ne hxy, he x y hxy]

end AssociativityAndStrongRep

end

end Papers.arxiv_2201_03098
