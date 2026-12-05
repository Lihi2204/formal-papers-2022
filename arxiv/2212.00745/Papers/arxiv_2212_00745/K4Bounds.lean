module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teeradej Kittipassorn, Thanaporn Sumalroj,
   "Multithreshold multipartite graphs with small parts", arXiv:2212.00745,
   https://arxiv.org/abs/2212.00745, DOI: https://doi.org/10.1016/j.disc.2024.113979. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00745.K3Bounds

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Multithreshold Bounds for 4-Part Equipartite Graphs and Disjoint Copies of `K_4`

Counting bounds, lower/upper triangle-palette dichotomy, and extreme-color uniqueness lemmas for
`nK_4` and `K_{n×4}` from Kittipassorn and Sumalroj, *Multithreshold multipartite graphs with
small parts* (`arXiv:2212.00745`, `main.tex`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_00745.k4Bound`, `Papers.arxiv_2212_00745.k4Bound_def`,
  `Papers.arxiv_2212_00745.k4Bound_even`, `Papers.arxiv_2212_00745.k4Bound_odd`,
  `Papers.arxiv_2212_00745.k4Bound_mono`
* `Papers.arxiv_2212_00745.exists_triangle_mem_lower_or_upper`
* `Papers.arxiv_2212_00745.lemK4_compl_of_palette`,
  `Papers.arxiv_2212_00745.lemK4_compl_of_colors`, `Papers.arxiv_2212_00745.lemK4_compl`
* `Papers.arxiv_2212_00745.lemK4_completeEquipartite_of_palette`,
  `Papers.arxiv_2212_00745.lemK4_completeEquipartite_of_colors`,
  `Papers.arxiv_2212_00745.lemK4_completeEquipartite`
* `Papers.arxiv_2212_00745.card_compl_k4_le_of_rep_odd`,
  `Papers.arxiv_2212_00745.card_completeEquipartite_k4_le_of_rep_even`
* `Papers.arxiv_2212_00745.nocolorK4_compl`,
  `Papers.arxiv_2212_00745.nocolorK4_completeEquipartite_first`,
  `Papers.arxiv_2212_00745.nocolorK4_completeEquipartite_last`

## Source correspondence

* `main.tex` (`arXiv:2212.00745`):
  - Claim inside Lemma `\label{lemK4}` (L859–876) —
    `Papers.arxiv_2212_00745.exists_triangle_mem_lower_or_upper`.
  - Lemma `\label{lemK4}` `(i)` & `(ii)` (L827–888) —
    `Papers.arxiv_2212_00745.k4Bound`, `Papers.arxiv_2212_00745.lemK4_compl_of_palette`,
    `Papers.arxiv_2212_00745.lemK4_compl_of_colors`, `Papers.arxiv_2212_00745.lemK4_compl`,
    `Papers.arxiv_2212_00745.lemK4_completeEquipartite_of_palette`,
    `Papers.arxiv_2212_00745.lemK4_completeEquipartite_of_colors`,
    `Papers.arxiv_2212_00745.lemK4_completeEquipartite`.
  - Lemma `\label{nocolorK4}` `(i)`–`(iii)` and filtered sharp bounds (L892–912, L1594–1600,
    L1713–1720) — `Papers.arxiv_2212_00745.nocolorK4_compl`,
    `Papers.arxiv_2212_00745.nocolorK4_completeEquipartite_first`,
    `Papers.arxiv_2212_00745.nocolorK4_completeEquipartite_last`,
    `Papers.arxiv_2212_00745.card_compl_k4_le_of_rep_odd`,
    `Papers.arxiv_2212_00745.card_completeEquipartite_k4_le_of_rep_even`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_00745

open SimpleGraph

section K4CountingBounds

/-- The upper bound `m + (m / 2).choose 3 + ((m + 1) / 2).choose 3` on the number of blocks or
parts in a multithreshold representation of `nK_4` or `K_{n×4}` using at most `m` colors. -/
def k4Bound (m : ℕ) : ℕ :=
  m + (m / 2).choose 3 + ((m + 1) / 2).choose 3

theorem k4Bound_def (m : ℕ) :
    k4Bound m = m + (m / 2).choose 3 + ((m + 1) / 2).choose 3 := by rfl

/-- Evaluation of `k4Bound` at an even number of colors `2 * M`. -/
@[simp]
theorem k4Bound_even (M : ℕ) : k4Bound (2 * M) = 2 * M + 2 * M.choose 3 := by
  have h1 : (2 * M) / 2 = M := by omega
  have h2 : (2 * M + 1) / 2 = M := by omega
  rw [k4Bound_def, h1, h2]
  omega

/-- Evaluation of `k4Bound` at an odd number of colors `2 * M + 1`. -/
@[simp]
theorem k4Bound_odd (M : ℕ) :
    k4Bound (2 * M + 1) = 2 * M + 1 + M.choose 3 + (M + 1).choose 3 := by
  have h1 : (2 * M + 1) / 2 = M := by omega
  have h2 : (2 * M + 1 + 1) / 2 = M + 1 := by omega
  rw [k4Bound_def, h1, h2]

/-- Monotonicity of `k4Bound`. -/
@[gcongr]
theorem k4Bound_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) : k4Bound m₁ ≤ k4Bound m₂ := by
  have h1 : (m₁ / 2).choose 3 ≤ (m₂ / 2).choose 3 := Nat.choose_le_choose 3 (by omega)
  have h2 : ((m₁ + 1) / 2).choose 3 ≤ ((m₂ + 1) / 2).choose 3 :=
    Nat.choose_le_choose 3 (by omega)
  rw [k4Bound_def, k4Bound_def]
  omega

/-- In any 4-vertex block whose pair colors lie in `{0, ..., m - 1}` and whose four triangles all
have rainbow (`Nodup`) color multisets, at least one triangle has all three pair colors in the
lower half `{0, ..., m / 2 - 1}` or all three pair colors in `{m / 2, ..., m - 1}`. -/
theorem exists_triangle_mem_lower_or_upper {n m k : ℕ} {r : Fin n × Fin 4 → ℝ} {θ : Fin k → ℝ}
    (p : Fin n)
    (hm : ∀ a b : Fin 4, a ≠ b → pairThresholdColor θ r (p, a) (p, b) < m)
    (hnodup : ∀ f : Fin 3 ↪ Fin 4, (triColorMultiset θ r (fun a ↦ (p, f a))).Nodup) :
    ∃ f : Fin 3 ↪ Fin 4,
      (triColorMultiset θ r (fun a ↦ (p, f a))).Nodup ∧
      ((∀ c ∈ triColorMultiset θ r (fun a ↦ (p, f a)), c < m / 2) ∨
       (∀ c ∈ triColorMultiset θ r (fun a ↦ (p, f a)), m / 2 ≤ c ∧ c < m)) := by
  let σ : Equiv.Perm (Fin 4) := Tuple.sort fun i : Fin 4 ↦ r (p, i)
  have hr : Monotone fun i : Fin 4 ↦ r (p, σ i) := Tuple.monotone_sort fun i : Fin 4 ↦ r (p, i)
  let loEmb : Fin 3 ↪ Fin 4 := (⟨Fin.castSucc, Fin.castSucc_injective 3⟩ : Fin 3 ↪ Fin 4).trans
    σ.toEmbedding
  let hiEmb : Fin 3 ↪ Fin 4 := (⟨Fin.succ, Fin.succ_injective 3⟩ : Fin 3 ↪ Fin 4).trans
    σ.toEmbedding
  by_cases hmid : pairThresholdColor θ r (p, σ 1) (p, σ 2) < m / 2
  · refine ⟨loEmb, hnodup loEmb, Or.inl fun c hc ↦ ?_⟩
    rw [triColorMultiset_def] at hc
    rcases (by simpa [loEmb] using hc :
      c = pairThresholdColor θ r (p, σ 0) (p, σ 1) ∨
      c = pairThresholdColor θ r (p, σ 0) (p, σ 2) ∨
      c = pairThresholdColor θ r (p, σ 1) (p, σ 2)) with rfl | rfl | rfl
    · exact (pairThresholdColor_mono (add_le_add (hr (by decide)) (hr (by decide)))).trans_lt hmid
    · exact (pairThresholdColor_mono (add_le_add (hr (by decide)) le_rfl)).trans_lt hmid
    · exact hmid
  · have hge : m / 2 ≤ pairThresholdColor θ r (p, σ 1) (p, σ 2) := Nat.le_of_not_lt hmid
    refine ⟨hiEmb, hnodup hiEmb, Or.inr fun c hc ↦ ?_⟩
    rw [triColorMultiset_def] at hc
    rcases (by simpa [hiEmb] using hc :
      c = pairThresholdColor θ r (p, σ 1) (p, σ 2) ∨
      c = pairThresholdColor θ r (p, σ 1) (p, σ 3) ∨
      c = pairThresholdColor θ r (p, σ 2) (p, σ 3)) with rfl | rfl | rfl
    · exact ⟨hge, hm (σ 1) (σ 2) (σ.injective.ne (by decide))⟩
    · exact ⟨hge.trans (pairThresholdColor_mono (add_le_add le_rfl (hr (by decide)))),
        hm (σ 1) (σ 3) (σ.injective.ne (by decide))⟩
    · exact ⟨hge.trans (pairThresholdColor_mono (add_le_add (hr (by decide)) (hr (by decide)))),
        hm (σ 2) (σ 3) (σ.injective.ne (by decide))⟩

private lemma triColorMultiset_mem_of_pairs {n k : ℕ} {r : Fin n × Fin 4 → ℝ}
    {θ : Fin k → ℝ} {C : Finset ℕ} {p : Fin n}
    (hC : ∀ a b : Fin 4, a ≠ b → pairThresholdColor θ r (p, a) (p, b) ∈ C)
    (f : Fin 3 ↪ Fin 4) {c : ℕ} (hc : c ∈ triColorMultiset θ r (fun i ↦ (p, f i))) :
    c ∈ C := by
  rw [triColorMultiset_def] at hc
  rcases (by simpa using hc :
    c = pairThresholdColor θ r (p, f 0) (p, f 1) ∨
    c = pairThresholdColor θ r (p, f 0) (p, f 2) ∨
    c = pairThresholdColor θ r (p, f 1) (p, f 2)) with rfl | rfl | rfl
  · exact hC (f 0) (f 1) (f.injective.ne (by decide))
  · exact hC (f 0) (f 2) (f.injective.ne (by decide))
  · exact hC (f 1) (f 2) (f.injective.ne (by decide))

private lemma lemK4_core {n k : ℕ} {r : Fin n × Fin 4 → ℝ} {θ : Fin k → ℝ}
    (hnodup : ∀ ⦃p q : Fin n⦄, p ≠ q → ∀ (f g : Fin 3 ↪ Fin 4),
      triColorMultiset θ r (fun a ↦ (p, f a)) ≠ triColorMultiset θ r (fun a ↦ (q, g a)))
    (hkey : ∀ ⦃p q : Fin n⦄, p ≠ q → ∀ (f g : Fin 3 ↪ Fin 4) {i j l : ℕ},
      triColorMultiset θ r (fun a ↦ (p, f a)) = {i, j, j} →
      triColorMultiset θ r (fun a ↦ (q, g a)) = {i, l, l} → False)
    (P : Finset (Fin n)) (C : Finset ℕ)
    (hsub : ∀ p ∈ P, ∀ a b : Fin 4, a ≠ b → pairThresholdColor θ r (p, a) (p, b) ∈ C) :
    P.card ≤ k4Bound C.card := by
  classical
  let loEmb : Fin 3 ↪ Fin 4 := ⟨Fin.castSucc, Fin.castSucc_injective 3⟩
  let hiEmb : Fin 3 ↪ Fin 4 := ⟨Fin.succ, Fin.succ_injective 3⟩
  let P₁ : Finset (Fin n) :=
    P.filter fun p ↦ ∃ f : Fin 3 ↪ Fin 4, ¬ (triColorMultiset θ r (fun a ↦ (p, f a))).Nodup
  let P₂ : Finset (Fin n) :=
    P.filter fun p ↦ ¬ ∃ f : Fin 3 ↪ Fin 4, ¬ (triColorMultiset θ r (fun a ↦ (p, f a))).Nodup
  have hpart : P₁.card + P₂.card = P.card :=
    Finset.card_filter_add_card_filter_not (s := P)
      fun p ↦ ∃ f : Fin 3 ↪ Fin 4, ¬ (triColorMultiset θ r (fun a ↦ (p, f a))).Nodup
  let f₁ : Fin n → Fin 3 ↪ Fin 4 := fun p ↦
    if h : ∃ f : Fin 3 ↪ Fin 4, ¬ (triColorMultiset θ r (fun a ↦ (p, f a))).Nodup
    then h.choose else loEmb
  have h1 : P₁.card ≤ C.card := by
    refine card_le_of_double_palette hkey P₁ f₁ C fun p hp ↦ ?_
    obtain ⟨hpP, hpex⟩ := Finset.mem_filter.mp hp
    have hf₁ : f₁ p = hpex.choose := by simp only [f₁, hpex, ↓reduceDIte]
    have hpnot : ¬ (triColorMultiset θ r (fun a ↦ (p, f₁ p a))).Nodup := hf₁ ▸ hpex.choose_spec
    rw [triColorMultiset_def] at hpnot
    rcases multiset_three_nodup_or_double
        (a := pairThresholdColor θ r (p, f₁ p 0) (p, f₁ p 1))
        (b := pairThresholdColor θ r (p, f₁ p 0) (p, f₁ p 2))
        (c := pairThresholdColor θ r (p, f₁ p 1) (p, f₁ p 2)) with hnd | ⟨i, j, heq⟩
    · exact absurd hnd hpnot
    · have himem : i ∈ triColorMultiset θ r (fun a ↦ (p, f₁ p a)) := by
        rw [triColorMultiset_def, heq]
        simp
      refine ⟨i, triColorMultiset_mem_of_pairs (hsub p hpP) (f₁ p) himem, j, ?_⟩
      rw [triColorMultiset_def]
      exact heq
  let eC : Fin C.card ≃o C := C.orderIsoOfFin rfl
  let L : Finset ℕ :=
    (Finset.univ.filter fun j : Fin C.card ↦ j.1 < C.card / 2).image fun j ↦ (eC j).1
  let U : Finset ℕ :=
    (Finset.univ.filter fun j : Fin C.card ↦ C.card / 2 ≤ j.1).image fun j ↦ (eC j).1
  have hL_card : L.card ≤ C.card / 2 := by
    refine Finset.card_image_le.trans ?_
    calc
      (Finset.univ.filter fun j : Fin C.card ↦ j.1 < C.card / 2).card
          ≤ (Finset.range (C.card / 2)).card :=
        Finset.card_le_card_of_injOn Fin.val
          (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          fun _ _ _ _ h ↦ Fin.ext h
      _ = C.card / 2 := Finset.card_range _
  have hU_card : U.card ≤ (C.card + 1) / 2 := by
    refine Finset.card_image_le.trans ?_
    calc
      (Finset.univ.filter fun j : Fin C.card ↦ C.card / 2 ≤ j.1).card
          ≤ (Finset.range ((C.card + 1) / 2)).card := by
        refine Finset.card_le_card_of_injOn (fun j ↦ j.1 - C.card / 2)
          (fun j hj ↦ Finset.mem_range.mpr ?_) fun j₁ hj₁ j₂ hj₂ heq ↦ ?_
        · have hj' := (Finset.mem_filter.mp hj).2
          have hlt := j.isLt
          dsimp only
          omega
        · have h1' := (Finset.mem_filter.mp hj₁).2
          have h2' := (Finset.mem_filter.mp hj₂).2
          dsimp only at heq
          exact Fin.ext (by omega)
      _ = (C.card + 1) / 2 := Finset.card_range _
  have hL_down : ∀ {x y : ℕ}, x ∈ L → y ∈ C → y ≤ x → y ∈ L := by
    intro x y hx hy hyx
    rcases Finset.mem_image.mp hx with ⟨jx, hjx, rfl⟩
    have hjx_lt : jx.1 < C.card / 2 := (Finset.mem_filter.mp hjx).2
    let jy : Fin C.card := eC.symm ⟨y, hy⟩
    have hjy_val : (eC jy).1 = y := congrArg Subtype.val (eC.apply_symm_apply ⟨y, hy⟩)
    have hjy_le : jy ≤ jx :=
      eC.le_iff_le.mp (Subtype.coe_le_coe.mp (hjy_val.symm ▸ hyx))
    refine Finset.mem_image.mpr ⟨jy, Finset.mem_filter.mpr ⟨Finset.mem_univ jy, ?_⟩, hjy_val⟩
    exact (Fin.le_def.mp hjy_le).trans_lt hjx_lt
  have hU_up : ∀ {x y : ℕ}, x ∈ C → x ∉ L → y ∈ C → x ≤ y → y ∈ U := by
    intro x y hxC hxL hyC hxy
    let jx : Fin C.card := eC.symm ⟨x, hxC⟩
    let jy : Fin C.card := eC.symm ⟨y, hyC⟩
    have hjx_val : (eC jx).1 = x := congrArg Subtype.val (eC.apply_symm_apply ⟨x, hxC⟩)
    have hjy_val : (eC jy).1 = y := congrArg Subtype.val (eC.apply_symm_apply ⟨y, hyC⟩)
    have hjx_ge : C.card / 2 ≤ jx.1 := by
      by_contra hlt
      exact hxL (Finset.mem_image.mpr
        ⟨jx, Finset.mem_filter.mpr ⟨Finset.mem_univ jx, Nat.lt_of_not_ge hlt⟩, hjx_val⟩)
    have hj_le : jx ≤ jy :=
      eC.le_iff_le.mp (Subtype.coe_le_coe.mp (by simpa [hjx_val, hjy_val] using hxy))
    refine Finset.mem_image.mpr ⟨jy, Finset.mem_filter.mpr ⟨Finset.mem_univ jy, ?_⟩, hjy_val⟩
    exact hjx_ge.trans (Fin.le_def.mp hj_le)
  let σ : Fin n → Equiv.Perm (Fin 4) := fun p ↦ Tuple.sort fun i : Fin 4 ↦ r (p, i)
  let fLo : Fin n → Fin 3 ↪ Fin 4 := fun p ↦ loEmb.trans (σ p).toEmbedding
  let fHi : Fin n → Fin 3 ↪ Fin 4 := fun p ↦ hiEmb.trans (σ p).toEmbedding
  let midColor : Fin n → ℕ := fun p ↦ pairThresholdColor θ r (p, σ p 1) (p, σ p 2)
  let P₂L : Finset (Fin n) := P₂.filter fun p ↦ midColor p ∈ L
  let P₂U : Finset (Fin n) := P₂.filter fun p ↦ ¬ midColor p ∈ L
  have hpart₂ : P₂L.card + P₂U.card = P₂.card :=
    Finset.card_filter_add_card_filter_not (s := P₂) fun p ↦ midColor p ∈ L
  have h2L : P₂L.card ≤ L.card.choose 3 := by
    refine card_le_choose_three_of_nodup_palette hnodup P₂L fLo L (fun p hp c hc ↦ ?_) fun p hp ↦ ?_
    · obtain ⟨hpP₂, hmidL⟩ := Finset.mem_filter.mp hp
      have hpP : p ∈ P := (Finset.mem_filter.mp hpP₂).1
      have hcC : c ∈ C := triColorMultiset_mem_of_pairs (hsub p hpP) (fLo p) hc
      have hr : Monotone fun i : Fin 4 ↦ r (p, σ p i) :=
        Tuple.monotone_sort fun i : Fin 4 ↦ r (p, i)
      have hcle : c ≤ midColor p := by
        rw [triColorMultiset_def] at hc
        rcases (by simpa [fLo, loEmb] using hc :
          c = pairThresholdColor θ r (p, σ p 0) (p, σ p 1) ∨
          c = pairThresholdColor θ r (p, σ p 0) (p, σ p 2) ∨
          c = pairThresholdColor θ r (p, σ p 1) (p, σ p 2)) with rfl | rfl | rfl
        · exact pairThresholdColor_mono (add_le_add (hr (by decide)) (hr (by decide)))
        · exact pairThresholdColor_mono (add_le_add (hr (by decide)) le_rfl)
        · exact le_rfl
      exact hL_down hmidL hcC hcle
    · by_contra hnot
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 ⟨fLo p, hnot⟩
  have h2U : P₂U.card ≤ U.card.choose 3 := by
    refine card_le_choose_three_of_nodup_palette hnodup P₂U fHi U (fun p hp c hc ↦ ?_) fun p hp ↦ ?_
    · obtain ⟨hpP₂, hmidNotL⟩ := Finset.mem_filter.mp hp
      have hpP : p ∈ P := (Finset.mem_filter.mp hpP₂).1
      have hmidC : midColor p ∈ C :=
        hsub p hpP (σ p 1) (σ p 2) ((σ p).injective.ne (by decide))
      have hcC : c ∈ C := triColorMultiset_mem_of_pairs (hsub p hpP) (fHi p) hc
      have hr : Monotone fun i : Fin 4 ↦ r (p, σ p i) :=
        Tuple.monotone_sort fun i : Fin 4 ↦ r (p, i)
      have hle_c : midColor p ≤ c := by
        rw [triColorMultiset_def] at hc
        rcases (by simpa [fHi, hiEmb] using hc :
          c = pairThresholdColor θ r (p, σ p 1) (p, σ p 2) ∨
          c = pairThresholdColor θ r (p, σ p 1) (p, σ p 3) ∨
          c = pairThresholdColor θ r (p, σ p 2) (p, σ p 3)) with rfl | rfl | rfl
        · exact le_rfl
        · exact pairThresholdColor_mono (add_le_add le_rfl (hr (by decide)))
        · exact pairThresholdColor_mono (add_le_add (hr (by decide)) (hr (by decide)))
      exact hU_up hmidC hmidNotL hcC hle_c
    · by_contra hnot
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2 ⟨fHi p, hnot⟩
  have hchL : L.card.choose 3 ≤ (C.card / 2).choose 3 := Nat.choose_le_choose 3 hL_card
  have hchU : U.card.choose 3 ≤ ((C.card + 1) / 2).choose 3 := Nat.choose_le_choose 3 hU_card
  rw [k4Bound_def]
  omega

/-- If every edge color in a threshold representation of `nK_4` belongs to a palette `C` with
`C.card ≤ m`, then `n ≤ k4Bound m`. -/
theorem lemK4_compl_of_palette {n m k : ℕ} {r : Fin n × Fin 4 → ℝ} {θ : Fin k → ℝ}
    (hrep : ((completeEquipartiteGraph n 4)ᶜ).IsKThresholdRep k r θ)
    (C : Finset ℕ) (hC_card : C.card ≤ m)
    (hC : ∀ p : Fin n, ∀ a b : Fin 4, a ≠ b → pairThresholdColor θ r (p, a) (p, b) ∈ C) :
    n ≤ k4Bound m := by
  have hcore := lemK4_core
    (fun _ _ hpq f g ↦ noTwoSameColor_compl_of_inj hrep hpq f g)
    (fun _ _ hpq f g _ _ _ hp hq ↦ keyLowerBound_compl_of_inj hrep hpq f g hp hq)
    (Finset.univ : Finset (Fin n)) C fun p _ ↦ hC p
  simp only [Finset.card_univ, Fintype.card_fin] at hcore
  exact hcore.trans (k4Bound_mono hC_card)

/-- If at most `m` edge colors appear in a threshold representation of `nK_4`, then
`n ≤ k4Bound m`. -/
theorem lemK4_compl_of_colors {n m k : ℕ} {r : Fin n × Fin 4 → ℝ} {θ : Fin k → ℝ}
    (hrep : ((completeEquipartiteGraph n 4)ᶜ).IsKThresholdRep k r θ)
    (hm : ∀ p : Fin n, ∀ a b : Fin 4, a ≠ b → pairThresholdColor θ r (p, a) (p, b) < m) :
    n ≤ k4Bound m :=
  lemK4_compl_of_palette hrep (Finset.range m) (Finset.card_range m).le
    fun p a b hab ↦ Finset.mem_range.mpr (hm p a b hab)

/-- If `nK_4` is a `k`-threshold graph, then
`n ≤ (k + 1) / 2 + ((k + 1) / 4).choose 3 + ((k + 3) / 4).choose 3`. -/
theorem lemK4_compl {n k : ℕ} (hk : ((completeEquipartiteGraph n 4)ᶜ).IsKThresholdGraph k) :
    n ≤ (k + 1) / 2 + ((k + 1) / 4).choose 3 + ((k + 3) / 4).choose 3 := by
  rcases hk with ⟨r, θ, hrep⟩
  have h := lemK4_compl_of_colors hrep fun _ _ _ hab ↦ pairThresholdColor_lt_of_compl hrep hab
  have h1 : ((k + 1) / 2) / 2 = (k + 1) / 4 := by omega
  have h2 : ((k + 1) / 2 + 1) / 2 = (k + 3) / 4 := by omega
  rw [k4Bound_def, h1, h2] at h
  exact h

/-- If every nonedge color in a threshold representation of `K_{n×4}` belongs to a palette `C`
with `C.card ≤ m`, then `n ≤ k4Bound m`. -/
theorem lemK4_completeEquipartite_of_palette {n m k : ℕ} {r : Fin n × Fin 4 → ℝ} {θ : Fin k → ℝ}
    (hrep : (completeEquipartiteGraph n 4).IsKThresholdRep k r θ)
    (C : Finset ℕ) (hC_card : C.card ≤ m)
    (hC : ∀ p : Fin n, ∀ a b : Fin 4, a ≠ b → pairThresholdColor θ r (p, a) (p, b) ∈ C) :
    n ≤ k4Bound m := by
  have hcore := lemK4_core
    (fun _ _ hpq f g ↦ noTwoSameColor_completeEquipartite_of_inj hrep hpq f g)
    (fun _ _ hpq f g _ _ _ hp hq ↦
      keyLowerBound_completeEquipartite_of_inj hrep hpq f g hp hq)
    (Finset.univ : Finset (Fin n)) C fun p _ ↦ hC p
  simp only [Finset.card_univ, Fintype.card_fin] at hcore
  exact hcore.trans (k4Bound_mono hC_card)

/-- If at most `m` nonedge colors appear in a threshold representation of `K_{n×4}`, then
`n ≤ k4Bound m`. -/
theorem lemK4_completeEquipartite_of_colors {n m k : ℕ} {r : Fin n × Fin 4 → ℝ} {θ : Fin k → ℝ}
    (hrep : (completeEquipartiteGraph n 4).IsKThresholdRep k r θ)
    (hm : ∀ p : Fin n, ∀ a b : Fin 4, a ≠ b → pairThresholdColor θ r (p, a) (p, b) < m) :
    n ≤ k4Bound m :=
  lemK4_completeEquipartite_of_palette hrep (Finset.range m) (Finset.card_range m).le
    fun p a b hab ↦ Finset.mem_range.mpr (hm p a b hab)

/-- If `K_{n×4}` is a `k`-threshold graph, then
`n ≤ (k + 2) / 2 + ((k + 2) / 4).choose 3 + ((k + 4) / 4).choose 3`. -/
theorem lemK4_completeEquipartite {n k : ℕ}
    (hk : (completeEquipartiteGraph n 4).IsKThresholdGraph k) :
    n ≤ (k + 2) / 2 + ((k + 2) / 4).choose 3 + ((k + 4) / 4).choose 3 := by
  rcases hk with ⟨r, θ, hrep⟩
  have h := lemK4_completeEquipartite_of_colors hrep fun _ _ _ hab ↦
    pairThresholdColor_lt_of_completeEquipartite hrep hab
  have h1 : ((k + 2) / 2) / 2 = (k + 2) / 4 := by omega
  have h2 : ((k + 2) / 2 + 1) / 2 = (k + 4) / 4 := by omega
  rw [k4Bound_def, h1, h2] at h
  exact h

end K4CountingBounds

section FilteredSharpBoundsAndExtremeColors

/-- If `1 ≤ m` and `nK_4` is a `(2m - 1)`-threshold graph, then `n ≤ k4Bound (m - 1) + 1`. -/
theorem card_compl_k4_le_of_rep_odd {n m : ℕ} (hm : 1 ≤ m)
    (hk : ((completeEquipartiteGraph n 4)ᶜ).IsKThresholdGraph (2 * m - 1)) :
    n ≤ k4Bound (m - 1) + 1 := by
  rcases hk with ⟨r, θ, hrep⟩
  have hfilt := card_compl_without_last hm hrep
  have hcore := lemK4_core
    (fun _ _ hpq f g ↦ noTwoSameColor_compl_of_inj hrep hpq f g)
    (fun _ _ hpq f g _ _ _ hp hq ↦ keyLowerBound_compl_of_inj hrep hpq f g hp hq)
    (Finset.univ.filter fun p : Fin n ↦ ∀ a b : Fin 4, a ≠ b →
      pairThresholdColor θ r (p, a) (p, b) ∈ Finset.range (m - 1))
    (Finset.range (m - 1))
    fun p hp ↦ (Finset.mem_filter.mp hp).2
  rw [Finset.card_range] at hcore
  omega

/-- If `1 ≤ m` and `K_{n×4}` is a `(2m)`-threshold graph, then `n ≤ k4Bound (m - 1) + 2`. -/
theorem card_completeEquipartite_k4_le_of_rep_even {n m : ℕ} (hm : 1 ≤ m)
    (hk : (completeEquipartiteGraph n 4).IsKThresholdGraph (2 * m)) :
    n ≤ k4Bound (m - 1) + 2 := by
  rcases hk with ⟨r, θ, hrep⟩
  have hfilt := card_completeEquipartite_without_first_last hm hrep
  have hcore := lemK4_core
    (fun _ _ hpq f g ↦ noTwoSameColor_completeEquipartite_of_inj hrep hpq f g)
    (fun _ _ hpq f g _ _ _ hp hq ↦
      keyLowerBound_completeEquipartite_of_inj hrep hpq f g hp hq)
    (Finset.univ.filter fun p : Fin n ↦ ∀ a b : Fin 4, a ≠ b →
      pairThresholdColor θ r (p, a) (p, b) ∈ Finset.Ico 1 m)
    (Finset.Ico 1 m)
    fun p hp ↦ (Finset.mem_filter.mp hp).2
  rw [Nat.card_Ico] at hcore
  omega

/-- In a `(2m - 1)`-threshold representation of `nK_4` with `1 ≤ m`, an edge of color `m - 1`
appears in at most one `K_4` component. -/
theorem nocolorK4_compl {n m : ℕ} (hm : 1 ≤ m) {r : Fin n × Fin 4 → ℝ} {θ : Fin (2 * m - 1) → ℝ}
    (hrep : ((completeEquipartiteGraph n 4)ᶜ).IsKThresholdRep (2 * m - 1) r θ)
    {p q : Fin n} {x₁ x₂ y₁ y₂ : Fin 4} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂)
    (hpx : pairThresholdColor θ r (p, x₁) (p, x₂) = m - 1)
    (hqy : pairThresholdColor θ r (q, y₁) (q, y₂) = m - 1) : p = q :=
  nocolor_compl_last hm hrep hx hy hpx hqy

/-- In a `k`-threshold representation of `K_{n×4}`, a nonedge of color `0` appears in at most one
part. -/
theorem nocolorK4_completeEquipartite_first {n k : ℕ} {r : Fin n × Fin 4 → ℝ} {θ : Fin k → ℝ}
    (hrep : (completeEquipartiteGraph n 4).IsKThresholdRep k r θ)
    {p q : Fin n} {x₁ x₂ y₁ y₂ : Fin 4} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂)
    (hpx : pairThresholdColor θ r (p, x₁) (p, x₂) = 0)
    (hqy : pairThresholdColor θ r (q, y₁) (q, y₂) = 0) : p = q :=
  nocolor_completeEquipartite_first hrep hx hy hpx hqy

/-- In a `(2m)`-threshold representation of `K_{n×4}` with `1 ≤ m`, a nonedge of color `m` appears
in at most one part. -/
theorem nocolorK4_completeEquipartite_last {n m : ℕ} (hm : 1 ≤ m) {r : Fin n × Fin 4 → ℝ}
    {θ : Fin (2 * m) → ℝ} (hrep : (completeEquipartiteGraph n 4).IsKThresholdRep (2 * m) r θ)
    {p q : Fin n} {x₁ x₂ y₁ y₂ : Fin 4} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂)
    (hpx : pairThresholdColor θ r (p, x₁) (p, x₂) = m)
    (hqy : pairThresholdColor θ r (q, y₁) (q, y₂) = m) : p = q :=
  nocolor_completeEquipartite_last hm hrep hx hy hpx hqy

end FilteredSharpBoundsAndExtremeColors

end Papers.arxiv_2212_00745
