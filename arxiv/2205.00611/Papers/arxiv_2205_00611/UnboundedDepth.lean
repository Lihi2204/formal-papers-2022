module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Kush, Shubhangi Saraf, "Improved
   Low-Depth Set-Multilinear Circuit Lower Bounds", arXiv:2205.00611,
   https://arxiv.org/abs/2205.00611. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00611.NisanWigdersonRank
public import Papers.arxiv_2205_00611.ProbBounds

import Mathlib.Algebra.BigOperators.Field

/-!
# Unbounded-Depth Set-Multilinear Formula Lower Bounds (Lemmas 8, 9 and Theorem 7)

Formalizes the Product Lemma (`lem:prod-ub-depth`, `main.tex:337-347`), the unbounded-depth
relative rank upper bound (`lem:rk-gen-depth`, `main.tex:349-388`), and the unbounded-depth size
lower bound (`thm:main-gen-depth`, `main.tex:328-333`) of Kush and Saraf (`arXiv:2205.00611`).

## Main results

* `Papers.arxiv_2205_00611.lemma_prod_ub_depth`: Product Lemma (`lem:prod-ub-depth`),
  decomposing any set-multilinear formula of leaf size `s` on `d ≥ 6` blocks into at most `s`
  set-multilinear products of length `ℓ_i ≥ log₃ d` whose factor degrees decay geometrically in
  `[(1 / 3) ^ j * d, (2 / 3) ^ j * d]` with final degree `1`.
* `Papers.arxiv_2205_00611.lemma_rk_gen_depth`: Lemma 9 (`lem:rk-gen-depth`), proving
  `relrk_w(F) ≤ s * 2 ^ (-(k * log₂ d / 20))` with probability at least `1 - s * d ^ (-log₂ d / 60)`
  for `d ≥ 2 ^ 21`.
* `Papers.arxiv_2205_00611.thm_main_gen_depth`: Theorem 7 (`thm:main-gen-depth`), proving
  `d ^ (log₂ d / 120) ≤ F.leafSize ≤ F.nodeCount` for `d ≥ 2 ^ 241` and `d ≤ 2 ^ k`.
-/

public section

namespace Papers.arxiv_2205_00611

open Cslib.Circuits Cslib.Circuits.Arithmetic Function MvPolynomial

/-! ### Lemma 8: Product Lemma (`lem:prod-ub-depth`, `main.tex:337-347`) -/

section ProductLemma

variable {K : Type*} {N d : ℕ}

/-- A set-multilinear formula on a nonempty block set with `leafSize = 0` computes `0`. -/
private theorem polynomial_eq_zero_of_leafSize_eq_zero [CommSemiring K] {blk : Fin N → Fin d}
    {F : SPFormula K N} {S : Finset (Fin d)} (hF : F.IsSetMultilinear blk S)
    (hS : S.Nonempty) (hleaf : F.leafSize = 0) : F.polynomial = 0 := by
  induction hF with
  | input i =>
    simp [Formula.leafSize_input] at hleaf
  | const a =>
    exact absurd hS Finset.not_nonempty_empty
  | add c G S' _ ih =>
    rw [Formula.leafSize_gate] at hleaf
    rw [SPFormula.polynomial_add]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : (G j).leafSize = 0 :=
      (Finset.sum_eq_zero_iff.mp hleaf) j (Finset.mem_univ j)
    rw [ih j hS hj, mul_zero]
  | mul G T _ _ ih =>
    rw [Formula.leafSize_gate] at hleaf
    obtain ⟨x, hx⟩ := hS
    obtain ⟨j₀, -, hxT⟩ := Finset.mem_biUnion.mp hx
    have hj₀ : (G j₀).leafSize = 0 :=
      (Finset.sum_eq_zero_iff.mp hleaf) j₀ (Finset.mem_univ j₀)
    rw [SPFormula.polynomial_mul]
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ih j₀ ⟨x, hxT⟩ hj₀)

/-- **Single-split decomposition**: given a target degree `D ≥ 2` and a syntactically
set-multilinear formula `F` on `S` with `(2 / 3) * D < |S| ≤ D`, we can write
`F.polynomial = ∑_{x ∈ L} H_x.polynomial * R_x`, where each `H_x` is a syntactically
set-multilinear formula on `U_x ⊆ S` with `(1 / 3) * D ≤ |U_x| ≤ (2 / 3) * D`, each `R_x` is a
set-multilinear polynomial on `S \ U_x`, and `∑_{x ∈ L} H_x.leafSize ≤ F.leafSize`. -/
private theorem exists_single_split [CommSemiring K] {blk : Fin N → Fin d} {D : ℕ}
    (hD : 2 ≤ D) {S : Finset (Fin d)} {F : SPFormula K N}
    (hF : F.IsSetMultilinear blk S) (hSlow : (2 / 3 : ℝ) * D < S.card) :
    ∃ L : List (Σ _ : Finset (Fin d), SPFormula K N × MvPolynomial (Fin N) K),
      (∀ x ∈ L, x.1 ⊆ S ∧ (1 / 3 : ℝ) * D ≤ x.1.card ∧ (x.1.card : ℝ) ≤ (2 / 3 : ℝ) * D ∧
        x.2.1.IsSetMultilinear blk x.1 ∧ MvPolynomial.IsSetMultilinear blk (S \ x.1) x.2.2) ∧
      F.polynomial = (L.map fun x => x.2.1.polynomial * x.2.2).sum ∧
      (L.map fun x => x.2.1.leafSize).sum ≤ F.leafSize := by
  classical
  induction hF with
  | input i =>
    rw [Finset.card_singleton, Nat.cast_one] at hSlow
    have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  | const a =>
    rw [Finset.card_empty, Nat.cast_zero] at hSlow
    have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  | @add m c G S' _ ih =>
    choose Lj hLj_prop hLj_poly hLj_leaf using fun j => ih j hSlow
    let scale : (Fin m → K) → (j : Fin m) →
        (Σ U : Finset (Fin d), SPFormula K N × MvPolynomial (Fin N) K) →
        (Σ U : Finset (Fin d), SPFormula K N × MvPolynomial (Fin N) K) :=
      fun c j x => ⟨x.1, (x.2.1, MvPolynomial.C (c j) * x.2.2)⟩
    let L := (List.finRange m).flatMap fun j => (Lj j).map (scale c j)
    refine ⟨L, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨j, -, hx'⟩ := List.mem_flatMap.mp hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx'
      obtain ⟨hsub, hlo, hhi, hH, hR⟩ := hLj_prop j y hy
      refine ⟨hsub, hlo, hhi, hH, ?_⟩
      dsimp only [scale]
      rw [MvPolynomial.C_mul']
      exact hR.smul (c j)
    · have hflat_sum : ∀ (M : List (Fin m)) (g : Fin m → List (MvPolynomial (Fin N) K)),
          (M.flatMap g).sum = (M.map fun a => (g a).sum).sum := by
        intro M g
        induction M with
        | nil => simp
        | cons a M ihM => simp [ihM]
      rw [SPFormula.polynomial_add, Fin.sum_univ_def]
      simp only [L, List.map_flatMap]
      rw [hflat_sum]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      rw [hLj_poly j]
      have hmul : ∀ M : List (Σ U : Finset (Fin d), SPFormula K N × MvPolynomial (Fin N) K),
          MvPolynomial.C (c j) * (M.map fun x => x.2.1.polynomial * x.2.2).sum =
            (M.map fun x => x.2.1.polynomial * (MvPolynomial.C (c j) * x.2.2)).sum := by
        intro M
        induction M with
        | nil => simp
        | cons a M ihM =>
          simp only [List.map_cons, List.sum_cons, mul_add, ihM]
          ring
      simpa [List.map_map, Function.comp_def, scale] using hmul (Lj j)
    · have hflat_sum : ∀ (M : List (Fin m)) (g : Fin m → List ℕ),
          (M.flatMap g).sum = (M.map fun a => (g a).sum).sum := by
        intro M g
        induction M with
        | nil => simp
        | cons a M ihM => simp [ihM]
      rw [Formula.leafSize_gate, Fin.sum_univ_def]
      simp only [L, List.map_flatMap, SigmaPiOp.arity]
      rw [hflat_sum]
      have hle : ∀ (M : List (Fin m)),
          (M.map fun j => ((Lj j).map (fun x => (scale c j x).2.1.leafSize)).sum).sum ≤
            (M.map fun j => (G j).leafSize).sum := by
        intro M
        induction M with
        | nil => simp
        | cons j M ihM =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (by simpa [scale] using hLj_leaf j) ihM
      simpa [List.map_map, Function.comp_def] using hle (List.finRange m)
  | mul G T hT hG ih =>
    rename_i m
    set S' := Finset.univ.biUnion T
    by_cases hbig : ∃ j₀ : Fin m, (2 / 3 : ℝ) * D < (T j₀).card
    · -- Subcase 4a: one factor `G j₀` still exceeds `(2 / 3) * D`; recurse into `G j₀`.
      obtain ⟨j₀, hj₀⟩ := hbig
      obtain ⟨L₀, hL₀_prop, hL₀_poly, hL₀_leaf⟩ := ih j₀ hj₀
      let restPoly : MvPolynomial (Fin N) K :=
        ∏ j ∈ Finset.univ.erase j₀, (G j).polynomial
      have hrest_sm : MvPolynomial.IsSetMultilinear blk (S' \ T j₀) restPoly := by
        have hU : (Finset.univ.erase j₀).biUnion T = S' \ T j₀ := by
          ext x
          simp only [S', Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_sdiff, true_and]
          constructor
          · rintro ⟨j, hjne, hxT⟩
            exact ⟨⟨j, hxT⟩, fun h => Finset.disjoint_left.mp (hT hjne) hxT h⟩
          · rintro ⟨⟨j, hxT⟩, hxnot⟩
            refine ⟨j, fun h => hxnot (h ▸ hxT), hxT⟩
        rw [← hU]
        exact MvPolynomial.IsSetMultilinear.prod _ (hT.set_pairwise _)
          fun j _ => (hG j).isSetMultilinear_polynomial
      let L : List (Σ U : Finset (Fin d), SPFormula K N × MvPolynomial (Fin N) K) :=
        L₀.map fun x => ⟨x.1, (x.2.1, x.2.2 * restPoly)⟩
      refine ⟨L, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨hsub, hlo, hhi, hH, hR⟩ := hL₀_prop y hy
        have hsubS : y.1 ⊆ S' := hsub.trans (Finset.subset_biUnion_of_mem T (Finset.mem_univ j₀))
        have hdisj_rem : Disjoint (T j₀ \ y.1) (S' \ T j₀) := by
          rw [Finset.disjoint_left]
          intro a ha₁ ha₂
          exact (Finset.mem_sdiff.mp ha₂).2 (Finset.mem_sdiff.mp ha₁).1
        have hunion_rem : (T j₀ \ y.1) ∪ (S' \ T j₀) = S' \ y.1 := by
          ext a
          simp only [Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨Finset.subset_biUnion_of_mem T (Finset.mem_univ j₀) h1, h2⟩
            · exact ⟨h1, fun ha => h2 (hsub ha)⟩
          · rintro ⟨h1, h2⟩
            by_cases hT0 : a ∈ T j₀
            · exact Or.inl ⟨hT0, h2⟩
            · exact Or.inr ⟨h1, hT0⟩
        refine ⟨hsubS, hlo, hhi, hH, hunion_rem ▸ hR.mul hrest_sm hdisj_rem⟩
      · rw [SPFormula.polynomial_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
          hL₀_poly]
        have hmul : ∀ M : List (Σ U : Finset (Fin d), SPFormula K N × MvPolynomial (Fin N) K),
            (M.map fun x => x.2.1.polynomial * x.2.2).sum * restPoly =
              (M.map fun x => x.2.1.polynomial * (x.2.2 * restPoly)).sum := by
          intro M
          induction M with
          | nil => simp
          | cons a M ihM =>
            simp only [List.map_cons, List.sum_cons, add_mul, ihM]
            ring
        simpa [L, List.map_map, Function.comp_def, restPoly] using hmul L₀
      · rw [Formula.leafSize_gate]
        have hle1 : (L.map fun x => x.2.1.leafSize).sum ≤ (G j₀).leafSize := by
          simpa [L, List.map_map, Function.comp_def] using hL₀_leaf
        exact hle1.trans (Finset.single_le_sum (f := fun j => (G j).leafSize)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀))
    · push Not at hbig
      by_cases hmid : ∃ j₀ : Fin m, (1 / 3 : ℝ) * D ≤ (T j₀).card
      · -- Subcase 4b(i): some single factor `G j₀` lies in `[(1 / 3) * D, (2 / 3) * D]`.
        obtain ⟨j₀, hj₀⟩ := hmid
        let restPoly : MvPolynomial (Fin N) K :=
          ∏ j ∈ Finset.univ.erase j₀, (G j).polynomial
        have hrest_sm : MvPolynomial.IsSetMultilinear blk (S' \ T j₀) restPoly := by
          have hU : (Finset.univ.erase j₀).biUnion T = S' \ T j₀ := by
            ext x
            simp only [S', Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
              Finset.mem_sdiff, true_and]
            constructor
            · rintro ⟨j, hjne, hxT⟩
              exact ⟨⟨j, hxT⟩, fun h => Finset.disjoint_left.mp (hT hjne) hxT h⟩
            · rintro ⟨⟨j, hxT⟩, hxnot⟩
              refine ⟨j, fun h => hxnot (h ▸ hxT), hxT⟩
          rw [← hU]
          exact MvPolynomial.IsSetMultilinear.prod _ (hT.set_pairwise _)
            fun j _ => (hG j).isSetMultilinear_polynomial
        refine ⟨[⟨T j₀, (G j₀, restPoly)⟩], ?_, ?_, ?_⟩
        · intro x hx
          rw [List.mem_singleton.mp hx]
          exact ⟨Finset.subset_biUnion_of_mem T (Finset.mem_univ j₀), hj₀, hbig j₀, hG j₀, hrest_sm⟩
        · simp only [List.map_singleton, List.sum_singleton, SPFormula.polynomial_mul, restPoly]
          exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)).symm
        · simp only [List.map_singleton, List.sum_singleton, Formula.leafSize_gate]
          exact Finset.single_le_sum (f := fun j => (G j).leafSize)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)
      · -- Subcase 4b(ii): every factor has size `< D / 3`; take the minimal prefix `≥ D / 3`.
        push Not at hmid
        have hex_pref : ∃ r : ℕ, r ≤ m ∧
            (1 / 3 : ℝ) * D ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < r),
              ((T j).card : ℝ) := by
          refine ⟨m, le_rfl, ?_⟩
          have hall : Finset.univ.filter (fun j : Fin m => (j : ℕ) < m) = Finset.univ := by
            ext j; simp
          rw [hall]
          have hsum_eq : ∑ j : Fin m, (T j).card = S'.card :=
            (Finset.card_biUnion (hT.set_pairwise _)).symm
          have hsumR : ∑ j : Fin m, ((T j).card : ℝ) = (S'.card : ℝ) := by exact_mod_cast hsum_eq
          linarith
        let r₀ : ℕ := Nat.find hex_pref
        have hr₀_spec := Nat.find_spec hex_pref
        have hr₀_le : r₀ ≤ m := hr₀_spec.1
        have hr₀_ge : (1 / 3 : ℝ) * D ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < r₀), ((T j).card : ℝ) :=
          hr₀_spec.2
        have hr₀_pos : 1 ≤ r₀ := by
          by_contra h0
          have hr0 : r₀ = 0 := by omega
          rw [hr0] at hr₀_ge
          simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty] at hr₀_ge
          have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
          linarith
        have hprev_lt : ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < r₀ - 1),
            ((T j).card : ℝ) < (1 / 3 : ℝ) * D := by
          by_contra hge
          push Not at hge
          have hmin := Nat.find_min hex_pref (by omega : r₀ - 1 < r₀)
          exact hmin ⟨by omega, hge⟩
        have hr₀_hi : ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < r₀),
            ((T j).card : ℝ) ≤ (2 / 3 : ℝ) * D := by
          let jlast : Fin m := ⟨r₀ - 1, by omega⟩
          have hsplit : Finset.univ.filter (fun j : Fin m => (j : ℕ) < r₀) =
              insert jlast (Finset.univ.filter fun j : Fin m => (j : ℕ) < r₀ - 1) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, jlast]
            omega
          have hnot : jlast ∉ Finset.univ.filter (fun j : Fin m => (j : ℕ) < r₀ - 1) := by
            simp [jlast]
          rw [hsplit, Finset.sum_insert hnot]
          linarith [hmid jlast]
        let U : Finset (Fin d) :=
          Finset.univ.biUnion fun j : Fin r₀ => T (Fin.castLE hr₀_le j)
        let H : SPFormula K N := SPFormula.mul fun j : Fin r₀ => G (Fin.castLE hr₀_le j)
        let R : MvPolynomial (Fin N) K :=
          ∏ j ∈ Finset.univ.filter (fun j : Fin m => r₀ ≤ (j : ℕ)), (G j).polynomial
        have hUcard : (U.card : ℝ) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < r₀), ((T j).card : ℝ) := by
          have hdisj_sub : Pairwise (Disjoint on fun j : Fin r₀ => T (Fin.castLE hr₀_le j)) :=
            fun a b hne => hT (fun h => hne (Fin.castLE_injective hr₀_le h))
          have h1 : U.card = ∑ j : Fin r₀, (T (Fin.castLE hr₀_le j)).card :=
            Finset.card_biUnion (hdisj_sub.set_pairwise _)
          have h2 : ∑ j : Fin r₀, (T (Fin.castLE hr₀_le j)).card =
              ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < r₀), (T j).card := by
            refine Finset.sum_bij (fun j _ => Fin.castLE hr₀_le j) ?_ ?_ ?_ ?_
            · intro j _; simp [j.2]
            · intro a _ b _ h; exact Fin.castLE_injective hr₀_le h
            · intro j hj
              exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · intro _ _; rfl
          rw [h1, h2]
          push_cast
          rfl
        have hHsm : H.IsSetMultilinear blk U :=
          SPFormula.IsSetMultilinear.mul _ (fun j : Fin r₀ => T (Fin.castLE hr₀_le j))
            (fun a b hne => hT (fun h => hne (Fin.castLE_injective hr₀_le h)))
            (fun j => hG (Fin.castLE hr₀_le j))
        have hRsm : MvPolynomial.IsSetMultilinear blk (S' \ U) R := by
          have hSU : (Finset.univ.filter fun j : Fin m => r₀ ≤ (j : ℕ)).biUnion T = S' \ U := by
            ext x
            simp only [S', U, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_sdiff]
            constructor
            · rintro ⟨j, hjge, hxT⟩
              refine ⟨⟨j, hxT⟩, ?_⟩
              rintro ⟨r, hxr⟩
              have hne : j ≠ Fin.castLE hr₀_le r := fun h => by
                have := congrArg Fin.val h; simp at this; omega
              exact Finset.disjoint_left.mp (hT hne) hxT hxr
            · rintro ⟨⟨j, hxT⟩, hxnot⟩
              refine ⟨j, ?_, hxT⟩
              by_contra hlt
              exact hxnot ⟨⟨j.1, by omega⟩, by simpa using hxT⟩
          rw [← hSU]
          exact MvPolynomial.IsSetMultilinear.prod _ (hT.set_pairwise _)
            fun j _ => (hG j).isSetMultilinear_polynomial
        refine ⟨[⟨U, (H, R)⟩], ?_, ?_, ?_⟩
        · intro x hx
          rw [List.mem_singleton.mp hx]
          have hsub : U ⊆ S' := by
            intro a ha
            obtain ⟨j, -, haj⟩ := Finset.mem_biUnion.mp ha
            exact Finset.mem_biUnion.mpr ⟨Fin.castLE hr₀_le j, Finset.mem_univ _, haj⟩
          exact ⟨hsub, hUcard ▸ hr₀_ge, hUcard ▸ hr₀_hi, hHsm, hRsm⟩
        · simp only [List.map_singleton, List.sum_singleton, SPFormula.polynomial_mul, H, R]
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m => (j : ℕ) < r₀)]
          congr 1
          · refine (Finset.prod_bij (fun j _ => Fin.castLE hr₀_le j)
              (fun j _ => by simp [j.2])
              (fun a _ b _ h => Fin.castLE_injective hr₀_le h)
              (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun _ _ => rfl)).symm
          · refine Finset.prod_congr ?_ fun _ _ => rfl
            ext j
            simp
        · simp only [List.map_singleton, List.sum_singleton, Formula.leafSize_gate, H]
          have hle_sum : ∑ j : Fin r₀, (G (Fin.castLE hr₀_le j)).leafSize =
              ∑ j ∈ Finset.univ.filter (fun j : Fin m => (j : ℕ) < r₀), (G j).leafSize := by
            refine Finset.sum_bij (fun j _ => Fin.castLE hr₀_le j)
              (fun j _ => by simp [j.2])
              (fun a _ b _ h => Fin.castLE_injective hr₀_le h)
              (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun _ _ => rfl)
          rw [hle_sum]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Number-theoretic step bound for the last factor of the Product Lemma:
if `d_0, …, d_L` satisfies `d_L = 1` and `3 * d_{j+1} ≤ 2 * d_j` for all `j < L`, then
`L ≥ 4` implies `(3 / 2) ^ (L + 1) ≤ d_0` (and in general `d_0 ≥ 6` implies
`(3 / 2) ^ (L + 1) ≤ d_0` for all `L ≥ 0`). -/
private theorem three_halves_pow_succ_le_of_chain :
    ∀ (L : ℕ) (a : ℕ → ℕ),
      a L = 1 → (∀ j < L, 3 * a (j + 1) ≤ 2 * a j) →
      (4 ≤ L ∨ 6 ≤ a 0) → (3 / 2 : ℝ) ^ (L + 1) ≤ (a 0 : ℝ) := by
  intro L
  induction L with
  | zero =>
    intro a _ _ hcase
    rcases hcase with h4 | h6
    · omega
    · have : (6 : ℝ) ≤ a 0 := by exact_mod_cast h6
      linarith [show (3 / 2 : ℝ) ^ (0 + 1) = 3 / 2 by norm_num]
  | succ L ih =>
    intro a haL hstep hcase
    rcases lt_or_ge L 3 with hLlt | hLge3
    · -- `L ∈ {0, 1, 2}`: `4 ≤ L + 1` is impossible, so `6 ≤ a 0` and `(3/2)^(L+2) ≤ (3/2)^4 < 6`.
      rcases hcase with h4 | h6
      · omega
      · have hpow : (3 / 2 : ℝ) ^ (L + 1 + 1) ≤ (3 / 2 : ℝ) ^ 4 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h6R : (6 : ℝ) ≤ a 0 := by exact_mod_cast h6
        have h81 : (3 / 2 : ℝ) ^ 4 < (6 : ℝ) := by norm_num
        linarith
    · rcases eq_or_lt_of_le hLge3 with rfl | hLge4
      · -- `L = 3`, `L + 1 = 4`: `a 4 = 1 ⇒ a 3 ≥ 2 ⇒ a 2 ≥ 3 ⇒ a 1 ≥ 5 ⇒ a 0 ≥ 8 > (3/2)^5`.
        have h3 : 2 ≤ a 3 := by have := hstep 3 (by omega); omega
        have h2 : 3 ≤ a 2 := by
          have := hstep 2 (by omega)
          change 3 * a 3 ≤ 2 * a 2 at this
          omega
        have h1 : 5 ≤ a 1 := by
          have := hstep 1 (by omega)
          change 3 * a 2 ≤ 2 * a 1 at this
          omega
        have h0 : 8 ≤ a 0 := by
          have := hstep 0 (by omega)
          change 3 * a 1 ≤ 2 * a 0 at this
          omega
        have h0R : (8 : ℝ) ≤ a 0 := by exact_mod_cast h0
        norm_num
        linarith
      · -- `L ≥ 4`: apply IH to the shifted chain `fun j => a (j + 1)`!
        have h1 := ih (fun j => a (j + 1)) haL (fun j hj => hstep (j + 1) (by omega))
          (Or.inl hLge4)
        have h0 : (3 / 2 : ℝ) * (a 1 : ℝ) ≤ (a 0 : ℝ) := by
          have hnat := hstep 0 (by omega)
          have hR : (3 : ℝ) * (a 1 : ℝ) ≤ 2 * (a 0 : ℝ) := by exact_mod_cast hnat
          linarith
        rw [pow_succ']
        nlinarith

/-- Core recursive peeling lemma returning a list of geometric-decay product decompositions
for any `S.card ≥ 1`. -/
private theorem exists_peeled_decomp [CommSemiring K] {blk : Fin N → Fin d} :
    ∀ (m : ℕ) {S : Finset (Fin d)} {F : SPFormula K N},
      S.card ≤ m → 1 ≤ S.card → F.IsSetMultilinear blk S →
      ∃ L : List (Σ ℓ : ℕ, (Fin ℓ → Finset (Fin d)) × (Fin ℓ → MvPolynomial (Fin N) K)),
        L.length ≤ F.leafSize ∧
        F.polynomial = (L.map fun x => ∏ j : Fin x.1, x.2.2 j).sum ∧
        ∀ x ∈ L, ∃ hℓ : 0 < x.1,
          Pairwise (Disjoint on x.2.1) ∧
          Finset.univ.biUnion x.2.1 = S ∧
          (∀ j : Fin x.1, MvPolynomial.IsSetMultilinear blk (x.2.1 j) (x.2.2 j)) ∧
          (x.2.1 ⟨x.1 - 1, by omega⟩).card = 1 ∧
          (∀ j : Fin x.1, (j : ℕ) + 1 < x.1 →
            (1 / 3 : ℝ) ^ ((j : ℕ) + 1) * S.card ≤ (x.2.1 j).card ∧
            ((x.2.1 j).card : ℝ) ≤ (2 / 3 : ℝ) ^ ((j : ℕ) + 1) * S.card) ∧
          (1 / 3 : ℝ) ^ (x.1 - 1) * S.card ≤ 1 ∧
          (∃ chain : ℕ → ℕ, chain 0 = S.card ∧ chain (x.1 - 1) = 1 ∧
            ∀ t < x.1 - 1, 3 * chain (t + 1) ≤ 2 * chain t) := by
  intro m
  induction m with
  | zero =>
    intro S _ hle h1 _
    omega
  | succ m ih =>
    intro S F hle h1 hF
    by_cases hS1 : S.card = 1
    · by_cases hleaf : F.leafSize = 0
      · refine ⟨[], by simp, ?_, fun _ hx => absurd hx List.not_mem_nil⟩
        simpa using polynomial_eq_zero_of_leafSize_eq_zero hF (Finset.card_pos.mp (by omega)) hleaf
      · refine ⟨[⟨1, (fun _ => S, fun _ => F.polynomial)⟩], by simp; omega, by simp, fun x hx => ?_⟩
        rw [List.mem_singleton.mp hx]
        refine ⟨Nat.one_pos, fun a b h => absurd (Subsingleton.elim a b) h, by simp,
          fun _ => hF.isSetMultilinear_polynomial, hS1, fun j hj => by simp at hj, ?_,
          ⟨fun _ => 1, hS1.symm, rfl, fun t ht => by simp at ht⟩⟩
        simp [hS1]
    · have hS2 : 2 ≤ S.card := by omega
      have hSlow : (2 / 3 : ℝ) * S.card < S.card := by
        have : (2 : ℝ) ≤ S.card := by exact_mod_cast hS2
        linarith
      obtain ⟨splits, hsplits_prop, hsplits_poly, hsplits_leaf⟩ :=
        exists_single_split hS2 hF hSlow
      have hsub_decomp : ∀ x ∈ splits,
          ∃ Lx : List (Σ ℓ : ℕ, (Fin ℓ → Finset (Fin d)) × (Fin ℓ → MvPolynomial (Fin N) K)),
            Lx.length ≤ x.2.1.leafSize ∧
            x.2.1.polynomial * x.2.2 = (Lx.map fun y => ∏ j : Fin y.1, y.2.2 j).sum ∧
            ∀ y ∈ Lx, ∃ hℓ : 0 < y.1,
              Pairwise (Disjoint on y.2.1) ∧
              Finset.univ.biUnion y.2.1 = S ∧
              (∀ j : Fin y.1, MvPolynomial.IsSetMultilinear blk (y.2.1 j) (y.2.2 j)) ∧
              (y.2.1 ⟨y.1 - 1, by omega⟩).card = 1 ∧
              (∀ j : Fin y.1, (j : ℕ) + 1 < y.1 →
                (1 / 3 : ℝ) ^ ((j : ℕ) + 1) * S.card ≤ (y.2.1 j).card ∧
                ((y.2.1 j).card : ℝ) ≤ (2 / 3 : ℝ) ^ ((j : ℕ) + 1) * S.card) ∧
              (1 / 3 : ℝ) ^ (y.1 - 1) * S.card ≤ 1 ∧
              (∃ chain : ℕ → ℕ, chain 0 = S.card ∧ chain (y.1 - 1) = 1 ∧
                ∀ t < y.1 - 1, 3 * chain (t + 1) ≤ 2 * chain t) := by
        intro x hx
        obtain ⟨hUsub, hUlo, hUhi, hH, hR⟩ := hsplits_prop x hx
        have hUpos : 1 ≤ x.1.card := by
          have hpos : (0 : ℝ) < x.1.card := by
            have : (2 : ℝ) ≤ S.card := by exact_mod_cast hS2
            linarith
          by_contra h0
          have h0' : x.1.card = 0 := by omega
          rw [h0', Nat.cast_zero] at hpos
          linarith
        have hUlt : x.1.card < S.card := by
          have : (x.1.card : ℝ) < S.card := by
            have : (2 : ℝ) ≤ S.card := by exact_mod_cast hS2
            linarith
          exact_mod_cast this
        obtain ⟨Ly, hLy_len, hLy_poly, hLy_prop⟩ := ih (by omega) hUpos hH
        let prepend :
            (Σ ℓ : ℕ, (Fin ℓ → Finset (Fin d)) × (Fin ℓ → MvPolynomial (Fin N) K)) →
            (Σ ℓ : ℕ, (Fin ℓ → Finset (Fin d)) × (Fin ℓ → MvPolynomial (Fin N) K)) :=
          fun y => ⟨y.1 + 1, (Fin.cons (S \ x.1) y.2.1, Fin.cons x.2.2 y.2.2)⟩
        refine ⟨Ly.map prepend, by simpa using hLy_len, ?_, ?_⟩
        · rw [hLy_poly]
          have hmul : ∀ M : List
              (Σ ℓ : ℕ, (Fin ℓ → Finset (Fin d)) × (Fin ℓ → MvPolynomial (Fin N) K)),
              (M.map fun y => ∏ j : Fin y.1, y.2.2 j).sum * x.2.2 =
                ((M.map prepend).map fun z => ∏ j : Fin z.1, z.2.2 j).sum := by
            intro M
            induction M with
            | nil => simp
            | cons y M ihM =>
              simp only [List.map_cons, List.sum_cons, add_mul, ihM, prepend, Fin.prod_univ_succ,
                Fin.cons_zero, Fin.cons_succ]
              ring
          exact hmul Ly
        · intro z hz
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
          obtain ⟨hypos, hydisj, hyU, hysm, hylast, hygeom, hylow,
            ⟨ychain, hych0, hych_last, hych_step⟩⟩ := hLy_prop y hy
          dsimp only [prepend]
          refine ⟨Nat.succ_pos y.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro a b hne
            cases a using Fin.cases with
            | zero =>
              cases b using Fin.cases with
              | zero => exact absurd rfl hne
              | succ b =>
                change Disjoint (S \ x.1) (y.2.1 b)
                rw [Finset.disjoint_left]
                intro v hv1 hv2
                have hvx : v ∈ x.1 := hyU ▸ Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hv2⟩
                exact (Finset.mem_sdiff.mp hv1).2 hvx
            | succ a =>
              cases b using Fin.cases with
              | zero =>
                change Disjoint (y.2.1 a) (S \ x.1)
                rw [Finset.disjoint_right]
                intro v hv1 hv2
                have hvx : v ∈ x.1 := hyU ▸ Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hv2⟩
                exact (Finset.mem_sdiff.mp hv1).2 hvx
              | succ b =>
                change Disjoint (y.2.1 a) (y.2.1 b)
                exact hydisj (fun h => hne (congrArg Fin.succ h))
          · ext v
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ,
              Fin.cons_zero, Fin.cons_succ, Finset.mem_sdiff]
            constructor
            · rintro (⟨hvS, _⟩ | ⟨j, hvj⟩)
              · exact hvS
              · exact hUsub (hyU ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hvj⟩)
            · intro hvS
              by_cases hvx : v ∈ x.1
              · rw [← hyU, Finset.mem_biUnion] at hvx
                obtain ⟨j, -, hvj⟩ := hvx
                exact Or.inr ⟨j, hvj⟩
              · exact Or.inl ⟨hvS, hvx⟩
          · intro j
            cases j using Fin.cases with
            | zero => simpa using hR
            | succ j => simpa using hysm j
          · have hidx : (⟨y.1 + 1 - 1, by omega⟩ : Fin (y.1 + 1)) =
                Fin.succ ⟨y.1 - 1, by omega⟩ := by
              ext; simp; omega
            rw [hidx, Fin.cons_succ]
            exact hylast
          · intro j hj
            cases j using Fin.cases with
            | zero =>
              simp only [Fin.val_zero, zero_add, pow_one, Fin.cons_zero]
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUsub,
                Nat.cast_sub (Finset.card_le_card hUsub)]
              constructor <;> linarith
            | succ j =>
              simp only [Fin.val_succ, Fin.cons_succ]
              have hj' : (j : ℕ) + 1 < y.1 := by simp only [Fin.val_succ] at hj; omega
              obtain ⟨hlo', hhi'⟩ := hygeom j hj'
              constructor
              · calc (1 / 3 : ℝ) ^ ((j : ℕ) + 1 + 1) * S.card
                    = (1 / 3 : ℝ) ^ ((j : ℕ) + 1) * ((1 / 3 : ℝ) * S.card) := by
                        rw [pow_succ]; ring
                  _ ≤ (1 / 3 : ℝ) ^ ((j : ℕ) + 1) * x.1.card := by gcongr
                  _ ≤ (y.2.1 j).card := hlo'
              · calc ((y.2.1 j).card : ℝ)
                    ≤ (2 / 3 : ℝ) ^ ((j : ℕ) + 1) * x.1.card := hhi'
                  _ ≤ (2 / 3 : ℝ) ^ ((j : ℕ) + 1) * ((2 / 3 : ℝ) * S.card) := by gcongr
                  _ = (2 / 3 : ℝ) ^ ((j : ℕ) + 1 + 1) * S.card := by rw [pow_succ]; ring
          · have hy1 : y.1 + 1 - 1 = (y.1 - 1) + 1 := by omega
            calc (1 / 3 : ℝ) ^ (y.1 + 1 - 1) * S.card
                = (1 / 3 : ℝ) ^ (y.1 - 1) * ((1 / 3 : ℝ) * S.card) := by
                    rw [hy1, pow_succ]; ring
              _ ≤ (1 / 3 : ℝ) ^ (y.1 - 1) * x.1.card := by gcongr
              _ ≤ 1 := hylow
          · refine ⟨fun t => match t with | 0 => S.card | t + 1 => ychain t, rfl, ?_, ?_⟩
            · have hy1 : y.1 + 1 - 1 = (y.1 - 1) + 1 := by omega
              rw [hy1]
              exact hych_last
            · intro t ht
              cases t with
              | zero =>
                simp only [hych0]
                have hR : (3 : ℝ) * (x.1.card : ℝ) ≤ 2 * (S.card : ℝ) := by linarith
                exact_mod_cast hR
              | succ t =>
                exact hych_step t (by omega)
      -- Combine all `Lx` across `x ∈ splits` via `List.flatMap` on `splits.attach`.
      choose fLx hfLx_len hfLx_poly hfLx_prop using hsub_decomp
      let L := splits.attach.flatMap fun x => fLx x.1 x.2
      refine ⟨L, ?_, ?_, ?_⟩
      · have hlen_flat : L.length = (splits.attach.map fun x => (fLx x.1 x.2).length).sum := by
          simp [L, List.length_flatMap]
        have hlen_le : (splits.attach.map fun x => (fLx x.1 x.2).length).sum ≤
            (splits.map fun x => x.2.1.leafSize).sum := by
          have h1 : ∀ (M : List (Σ U : Finset (Fin d), SPFormula K N × MvPolynomial (Fin N) K))
              (g : ∀ x ∈ M, ℕ), (∀ x (hx : x ∈ M), g x hx ≤ x.2.1.leafSize) →
              (M.attach.map fun x => g x.1 x.2).sum ≤ (M.map fun x => x.2.1.leafSize).sum := by
            intro M
            induction M with
            | nil => intros; simp
            | cons a M ihM =>
              intro g hg
              simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map,
                Function.comp_def]
              exact Nat.add_le_add (hg a List.mem_cons_self)
                (ihM (fun x hx => g x (List.mem_cons_of_mem a hx))
                  (fun x hx => hg x (List.mem_cons_of_mem a hx)))
          exact h1 splits (fun x hx => (fLx x hx).length) hfLx_len
        exact (hlen_flat.trans_le hlen_le).trans hsplits_leaf
      · rw [hsplits_poly]
        have hflat_sum : ∀ (M : List {x // x ∈ splits})
            (g : {x // x ∈ splits} → List (MvPolynomial (Fin N) K)),
            (M.flatMap g).sum = (M.map fun a => (g a).sum).sum := by
          intro M g
          induction M with
          | nil => simp
          | cons a M ihM => simp [ihM]
        simp only [L, List.map_flatMap]
        rw [hflat_sum splits.attach (fun a => (fLx a.1 a.2).map fun x => ∏ j, x.2.2 j)]
        have hsum_eq : ∀ (M : List (Σ U : Finset (Fin d), SPFormula K N × MvPolynomial (Fin N) K))
            (g : ∀ x ∈ M, List
              (Σ ℓ : ℕ, (Fin ℓ → Finset (Fin d)) × (Fin ℓ → MvPolynomial (Fin N) K))),
            (∀ x (hx : x ∈ M), x.2.1.polynomial * x.2.2 =
              ((g x hx).map fun y => ∏ j : Fin y.1, y.2.2 j).sum) →
            (M.map fun x => x.2.1.polynomial * x.2.2).sum =
              (M.attach.map fun x =>
                ((g x.1 x.2).map fun y => ∏ j : Fin y.1, y.2.2 j).sum).sum := by
          intro M
          induction M with
          | nil => intros; simp
          | cons a M ihM =>
            intro g hg
            simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map,
              Function.comp_def]
            rw [hg a List.mem_cons_self,
              ihM (fun x hx => g x (List.mem_cons_of_mem a hx))
                (fun x hx => hg x (List.mem_cons_of_mem a hx))]
        exact hsum_eq splits fLx hfLx_poly
      · intro z hz
        obtain ⟨x, -, hzx⟩ := List.mem_flatMap.mp hz
        exact hfLx_prop x.1 x.2 z hzx

/-- **Lemma 8 (Product Lemma, `lem:prod-ub-depth`, `main.tex:337-347`)**:
every semantically (or syntactically) set-multilinear formula `F` over a field `K` with at most `s`
leaves computing a set-multilinear polynomial on `d ≥ 6` blocks can be written as a sum
`F.polynomial = ∑ i : Fin t, ∏ j : Fin (ℓ i), P i j` with `t ≤ s`, where each summand `i` has
`ℓ i ≥ log₃ d`, factors `P i j` set-multilinear on a partition `T i` of `Fin d` satisfying
`(1 / 3) ^ (j + 1) * d ≤ |T i j| ≤ (2 / 3) ^ (j + 1) * d` for all `j : Fin (ℓ i)`, and final
factor degree `|T i (ℓ i - 1)| = 1`. -/
theorem lemma_prod_ub_depth [Field K] {blk : Fin N → Fin d} (hd : 6 ≤ d)
    {F : SPFormula K N} {s : ℕ} (hsem : IsSemSetMultilinear blk F)
    (hFsm : MvPolynomial.IsSetMultilinear blk Finset.univ F.polynomial) (hleaf : F.leafSize ≤ s) :
    ∃ (t : ℕ) (_ht : t ≤ s) (ℓ : Fin t → ℕ) (hℓpos : ∀ i, 0 < ℓ i)
      (T : ∀ i : Fin t, Fin (ℓ i) → Finset (Fin d))
      (P : ∀ i : Fin t, Fin (ℓ i) → MvPolynomial (Fin N) K),
      F.polynomial = ∑ i : Fin t, ∏ j : Fin (ℓ i), P i j ∧
      (∀ i, Real.logb 3 d ≤ (ℓ i : ℝ)) ∧
      (∀ i, Pairwise (Disjoint on T i)) ∧
      (∀ i, Finset.univ.biUnion (T i) = Finset.univ) ∧
      (∀ i j, MvPolynomial.IsSetMultilinear blk (T i j) (P i j)) ∧
      (∀ (i : Fin t) (j : Fin (ℓ i)), (1 / 3 : ℝ) ^ ((j : ℕ) + 1) * d ≤ (T i j).card ∧
        ((T i j).card : ℝ) ≤ (2 / 3 : ℝ) ^ ((j : ℕ) + 1) * d) ∧
      (∀ i, (T i ⟨ℓ i - 1, by have := hℓpos i; omega⟩).card = 1) := by
  obtain ⟨F', hF'sm, hF'poly, -, hF'leaf, -⟩ :=
    exists_isSetMultilinear_of_isSemSetMultilinear hsem hFsm
  obtain ⟨L, hLlen, hLpoly, hLprop⟩ :=
    exists_peeled_decomp d (S := Finset.univ) (F := F') (by simp) (by simp; omega) hF'sm
  refine ⟨L.length, hLlen.trans (hF'leaf.trans hleaf), fun i => L[i].1,
    fun i => (hLprop L[i] (List.getElem_mem i.2)).choose,
    fun i => L[i].2.1, fun i => L[i].2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hF'poly, hLpoly, Fin.sum_univ_def]
    congr 1
    have hL_eq : L = (List.finRange L.length).map fun i : Fin L.length => L[i] := by
      refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
      simp
    conv_lhs => rw [hL_eq]
    rw [List.map_map]
    rfl
  · intro i
    obtain ⟨hℓ, -, -, -, -, -, hlow, -⟩ := hLprop L[i] (List.getElem_mem i.2)
    simp only [Finset.card_univ, Fintype.card_fin] at hlow
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hpow : (d : ℝ) ≤ (3 : ℝ) ^ (L[i].1 - 1) := by
      rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one] at hlow
      exact hlow
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3) hd_pos hpow
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    have hle : ((L[i].1 - 1 : ℕ) : ℝ) ≤ (L[i].1 : ℝ) := by
      exact_mod_cast Nat.sub_le L[i].1 1
    exact hlog.trans hle
  · intro i; exact (hLprop L[i] (List.getElem_mem i.2)).choose_spec.1
  · intro i; exact (hLprop L[i] (List.getElem_mem i.2)).choose_spec.2.1
  · intro i; exact (hLprop L[i] (List.getElem_mem i.2)).choose_spec.2.2.1
  · intro i j
    obtain ⟨hℓ, -, -, -, hlast, hgeom, hlow, ⟨chain, hch0, hch_last, hch_step⟩⟩ :=
      hLprop L[i] (List.getElem_mem i.2)
    simp only [Finset.card_univ, Fintype.card_fin] at hgeom hlow hch0
    by_cases hj : (j : ℕ) + 1 < L[i].1
    · exact hgeom j hj
    · have hjt : (j : ℕ) < L[i.1].1 := j.2
      have hj' : ¬ (j : ℕ) + 1 < L[i.1].1 := hj
      have hj_eq : j = ⟨L[i].1 - 1, by omega⟩ := by ext; simp; omega
      rw [hj_eq, hlast, Nat.cast_one]
      have hidx : (L[i].1 - 1) + 1 = L[i].1 := by omega
      rw [hidx]
      constructor
      · have hstep : (1 / 3 : ℝ) ^ L[i].1 * d ≤ (1 / 3 : ℝ) ^ (L[i].1 - 1) * d := by
          have : (1 / 3 : ℝ) ^ L[i].1 ≤ (1 / 3 : ℝ) ^ (L[i].1 - 1) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.sub_le _ _)
          gcongr
        exact hstep.trans hlow
      · have h32 := three_halves_pow_succ_le_of_chain (L[i].1 - 1) chain hch_last hch_step
          (Or.inr (hch0.symm ▸ hd))
        rw [hidx, hch0] at h32
        have hmul : (2 / 3 : ℝ) ^ L[i].1 * (3 / 2 : ℝ) ^ L[i].1 = 1 := by
          rw [← mul_pow]; norm_num
        calc (1 : ℝ) = (2 / 3 : ℝ) ^ L[i].1 * (3 / 2 : ℝ) ^ L[i].1 := hmul.symm
          _ ≤ (2 / 3 : ℝ) ^ L[i].1 * (d : ℝ) := by gcongr
  · intro i; exact (hLprop L[i] (List.getElem_mem i.2)).choose_spec.2.2.2.1

end ProductLemma

/-! ### Lemma 9 (`lem:rk-gen-depth`, `main.tex:349-388`) and Theorem 7 (`thm:main-gen-depth`) -/

section UnboundedDepthLowerBound

variable {K : Type*} [Field K]

/-- **Lemma 9 (`lem:rk-gen-depth`, `main.tex:349-355`)**: for `d ≥ 2 ^ 21` and any semantically
set-multilinear formula `F` of leaf size `≤ s` (in particular, node count `≤ s`) on `d` blocks of
size `2 ^ k`, under uniform `w ∈ {k, -k}^d`:
`Pr[relrk_w(F) ≤ s * 2 ^ (-(k * log₂ d / 20))] ≥ 1 - s * d ^ (-log₂ d / 60)`. -/
theorem lemma_rk_gen_depth {N d k s : ℕ} (hd : 2 ^ 21 ≤ d) {blk : Fin N → Fin d}
    (hblk : ∀ i, Fintype.card {x : Fin N // blk x = i} = 2 ^ k)
    {F : SPFormula K N} (hsem : IsSemSetMultilinear blk F)
    (hFsm : MvPolynomial.IsSetMultilinear blk Finset.univ F.polynomial) (hleaf : F.leafSize ≤ s) :
    1 - (s : ℝ) * (d : ℝ) ^ (-(Real.logb 2 d / 60)) ≤
      probUniform (fun σ : Fin d → Bool =>
        relRank blk (wordPos (wordOfSign k σ)) (wordNeg (wordOfSign k σ)) F.polynomial ≤
          (s : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * Real.logb 2 d / 20))) := by
  have hd6 : 6 ≤ d := le_trans (by norm_num) hd
  obtain ⟨t, ht, ℓ, hℓpos, T, P, hpoly, -, hdisj, hU, hPsm, hgeom, hlast⟩ :=
    lemma_prod_ub_depth hd6 hsem hFsm hleaf
  have hbad_sub : ∀ σ : Fin d → Bool,
      ¬ (relRank blk (wordPos (wordOfSign k σ)) (wordNeg (wordOfSign k σ)) F.polynomial ≤
          (s : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * Real.logb 2 d / 20))) →
      ∃ i ∈ (Finset.univ : Finset (Fin t)),
        (∑ j : Fin (ℓ i), |∑ x ∈ T i j, signVal (σ x)| : ℝ) < Real.logb 2 d / 10 := by
    intro σ hbad
    by_contra hall
    push Not at hall
    apply hbad
    rw [hpoly]
    have hblk_w : ∀ a, Fintype.card {x : Fin N // blk x = a} =
        2 ^ (wordOfSign k σ a).natAbs := fun a => by
      rw [natAbs_wordOfSign]; exact hblk a
    calc relRank blk (wordPos (wordOfSign k σ)) (wordNeg (wordOfSign k σ))
          (∑ i : Fin t, ∏ j : Fin (ℓ i), P i j)
        ≤ ∑ i : Fin t, relRank blk (wordPos (wordOfSign k σ)) (wordNeg (wordOfSign k σ))
            (∏ j : Fin (ℓ i), P i j) := relRank_sum_le _ _ _ _
      _ ≤ ∑ _i : Fin t, (2 : ℝ) ^ (-((k : ℝ) * Real.logb 2 d / 20)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hmul_le : relRank blk (wordPos (wordOfSign k σ)) (wordNeg (wordOfSign k σ))
              (∏ j : Fin (ℓ i), P i j) ≤
              ∏ j : Fin (ℓ i), (2 : ℝ) ^ (-(|∑ x ∈ T i j, (wordOfSign k σ x : ℝ)| / 2)) := by
            have h1 := relRank_prod_le (blk := blk) (A := wordPos (wordOfSign k σ))
              (B := wordNeg (wordOfSign k σ)) Finset.univ ((hdisj i).set_pairwise _)
              (fun j _ => hPsm i j) ((hU i).symm ▸ Finset.subset_univ _)
              ((hU i).symm ▸ Finset.subset_univ _)
            refine h1.trans (Finset.prod_le_prod₀ (fun _ _ => relRank_nonneg _ _ _ _) fun j _ => ?_)
            exact relRank_le_two_rpow_abs_sum (wordOfSign k σ) hblk_w (T i j) (P i j)
          refine hmul_le.trans ?_
          rw [← Real.rpow_sum_of_pos two_pos]
          have hsum_eq : ∑ j : Fin (ℓ i), -(|∑ x ∈ T i j, (wordOfSign k σ x : ℝ)| / 2) =
              -((k : ℝ) * (∑ j : Fin (ℓ i), |∑ x ∈ T i j, signVal (σ x)| : ℝ) / 2) := by
            rw [Finset.sum_neg_distrib, ← Finset.sum_div, Finset.mul_sum]
            congr 2
            refine Finset.sum_congr rfl fun j _ => ?_
            have hfac : ∑ x ∈ T i j, (wordOfSign k σ x : ℝ) =
                (k : ℝ) * ∑ x ∈ T i j, (signVal (σ x) : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              exact_mod_cast wordOfSign_eq_mul_signVal k σ x
            rw [hfac, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
          rw [hsum_eq]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have hge := hall i (Finset.mem_univ i)
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          nlinarith
      _ = (t : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * Real.logb 2 d / 20)) := by simp
      _ ≤ (s : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * Real.logb 2 d / 20)) := by
          gcongr
  have hbad_le : probUniform (fun σ : Fin d → Bool =>
      ¬ (relRank blk (wordPos (wordOfSign k σ)) (wordNeg (wordOfSign k σ)) F.polynomial ≤
          (s : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * Real.logb 2 d / 20)))) ≤
      (s : ℝ) * (d : ℝ) ^ (-(Real.logb 2 d / 60)) := by
    calc probUniform (fun σ : Fin d → Bool =>
            ¬ (relRank blk (wordPos (wordOfSign k σ)) (wordNeg (wordOfSign k σ)) F.polynomial ≤
              (s : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * Real.logb 2 d / 20))))
        ≤ probUniform (fun σ : Fin d → Bool =>
            ∃ i ∈ (Finset.univ : Finset (Fin t)),
              (∑ j : Fin (ℓ i), |∑ x ∈ T i j, signVal (σ x)| : ℝ) < Real.logb 2 d / 10) :=
          probUniform_mono hbad_sub
      _ ≤ ∑ i : Fin t, probUniform (fun σ : Fin d → Bool =>
            (∑ j : Fin (ℓ i), |∑ x ∈ T i j, signVal (σ x)| : ℝ) < Real.logb 2 d / 10) :=
          probUniform_exists_le Finset.univ _
      _ ≤ ∑ _i : Fin t, (d : ℝ) ^ (-(Real.logb 2 d / 60)) :=
          Finset.sum_le_sum fun i _ =>
            claim_sum_lb_easy hd (hℓpos i) (T i) (hdisj i) (fun j => (hgeom i j).1) (hlast i)
      _ = (t : ℝ) * (d : ℝ) ^ (-(Real.logb 2 d / 60)) := by simp
      _ ≤ (s : ℝ) * (d : ℝ) ^ (-(Real.logb 2 d / 60)) := by gcongr
  have hnot := probUniform_not (fun σ : Fin d → Bool =>
    relRank blk (wordPos (wordOfSign k σ)) (wordNeg (wordOfSign k σ)) F.polynomial ≤
      (s : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * Real.logb 2 d / 20)))
  linarith

/-- **Theorem 7 (`thm:main-gen-depth`, `main.tex:328-333`)**: for `k ≥ 1`, `2 ^ 241 ≤ d ≤ 2 ^ k`,
any semantically (or syntactically) set-multilinear formula `F` over any field `K` computing
`NW_{2^k, d}` (up to variable renaming `e`) has leaf size (and hence node count) at least
`d ^ (log₂ d / 120)`. -/
theorem thm_main_gen_depth {k d N : ℕ} (hk : 1 ≤ k) (hdn : d ≤ 2 ^ k) (hd : 2 ^ 241 ≤ d)
    (e : Fin N ≃ Fin d × Fin (2 ^ k)) {F : SPFormula K N}
    (hsem : IsSemSetMultilinear (fun v => (e v).1) F)
    (hFP : MvPolynomial.rename e F.polynomial = nwPolyFin K hk hdn) :
    (d : ℝ) ^ (Real.logb 2 d / 120) ≤ (F.leafSize : ℝ) ∧
      (d : ℝ) ^ (Real.logb 2 d / 120) ≤ (F.nodeCount : ℝ) := by
  suffices hleaf : (d : ℝ) ^ (Real.logb 2 d / 120) ≤ (F.leafSize : ℝ) by
    refine ⟨hleaf, hleaf.trans ?_⟩
    have : F.leafSize ≤ F.nodeCount := by
      rw [Formula.nodeCount]
      exact Nat.le_add_left _ _
    exact_mod_cast this
  have hd21 : 2 ^ 21 ≤ d := le_trans (by norm_num) hd
  have hd_ge2 : 2 ≤ d := le_trans (by norm_num) hd
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd_ge2
  set L : ℝ := Real.logb 2 d
  have hLge : (241 : ℝ) ≤ L := by
    calc (241 : ℝ) = Real.logb 2 ((2 : ℝ) ^ ((241 : ℕ) : ℝ)) :=
          (Real.logb_rpow two_pos one_lt_two.ne').symm
      _ ≤ Real.logb 2 d := Real.logb_le_logb_of_le one_lt_two (by positivity)
          (by rw [Real.rpow_natCast]; exact_mod_cast hd)
  have hblk : ∀ i : Fin d, Fintype.card {x : Fin N // (e x).1 = i} = 2 ^ k := fun i => by
    have heq : {x : Fin N // (e x).1 = i} ≃ Fin (2 ^ k) :=
      { toFun := fun x => (e x.1).2
        invFun := fun y => ⟨e.symm (i, y), by simp⟩
        left_inv := fun ⟨x, hx⟩ => by
          apply Subtype.ext
          apply e.injective
          simp [← hx]
        right_inv := fun y => by simp }
    rw [Fintype.card_congr heq, Fintype.card_fin]
  have hFsm : MvPolynomial.IsSetMultilinear (fun v => (e v).1) Finset.univ F.polynomial := by
    have hnw := isSetMultilinear_nwPolyFin (K := K) hk hdn
    rw [← hFP] at hnw
    intro m hm
    have hm' : Finsupp.mapDomain e m ∈ (MvPolynomial.rename e F.polynomial).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_rename_mapDomain e e.injective]
      exact MvPolynomial.mem_support_iff.mp hm
    obtain ⟨x, hx⟩ := hnw _ hm'
    refine ⟨blockChoiceCongr (blk := Prod.fst) (blk' := fun v => (e v).1) e.symm
      (fun _ => by simp) Finset.univ x, ?_⟩
    rw [blockMonomial_blockChoiceCongr, hx, ← Finsupp.mapDomain_comp, Equiv.symm_comp_self,
      Finsupp.mapDomain_id]
  by_contra hlt
  push Not at hlt
  have hlem := lemma_rk_gen_depth hd21 hblk hsem hFsm le_rfl
  have hbad_lt : probUniform (fun σ : Fin d → Bool =>
      ¬ (relRank (fun v => (e v).1) (wordPos (wordOfSign k σ)) (wordNeg (wordOfSign k σ))
          F.polynomial ≤
        (F.leafSize : ℝ) * (2 : ℝ) ^ (-((k : ℝ) * L / 20)))) <
      (d : ℝ) ^ (-(L / 120)) := by
    rw [probUniform_not]
    have hmul : (F.leafSize : ℝ) * (d : ℝ) ^ (-(L / 60)) < (d : ℝ) ^ (-(L / 120)) := by
      calc (F.leafSize : ℝ) * (d : ℝ) ^ (-(L / 60))
          < (d : ℝ) ^ (L / 120) * (d : ℝ) ^ (-(L / 60)) :=
            mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hd_pos _)
        _ = (d : ℝ) ^ (-(L / 120)) := by
            rw [← Real.rpow_add hd_pos]
            congr 1
            ring
    linarith
  have hbal_gt : (d : ℝ) ^ (-(L / 120)) ≤
      probUniform (fun σ : Fin d → Bool =>
        (Finset.univ.filter fun i : Fin d => σ i = true).card = (d + 1) / 2) := by
    refine le_trans ?_ (probUniform_balanced_ge d)
    have h2le : (2 : ℝ) ≤ L / 120 := by linarith
    have hdp : (d : ℝ) + 1 ≤ (d : ℝ) ^ (2 : ℝ) := by
      have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd_ge2
      have : (d : ℝ) ^ (2 : ℝ) = (d : ℝ) * d := by norm_cast; ring
      rw [this]
      nlinarith
    have hpow : (d : ℝ) + 1 ≤ (d : ℝ) ^ (L / 120) :=
      hdp.trans (Real.rpow_le_rpow_of_exponent_le hd1.le h2le)
    rw [Real.rpow_neg hd_pos.le, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hpow
  obtain ⟨σ, hgood, hbal⟩ := exists_and_of_probUniform_lt (hbad_lt.trans_le hbal_gt)
  rw [← relRank_rename (blk' := Prod.fst) e (fun _ => rfl), hFP] at hgood
  have hlow := relRank_nwPolyFin_ge_of_balanced (K := K) hk hdn σ hbal
  have hcomb := hlow.trans hgood
  have hpos_rpow : (0 : ℝ) < (2 : ℝ) ^ (-((k : ℝ) * L / 20)) := by positivity
  have hlower_leaf : (2 : ℝ) ^ ((k : ℝ) * (L / 20 - 1 / 2)) ≤ (F.leafSize : ℝ) := by
    have hsplit : (2 : ℝ) ^ ((k : ℝ) * (L / 20 - 1 / 2)) *
        (2 : ℝ) ^ (-((k : ℝ) * L / 20)) = (2 : ℝ) ^ (-(k : ℝ) / 2) := by
      rw [← Real.rpow_add two_pos]
      congr 1
      ring
    exact le_of_mul_le_mul_right (hsplit.trans_le hcomb) hpos_rpow
  have hexp_ge : L / 120 ≤ L / 20 - 1 / 2 := by linarith
  have hd_le_2k : (d : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hdn
  have hfinal : (d : ℝ) ^ (L / 120) ≤ (F.leafSize : ℝ) := by
    calc (d : ℝ) ^ (L / 120)
        ≤ ((2 : ℝ) ^ (k : ℝ)) ^ (L / 120) :=
          Real.rpow_le_rpow hd_pos.le hd_le_2k (by positivity)
      _ = (2 : ℝ) ^ ((k : ℝ) * (L / 120)) := by rw [← Real.rpow_mul zero_le_two]
      _ ≤ (2 : ℝ) ^ ((k : ℝ) * (L / 20 - 1 / 2)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two
            (mul_le_mul_of_nonneg_left hexp_ge (Nat.cast_nonneg k))
      _ ≤ (F.leafSize : ℝ) := hlower_leaf
  linarith

end UnboundedDepthLowerBound

end Papers.arxiv_2205_00611
