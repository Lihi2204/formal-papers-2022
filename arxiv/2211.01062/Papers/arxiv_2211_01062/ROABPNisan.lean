module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Hu, Dieter van Melkebeek, Andrew
   Morgan, "Polynomial Identity Testing via Evaluation of Rational Functions", arXiv:2211.01062,
   https://arxiv.org/abs/2211.01062, DOI: https://doi.org/10.4086/toc.2024.v020a001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01062.CoeffMatrix

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nisan's Characterization and Homogeneity of ROABPs

This module formalizes Nisan's characterization of ordered ROABP width via coefficient matrix
ranks (`lem.roabp-char`), block-diagonal rank decomposition for homogeneous polynomials, and
lowest-degree homogeneous part width preservation (`lem.roabp-homog`).
-/

public section

open scoped Polynomial BigOperators

namespace Papers.arxiv_2211_01062

open Finset MvPolynomial Cslib.Circuits.Arithmetic


/-! ### ROABPs and Nisan's Characterization (`lem.roabp-char`) -/

section NisanCharacterization

variable {F : Type*} [Field F] {n : ℕ}

/-- Prefix variable set `U_s = {σ(0), …, σ(s-1)}` for a permutation `σ` and cut index `s ≤ n`. -/
@[expose]
def prefixVarSet (σ : Equiv.Perm (Fin n)) (s : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => (σ.symm i : ℕ) < s

/-- Membership characterization for `prefixVarSet`. -/
@[simp]
theorem mem_prefixVarSet {σ : Equiv.Perm (Fin n)} {s : ℕ} {i : Fin n} :
    i ∈ prefixVarSet σ s ↔ (σ.symm i : ℕ) < s := by
  simp [prefixVarSet]

/-- The empty prefix variable set at `s = 0`. -/
@[simp]
theorem prefixVarSet_zero (σ : Equiv.Perm (Fin n)) : prefixVarSet σ 0 = ∅ := by
  ext i; simp

/-- The full prefix variable set at `s = n`. -/
@[simp]
theorem prefixVarSet_eq_univ (σ : Equiv.Perm (Fin n)) : prefixVarSet σ n = Finset.univ := by
  ext i; simp

/-- `p` is computed by a width-`w` ROABP in variable order `σ`: there exist layer matrices
`M : Fin n → Matrix (Fin w) (Fin w) F[X]` and boundary vectors `u, v : Fin w → F` such that
`p = uᵀ · roabpProd M (List.ofFn σ) · v`. -/
@[expose]
def HasOrderedROABP (w : ℕ) (σ : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) F) : Prop :=
  ∃ (M : Fin n → Matrix (Fin w) (Fin w) F[X]) (u v : Fin w → F),
    p = ∑ a : Fin w, ∑ b : Fin w, C (u a) * roabpProd M (List.ofFn σ) a b * C (v b)

/-- `p` is computed by a width-`w` ROABP in some variable order `σ`. -/
@[expose]
def HasROABP (w : ℕ) (p : MvPolynomial (Fin n) F) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), HasOrderedROABP w σ p

/-- Every polynomial computed by an upstream `Cslib.Circuits.Arithmetic.IsROABP w δ` satisfies
`HasROABP w`. -/
theorem hasROABP_of_isROABP {w δ : ℕ} {p : MvPolynomial (Fin n) F} (h : IsROABP w δ p) :
    HasROABP w p := by
  classical
  obtain ⟨l, M, s, t, hnodup, _, rfl⟩ := h
  -- Complete the nodup list `l` to a full permutation `σ` by appending unused variables with `1`.
  let rest : List (Fin n) := (Finset.univ.filter (fun i => i ∉ l)).toList
  have hrest_nodup : rest.Nodup := Finset.nodup_toList _
  have hdisj : ∀ a ∈ l, ∀ b ∈ rest, a ≠ b := by
    intro a ha b hb heq
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hb)).2 (heq ▸ ha)
  have hfull_nodup : (l ++ rest).Nodup := List.nodup_append.mpr ⟨hnodup, hrest_nodup, hdisj⟩
  have hfull_mem : ∀ i : Fin n, i ∈ l ++ rest := fun i => by
    rw [List.mem_append]
    by_cases hi : i ∈ l
    · exact Or.inl hi
    · exact Or.inr (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
  have hfull_len : (l ++ rest).length = n := by
    have hcard : (l ++ rest).toFinset = Finset.univ := by
      ext i
      simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
      exact hfull_mem i
    rw [← List.toFinset_card_of_nodup hfull_nodup, hcard, Finset.card_univ, Fintype.card_fin]
  let f : Fin n → Fin n := fun k => (l ++ rest).get ⟨k.1, hfull_len.symm ▸ k.2⟩
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have := (List.Nodup.get_inj_iff hfull_nodup).mp h
    exact Fin.ext (congrArg (Fin.val : Fin (l ++ rest).length → ℕ) this)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hofFn : List.ofFn σ = l ++ rest := by
    refine List.ext_get (by simp [hfull_len]) fun k h1 h2 => ?_
    simp [σ, f]
  let M' : Fin n → Matrix (Fin w) (Fin w) F[X] := fun i => if i ∈ l then M i else 1
  have hprod_eq : roabpProd M' (List.ofFn σ) = roabpProd M l := by
    rw [hofFn, roabpProd, List.map_append, List.prod_append]
    have hleft : (l.map fun i => (M' i).map (Polynomial.aeval (X i : MvPolynomial (Fin n) F))) =
        l.map fun i => (M i).map (Polynomial.aeval (X i : MvPolynomial (Fin n) F)) :=
      List.map_congr_left fun i hi => by simp [M', hi]
    have hright : (rest.map fun i => (M' i).map
        (Polynomial.aeval (X i : MvPolynomial (Fin n) F))).prod = 1 := by
      have hall : ∀ A ∈ rest.map (fun i => (M' i).map
          (Polynomial.aeval (X i : MvPolynomial (Fin n) F))), A = 1 := by
        intro A hA
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
        have hi_not : i ∉ l := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
        simp only [M', ite_eq_right hi_not]
        ext a b
        simp [Matrix.one_apply, apply_ite]
      exact List.prod_eq_one hall
    rw [hleft, hright, mul_one]
    rfl
  refine ⟨σ, M', fun a => if a = s then 1 else 0, fun b => if b = t then 1 else 0, ?_⟩
  rw [hprod_eq, Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single t]
    · simp
    · intro b _ hb; simp [hb]
    · intro hnot; exact absurd (Finset.mem_univ t) hnot
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha]
  · intro hnot; exact absurd (Finset.mem_univ s) hnot

/-- Every `IsAnyOrderROABP w p` satisfies `HasOrderedROABP w σ p` for every permutation `σ`. -/
theorem hasOrderedROABP_of_isAnyOrderROABP {w : ℕ} {p : MvPolynomial (Fin n) F}
    (h : IsAnyOrderROABP w p) (σ : Equiv.Perm (Fin n)) :
    HasOrderedROABP w σ p := by
  classical
  have hnodup : (List.ofFn σ).Nodup := List.nodup_ofFn.mpr σ.injective
  have hmem : ∀ i : Fin n, i ∈ List.ofFn σ := fun i =>
    List.mem_ofFn.mpr ⟨σ.symm i, σ.apply_symm_apply i⟩
  obtain ⟨M, s, t, rfl⟩ := h (List.ofFn σ) hnodup hmem
  refine ⟨M, fun a => if a = s then 1 else 0, fun b => if b = t then 1 else 0, ?_⟩
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single t]
    · simp
    · intro b _ hb; simp [hb]
    · intro hnot; exact absurd (Finset.mem_univ t) hnot
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha]
  · intro hnot; exact absurd (Finset.mem_univ s) hnot

/-- **Nisan's Characterization of ROABPs** (`lem.roabp-char`, Nisan 1991):
`p` is computed by a width-`w` ROABP in variable order `σ` if and only if for every cut
`s ∈ {0, …, n}`, the variable-split coefficient matrix across `U_s = {σ(0), …, σ(s-1)}` has rank
at most `w`. -/
theorem hasOrderedROABP_iff_coeffMatrixRank_le {w : ℕ} (σ : Equiv.Perm (Fin n))
    (p : MvPolynomial (Fin n) F) :
    HasOrderedROABP w σ p ↔ ∀ s : Fin (n + 1), coeffMatrixRank (prefixVarSet σ s) p ≤ w := by
  classical
  constructor
  · rintro ⟨M, u, v, rfl⟩ s
    rw [coeffMatrixRank_le_iff_splitRankLE]
    let l₁ : List (Fin n) := (List.ofFn σ).take s
    let l₂ : List (Fin n) := (List.ofFn σ).drop s
    have hsplit : roabpProd M (List.ofFn σ) = roabpProd M l₁ * roabpProd M l₂ := by
      rw [roabpProd, ← List.take_append_drop s (List.ofFn σ), List.map_append, List.prod_append]
      rfl
    have hl₁_mem : ∀ i ∈ l₁, i ∈ (prefixVarSet σ s : Set (Fin n)) := fun i hi => by
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hi
      have hlen : l₁.length = s := by
        simp [l₁, List.length_take, Nat.min_eq_left (Nat.le_of_lt_succ s.2)]
      have hks : k < s := hlen ▸ hk
      have hkn : k < n := lt_of_lt_of_le hks (Nat.le_of_lt_succ s.2)
      have hi_eq : σ ⟨k, hkn⟩ = i := by
        simpa [l₁, List.getElem_take, List.getElem_ofFn] using heq
      rw [← hi_eq]
      simp [prefixVarSet, hks]
    have hl₂_mem : ∀ i ∈ l₂, i ∈ (prefixVarSet σ s : Set (Fin n))ᶜ := fun i hi => by
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hi
      have hlen : l₂.length = n - s := by simp [l₂, List.length_drop]
      have hkn : s + k < n := by omega
      have hi_eq : σ ⟨s + k, hkn⟩ = i := by
        simpa [l₂, List.getElem_drop, List.getElem_ofFn] using heq
      rw [← hi_eq]
      simp [prefixVarSet]
    let f : Fin w → MvPolynomial (Fin n) F := fun k =>
      ∑ a : Fin w, C (u a) * roabpProd M l₁ a k
    let g : Fin w → MvPolynomial (Fin n) F := fun k =>
      ∑ b : Fin w, roabpProd M l₂ k b * C (v b)
    refine ⟨f, g, fun k => ?_, fun k => ?_, ?_⟩
    · exact Subalgebra.sum_mem _ fun a _ =>
        Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
          (roabpProd_mem_supported M l₁ hl₁_mem a k)
    · exact Subalgebra.sum_mem _ fun b _ =>
        Subalgebra.mul_mem _ (roabpProd_mem_supported M l₂ hl₂_mem k b)
          (Subalgebra.algebraMap_mem _ _)
    · simp only [hsplit, Matrix.mul_apply, f, g]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      calc ∑ a : Fin w, ∑ b : Fin w, ∑ k : Fin w,
              C (u a) * (roabpProd M l₁ a k * roabpProd M l₂ k b) * C (v b)
          = ∑ a : Fin w, ∑ k : Fin w, ∑ b : Fin w,
              C (u a) * roabpProd M l₁ a k * (roabpProd M l₂ k b * C (v b)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ k : Fin w, ∑ a : Fin w, ∑ b : Fin w,
              C (u a) * roabpProd M l₁ a k * (roabpProd M l₂ k b * C (v b)) := Finset.sum_comm
        _ = ∑ k : Fin w, ∑ b : Fin w, ∑ a : Fin w,
              C (u a) * roabpProd M l₁ a k * (roabpProd M l₂ k b * C (v b)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · intro hrank
    -- For each s : Fin (n + 1), choose a spanning family B s : Fin w → MvPolynomial (Fin n) F
    -- of W s := coeffRowSpace (prefixVarSet σ s) p.
    have hspan_exists : ∀ s : Fin (n + 1),
        ∃ B : Fin w → MvPolynomial (Fin n) F,
          (∀ k, B k ∈ coeffRowSpace (prefixVarSet σ s) p) ∧
          coeffRowSpace (prefixVarSet σ s) p ≤ Submodule.span F (Set.range B) := fun s => by
      have := coeffRowSpace_finite (prefixVarSet σ s) p
      let b := Module.finBasis F (coeffRowSpace (prefixVarSet σ s) p)
      let r := coeffMatrixRank (prefixVarSet σ s) p
      have hr : r ≤ w := hrank s
      let B : Fin w → MvPolynomial (Fin n) F := fun k =>
        if hk : (k : ℕ) < r then (b ⟨k.1, hk⟩ : MvPolynomial (Fin n) F) else 0
      refine ⟨B, fun k => ?_, fun q hq => ?_⟩
      · dsimp only [B]; split_ifs with hk
        · exact (b ⟨k.1, hk⟩).2
        · exact Submodule.zero_mem _
      · have hlin := congrArg Subtype.val (b.sum_repr ⟨q, hq⟩)
        simp only [Submodule.coe_sum, SetLike.val_smul] at hlin
        rw [← hlin]
        refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        refine ⟨⟨j.1, lt_of_lt_of_le j.2 hr⟩, ?_⟩
        simp only [B, dite_eq_left (show j.1 < r from j.2)]
    choose B hB_mem hB_span using hspan_exists
    -- Step 1: Express p ∈ W_0 as a linear combination of B 0.
    have hp_mem_W0 : p ∈ coeffRowSpace (prefixVarSet σ 0) p := by
      have hU0 : prefixVarSet σ 0 = ∅ := by
        ext i; simp [prefixVarSet]
      have hrow0 : coeffRow (prefixVarSet σ 0) p 0 = p := by
        ext m
        rw [coeff_coeffRow, hU0]
        simp
      exact Submodule.subset_span ⟨0, hrow0⟩
    have hu_ex : ∃ u : Fin w → F, p = ∑ a : Fin w, C (u a) * B 0 a := by
      have hmem := hB_span 0 hp_mem_W0
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨u, hu⟩ := hmem
      refine ⟨u, ?_⟩
      rw [← hu]
      refine Finset.sum_congr rfl fun a _ => by rw [MvPolynomial.smul_eq_C_mul]
    obtain ⟨u, hu⟩ := hu_ex
    -- Step 2: At s = n, every B n b is supported on ∅, hence a constant C (v b).
    let v : Fin w → F := fun b => (B ⟨n, Nat.lt_succ_self n⟩ b).coeff 0
    have hBn_eq : ∀ b : Fin w, B ⟨n, Nat.lt_succ_self n⟩ b = C (v b) := fun b => by
      have hUn : prefixVarSet σ n = Finset.univ := by
        ext i; simp [prefixVarSet]
      have hsupp := coeffRowSpace_le_supported (prefixVarSet σ n) p _
        (hB_mem ⟨n, Nat.lt_succ_self n⟩ b)
      ext m
      by_cases hm : m = 0
      · subst hm; simp [v]
      · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm)]
        by_contra hne
        obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
          by_contra hall; push Not at hall; exact hm (Finsupp.ext hall)
        have hi_mem := MvPolynomial.mem_supported.mp hsupp (Finset.mem_coe.mpr
          ((MvPolynomial.mem_vars_iff_mem_support i).mpr
            ⟨m, MvPolynomial.mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hi⟩))
        simp at hi_mem
    -- Step 3: For each s : Fin n, expand B s.castSucc k in X (σ s) with coeffs in W_{s+1}.
    have hstep_coeff : ∀ (s : Fin n) (q : MvPolynomial (Fin n) F) (e : ℕ),
        q ∈ coeffRowSpace (prefixVarSet σ s.1) p →
        patternCoeff (J := {σ s}) (fun _ => e) q ∈ coeffRowSpace (prefixVarSet σ (s.1 + 1)) p := by
      intro s q e hq
      have hUsucc : prefixVarSet σ (s.1 + 1) = insert (σ s) (prefixVarSet σ s.1) := by
        ext i
        simp only [prefixVarSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hlt
          by_cases h : (σ.symm i : ℕ) = s.1
          · exact Or.inl (by rw [← σ.apply_symm_apply i]; exact congrArg σ (Fin.ext h))
          · exact Or.inr (by omega)
        · rintro (rfl | hlt)
          · simp
          · omega
      have hnotmem : σ s ∉ prefixVarSet σ s.1 := by simp [prefixVarSet]
      -- It suffices to prove this on generators `coeffRow (prefixVarSet σ s.1) p mU`.
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
      · rintro _ ⟨mU, rfl⟩
        by_cases hmU_supp : ∀ i ∈ mU.support, i ∈ prefixVarSet σ s.1
        · have heq : patternCoeff (J := {σ s}) (fun _ => e)
              (coeffRow (prefixVarSet σ s.1) p mU) =
              coeffRow (prefixVarSet σ (s.1 + 1)) p (mU + Finsupp.single (σ s) e) := by
            ext mV
            rw [coeff_patternCoeff, coeff_coeffRow]
            have hsum_single : (∑ j : ↥({σ s} : Finset (Fin n)), Finsupp.single j.1 e) =
                Finsupp.single (σ s) e := by
              rw [Finset.sum_eq_single ⟨σ s, Finset.mem_singleton_self _⟩]
              · intro x _ hx; exact absurd (Subtype.ext (Finset.mem_singleton.mp x.2)) hx
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsum_single]
            by_cases hzero : ∀ j ∈ ({σ s} : Finset (Fin n)), mV j = 0
            · rw [ite_eq_left hzero, coeff_coeffRow]
              have hmV_σ : mV (σ s) = 0 := hzero (σ s) (Finset.mem_singleton_self _)
              by_cases hmV_V : ∀ i ∈ mV.support, i ∉ prefixVarSet σ s.1
              · have hmU'_supp : ∀ i ∈ (mU + Finsupp.single (σ s) e).support,
                    i ∈ prefixVarSet σ (s.1 + 1) := fun i hi => by
                  rw [hUsucc, Finset.mem_insert]
                  by_cases his : i = σ s
                  · exact Or.inl his
                  · right
                    apply hmU_supp
                    rw [Finsupp.mem_support_iff, Finsupp.add_apply,
                      Finsupp.single_eq_of_ne his, add_zero] at hi
                    exact Finsupp.mem_support_iff.mpr hi
                have hmV'_supp : ∀ i ∈ mV.support, i ∉ prefixVarSet σ (s.1 + 1) := fun i hi => by
                  rw [hUsucc, Finset.mem_insert, not_or]
                  exact ⟨fun h => (Finsupp.mem_support_iff.mp hi) (h ▸ hmV_σ), hmV_V i hi⟩
                have hmV_plus_supp : ∀ i ∈ (mV + Finsupp.single (σ s) e).support,
                    i ∉ prefixVarSet σ s.1 := fun i hi => by
                  by_cases his : i = σ s
                  · exact his ▸ hnotmem
                  · apply hmV_V
                    rw [Finsupp.mem_support_iff, Finsupp.add_apply,
                      Finsupp.single_eq_of_ne his, add_zero] at hi
                    exact Finsupp.mem_support_iff.mpr hi
                rw [ite_eq_left ⟨hmU_supp, hmV_plus_supp⟩, ite_eq_left ⟨hmU'_supp, hmV'_supp⟩]
                congr 1
                abel
              · rw [ite_eq_right, ite_eq_right]
                · intro h
                  apply hmV_V
                  intro i hi
                  exact fun hiS => h.2 i hi (hUsucc ▸ Finset.mem_insert_of_mem hiS)
                · intro h
                  apply hmV_V
                  intro i hi
                  have hi' : i ∈ (mV + Finsupp.single (σ s) e).support := by
                    rw [Finsupp.mem_support_iff, Finsupp.add_apply]
                    have := Finsupp.mem_support_iff.mp hi; omega
                  exact h.2 i hi'
            · rw [ite_eq_right hzero, coeff_coeffRow, ite_eq_right]
              intro h
              apply hzero
              intro j hj
              rw [Finset.mem_singleton.mp hj]
              by_contra hne
              exact h.2 (σ s) (Finsupp.mem_support_iff.mpr hne)
                (hUsucc ▸ Finset.mem_insert_self _ _)
          rw [heq]
          exact Submodule.subset_span ⟨mU + Finsupp.single (σ s) e, rfl⟩
        · have hrow0 : coeffRow (prefixVarSet σ s.1) p mU = 0 := by
            ext mV; rw [coeff_coeffRow, ite_eq_right (fun h => hmU_supp h.1), mvCoeff_zero]
          rw [hrow0, patternCoeff_zero]
          exact Submodule.zero_mem _
      · rw [patternCoeff_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy; rw [patternCoeff_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx
        have hsmul : patternCoeff (J := {σ s}) (fun _ => e) (c • x) =
            c • patternCoeff (J := {σ s}) (fun _ => e) x := by
          ext m
          rw [MvPolynomial.coeff_smul, coeff_patternCoeff, coeff_patternCoeff]
          split_ifs
          · rw [MvPolynomial.coeff_smul]
          · simp
        rw [hsmul]
        exact Submodule.smul_mem _ _ hx
    have hlayer_exists : ∀ s : Fin n,
        ∃ A : Matrix (Fin w) (Fin w) F[X],
          ∀ k : Fin w,
            B s.castSucc k =
              ∑ j : Fin w, Polynomial.aeval (X (σ s)) (A k j) * B s.succ j := fun s => by
      have hex_row : ∀ k : Fin w,
          ∃ row : Fin w → F[X],
            B s.castSucc k =
              ∑ j : Fin w, Polynomial.aeval (X (σ s)) (row j) * B s.succ j := fun k => by
        let q := B s.castSucc k
        let D := q.totalDegree
        have hex_e : ∀ e : ℕ, ∃ c : Fin w → F,
            patternCoeff (J := {σ s}) (fun _ => e) q = ∑ j : Fin w, C (c j) * B s.succ j := by
          intro e
          have hmem := hB_span s.succ (hstep_coeff s q e (hB_mem s.castSucc k))
          rw [Submodule.mem_span_range_iff_exists_fun] at hmem
          obtain ⟨c, hc⟩ := hmem
          exact ⟨c, by
            rw [← hc]
            exact Finset.sum_congr rfl fun j _ => MvPolynomial.smul_eq_C_mul _ _⟩
        choose c hc using hex_e
        refine ⟨fun j => ∑ e ∈ Finset.range (D + 1), Polynomial.C (c e j) * Polynomial.X ^ e, ?_⟩
        -- Expand q by degree in variable σ s via eq_sum_patternCoeff.
        have hq_exp : q = ∑ e ∈ Finset.range (D + 1),
            patternCoeff (J := {σ s}) (fun _ => e) q * X (σ s) ^ e := by
          conv_lhs => rw [eq_sum_patternCoeff ({σ s} : Finset (Fin n)) q]
          let S := q.support.image (fun m => (fun j : ↥({σ s} : Finset (Fin n)) => m j.1))
          have hS_sub : S ⊆ (Finset.range (D + 1)).image
              (fun e : ℕ => (fun _ : ↥({σ s} : Finset (Fin n)) => e)) := by
            intro d hd
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
            refine Finset.mem_image.mpr ⟨m (σ s), ?_, funext fun ⟨x, hx⟩ => by
              obtain rfl := Finset.mem_singleton.mp hx; rfl⟩
            rw [Finset.mem_range]
            have hle : m (σ s) ≤ m.degree := finsupp_le_degree m (σ s)
            have hdeg : m.degree ≤ D := MvPolynomial.le_totalDegree hm
            omega
          rw [Finset.sum_subset hS_sub]
          · rw [Finset.sum_image (fun e₁ _ e₂ _ h => congrFun h ⟨σ s, Finset.mem_singleton_self _⟩)]
            refine Finset.sum_congr rfl fun e _ => ?_
            congr 1
            rw [Finset.prod_eq_single ⟨σ s, Finset.mem_singleton_self _⟩]
            · intro x _ hx; exact absurd (Subtype.ext (Finset.mem_singleton.mp x.2)) hx
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro d _ hdnot
            have h0 : patternCoeff d q = 0 := by
              by_contra hne
              obtain ⟨m, hm, hmatch⟩ := (patternCoeff_ne_zero_iff d q).mp hne
              exact hdnot (Finset.mem_image.mpr ⟨m, hm, funext fun j => hmatch j⟩)
            rw [h0, zero_mul]
        change q = _
        rw [hq_exp]
        simp_rw [hc, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e _ => by ring
      choose A hA using hex_row
      exact ⟨Matrix.of A, hA⟩
    choose A hA using hlayer_exists
    let M : Fin n → Matrix (Fin w) (Fin w) F[X] := fun i => A (σ.symm i)
    -- Backward induction on r = n - s: B s k = ∑ b, roabpProd M ((List.ofFn σ).drop s) k b * B n b.
    have hind : ∀ (r : ℕ) (hr : r ≤ n) (k : Fin w),
        B ⟨n - r, by omega⟩ k =
          ∑ b : Fin w, roabpProd M ((List.ofFn σ).drop (n - r)) k b *
            B ⟨n, Nat.lt_succ_self n⟩ b := by
      intro r
      induction r with
      | zero =>
        intro _ k
        simp only [Nat.sub_zero, List.drop_eq_nil_of_le (by simp : (List.ofFn σ).length ≤ n),
          roabpProd, List.map_nil, List.prod_nil, Matrix.one_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      | succ r ih =>
        intro hr k
        let s : Fin n := ⟨n - (r + 1), by omega⟩
        have hs_cast : (⟨n - (r + 1), by omega⟩ : Fin (n + 1)) = s.castSucc := rfl
        have hs_succ : s.succ = ⟨n - r, by omega⟩ := Fin.ext (by simp [s]; omega)
        have hdrop : (List.ofFn σ).drop (n - (r + 1)) =
            σ s :: (List.ofFn σ).drop (n - r) := by
          have h1 : n - r = (n - (r + 1)) + 1 := by omega
          rw [h1, ← List.cons_getElem_drop_succ (h := by simp; omega)]
          simp [s]
        rw [hs_cast, hA s k, hdrop, roabpProd, List.map_cons, List.prod_cons]
        simp_rw [hs_succ, ih (by omega), Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [M, Equiv.symm_apply_apply, Matrix.map_apply, roabpProd]
        ring
    refine ⟨M, u, v, ?_⟩
    rw [hu]
    have h0 := hind n le_rfl
    simp only [Nat.sub_self, List.drop_zero] at h0
    have hzero : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
    simp_rw [← hzero, h0, hBn_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **ROABP invariance under variable rescaling**: scaling each variable by `s i` does not
increase ROABP width. -/
theorem hasROABP_scaleVars {w : ℕ} (s : Fin n → F) {p : MvPolynomial (Fin n) F}
    (hp : HasROABP w p) :
    HasROABP w (MvPolynomial.aeval (fun i => C (s i) * X i) p) := by
  obtain ⟨σ, hσ⟩ := hp
  refine ⟨σ, (hasOrderedROABP_iff_coeffMatrixRank_le σ _).mpr fun k => ?_⟩
  exact (coeffMatrixRank_scaleVars_le _ s p).trans
    ((hasOrderedROABP_iff_coeffMatrixRank_le σ p).mp hσ k)

end NisanCharacterization

/-! ### Block-Diagonal Rank Decomposition and Lowest-Degree Homogeneity (`lem.roabp-homog`) -/

section BlockStructure

variable {F : Type*} [Field F] {n : ℕ}

private theorem finsupp_degree_eq_weight {σ : Type*} (m : σ →₀ ℕ) :
    m.degree = Finsupp.weight 1 m := by
  simp [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum]

private theorem finsupp_degree_add {σ : Type*} (m₁ m₂ : σ →₀ ℕ) :
    (m₁ + m₂).degree = m₁.degree + m₂.degree := by
  simp [finsupp_degree_eq_weight, map_add]

/-- The `d`-th `U`-degree block of `p`: sum of monomials of `p` having degree `d` in `U`. -/
@[expose]
noncomputable def splitDegreePart (U : Finset (Fin n)) (d : ℕ) (p : MvPolynomial (Fin n) F) :
    MvPolynomial (Fin n) F :=
  ∑ m ∈ p.support with (m.filter (· ∈ U)).degree = d, monomial m (p.coeff m)

/-- Exact coefficient formula for `splitDegreePart U d p`. -/
theorem coeff_splitDegreePart (U : Finset (Fin n)) (d : ℕ) (p : MvPolynomial (Fin n) F)
    (m : Fin n →₀ ℕ) :
    (splitDegreePart U d p).coeff m = if (m.filter (· ∈ U)).degree = d then p.coeff m else 0 := by
  classical
  simp only [splitDegreePart, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hd : (m.filter (· ∈ U)).degree = d
  · rw [ite_eq_left hd]
    by_cases hm : m ∈ p.support
    · rw [Finset.sum_eq_single m]
      · rw [ite_eq_left rfl]
      · intro m' _ hne; rw [ite_eq_right hne]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hm, hd⟩) hnot
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      refine Finset.sum_eq_zero fun m' hm' => ?_
      rw [ite_eq_right (fun h : m' = m => hm (h ▸ (Finset.mem_filter.mp hm').1))]
  · rw [ite_eq_right hd]
    refine Finset.sum_eq_zero fun m' hm' => ?_
    rw [ite_eq_right (fun h : m' = m => hd (h ▸ (Finset.mem_filter.mp hm').2))]

/-- Exact formula for `coeffRow` of a `splitDegreePart`. -/
theorem coeffRow_splitDegreePart (U : Finset (Fin n)) (d : ℕ) (p : MvPolynomial (Fin n) F)
    (mU : Fin n →₀ ℕ) :
    coeffRow U (splitDegreePart U d p) mU =
      if mU.degree = d then coeffRow U p mU else 0 := by
  ext mV
  rw [coeff_coeffRow]
  by_cases hdeg : mU.degree = d
  · rw [ite_eq_left hdeg, coeff_coeffRow]
    by_cases hcond : (∀ i ∈ mU.support, i ∈ U) ∧ (∀ i ∈ mV.support, i ∉ U)
    · rw [ite_eq_left hcond, ite_eq_left hcond, coeff_splitDegreePart]
      have hfilt : (mU + mV).filter (· ∈ U) = mU := by
        ext i; rw [Finsupp.filter_apply, Finsupp.add_apply]
        by_cases hi : i ∈ U
        · rw [ite_eq_left hi]
          have h0 : mV i = 0 := by
            by_contra h; exact hcond.2 i (Finsupp.mem_support_iff.mpr h) hi
          rw [h0, add_zero]
        · rw [ite_eq_right hi]
          symm
          by_contra h
          exact hi (hcond.1 i (Finsupp.mem_support_iff.mpr h))
      rw [hfilt, ite_eq_left hdeg]
    · rw [ite_eq_right hcond, ite_eq_right hcond]
  · rw [ite_eq_right hdeg, mvCoeff_zero]
    split_ifs with hcond
    · rw [coeff_splitDegreePart]
      have hfilt : (mU + mV).filter (· ∈ U) = mU := by
        ext i; rw [Finsupp.filter_apply, Finsupp.add_apply]
        by_cases hi : i ∈ U
        · rw [ite_eq_left hi]
          have h0 : mV i = 0 := by
            by_contra h; exact hcond.2 i (Finsupp.mem_support_iff.mpr h) hi
          rw [h0, add_zero]
        · rw [ite_eq_right hi]
          symm
          by_contra h
          exact hi (hcond.1 i (Finsupp.mem_support_iff.mpr h))
      rw [hfilt, ite_eq_right hdeg]
    · rfl

/-- For homogeneous `p` of degree `D`, every row `coeffRow U p mU` with `mU.degree = d` is
homogeneous of degree `D - d` (and `0` if `d > D`). -/
theorem coeffRow_isHomogeneous (U : Finset (Fin n)) {D : ℕ} {p : MvPolynomial (Fin n) F}
    (hp : p.IsHomogeneous D) (mU : Fin n →₀ ℕ) :
    (coeffRow U p mU).IsHomogeneous (D - mU.degree) := by
  intro mV hmV
  rw [coeff_coeffRow] at hmV
  split_ifs at hmV with hcond
  · have htot : (mU + mV).degree = D := by rw [finsupp_degree_eq_weight]; exact hp hmV
    have hadd : (mU + mV).degree = mU.degree + mV.degree := finsupp_degree_add mU mV
    rw [← finsupp_degree_eq_weight]
    omega
  · exact absurd rfl hmV

/-- For homogeneous `p` of degree `D`, `coeffRowSpace U (splitDegreePart U d p)` lies in the
`(D - d)`-homogeneous submodule. -/
theorem coeffRowSpace_splitDegreePart_le_homog (U : Finset (Fin n)) {D : ℕ}
    {p : MvPolynomial (Fin n) F} (hp : p.IsHomogeneous D) (d : ℕ) :
    coeffRowSpace U (splitDegreePart U d p) ≤
      MvPolynomial.homogeneousSubmodule (Fin n) F (D - d) := by
  rw [coeffRowSpace_le_iff]
  intro mU
  rw [coeffRow_splitDegreePart]
  split_ifs with hdeg
  · subst hdeg; exact coeffRow_isHomogeneous U hp mU
  · exact Submodule.zero_mem _

/-- **Block-diagonal rank additivity**: for homogeneous `p` of degree `D`,
`rank(C_{U, V}(p)) = ∑_{d=0}^D rank(C_d)`. -/
theorem coeffMatrixRank_homog_eq_sum (U : Finset (Fin n)) {D : ℕ} {p : MvPolynomial (Fin n) F}
    (hp : p.IsHomogeneous D) :
    coeffMatrixRank U p =
      ∑ d ∈ Finset.range (D + 1), coeffMatrixRank U (splitDegreePart U d p) := by
  classical
  have hle_rowSpace : ∀ d : ℕ,
      coeffRowSpace U (splitDegreePart U d p) ≤ coeffRowSpace U p := fun d => by
    rw [coeffRowSpace_le_iff]
    intro mU
    rw [coeffRow_splitDegreePart]
    split_ifs
    · exact Submodule.subset_span ⟨mU, rfl⟩
    · exact Submodule.zero_mem _
  have hsup : coeffRowSpace U p =
      ⨆ d ∈ Finset.range (D + 1), coeffRowSpace U (splitDegreePart U d p) := by
    apply le_antisymm
    · rw [coeffRowSpace_le_iff]
      intro mU
      by_cases hle : mU.degree ≤ D
      · refine Submodule.mem_iSup_of_mem mU.degree (Submodule.mem_iSup_of_mem
          (Finset.mem_range.mpr (by omega)) ?_)
        have heq : coeffRow U p mU = coeffRow U (splitDegreePart U mU.degree p) mU := by
          rw [coeffRow_splitDegreePart, ite_eq_left rfl]
        rw [heq]
        exact Submodule.subset_span ⟨mU, rfl⟩
      · have h0 : coeffRow U p mU = 0 := by
          ext mV
          rw [coeff_coeffRow, mvCoeff_zero]
          split_ifs with hcond
          · by_contra hne
            have htot : (mU + mV).degree = D := by rw [finsupp_degree_eq_weight]; exact hp hne
            have hadd : (mU + mV).degree = mU.degree + mV.degree := finsupp_degree_add mU mV
            omega
          · rfl
        rw [h0]; exact Submodule.zero_mem _
    · exact iSup₂_le fun d _ => hle_rowSpace d
  -- Any block `a ∈ range (D + 1)` is disjoint from the sup of all other blocks `s ⊆ range (D + 1)`.
  have hdisj_of_notMem : ∀ (a : ℕ) (s : Finset ℕ), a ∈ Finset.range (D + 1) →
      s ⊆ Finset.range (D + 1) → a ∉ s →
      Disjoint (coeffRowSpace U (splitDegreePart U a p))
        (⨆ d ∈ s, coeffRowSpace U (splitDegreePart U d p)) := by
    intro a s ha_mem hs_sub ha_not
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    have hxhom : x.IsHomogeneous (D - a) := coeffRowSpace_splitDegreePart_le_homog U hp a hx1
    have hle_ker : (⨆ d ∈ s, coeffRowSpace U (splitDegreePart U d p)) ≤
        LinearMap.ker (MvPolynomial.homogeneousComponent (D - a) :
          MvPolynomial (Fin n) F →ₗ[F] MvPolynomial (Fin n) F) := by
      refine iSup₂_le fun d hd => ?_
      intro z hz
      rw [LinearMap.mem_ker]
      have hzhom : z.IsHomogeneous (D - d) := coeffRowSpace_splitDegreePart_le_homog U hp d hz
      have hdeg_ne : D - d ≠ D - a := by
        have ha_lt := Finset.mem_range.mp ha_mem
        have hd_lt := Finset.mem_range.mp (hs_sub hd)
        have hda : d ≠ a := fun h => ha_not (h ▸ hd)
        omega
      ext m
      rw [MvPolynomial.coeff_homogeneousComponent, mvCoeff_zero]
      split_ifs with hmd
      · by_contra hzm
        rw [finsupp_degree_eq_weight] at hmd
        exact hdeg_ne ((hzhom hzm).symm.trans hmd)
      · rfl
    have h0 : MvPolynomial.homogeneousComponent (D - a) x = 0 := hle_ker hx2
    have hself : MvPolynomial.homogeneousComponent (D - a) x = x := by
      ext m
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases h : x.coeff m = 0
      · simp [h]
      · rw [ite_eq_left (by rw [finsupp_degree_eq_weight]; exact hxhom h)]
    rwa [hself] at h0
  have := coeffRowSpace_finite U p
  rw [coeffMatrixRank_eq_finrank, hsup]
  have hfin_sum : ∀ (S : Finset ℕ), S ⊆ Finset.range (D + 1) →
      Module.finrank F (↥(⨆ d ∈ S, coeffRowSpace U (splitDegreePart U d p))) =
        ∑ d ∈ S, coeffMatrixRank U (splitDegreePart U d p) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have hbot : (⨆ d ∈ (∅ : Finset ℕ), coeffRowSpace U (splitDegreePart U d p)) = ⊥ := by
        simp
      rw [hbot, finrank_bot, Finset.sum_empty]
    | insert a s ha ih =>
      intro hsub
      have ha_mem : a ∈ Finset.range (D + 1) := hsub (Finset.mem_insert_self a s)
      have hs_sub : s ⊆ Finset.range (D + 1) := (Finset.subset_insert a s).trans hsub
      rw [Finset.sum_insert ha, ← ih hs_sub]
      have hsup_ins : (⨆ d ∈ insert a s, coeffRowSpace U (splitDegreePart U d p)) =
          coeffRowSpace U (splitDegreePart U a p) ⊔
            ⨆ d ∈ s, coeffRowSpace U (splitDegreePart U d p) := by
        apply le_antisymm
        · refine iSup₂_le fun d hd => ?_
          rcases Finset.mem_insert.mp hd with rfl | hds
          · exact le_sup_left
          · exact le_sup_of_le_right (le_iSup₂_of_le d hds le_rfl)
        · refine sup_le (le_iSup₂_of_le a (Finset.mem_insert_self a s) le_rfl) ?_
          exact iSup₂_le fun d hd => le_iSup₂_of_le d (Finset.mem_insert_of_mem hd) le_rfl
      rw [hsup_ins]
      have hdisj := hdisj_of_notMem a s ha_mem hs_sub ha
      have : Module.Finite F (coeffRowSpace U (splitDegreePart U a p)) :=
        coeffRowSpace_finite U (splitDegreePart U a p)
      have hle_s : (⨆ d ∈ s, coeffRowSpace U (splitDegreePart U d p)) ≤ coeffRowSpace U p :=
        iSup₂_le fun d _ => hle_rowSpace d
      have : Module.Finite F (↥(⨆ d ∈ s, coeffRowSpace U (splitDegreePart U d p))) :=
        Module.Finite.of_injective (Submodule.inclusion hle_s) (Submodule.inclusion_injective hle_s)
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq
        (coeffRowSpace U (splitDegreePart U a p))
        (⨆ d ∈ s, coeffRowSpace U (splitDegreePart U d p))
      rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
      exact hadd
  exact hfin_sum (Finset.range (D + 1)) Subset.rfl

/-- **Ingredient 1**: for homogeneous `p` of degree `D`, `rank(C)` is at least the number of
nonzero blocks `C_d`. -/
theorem card_nonzero_blocks_le_coeffMatrixRank (U : Finset (Fin n)) {D : ℕ}
    {p : MvPolynomial (Fin n) F} (hp : p.IsHomogeneous D)
    [DecidablePred fun d => splitDegreePart U d p ≠ 0] :
    ((Finset.range (D + 1)).filter fun d => splitDegreePart U d p ≠ 0).card ≤
      coeffMatrixRank U p := by
  rw [coeffMatrixRank_homog_eq_sum U hp]
  calc ((Finset.range (D + 1)).filter fun d => splitDegreePart U d p ≠ 0).card
      = ∑ _d ∈ (Finset.range (D + 1)).filter (fun d => splitDegreePart U d p ≠ 0), 1 := by simp
    _ ≤ ∑ d ∈ (Finset.range (D + 1)).filter (fun d => splitDegreePart U d p ≠ 0),
          coeffMatrixRank U (splitDegreePart U d p) :=
        Finset.sum_le_sum fun d hd => one_le_coeffMatrixRank U (Finset.mem_filter.mp hd).2
    _ ≤ ∑ d ∈ Finset.range (D + 1), coeffMatrixRank U (splitDegreePart U d p) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Zeroing out blocks does not increase `coeffMatrixRank` for homogeneous polynomials. -/
theorem coeffMatrixRank_filter_blocks_le (U : Finset (Fin n)) {D : ℕ}
    {p : MvPolynomial (Fin n) F} (hp : p.IsHomogeneous D) (P : ℕ → Prop) [DecidablePred P] :
    coeffMatrixRank U (∑ d ∈ (Finset.range (D + 1)).filter P, splitDegreePart U d p) ≤
      coeffMatrixRank U p := by
  let p' := ∑ d ∈ (Finset.range (D + 1)).filter P, splitDegreePart U d p
  have hp'_hom : p'.IsHomogeneous D := by
    refine Submodule.sum_mem (MvPolynomial.homogeneousSubmodule (Fin n) F D) fun d _ => ?_
    intro m hm
    rw [coeff_splitDegreePart] at hm
    split_ifs at hm with h
    · exact hp hm
    · exact absurd rfl hm
  rw [coeffMatrixRank_homog_eq_sum U hp'_hom, coeffMatrixRank_homog_eq_sum U hp]
  refine Finset.sum_le_sum fun d hd => ?_
  have hpart : splitDegreePart U d p' = if P d then splitDegreePart U d p else 0 := by
    ext m
    rw [coeff_splitDegreePart, MvPolynomial.coeff_sum]
    by_cases hmd : (m.filter (· ∈ U)).degree = d
    · rw [ite_eq_left hmd]
      by_cases hPd : P d
      · rw [ite_eq_left hPd, coeff_splitDegreePart, ite_eq_left hmd]
        rw [Finset.sum_eq_single d]
        · rw [coeff_splitDegreePart, ite_eq_left hmd]
        · intro d' _ hne; rw [coeff_splitDegreePart, ite_eq_right (hmd ▸ hne.symm)]
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hd, hPd⟩) hnot
      · rw [ite_eq_right hPd, mvCoeff_zero]
        refine Finset.sum_eq_zero fun d' hd' => ?_
        have hne : d' ≠ d := fun h => hPd (h ▸ (Finset.mem_filter.mp hd').2)
        rw [coeff_splitDegreePart, ite_eq_right (hmd ▸ hne.symm)]
    · rw [ite_eq_right hmd]
      split_ifs <;> simp [coeff_splitDegreePart, hmd]
  rw [hpart]
  split_ifs
  · exact le_rfl
  · rw [(coeffMatrixRank_eq_zero_iff U 0).mpr rfl]; exact Nat.zero_le _

/-- The lowest degree of any monomial in a nonzero polynomial `p` (`0` if `p = 0`). -/
@[expose]
noncomputable def lowestHomogDeg (p : MvPolynomial (Fin n) F) : ℕ :=
  if h : p.support.Nonempty then
    (p.support.image Finsupp.degree).min' (h.image _)
  else 0

/-- The lowest-degree homogeneous part `p_↓` of `p` (`lem.roabp-homog`). -/
@[expose]
noncomputable def lowestHomogPart (p : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  MvPolynomial.homogeneousComponent (lowestHomogDeg p) p

/-- Every monomial in `p.support` has degree at least `lowestHomogDeg p`. -/
theorem lowestHomogDeg_le_degree {p : MvPolynomial (Fin n) F} {m : Fin n →₀ ℕ}
    (hm : m ∈ p.support) :
    lowestHomogDeg p ≤ m.degree := by
  have hne : p.support.Nonempty := ⟨m, hm⟩
  simp only [lowestHomogDeg, dite_eq_left hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem Finsupp.degree hm)

/-- If `p ≠ 0`, its lowest-degree homogeneous part `lowestHomogPart p` is nonzero. -/
theorem lowestHomogPart_ne_zero {p : MvPolynomial (Fin n) F} (hp : p ≠ 0) :
    lowestHomogPart p ≠ 0 := by
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  have hmin_mem : lowestHomogDeg p ∈ p.support.image Finsupp.degree := by
    simp only [lowestHomogDeg, dite_eq_left hne]
    exact Finset.min'_mem _ _
  obtain ⟨m, hm, hdeg⟩ := Finset.mem_image.mp hmin_mem
  intro h0
  have hc := congrArg (fun q => q.coeff m) h0
  rw [lowestHomogPart, MvPolynomial.coeff_homogeneousComponent, ite_eq_left hdeg,
    mvCoeff_zero] at hc
  exact MvPolynomial.mem_support_iff.mp hm hc

/-- `lowestHomogPart p` is homogeneous of degree `lowestHomogDeg p`. -/
theorem lowestHomogPart_isHomogeneous (p : MvPolynomial (Fin n) F) :
    (lowestHomogPart p).IsHomogeneous (lowestHomogDeg p) :=
  MvPolynomial.homogeneousComponent_isHomogeneous _ p

/-- **Lower bound on rank via lowest-degree homogeneous part**:
`rank(C_{U, V}(p_↓)) ≤ rank(C_{U, V}(p))`. -/
theorem coeffMatrixRank_lowestHomogPart_le (U : Finset (Fin n)) (p : MvPolynomial (Fin n) F) :
    coeffMatrixRank U (lowestHomogPart p) ≤ coeffMatrixRank U p := by
  classical
  by_cases hp : p = 0
  · subst hp
    have h0 : lowestHomogPart (0 : MvPolynomial (Fin n) F) = 0 := by
      simp [lowestHomogPart]
    rw [h0]
  let D := lowestHomogDeg p
  let pLo := lowestHomogPart p
  have hpLo_hom : pLo.IsHomogeneous D := lowestHomogPart_isHomogeneous p
  rw [coeffMatrixRank_homog_eq_sum U hpLo_hom]
  -- For each d ∈ 0..D, pick r_d = rank(block d of pLo) row indices mU of degree d whose
  -- pLo-rows are linearly independent.
  have hchoose : ∀ d : Fin (D + 1),
      ∃ rows : Fin (coeffMatrixRank U (splitDegreePart U d.1 pLo)) → (Fin n →₀ ℕ),
        (∀ j, (rows j).degree = d.1) ∧
        LinearIndependent F (fun j => coeffRow U pLo (rows j)) := fun d => by
    let Sfin : Finset (Fin n →₀ ℕ) :=
      (pLo.support.image (fun m => m.filter (· ∈ U))).filter (fun mU => mU.degree = d.1)
    have hgen : coeffRowSpace U (splitDegreePart U d.1 pLo) =
        Submodule.span F ((coeffRow U pLo) '' (Sfin : Set (Fin n →₀ ℕ))) := by
      rw [coeffRowSpace_eq_span_range]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨mU, rfl⟩
        rw [coeffRow_splitDegreePart]
        split_ifs with hdeg
        · by_cases hmU : mU ∈ pLo.support.image (fun m => m.filter (· ∈ U))
          · exact Submodule.subset_span ⟨mU, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmU, hdeg⟩),
              rfl⟩
          · rw [coeffRow_eq_zero_of_notMem_image U pLo hmU]
            exact Submodule.zero_mem _
        · exact Submodule.zero_mem _
      · rw [Submodule.span_le]
        rintro _ ⟨mU, hmU, rfl⟩
        have hdeg : mU.degree = d.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hmU)).2
        have heq : coeffRow U pLo mU = coeffRow U (splitDegreePart U d.1 pLo) mU := by
          rw [coeffRow_splitDegreePart, ite_eq_left hdeg]
        rw [heq]; exact Submodule.subset_span ⟨mU, rfl⟩
    have := coeffRowSpace_finite U (splitDegreePart U d.1 pLo)
    -- Extract a maximal linearly independent subset of `coeffRow U pLo '' Sfin` (a finite basis).
    obtain ⟨t, ht_sub, hspan_t, hli_t⟩ :=
      exists_linearIndependent F ((coeffRow U pLo) '' (Sfin : Set (Fin n →₀ ℕ)))
    have ht_fin : t.Finite := ((Finset.finite_toSet Sfin).image _).subset ht_sub
    have : Fintype t := ht_fin.fintype
    have hsp : Submodule.span F t = coeffRowSpace U (splitDegreePart U d.1 pLo) := by
      rw [hgen, hspan_t]
    let b : Module.Basis t F (coeffRowSpace U (splitDegreePart U d.1 pLo)) :=
      Module.Basis.mk (v := fun x : t => ⟨x.1, hsp ▸ Submodule.subset_span x.2⟩)
        (by
          rw [linearIndependent_iff'] at hli_t ⊢
          intro s g hsum i hi
          exact hli_t s g (by simpa using congrArg Subtype.val hsum) i hi)
        (by
          rw [top_le_iff]
          ext ⟨x, hx⟩
          simp only [Submodule.mem_top, iff_true]
          have hmem_t : x ∈ Submodule.span F t := hsp.symm ▸ hx
          have haux : ∀ y ∈ Submodule.span F t,
              ∀ hy : y ∈ coeffRowSpace U (splitDegreePart U d.1 pLo),
                (⟨y, hy⟩ : coeffRowSpace U (splitDegreePart U d.1 pLo)) ∈
                  Submodule.span F (Set.range fun z : t =>
                    (⟨z.1, hsp ▸ Submodule.subset_span z.2⟩ :
                      coeffRowSpace U (splitDegreePart U d.1 pLo))) := by
            intro y hy
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
            · intro z hz _
              exact Submodule.subset_span ⟨⟨z, hz⟩, rfl⟩
            · intro _; exact Submodule.zero_mem _
            · intro y₁ y₂ hy₁ hy₂ ih₁ ih₂ _
              exact Submodule.add_mem _ (ih₁ (hsp ▸ hy₁)) (ih₂ (hsp ▸ hy₂))
            · intro c y₁ hy₁ ih₁ _
              exact Submodule.smul_mem _ c (ih₁ (hsp ▸ hy₁))
          exact haux x hmem_t hx)
    have hcard : Fintype.card t = coeffMatrixRank U (splitDegreePart U d.1 pLo) :=
      (Module.finrank_eq_card_basis b).symm
    let e : Fin (coeffMatrixRank U (splitDegreePart U d.1 pLo)) ≃ t :=
      (Fintype.equivFinOfCardEq hcard).symm
    -- Pick a preimage mU ∈ Sfin for each x ∈ t.
    have hpre : ∀ x : t, ∃ mU ∈ Sfin, coeffRow U pLo mU = x.1 := fun x => by
      obtain ⟨mU, hmU, heq⟩ := ht_sub x.2
      exact ⟨mU, Finset.mem_coe.mp hmU, heq⟩
    choose pre hpre_S hpre_eq using hpre
    refine ⟨fun j => pre (e j), fun j => (Finset.mem_filter.mp (hpre_S (e j))).2, ?_⟩
    have hcomp : (fun j => coeffRow U pLo (pre (e j))) = (fun x : t => x.1) ∘ e :=
      funext fun j => hpre_eq (e j)
    rw [hcomp]
    exact hli_t.comp e e.injective
  choose rows hrows_deg hrows_li using hchoose
  -- Show the combined family `{coeffRow U p (rows d j)}` over `Σ d, Fin (r d)` is linearly
  -- independent in `coeffRowSpace U p`!
  let ι := Σ d : Fin (D + 1), Fin (coeffMatrixRank U (splitDegreePart U d.1 pLo))
  let vec : ι → coeffRowSpace U p := fun idx =>
    ⟨coeffRow U p (rows idx.1 idx.2), Submodule.subset_span ⟨rows idx.1 idx.2, rfl⟩⟩
  have hli_all : LinearIndependent F vec := by
    rw [linearIndependent_iff']
    intro s c hsum
    by_contra hnotall
    push Not at hnotall
    -- Let `dMax` be the maximum `d` with some `(d, j) ∈ s` having `c (d, j) ≠ 0`.
    let active : Finset (Fin (D + 1)) := (s.filter (fun idx => c idx ≠ 0)).image Sigma.fst
    have hact_ne : active.Nonempty := by
      obtain ⟨idx, hidx, hcne⟩ := hnotall
      exact ⟨idx.1, Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr ⟨hidx, hcne⟩, rfl⟩⟩
    let dMax : Fin (D + 1) := active.max' hact_ne
    have hdMax_mem : dMax ∈ active := Finset.max'_mem active hact_ne
    -- Take the degree `(D - dMax)` homogeneous component of the linear relation.
    have hval0 : ∑ idx ∈ s, c idx • coeffRow U p (rows idx.1 idx.2) = 0 := by
      simpa [vec] using congrArg Subtype.val hsum
    have hcomp0 := congrArg (MvPolynomial.homogeneousComponent (D - dMax.1)) hval0
    rw [map_zero, map_sum] at hcomp0
    -- Compute each term's homogeneous component of degree `D - dMax`:
    -- * For idx.1 > dMax: c idx = 0.
    -- * For idx.1 < dMax: every monomial of coeffRow U p (rows idx.1 idx.2) has degree > D - dMax.
    -- * For idx.1 = dMax: component = c idx • coeffRow U pLo (rows dMax idx.2).
    have hterm : ∀ idx ∈ s,
        MvPolynomial.homogeneousComponent (D - dMax.1) (c idx • coeffRow U p (rows idx.1 idx.2)) =
          if h : idx.1 = dMax then
            c idx • coeffRow U pLo (rows dMax (h ▸ idx.2))
          else 0 := fun idx hidx => by
      rw [map_smul]
      rcases idx with ⟨d, j⟩
      dsimp only
      by_cases heq : d = dMax
      · subst heq
        rw [dite_eq_left rfl]
        congr 1
        ext mV
        rw [MvPolynomial.coeff_homogeneousComponent, coeff_coeffRow, coeff_coeffRow]
        by_cases hcond : (∀ i ∈ (rows dMax j).support, i ∈ U) ∧ (∀ i ∈ mV.support, i ∉ U)
        · rw [ite_eq_left hcond, ite_eq_left hcond]
          have hdeg_row : (rows dMax j).degree = dMax.1 := hrows_deg dMax j
          have hdeg_add : (rows dMax j + mV).degree = dMax.1 + mV.degree := by
            rw [finsupp_degree_add, hdeg_row]
          by_cases hmV : mV.degree = D - dMax.1
          · rw [ite_eq_left hmV]
            dsimp only [pLo, lowestHomogPart]
            rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left (by omega)]
          · rw [ite_eq_right hmV]
            dsimp only [pLo, lowestHomogPart]
            rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_right (by omega)]
        · rw [ite_eq_right hcond, ite_eq_right hcond]
          split_ifs <;> rfl
      · rw [dite_eq_right heq]
        by_cases hlt : d < dMax
        · suffices h0 : MvPolynomial.homogeneousComponent (D - dMax.1)
              (coeffRow U p (rows d j)) = 0 by rw [h0, smul_zero]
          ext mV
          rw [MvPolynomial.coeff_homogeneousComponent, mvCoeff_zero]
          split_ifs with hmV
          · rw [coeff_coeffRow]
            split_ifs with hcond
            · by_contra hne
              have hle := lowestHomogDeg_le_degree (MvPolynomial.mem_support_iff.mpr hne)
              have hadd : (rows d j + mV).degree = d.1 + mV.degree := by
                rw [finsupp_degree_add, hrows_deg]
              have hlt' : d.1 < dMax.1 := hlt
              have hdMax_lt : dMax.1 < D + 1 := dMax.2
              omega
            · rfl
          · rfl
        · have hc0 : c ⟨d, j⟩ = 0 := by
            by_contra hcne
            have hmem : d ∈ active :=
              Finset.mem_image.mpr ⟨⟨d, j⟩, Finset.mem_filter.mpr ⟨hidx, hcne⟩, rfl⟩
            have hle := Finset.le_max' active d hmem
            exact hlt (lt_of_le_of_ne hle heq)
          rw [hc0, zero_smul]
    -- Restrict sum to fibers over `dMax`.
    let sMax : Finset (Fin (coeffMatrixRank U (splitDegreePart U dMax.1 pLo))) :=
      Finset.univ.filter fun j => (⟨dMax, j⟩ : ι) ∈ s
    have hsum_dMax : ∑ j ∈ sMax, c ⟨dMax, j⟩ • coeffRow U pLo (rows dMax j) = 0 := by
      rw [← hcomp0]
      symm
      rw [Finset.sum_congr rfl hterm]
      rw [← Finset.sum_subset (Finset.filter_subset (fun idx : ι => idx.1 = dMax) s) (by
        intro idx hidx hnot
        have hne : idx.1 ≠ dMax := fun h => hnot (Finset.mem_filter.mpr ⟨hidx, h⟩)
        rw [dite_eq_right hne])]
      refine Finset.sum_bij (fun idx hidx => (Finset.mem_filter.mp hidx).2 ▸ idx.2) ?_ ?_ ?_ ?_
      · intro idx hidx
        obtain ⟨hidx_s, heq⟩ := Finset.mem_filter.mp hidx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        cases idx with
        | mk d j =>
          dsimp only at heq ⊢
          subst heq
          exact hidx_s
      · intro idx₁ h₁ idx₂ h₂ h
        cases idx₁ with | mk d₁ j₁ =>
        cases idx₂ with | mk d₂ j₂ =>
        have hd₁ : d₁ = dMax := (Finset.mem_filter.mp h₁).2
        have hd₂ : d₂ = dMax := (Finset.mem_filter.mp h₂).2
        subst hd₁ hd₂
        exact Sigma.ext rfl (heq_of_eq (by simpa using h))
      · intro j hj
        refine ⟨⟨dMax, j⟩, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, rfl⟩, rfl⟩
      · intro idx hidx
        have heq : idx.1 = dMax := (Finset.mem_filter.mp hidx).2
        cases idx with | mk d j =>
        dsimp only at heq ⊢
        subst heq
        simp
    have hzero_j := linearIndependent_iff'.mp (hrows_li dMax) sMax (fun j => c ⟨dMax, j⟩) hsum_dMax
    obtain ⟨idx, hidx_filt, hidx_fst⟩ := Finset.mem_image.mp hdMax_mem
    obtain ⟨hidx_s, hcne⟩ := Finset.mem_filter.mp hidx_filt
    cases idx with | mk d j =>
    dsimp only at hidx_fst
    subst hidx_fst
    exact hcne (hzero_j j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_s⟩))
  have := coeffRowSpace_finite U p
  have hcard_le : Fintype.card ι ≤ coeffMatrixRank U p :=
    hli_all.fintype_card_le_finrank
  have hcard_eq : Fintype.card ι =
      ∑ d ∈ Finset.range (D + 1), coeffMatrixRank U (splitDegreePart U d pLo) := by
    simp only [ι, Fintype.card_sigma, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun d => coeffMatrixRank U (splitDegreePart U d pLo))]
  exact hcard_eq ▸ hcard_le

/-- **Homogeneity of ROABPs** (`lem.roabp-homog`): if `p` is computed by a width-`w` ROABP in
variable order `σ`, then so is its lowest-degree homogeneous part `lowestHomogPart p`. -/
theorem hasOrderedROABP_lowestHomogPart {w : ℕ} {σ : Equiv.Perm (Fin n)}
    {p : MvPolynomial (Fin n) F} (hp : HasOrderedROABP w σ p) :
    HasOrderedROABP w σ (lowestHomogPart p) := by
  rw [hasOrderedROABP_iff_coeffMatrixRank_le] at hp ⊢
  intro s
  exact (coeffMatrixRank_lowestHomogPart_le _ p).trans (hp s)

/-- **Homogeneity of ROABPs (existential variable order)** (`lem.roabp-homog`). -/
theorem hasROABP_lowestHomogPart {w : ℕ} {p : MvPolynomial (Fin n) F} (hp : HasROABP w p) :
    HasROABP w (lowestHomogPart p) :=
  let ⟨σ, hσ⟩ := hp
  ⟨σ, hasOrderedROABP_lowestHomogPart hσ⟩

end BlockStructure

end Papers.arxiv_2211_01062
