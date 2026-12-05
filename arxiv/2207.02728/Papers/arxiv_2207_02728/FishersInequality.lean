module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chelsea Edmonds and Lawrence C. Paulson, "Formalising Fisher's Inequality: Formal Linear Algebraic
Proof Techniques in Combinatorics", arXiv:2207.02728 (v1, ITP 2022, DOI 10.4230/LIPIcs.ITP.2022.11),
https://arxiv.org/abs/2207.02728. Original paper copyright (c) 2022 Chelsea Edmonds and
Lawrence C. Paulson, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Papers.arxiv_2207_02728.DesignAlgebra
public import Papers.arxiv_2207_02728.DualSystems
public import Papers.arxiv_2207_02728.LinearMethods

/-!
# Variations of Fisher's Inequality (`arXiv:2207.02728v1`, Sections 6.2–6.5)

Formalization of Sections 6.2–6.5 of Edmonds and Paulson (2022), `arXiv:2207.02728v1`, applying
the rank argument and linear algebra bound method from `Papers.arxiv_2207_02728.LinearMethods`
together with the incidence matrix, design algebra, and dual-system framework from
`Papers.arxiv_2207_02728.{Defs,IncidenceMatrices,DesignAlgebra,DualSystems}` to prove:

1. **Uniform Fisher's inequality** (Section 6.2, Theorem 6): `Vs.length ≤ Bs.length` for any
   ordered `(k, lam)`-BIBD with `1 ≤ lam` and `2 ≤ Vs.length` (or `Bs ≠ []`), proved directly
   via the real incidence matrix `incMatOf` and `rank_argument_det_fin` + `det_gram_uniform`.
2. **The Odd Town theorem** (Section 6.3, Theorem 7): `Bs.length ≤ Vs.length` for ordered
   incidence systems with odd block sizes and even pairwise intersections (`IsOddTown`), proved
   via `lift01Mat` over `ZMod 2` and `lin_bound_argument_fin`, together with the `Finset.range n`
   set-family formulation.
3. **Generalised Fisher's inequality** (Section 6.4, Theorem 8): `Bs.length ≤ Vs.length` for
   simple ordered constant-intersection designs (`IsOrderedDesign`, `IsSimpleBlocks`,
   `IsConstIntersect`) via `sum_split_coeffs_0`, `lift01Mat` over `ℝ`, and
   `lin_bound_argument_fin`, plus the textbook `{1, ..., n}` (`Finset.Icc 1 n`) and finite-type
   `Finset` formulations.
4. **Dual of generalised Fisher's inequality** (Section 6.5): `Vs.length ≤ Bs.length` for
   incomplete pairwise balanced designs (`IsPairwiseBalanced`, `IsIncompleteBlocks`) with `0 < lam`
   and `2 ≤ Vs.length` (or `Bs ≠ []`), obtained by applying generalised Fisher's inequality to the
   dual design, together with its deduction of uniform Fisher's inequality on BIBDs.
5. **Concrete intended-domain witnesses**: non-degenerate Section 6 witnesses (Fano plane
   `(7, 3, 1)`-BIBD, sharp `4`-block Odd Town on `Fin 4`, non-uniform `{1}`-intersecting family,
   non-uniform PBD on `Fin 4`, `(4, 2, 1)`-BIBD, and `Fin 3` triangle family).

## Main declarations (all in `Papers.arxiv_2207_02728`)

- **Uniform Fisher's inequality**: `Papers.arxiv_2207_02728.IsBIBD.points_le_blocks_rank`,
  `Papers.arxiv_2207_02728.IsBIBD.points_le_blocks_of_nonempty_blocks`,
  `Papers.arxiv_2207_02728.IsBIBD.points_le_blocks_of_dual`.
- **Odd Town**: `Papers.arxiv_2207_02728.IsOddTown.blocks_le_points`,
  `Papers.arxiv_2207_02728.odd_town_indexed_range`,
  `Papers.arxiv_2207_02728.odd_town_finset_range`.
- **Generalised Fisher's inequality**: `Papers.arxiv_2207_02728.sum_split_coeffs_0`,
  `Papers.arxiv_2207_02728.IsConstIntersect.blocks_le_points`,
  `Papers.arxiv_2207_02728.generalized_fishers_indexed_Icc`,
  `Papers.arxiv_2207_02728.generalized_fishers_finset`.
- **Dual generalised Fisher's inequality**:
  `Papers.arxiv_2207_02728.IsPairwiseBalanced.points_le_blocks`,
  `Papers.arxiv_2207_02728.IsPairwiseBalanced.points_le_blocks_of_nonempty_blocks`.
- **Concrete witnesses**: `Papers.arxiv_2207_02728.fanoPoints`,
  `Papers.arxiv_2207_02728.fanoBlocks`, `Papers.arxiv_2207_02728.oddTownFourPoints`,
  `Papers.arxiv_2207_02728.oddTownFourBlocks`, `Papers.arxiv_2207_02728.nonunifConstPoints`,
  `Papers.arxiv_2207_02728.nonunifConstBlocks`, `Papers.arxiv_2207_02728.nonunifPBDPoints`,
  `Papers.arxiv_2207_02728.nonunifPBDBlocks`, `Papers.arxiv_2207_02728.k4Points`,
  `Papers.arxiv_2207_02728.k4Blocks`, `Papers.arxiv_2207_02728.triPoints`, and
  `Papers.arxiv_2207_02728.triBlocks`.
- **Non-vacuity theorems**: `Papers.arxiv_2207_02728.witness_bibd_and_constIntersect`,
  `Papers.arxiv_2207_02728.witness_section6_joint_nonvacuity`.

## Source correspondence

- Sec. 6.2 (`uniform_fishers.tex`, Theorem 6): `IsBIBD.points_le_blocks_rank`,
  `IsBIBD.points_le_blocks_of_nonempty_blocks`.
- Sec. 6.3 (`odd_town_proof.tex`, Theorem 7): `IsOddTown.blocks_le_points`,
  `odd_town_indexed_range`, `odd_town_finset_range`.
- Sec. 6.4 (`generalised_fishers.tex`, Theorem 8): `sum_split_coeffs_0`,
  `IsConstIntersect.blocks_le_points`, `generalized_fishers_indexed_Icc`,
  `generalized_fishers_finset`.
- Sec. 6.5 (`fishers_dual.tex`): `IsPairwiseBalanced.points_le_blocks`,
  `IsPairwiseBalanced.points_le_blocks_of_nonempty_blocks`, `IsBIBD.points_le_blocks_of_dual`.
-/

public section

namespace Papers.arxiv_2207_02728

open Matrix

/-! ### Uniform Fisher's Inequality (Section 6.2) -/

section UniformFishers

/-- Uniform Fisher's Inequality (`uniform_fishers.tex`): in an ordered `(k, lam)`-BIBD with
`2 ≤ Vs.length` and `1 ≤ lam`, `Vs.length ≤ Bs.length`, proved via `det_gram_uniform` and
`rank_argument_det_fin` on the lifted real incidence matrix. -/
theorem IsBIBD.points_le_blocks_rank {α : Type*} {Vs : List α} {Bs : List (Finset α)}
    {k lam : ℕ} [IsBIBD Vs Bs k lam] (hV : 2 ≤ Vs.length) (hlam : 1 ≤ lam) :
    Vs.length ≤ Bs.length := by
  have hk₂ : 2 ≤ k :=
    IsBIBD.two_le_card_of_two_le_points (Vs := Vs) (Bs := Bs) (k := k) (lam := lam) hV hlam
  let r : ℕ := (Vs.length - 1) * lam / (k - 1)
  have hrpbd : IsRegularPBD Vs Bs r lam :=
    IsBIBD.isRegularPBD (Vs := Vs) (Bs := Bs) (k := k) (lam := lam) hk₂
  have h0_mem : Vs[0] ∈ Vs := List.getElem_mem (by omega)
  have hrep0 : repNumber Bs Vs[0] = r :=
    IsBIBD.repNumber_eq (Vs := Vs) (Bs := Bs) (k := k) (lam := lam) hk₂ h0_mem
  have hmr : lam < r :=
    hrep0 ▸ IsBIBD.lam_lt_repNumber (Vs := Vs) (Bs := Bs) (k := k) (lam := lam) hV hlam h0_mem
  let NR : Matrix (Fin Vs.length) (Fin Bs.length) ℝ :=
    (incMatOf ℤ Vs Bs).map (Int.castRingHom ℝ)
  have hNR_eq : NR = incMatOf ℝ Vs Bs := by
    ext i j
    dsimp only [NR, Matrix.map_apply, Int.coe_castRingHom]
    by_cases h : Vs[i] ∈ Bs[j]
    · rw [incMatOf_apply_of_mem h, incMatOf_apply_of_mem h, Int.cast_one]
    · rw [incMatOf_apply_of_notMem h, incMatOf_apply_of_notMem h, Int.cast_zero]
  have hgram : NR * NRᵀ =
      (lam : ℝ) • Matrix.of (fun _ _ : Fin Vs.length ↦ (1 : ℝ)) +
        ((r : ℝ) - (lam : ℝ)) • (1 : Matrix (Fin Vs.length) (Fin Vs.length) ℝ) := by
    rw [hNR_eq]
    exact rpbd_incidence_matrix_cond ℝ (Vs := Vs) (Bs := Bs) (r := r) (lam := lam)
  have hdet_eq : (NR * NRᵀ).det =
      ((r : ℝ) + (lam : ℝ) * ((Vs.length - 1 : ℕ) : ℝ)) *
        ((r : ℝ) - (lam : ℝ)) ^ (Vs.length - 1) := by
    rw [hgram]
    exact det_gram_uniform (by omega : 0 < Vs.length) (r : ℝ) (lam : ℝ)
  have hfactor1 : (0 : ℝ) < (r : ℝ) + (lam : ℝ) * ((Vs.length - 1 : ℕ) : ℝ) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnonneg : (0 : ℝ) ≤ (lam : ℝ) * ((Vs.length - 1 : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hfactor2 : (0 : ℝ) < (r : ℝ) - (lam : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hmr)
  have hdet_ne : (NR * NRᵀ).det ≠ 0 := by
    rw [hdet_eq]
    exact (mul_pos hfactor1 (pow_pos hfactor2 _)).ne'
  exact rank_argument_det_fin NR hdet_ne

/-- `Bs ≠ []` form of Uniform Fisher's Inequality (matching Isabelle's `proper_design` context):
nonempty block list, nonempty blocks, and `k < Vs.length` force `2 ≤ Vs.length`. -/
theorem IsBIBD.points_le_blocks_of_nonempty_blocks {α : Type*} {Vs : List α}
    {Bs : List (Finset α)} {k lam : ℕ} [IsBIBD Vs Bs k lam]
    (hBs : Bs ≠ []) (hlam : 1 ≤ lam) :
    Vs.length ≤ Bs.length := by
  obtain ⟨B, hB⟩ := List.exists_mem_of_ne_nil Bs hBs
  have hBne : B.Nonempty := ‹IsBIBD Vs Bs k lam›.nonempty_blocks B hB
  have hk_pos : 0 < k := ‹IsBIBD Vs Bs k lam›.card_eq hB ▸ hBne.card_pos
  have hk_lt : k < Vs.length := ‹IsBIBD Vs Bs k lam›.incomplete
  exact IsBIBD.points_le_blocks_rank (Vs := Vs) (Bs := Bs) (k := k) (lam := lam)
    (by omega) hlam

end UniformFishers

/-! ### The Odd Town Problem (Section 6.3) -/

section OddTown

variable {α : Type*}

private lemma zmod_two_of_odd {k : ℕ} (hk : Odd k) : (k : ZMod 2) = 1 := by
  obtain ⟨t, rfl⟩ := hk
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
  rw [Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add, Nat.cast_one]

private lemma zmod_two_of_even {k : ℕ} (hk : Even k) : (k : ZMod 2) = 0 := by
  obtain ⟨t, rfl⟩ := hk
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
  rw [← two_mul, Nat.cast_mul, h2, zero_mul]

/-- Odd Town upper bound (`odd_town_proof.tex`): in an ordered Odd Town system `(Vs, Bs)`,
`Bs.length ≤ Vs.length`, proved by lifting `incMatOf ℤ Vs Bs` to `ZMod 2` via `lift01Mat` and
applying `lin_bound_argument_fin`. -/
theorem IsOddTown.blocks_le_points {Vs : List α} {Bs : List (Finset α)}
    [IsOrderedIncidence Vs Bs] [IsOddTown Bs] :
    Bs.length ≤ Vs.length := by
  have : IsSimpleBlocks Bs := IsOddTown.isSimpleBlocks
  let N2 : Matrix (Fin Vs.length) (Fin Bs.length) (ZMod 2) :=
    lift01Mat (S := ZMod 2) (incMatOf ℤ Vs Bs)
  have hN2 : N2 = incMatOf (ZMod 2) Vs Bs := lift01Mat_incMatOf (R := ℤ) (S := ZMod 2) Vs Bs
  have hcol : Function.Injective N2.col := by
    rw [hN2, col_injective_incMatOf_iff (R := ZMod 2)]
    exact ‹IsSimpleBlocks Bs›.nodup_blocks
  refine lin_bound_argument_fin N2 hcol fun f hf j₀ ↦ ?_
  have hsum_i : ∑ i : Fin Vs.length, (∑ j : Fin Bs.length, f (N2.col j) * N2 i j) * N2 i j₀ =
      0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hf i, zero_mul]
  have hswap : ∑ i : Fin Vs.length, (∑ j : Fin Bs.length, f (N2.col j) * N2 i j) * N2 i j₀ =
      ∑ j : Fin Bs.length, f (N2.col j) * (N2.col j ⬝ᵥ N2.col j₀) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.col_apply, mul_assoc]
  rw [hswap] at hsum_i
  have hdot : ∀ j : Fin Bs.length,
      N2.col j ⬝ᵥ N2.col j₀ = if j = j₀ then (1 : ZMod 2) else 0 := fun j ↦ by
    rw [hN2, dotProduct_incMatOf_col (ZMod 2) j j₀]
    by_cases h : j = j₀
    · subst h
      rw [interSize_self]
      simp only [↓reduceIte]
      exact zmod_two_of_odd (‹IsOddTown Bs›.odd_card Bs[j] (List.getElem_mem j.isLt))
    · simp only [h, ↓reduceIte]
      exact zmod_two_of_even (‹IsOddTown Bs›.even_inter h)
  simp_rw [hdot, mul_ite, mul_one, mul_zero] at hsum_i
  simpa using hsum_i

/-- Indexed Odd Town Theorem: given `m` subsets `B : Fin m → Finset ℕ` of `Finset.range n`
(`{0..<n}`) of odd size whose pairwise intersections for `i ≠ j` have even size, `m ≤ n`. -/
theorem odd_town_indexed_range {m n : ℕ} (B : Fin m → Finset ℕ)
    (hsub : ∀ i : Fin m, B i ⊆ Finset.range n)
    (hodd : ∀ i : Fin m, Odd (B i).card)
    (heven : ∀ {i j : Fin m}, i ≠ j → Even (B i ∩ B j).card) :
    m ≤ n := by
  let Vs : List ℕ := List.range n
  let Bs : List (Finset ℕ) := List.ofFn B
  have hinc : IsOrderedIncidence Vs Bs :=
    { nodup_points := List.nodup_range
      subset_points := fun S hS x hx ↦ by
        rw [List.mem_ofFn] at hS
        obtain ⟨i, rfl⟩ := hS
        exact List.mem_range.mpr (Finset.mem_range.mp (hsub i hx)) }
  have hot : IsOddTown Bs :=
    { odd_card := fun S hS ↦ by
        rw [List.mem_ofFn] at hS
        obtain ⟨i, rfl⟩ := hS
        exact hodd i
      even_inter := fun {i j} hne ↦ by
        have hlen : Bs.length = m := List.length_ofFn
        let i' : Fin m := i.cast hlen
        let j' : Fin m := j.cast hlen
        have hne' : i' ≠ j' := fun h ↦ hne (Fin.ext (by simpa [i', j'] using congrArg Fin.val h))
        rw [interSize_eq]
        simp only [Bs, Fin.getElem_fin, List.getElem_ofFn]
        exact heven hne' }
  have hle := IsOddTown.blocks_le_points (Vs := Vs) (Bs := Bs)
  simpa [Vs, Bs] using hle

/-- Set-family Odd Town Theorem: any `Finset` `ℬ` of odd-sized subsets of `Finset.range n` with
even pairwise intersections has cardinality at most `n`. -/
theorem odd_town_finset_range {n : ℕ} (ℬ : Finset (Finset ℕ))
    (hsub : ∀ B ∈ ℬ, B ⊆ Finset.range n)
    (hodd : ∀ B ∈ ℬ, Odd B.card)
    (heven : ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, B₁ ≠ B₂ → Even (B₁ ∩ B₂).card) :
    ℬ.card ≤ n := by
  let e := ℬ.equivFin
  have hle := odd_town_indexed_range (fun i ↦ (e.symm i).1)
    (fun i ↦ hsub _ (e.symm i).2)
    (fun i ↦ hodd _ (e.symm i).2)
    (fun {i j} hne ↦ heven _ (e.symm i).2 _ (e.symm j).2
      (fun h ↦ hne (e.symm.injective (Subtype.ext h))))
  exact hle

end OddTown

/-! ### Generalised Fisher's Inequality (Section 6.4) -/

section GeneralizedFishers

/-- Coefficient-vanishing lemma (`sum_split_coeffs_0`): if `0 < m`, `m ≤ sz j` for all `j`, at
most one `j` attains `sz j = m`, and `0 = ∑ j, (c j)^2 * (sz j - m) + m * (∑ j, c j)^2`, then
every `c j = 0`. -/
theorem sum_split_coeffs_0 {b m : ℕ} (hm : 0 < m) (sz : Fin b → ℕ)
    (hle : ∀ j : Fin b, m ≤ sz j)
    (huniq : ∀ {j₁ j₂ : Fin b}, j₁ ≠ j₂ → sz j₁ = m → sz j₂ ≠ m)
    (c : Fin b → ℝ)
    (hsum : (0 : ℝ) =
      (∑ j : Fin b, (c j) ^ 2 * ((sz j : ℝ) - (m : ℝ))) + (m : ℝ) * (∑ j : Fin b, c j) ^ 2) :
    ∀ j : Fin b, c j = 0 := by
  have hterm_nonneg : ∀ j : Fin b, 0 ≤ (c j) ^ 2 * ((sz j : ℝ) - (m : ℝ)) := fun j ↦
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr (hle j)))
  have hsum1_nonneg : 0 ≤ ∑ j : Fin b, (c j) ^ 2 * ((sz j : ℝ) - (m : ℝ)) :=
    Finset.sum_nonneg fun j _ ↦ hterm_nonneg j
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsum2_nonneg : 0 ≤ (m : ℝ) * (∑ j : Fin b, c j) ^ 2 :=
    mul_nonneg hm_pos.le (sq_nonneg _)
  have hsum1_zero : ∑ j : Fin b, (c j) ^ 2 * ((sz j : ℝ) - (m : ℝ)) = 0 := by linarith
  have hsum2_zero : (m : ℝ) * (∑ j : Fin b, c j) ^ 2 = 0 := by linarith
  have hsum_c_zero : ∑ j : Fin b, c j = 0 := by
    have hsq : (∑ j : Fin b, c j) ^ 2 = 0 := (mul_eq_zero.mp hsum2_zero).resolve_left hm_pos.ne'
    exact sq_eq_zero_iff.mp hsq
  have hgt_zero : ∀ j : Fin b, sz j ≠ m → c j = 0 := fun j hj ↦ by
    have hterm : (c j) ^ 2 * ((sz j : ℝ) - (m : ℝ)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nonneg k).mp
        hsum1_zero j (Finset.mem_univ j)
    have hne : (sz j : ℝ) - (m : ℝ) ≠ 0 := by
      rw [sub_ne_zero, Nat.cast_inj.ne]
      exact hj
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_right hne)
  intro j
  by_cases hj : sz j = m
  · have hother : ∀ k : Fin b, k ≠ j → c k = 0 := fun k hkj ↦ hgt_zero k (huniq hkj.symm hj)
    have hsingle : ∑ k : Fin b, c k = c j :=
      Finset.sum_eq_single j (fun k _ hkj ↦ hother k hkj)
        (fun hj_univ ↦ absurd (Finset.mem_univ j) hj_univ)
    linarith
  · exact hgt_zero j hj

/-- Generalised Fisher's Inequality (`generalised_fishers.tex`): in a simple ordered design with
constant pairwise block intersection size `m`, `Bs.length ≤ Vs.length`, proved via `lift01Mat` over
`ℝ`, `lin_bound_argument_fin`, and `sum_split_coeffs_0` when `0 < m` and `2 ≤ Bs.length` (using
direct arguments for `m = 0` or `Bs.length ≤ 1`). -/
theorem IsConstIntersect.blocks_le_points {α : Type*} {Vs : List α} {Bs : List (Finset α)}
    {m : ℕ} [IsOrderedDesign Vs Bs] [IsSimpleBlocks Bs] [IsConstIntersect Bs m] :
    Bs.length ≤ Vs.length := by
  by_cases htriv : m = 0 ∨ Bs.length ≤ 1
  · rcases htriv with rfl | hle1
    · classical
      have hpick : ∀ j : Fin Bs.length, ∃ i : Fin Vs.length, Vs[i] ∈ Bs[j] := fun j ↦ by
        obtain ⟨x, hx⟩ := ‹IsOrderedDesign Vs Bs›.nonempty_blocks Bs[j] (List.getElem_mem j.isLt)
        obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp
          (IsOrderedIncidence.mem_points_of_mem (Vs := Vs) (List.getElem_mem j.isLt) hx)
        exact ⟨⟨i, hi⟩, by simpa [hxi] using hx⟩
      let pick : Fin Bs.length → Fin Vs.length := fun j ↦ (hpick j).choose
      have hinj : Function.Injective pick := by
        intro j₁ j₂ heq
        by_contra hne
        have h1 : Vs[pick j₁] ∈ Bs[j₁] := (hpick j₁).choose_spec
        have h2 : Vs[pick j₁] ∈ Bs[j₂] := by simpa [heq] using (hpick j₂).choose_spec
        have hinter0 : interSize Bs[j₁] Bs[j₂] = 0 := ‹IsConstIntersect Bs 0›.inter_card_eq hne
        rw [interSize_eq] at hinter0
        have hpos : 0 < (Bs[j₁] ∩ Bs[j₂]).card :=
          Finset.card_pos.mpr ⟨Vs[pick j₁], Finset.mem_inter.mpr ⟨h1, h2⟩⟩
        omega
      simpa using Fintype.card_le_of_injective pick hinj
    · rcases Nat.eq_zero_or_pos Bs.length with hb0 | hb1
      · simp [hb0]
      · have hb_eq : Bs.length = 1 := by omega
        have h0_lt : 0 < Bs.length := by omega
        obtain ⟨x, hx⟩ := ‹IsOrderedDesign Vs Bs›.nonempty_blocks Bs[0] (List.getElem_mem h0_lt)
        have hxV : x ∈ Vs := IsOrderedIncidence.mem_points_of_mem (List.getElem_mem h0_lt) hx
        have hv_pos : 0 < Vs.length := List.length_pos_of_mem hxV
        omega
  · push Not at htriv
    obtain ⟨hm_pos, hb_ge2⟩ := htriv
    let NR : Matrix (Fin Vs.length) (Fin Bs.length) ℝ :=
      lift01Mat (S := ℝ) (incMatOf ℤ Vs Bs)
    have hNR : NR = incMatOf ℝ Vs Bs := lift01Mat_incMatOf (R := ℤ) (S := ℝ) Vs Bs
    have hcol : Function.Injective NR.col := by
      rw [hNR, col_injective_incMatOf_iff (R := ℝ)]
      exact ‹IsSimpleBlocks Bs›.nodup_blocks
    refine lin_bound_argument_fin NR hcol fun f hf j₀ ↦ ?_
    let c : Fin Bs.length → ℝ := fun j ↦ f (NR.col j)
    have hlin_zero : ∀ i : Fin Vs.length, ∑ j : Fin Bs.length, c j * NR i j = 0 := hf
    have hdot_zero :
        (∑ i : Fin Vs.length, (∑ j : Fin Bs.length, c j * NR i j) *
          (∑ k : Fin Bs.length, c k * NR i k)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hlin_zero i, zero_mul]
    have hexpand :
        (∑ i : Fin Vs.length, (∑ j : Fin Bs.length, c j * NR i j) *
          (∑ k : Fin Bs.length, c k * NR i k)) =
          (∑ j : Fin Bs.length, (c j) ^ 2 * ((Bs[j].card : ℝ) - (m : ℝ))) +
            (m : ℝ) * (∑ j : Fin Bs.length, c j) ^ 2 := by
      calc (∑ i : Fin Vs.length, (∑ j : Fin Bs.length, c j * NR i j) *
            (∑ k : Fin Bs.length, c k * NR i k))
        _ = ∑ j : Fin Bs.length, ∑ k : Fin Bs.length,
              c j * c k * (NR.col j ⬝ᵥ NR.col k) := by
            simp_rw [Finset.sum_mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Matrix.col_apply]
            ring
        _ = ∑ j : Fin Bs.length, ∑ k : Fin Bs.length,
              c j * c k * (if j = k then (Bs[j].card : ℝ) else (m : ℝ)) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hNR, dotProduct_incMatOf_col ℝ j k]
            by_cases hjk : j = k
            · subst hjk
              simp [interSize_self]
            · simp only [hjk, ↓reduceIte]
              rw [‹IsConstIntersect Bs m›.inter_card_eq hjk]
        _ = ∑ j : Fin Bs.length,
              ((c j) ^ 2 * ((Bs[j].card : ℝ) - (m : ℝ)) +
                (m : ℝ) * c j * (∑ k : Fin Bs.length, c k)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hsplit : ∀ k : Fin Bs.length,
                c j * c k * (if j = k then (Bs[j].card : ℝ) else (m : ℝ)) =
                  (if k = j then (c j) ^ 2 * ((Bs[j].card : ℝ) - (m : ℝ)) else 0) +
                    (m : ℝ) * c j * c k := fun k ↦ by
              by_cases hkj : k = j
              · subst hkj
                simp only [↓reduceIte]
                ring
              · simp only [hkj, Ne.symm hkj, ↓reduceIte]
                ring
            simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
            simp
        _ = (∑ j : Fin Bs.length, (c j) ^ 2 * ((Bs[j].card : ℝ) - (m : ℝ))) +
              (m : ℝ) * (∑ j : Fin Bs.length, c j) ^ 2 := by
            rw [Finset.sum_add_distrib]
            congr 1
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hexpand] at hdot_zero
    have hle : ∀ j : Fin Bs.length, m ≤ Bs[j].card := fun j ↦ by
      classical
      have hex : ∃ k : Fin Bs.length, k ≠ j := by
        rcases eq_or_ne j ⟨0, by omega⟩ with rfl | hj0
        · exact ⟨⟨1, by omega⟩, by intro h; simp [Fin.ext_iff] at h⟩
        · exact ⟨⟨0, by omega⟩, hj0.symm⟩
      obtain ⟨k, hkj⟩ := hex
      have hinter : (Bs[j] ∩ Bs[k]).card = m := by
        simpa [interSize_eq] using ‹IsConstIntersect Bs m›.inter_card_eq hkj.symm
      exact hinter ▸ Finset.card_le_card Finset.inter_subset_left
    have huniq : ∀ {j₁ j₂ : Fin Bs.length}, j₁ ≠ j₂ → Bs[j₁].card = m → Bs[j₂].card ≠ m := by
      classical
      intro j₁ j₂ hne hcard₁ hcard₂
      have hinter : (Bs[j₁] ∩ Bs[j₂]).card = m := by
        simpa [interSize_eq] using ‹IsConstIntersect Bs m›.inter_card_eq hne
      have hsub₁ : Bs[j₁] ∩ Bs[j₂] = Bs[j₁] :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hsub₂ : Bs[j₁] ∩ Bs[j₂] = Bs[j₂] :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have heqB : Bs[j₁] = Bs[j₂] := hsub₁.symm.trans hsub₂
      exact hne ((List.nodup_iff_injective_getElem.mp ‹IsSimpleBlocks Bs›.nodup_blocks) heqB)
    exact sum_split_coeffs_0 (Nat.pos_of_ne_zero hm_pos) (fun j ↦ Bs[j].card)
      hle huniq c hdot_zero.symm j₀

/-- Generalised Fisher's Inequality on `{1, ..., n}`: if `A₁, ..., Aₘ` are distinct subsets of
`{1, ..., n}` (`Finset.Icc 1 n`) such that `|Aᵢ ∩ Aⱼ| = k` for fixed `1 ≤ k ≤ n` and every
`i ≠ j`, then `m ≤ n`. -/
theorem generalized_fishers_indexed_Icc {m n k : ℕ} (A : Fin m → Finset ℕ)
    (hinj : Function.Injective A) (hsub : ∀ i : Fin m, A i ⊆ Finset.Icc 1 n)
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ n)
    (hinter : ∀ {i j : Fin m}, i ≠ j → (A i ∩ A j).card = k) :
    m ≤ n := by
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · omega
  let Vs : List ℕ := List.range' 1 n
  let Bs : List (Finset ℕ) := List.ofFn A
  have hnodupV : Vs.Nodup := List.nodup_range'
  have hnodupB : Bs.Nodup := List.nodup_ofFn.mpr hinj
  have hnonempty : ∀ B ∈ Bs, B.Nonempty := by
    intro B hB
    rw [List.mem_ofFn] at hB
    obtain ⟨i, rfl⟩ := hB
    have hex : ∃ j : Fin m, j ≠ i := by
      rcases eq_or_ne i ⟨0, by omega⟩ with rfl | hi0
      · exact ⟨⟨1, by omega⟩, by intro h; simp [Fin.ext_iff] at h⟩
      · exact ⟨⟨0, by omega⟩, hi0.symm⟩
    obtain ⟨j, hji⟩ := hex
    have hcard : 0 < (A i ∩ A j).card := by rw [hinter hji.symm]; omega
    exact Finset.card_pos.mp
      (Nat.lt_of_lt_of_le hcard (Finset.card_le_card Finset.inter_subset_left))
  have hdes : IsOrderedDesign Vs Bs :=
    { nodup_points := hnodupV
      subset_points := fun B hB x hx ↦ by
        rw [List.mem_ofFn] at hB
        obtain ⟨i, rfl⟩ := hB
        have hx' := Finset.mem_Icc.mp (hsub i hx)
        exact List.mem_range'_1.mpr ⟨hx'.1, by omega⟩
      nonempty_blocks := hnonempty }
  have hsimp : IsSimpleBlocks Bs := ⟨hnodupB⟩
  have hci : IsConstIntersect Bs k :=
    { inter_card_eq := fun {i j} hne ↦ by
        have hlen : Bs.length = m := List.length_ofFn
        let i' : Fin m := i.cast hlen
        let j' : Fin m := j.cast hlen
        have hne' : i' ≠ j' := fun h ↦ hne (Fin.ext (by simpa [i', j'] using congrArg Fin.val h))
        rw [interSize_eq]
        simp only [Bs, Fin.getElem_fin, List.getElem_ofFn]
        exact hinter hne' }
  have hle := IsConstIntersect.blocks_le_points (Vs := Vs) (Bs := Bs) (m := k)
  simpa [Vs, Bs] using hle

/-- Finite-type `Finset` formulation of Generalised Fisher's Inequality: if `1 ≤ k ≤ Fintype.card α`
and every pair of distinct members of `𝒜 : Finset (Finset α)` intersects in `k` elements, then
`𝒜.card ≤ Fintype.card α`. -/
theorem generalized_fishers_finset {α : Type*} [DecidableEq α] [Fintype α]
    (𝒜 : Finset (Finset α)) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ Fintype.card α)
    (hinter : Set.IsIntersectingOf {k} (𝒜 : Set (Finset α))) :
    𝒜.card ≤ Fintype.card α := by
  let e := Fintype.equivFin α
  let B : Fin 𝒜.card → Finset ℕ := fun i ↦
    ((𝒜.equivFin.symm i).1.image (fun a ↦ (e a).1 + 1))
  have hinj : Function.Injective B := by
    intro i j hij
    have hmap : (𝒜.equivFin.symm i).1 = (𝒜.equivFin.symm j).1 := by
      ext a
      have ha : (e a).1 + 1 ∈ B i ↔ (e a).1 + 1 ∈ B j := by rw [hij]
      simp only [B, Finset.mem_image] at ha
      constructor <;> intro hmem
      · obtain ⟨b, hb, hbeq⟩ := ha.mp ⟨a, hmem, rfl⟩
        have heq : b = a := e.injective (Fin.ext (by omega))
        exact heq ▸ hb
      · obtain ⟨b, hb, hbeq⟩ := ha.mpr ⟨a, hmem, rfl⟩
        have heq : b = a := e.injective (Fin.ext (by omega))
        exact heq ▸ hb
    exact 𝒜.equivFin.symm.injective (Subtype.ext hmap)
  have hsub : ∀ i, B i ⊆ Finset.Icc 1 (Fintype.card α) := by
    intro i x hx
    simp only [B, Finset.mem_image] at hx
    obtain ⟨a, _, rfl⟩ := hx
    exact Finset.mem_Icc.mpr ⟨by omega, (e a).isLt⟩
  have hinter' : ∀ {i j : Fin 𝒜.card}, i ≠ j → (B i ∩ B j).card = k := by
    intro i j hne
    have hneA : (𝒜.equivFin.symm i).1 ≠ (𝒜.equivFin.symm j).1 := fun h ↦
      hne (𝒜.equivFin.symm.injective (Subtype.ext h))
    have hinj_emb : Function.Injective (fun a : α ↦ (e a).1 + 1) := fun a b hab ↦ by
      dsimp only at hab
      exact e.injective (Fin.ext (by omega))
    have hinter_img : B i ∩ B j = ((𝒜.equivFin.symm i).1 ∩ (𝒜.equivFin.symm j).1).image
        (fun a ↦ (e a).1 + 1) := by
      ext x
      simp only [B, Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
        have heq : b = a := hinj_emb hab
        exact ⟨a, ⟨ha, heq ▸ hb⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
    rw [hinter_img, Finset.card_image_of_injective _ hinj_emb]
    exact Set.mem_singleton_iff.mp (hinter (𝒜.equivFin.symm i).2 (𝒜.equivFin.symm j).2 hneA)
  exact generalized_fishers_indexed_Icc B hinj hsub hk₁ hk₂ hinter'

end GeneralizedFishers

/-! ### Dual of Generalised Fisher's Inequality (Section 6.5) -/

section DualGeneralizedFishers

/-- Dual of Generalised Fisher's Inequality (`fishers_dual.tex`): for an incomplete pairwise
balanced design `(Vs, Bs)` with `0 < lam` and `2 ≤ Vs.length`, `Vs.length ≤ Bs.length`, proved by
applying `IsConstIntersect.blocks_le_points` to the dual design `(dualPoints Bs, dualBlocks Vs Bs)`.
-/
theorem IsPairwiseBalanced.points_le_blocks {α : Type*} {Vs : List α} {Bs : List (Finset α)}
    {lam : ℕ} [IsPairwiseBalanced Vs Bs lam] (hlam : 0 < lam)
    [IsIncompleteBlocks Vs Bs] (hV : 2 ≤ Vs.length) :
    Vs.length ≤ Bs.length := by
  have hpos : ∀ x ∈ Vs, 0 < repNumber Bs x := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    let i' : Fin Vs.length := ⟨i, hi⟩
    have hex : ∃ j : Fin Vs.length, j ≠ i' := by
      by_cases hi0 : i = 0
      · exact ⟨⟨1, by omega⟩, by intro h; simp [i', hi0, Fin.ext_iff] at h⟩
      · exact ⟨⟨0, by omega⟩, by intro h; simp [i', Fin.ext_iff] at h; exact hi0 h.symm⟩
    obtain ⟨j, hji⟩ := hex
    have hinj := List.nodup_iff_injective_getElem.mp ‹IsPairwiseBalanced Vs Bs lam›.nodup_points
    have hxy : Vs[i'] ≠ Vs[j] := hinj.ne hji.symm
    have hpair : pairIndex Bs Vs[i'] Vs[j] = lam :=
      ‹IsPairwiseBalanced Vs Bs lam›.pairIndex_eq
        (List.getElem_mem i'.isLt) (List.getElem_mem j.isLt) hxy
    have hpos_pair : 0 < pairIndex Bs Vs[i'] Vs[j] := hpair.symm ▸ hlam
    classical
    rw [pairIndex_def, Finset.card_pos] at hpos_pair
    obtain ⟨b, hb⟩ := hpos_pair
    rw [repNumber_def, Finset.card_pos]
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2.1⟩⟩
  have : IsOrderedDesign (dualPoints Bs) (dualBlocks Vs Bs) :=
    dual_isOrderedDesign_of_pos_rep Vs Bs hpos
  have : IsSimpleBlocks (dualBlocks Vs Bs) :=
    dual_isSimpleBlocks_of_incomplete_pbd (Vs := Vs) (Bs := Bs) hlam
  have : IsConstIntersect (dualBlocks Vs Bs) lam :=
    dual_isConstIntersect_of_isPairwiseBalanced (Vs := Vs) (Bs := Bs)
  have hle := IsConstIntersect.blocks_le_points
    (Vs := dualPoints Bs) (Bs := dualBlocks Vs Bs) (m := lam)
  simpa [dualPoints_length, dualBlocks_length] using hle

/-- `Bs ≠ []` form of the dual generalised Fisher's inequality (`fishers_dual.tex`,
`proper_design` context). -/
theorem IsPairwiseBalanced.points_le_blocks_of_nonempty_blocks {α : Type*} {Vs : List α}
    {Bs : List (Finset α)} {lam : ℕ} [IsPairwiseBalanced Vs Bs lam] (hlam : 0 < lam)
    [IsIncompleteBlocks Vs Bs] (hBs : Bs ≠ []) :
    Vs.length ≤ Bs.length := by
  obtain ⟨B, hB⟩ := List.exists_mem_of_ne_nil Bs hBs
  have hBne : B.Nonempty := ‹IsPairwiseBalanced Vs Bs lam›.nonempty_blocks B hB
  have hcard_lt : B.card < Vs.length := ‹IsIncompleteBlocks Vs Bs›.card_lt_length B hB
  have hV : 2 ≤ Vs.length := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hBne.card_pos hcard_lt)
  exact IsPairwiseBalanced.points_le_blocks (Vs := Vs) (Bs := Bs) hlam hV

/-- Deduction of Uniform Fisher's Inequality on BIBDs from the dual generalised Fisher's
inequality (`fishers_dual.tex`). -/
theorem IsBIBD.points_le_blocks_of_dual {α : Type*} {Vs : List α} {Bs : List (Finset α)}
    {k lam : ℕ} [IsBIBD Vs Bs k lam] (hV : 2 ≤ Vs.length) (hlam : 1 ≤ lam) :
    Vs.length ≤ Bs.length := by
  have : IsIncompleteBlocks Vs Bs :=
    IsBIBD.isIncompleteBlocks (Vs := Vs) (Bs := Bs) (k := k) (lam := lam)
  exact IsPairwiseBalanced.points_le_blocks (Vs := Vs) (Bs := Bs) (lam := lam) hlam hV

end DualGeneralizedFishers

/-! ### Concrete Section 6 witnesses -/

section Section6Witnesses

/-- Point list of the Fano plane `(7, 3, 1)`-BIBD on `Fin 7`. -/
def fanoPoints : List (Fin 7) := List.finRange 7
lemma fanoPoints_def : fanoPoints = List.finRange 7 := by rfl

/-- Block list of the Fano plane `(7, 3, 1)`-BIBD on `Fin 7`. -/
def fanoBlocks : List (Finset (Fin 7)) :=
  [{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2}]
lemma fanoBlocks_def :
    fanoBlocks = [{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2}] := by
  rfl

/-- Concrete `(7, 3, 1)`-BIBD instance for the Fano plane. -/
instance instIsBIBDFano : IsBIBD fanoPoints fanoBlocks 3 1 where
  nodup_points := List.nodup_finRange 7
  subset_points _ _ x _ := List.mem_finRange x
  nonempty_blocks B hB := by
    rw [fanoBlocks_def] at hB
    fin_cases hB <;> exact ⟨_, Finset.mem_insert_self _ _⟩
  pairIndex_eq {x y} _ _ hne := by
    rw [pairIndex_eq_card_filter, fanoBlocks_def]
    revert x y hne
    decide
  card_eq hB := by
    rw [fanoBlocks_def] at hB
    fin_cases hB <;> decide
  incomplete := by simp [fanoPoints_def]

/-- Point list of the `4`-point Odd Town witness. -/
def oddTownFourPoints : List (Fin 4) := List.finRange 4
lemma oddTownFourPoints_def : oddTownFourPoints = List.finRange 4 := by rfl

/-- Sharp `4`-block Odd Town family on `Fin 4`: every `3`-subset has odd size `3` and every pair
intersects in even size `2`. -/
def oddTownFourBlocks : List (Finset (Fin 4)) :=
  [{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}]
lemma oddTownFourBlocks_def :
    oddTownFourBlocks = [{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}] := by rfl

/-- Ordered incidence instance for the `Fin 4` Odd Town witness. -/
instance instIsOrderedIncidenceOddTownFour :
    IsOrderedIncidence oddTownFourPoints oddTownFourBlocks where
  nodup_points := List.nodup_finRange 4
  subset_points _ _ x _ := List.mem_finRange x

/-- `IsOddTown` instance for the sharp `4`-block `Fin 4` witness. -/
instance instIsOddTownFour : IsOddTown oddTownFourBlocks where
  odd_card B hB := by
    rw [oddTownFourBlocks_def] at hB
    fin_cases hB <;> decide
  even_inter {i j} hne := by
    rw [interSize_eq]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide

/-- Point list of the non-uniform `{1}`-intersecting witness on `Fin 4`. -/
def nonunifConstPoints : List (Fin 4) := List.finRange 4
lemma nonunifConstPoints_def : nonunifConstPoints = List.finRange 4 := by rfl

/-- Non-uniform `{1}`-intersecting simple design on `Fin 4` (`3` blocks of size `2`, `1` of size
`3`). -/
def nonunifConstBlocks : List (Finset (Fin 4)) := [{0, 1}, {0, 2}, {0, 3}, {1, 2, 3}]
lemma nonunifConstBlocks_def :
    nonunifConstBlocks = [{0, 1}, {0, 2}, {0, 3}, {1, 2, 3}] := by rfl

/-- Ordered design instance for `nonunifConstBlocks`. -/
instance instIsOrderedDesignNonunifConst :
    IsOrderedDesign nonunifConstPoints nonunifConstBlocks where
  nodup_points := List.nodup_finRange 4
  subset_points _ _ x _ := List.mem_finRange x
  nonempty_blocks B hB := by
    rw [nonunifConstBlocks_def] at hB
    fin_cases hB <;> decide

/-- Simple blocks instance for `nonunifConstBlocks`. -/
instance instIsSimpleBlocksNonunifConst : IsSimpleBlocks nonunifConstBlocks where
  nodup_blocks := by rw [nonunifConstBlocks_def]; decide

/-- Constant intersection `m = 1` instance for `nonunifConstBlocks`. -/
instance instIsConstIntersectNonunifConst : IsConstIntersect nonunifConstBlocks 1 where
  inter_card_eq {i j} hne := by
    rw [interSize_eq]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide

/-- Point list of the non-uniform incomplete PBD witness on `Fin 4`. -/
def nonunifPBDPoints : List (Fin 4) := List.finRange 4
lemma nonunifPBDPoints_def : nonunifPBDPoints = List.finRange 4 := by rfl

/-- Block list of the non-uniform incomplete PBD witness on `Fin 4` (`1` block of size `3`, `3`
blocks of size `2`, pairwise index `lam = 1`). -/
def nonunifPBDBlocks : List (Finset (Fin 4)) := [{0, 1, 2}, {0, 3}, {1, 3}, {2, 3}]
lemma nonunifPBDBlocks_def :
    nonunifPBDBlocks = [{0, 1, 2}, {0, 3}, {1, 3}, {2, 3}] := by rfl

/-- Pairwise balanced instance (`lam = 1`) for the non-uniform `Fin 4` PBD. -/
instance instIsPairwiseBalancedNonunifPBD :
    IsPairwiseBalanced nonunifPBDPoints nonunifPBDBlocks 1 where
  nodup_points := List.nodup_finRange 4
  subset_points _ _ x _ := List.mem_finRange x
  nonempty_blocks B hB := by
    rw [nonunifPBDBlocks_def] at hB
    fin_cases hB <;> decide
  pairIndex_eq {x y} _ _ hne := by
    rw [pairIndex_eq_card_filter, nonunifPBDBlocks_def]
    revert x y hne
    decide

/-- Incomplete blocks instance for the non-uniform `Fin 4` PBD. -/
instance instIsIncompleteBlocksNonunifPBD :
    IsIncompleteBlocks nonunifPBDPoints nonunifPBDBlocks where
  card_lt_length B hB := by
    rw [nonunifPBDBlocks_def] at hB
    fin_cases hB <;> decide

/-- Combined intended-domain non-vacuity witness exercising all four Fisher's-inequality and
Odd-Town theorems on non-degenerate combinatorial designs (Fano `(7, 3, 1)`-BIBD, sharp `4`-block
Odd Town, non-uniform `{1}`-intersecting simple design, and non-uniform incomplete `(4, 1)`-PBD).
-/
theorem witness_section6_joint_nonvacuity :
    (IsBIBD fanoPoints fanoBlocks 3 1 ∧ fanoPoints.length = 7 ∧ fanoBlocks.length = 7 ∧
      fanoPoints.length ≤ fanoBlocks.length) ∧
    (IsOddTown oddTownFourBlocks ∧ oddTownFourPoints.length = 4 ∧
      oddTownFourBlocks.length = 4 ∧ oddTownFourBlocks.length ≤ oddTownFourPoints.length) ∧
    (IsOrderedDesign nonunifConstPoints nonunifConstBlocks ∧
      IsSimpleBlocks nonunifConstBlocks ∧ IsConstIntersect nonunifConstBlocks 1 ∧
      nonunifConstBlocks.length ≤ nonunifConstPoints.length) ∧
    (IsPairwiseBalanced nonunifPBDPoints nonunifPBDBlocks 1 ∧
      IsIncompleteBlocks nonunifPBDPoints nonunifPBDBlocks ∧
      nonunifPBDPoints.length ≤ nonunifPBDBlocks.length) :=
  ⟨⟨inferInstance, by rw [fanoPoints_def]; rfl, by rw [fanoBlocks_def]; rfl,
      IsBIBD.points_le_blocks_rank (Vs := fanoPoints) (Bs := fanoBlocks) (k := 3) (lam := 1)
        (by decide) (by decide)⟩,
   ⟨inferInstance, by rw [oddTownFourPoints_def]; rfl, by rw [oddTownFourBlocks_def]; rfl,
      IsOddTown.blocks_le_points (Vs := oddTownFourPoints) (Bs := oddTownFourBlocks)⟩,
   ⟨inferInstance, inferInstance, inferInstance,
      IsConstIntersect.blocks_le_points (Vs := nonunifConstPoints) (Bs := nonunifConstBlocks)
        (m := 1)⟩,
   ⟨inferInstance, inferInstance,
      IsPairwiseBalanced.points_le_blocks (Vs := nonunifPBDPoints) (Bs := nonunifPBDBlocks)
        (lam := 1) (by decide) (by decide)⟩⟩

/-- Point list of the `(4, 2, 1)`-BIBD on `Fin 4`. -/
def k4Points : List (Fin 4) := List.finRange 4
lemma k4Points_def : k4Points = List.finRange 4 := by rfl

/-- Block list of the `(4, 2, 1)`-BIBD on `Fin 4` consisting of all `2`-element subsets. -/
def k4Blocks : List (Finset (Fin 4)) := [{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}]
lemma k4Blocks_def : k4Blocks = [{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}] := by rfl

/-- Concrete `(4, 2, 1)`-BIBD instance on `Fin 4`. -/
instance instIsBIBDK4 : IsBIBD k4Points k4Blocks 2 1 where
  nodup_points := List.nodup_finRange 4
  subset_points _ _ x _ := List.mem_finRange x
  nonempty_blocks B hB := by rw [k4Blocks_def] at hB; fin_cases hB <;> decide
  pairIndex_eq {x y} _ _ hne := by
    rw [pairIndex_eq_card_filter, k4Blocks_def]; revert x y hne; decide
  card_eq hB := by rw [k4Blocks_def] at hB; fin_cases hB <;> decide
  incomplete := by simp [k4Points_def]

/-- The `(4, 2, 1)`-BIBD on `Fin 4` is a `(3, 1)`-regular PBD. -/
instance instIsRegularPBDK4 : IsRegularPBD k4Points k4Blocks 3 1 where
  repNumber_eq {x} _ := by rw [repNumber_eq_card_filter, k4Blocks_def]; revert x; decide

/-- The `(4, 2, 1)`-BIBD on `Fin 4` has simple blocks. -/
instance instIsSimpleBlocksK4 : IsSimpleBlocks k4Blocks where
  nodup_blocks := by rw [k4Blocks_def]; decide

/-- The `(4, 2, 1)`-BIBD on `Fin 4` has incomplete blocks. -/
instance instIsIncompleteBlocksK4 : IsIncompleteBlocks k4Points k4Blocks :=
  IsBIBD.isIncompleteBlocks (k := 2) (lam := 1)

/-- Point list of the `Fin 3` constant-intersection witness (`m = 1`). -/
def triPoints : List (Fin 3) := List.finRange 3
lemma triPoints_def : triPoints = List.finRange 3 := by rfl

/-- Block list of the `Fin 3` constant-intersection witness (`m = 1`). -/
def triBlocks : List (Finset (Fin 3)) := [{0, 1}, {0, 2}, {1, 2}]
lemma triBlocks_def : triBlocks = [{0, 1}, {0, 2}, {1, 2}] := by rfl

/-- The triangle block family on `Fin 3` is an ordered design. -/
instance instIsOrderedDesignTri : IsOrderedDesign triPoints triBlocks where
  nodup_points := List.nodup_finRange 3
  subset_points _ _ x _ := List.mem_finRange x
  nonempty_blocks B hB := by rw [triBlocks_def] at hB; fin_cases hB <;> decide

/-- The triangle block family on `Fin 3` has constant intersection number `m = 1`. -/
instance instIsConstIntersectTri : IsConstIntersect triBlocks 1 where
  inter_card_eq {i j} hne := by
    classical rw [interSize_eq]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide

/-- Combined non-degeneracy check for the `(4, 2, 1)`-BIBD and `Fin 3` `IsConstIntersect`
witnesses. -/
theorem witness_bibd_and_constIntersect :
    IsBIBD k4Points k4Blocks 2 1 ∧ IsRegularPBD k4Points k4Blocks 3 1 ∧
      IsSimpleBlocks k4Blocks ∧ IsIncompleteBlocks k4Points k4Blocks ∧
      IsConstIntersect triBlocks 1 :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end Section6Witnesses

end Papers.arxiv_2207_02728

end
