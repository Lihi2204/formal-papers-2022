module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eve Vidalis, "A Combinatorial Proof of
   Buryak-Feigin-Nakajima", arXiv:2208.09310v2, https://arxiv.org/abs/2208.09310, DOI:
   https://doi.org/10.37236/11489. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09310.AccumulationSuccessors
public import Papers.arxiv_2208_09310.SuccessorDifferences

import Mathlib.Tactic.Linarith

/-!
# Multigraph Determination of $\mathrm{mid}$ and $\mathrm{crit}^+ + \mathrm{crit}^-$,
  Total Critical Formula, and Cylindrical Winding Numbers

Formalizes Corollaries 6.4 and 6.6, Proposition 6.7 (`ctot formula`), and Proposition 6.8
(`winding numbers`) from §6 of Eve Vidalis, *A Combinatorial Proof of Buryak-Feigin-Nakajima*
(`arXiv:2208.09310v2`), under standard Lean axioms.

## Main declarations

- `SameMrscGraph.midStat_eq` & `SameMrscGraph.critPlus_add_critMinus_eq`: Corollaries 6.4 and 6.6.
- `armLength_sub_legLength_mem_rskDiagram`, `critPlus_rskDiagram_eq_zero`,
  `critMinus_rskDiagram_eq_zero`, `critPlus_add_critMinus_rskDiagram`,
  `critPlus_add_critMinus_eq_of_le_rskDiagram`, `critPlus_add_critMinus_eq_of_rscLt_rskDiagram`,
  `critPlus_add_critMinus_eq_nat_of_rscLt_rskDiagram`: Proposition 6.7 (`ctot formula`).
- `MrscDirectedWalk`, `mrscIntVertexMap_eq_iff_shift`, `MrscDirectedWalk.lcm_dvd_length_sub`:
  directed walks in $M_{r,s,c}(\lambda)$ and Proposition 6.8(1).
- `IsUpperBoundaryVertex`, `cylWindingNumber`, `cylWindingNumber_eq_div`,
  `cylWindingNumber_eq_iff`, `cylWindingNumber_eq_iff_stepsAbove`,
  `abs_length_sub_lt_of_cylWindingNumber_eq`, `windingNumber_verbatim_counterexample`: cylindrical
  winding number, sharp repair of Proposition 6.8(2), and compiling counterexample to the paper's
  boundary condition.

## Source correspondence (`A_Combinatorial_Proof_of_Buryak-Feigin-Nakajima.tex`, §§6.1–6.2)

- Cor. 6.4 (`midcorol`, 2181) & Cor. 6.6 (`crittotcorol`, 2271): `SameMrscGraph.midStat_eq`,
  `SameMrscGraph.critPlus_add_critMinus_eq`.
- Prop. 6.7 (`ctot formula`, 2280–2334): `armLength_sub_legLength_mem_rskDiagram`,
  `critPlus_rskDiagram_eq_zero`, `critMinus_rskDiagram_eq_zero`,
  `critPlus_add_critMinus_rskDiagram`, `critPlus_add_critMinus_eq_of_le_rskDiagram`,
  `critPlus_add_critMinus_eq_of_rscLt_rskDiagram`,
  `critPlus_add_critMinus_eq_nat_of_rscLt_rskDiagram`.
- Def (1918) & Prop. 6.8 (`winding numbers`, 2340–2350): `MrscDirectedWalk`,
  `MrscDirectedWalk.lcm_dvd_length_sub`, `IsUpperBoundaryVertex`, `cylWindingNumber`,
  `cylWindingNumber_eq_iff`, `cylWindingNumber_eq_iff_stepsAbove`,
  `abs_length_sub_lt_of_cylWindingNumber_eq`, `windingNumber_verbatim_counterexample`.

-/

public section
open scoped BigOperators

namespace Papers.arxiv_2208_09310
open YoungDiagram

/-! ### 1. Multigraph determination of $\mathrm{mid}$ and $\mathrm{crit}^+ + \mathrm{crit}^-$ -/

/-- Corollary 6.4 (`midcorol`): for `0 < r`, `0 < s`, and `0 < c` (including `c = 1`),
`SameMrscGraph r s c lam μ` implies `midStat r s c lam = midStat r s c μ`. -/
theorem SameMrscGraph.midStat_eq {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    {lam μ : YoungDiagram} (h : SameMrscGraph r s c lam μ) :
    midStat r s c lam = midStat r s c μ := by
  exact_mod_cast eq_of_sameMrscGraph_of_succAt_factor hr hs hc
    (f := fun ν ↦ (midStat r s c ν : ℤ))
    (fun u M ↦ (if c = 1 then (1 : ℤ) else 0) +
      ∑ w ∈ Finset.Icc (u.1 + 1) (u.1 + (s : ℤ) + (r : ℤ) - 1),
        ((M (w + (s : ℤ), u.2 + 1)).1 - (M (w, u.2)).1 : ℤ))
    (fun ν ν' p hsucc ↦ by
      obtain ⟨hp, _, rfl⟩ := (isRscSuccAt_def r s c ν ν' p).mp hsucc
      rw [midStat_addCorner_sub hr hs c ν p hp]
      congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← mrscEin_add_east])
    h

/-- Corollary 6.6 (`crittotcorol`): for `0 < r`, `0 < s`, and `0 < c`, `SameMrscGraph r s c lam μ`
implies `critPlus r s c lam + critMinus r s c lam = critPlus r s c μ + critMinus r s c μ`. -/
theorem SameMrscGraph.critPlus_add_critMinus_eq {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    {lam μ : YoungDiagram} (h : SameMrscGraph r s c lam μ) :
    critPlus r s c lam + critMinus r s c lam = critPlus r s c μ + critMinus r s c μ := by
  exact_mod_cast eq_of_sameMrscGraph_of_succAt_factor hr hs hc
    (f := fun ν ↦ ((critPlus r s c ν + critMinus r s c ν : ℕ) : ℤ))
    (fun u M ↦ ((M u).2 : ℤ) - 1 +
      (((M (u.1 + (r : ℤ) + (s : ℤ), u.2)).2 : ℤ) - ((M (u.1 + (s : ℤ), u.2 + 1)).2 : ℤ)))
    (fun ν ν' p hsucc ↦ by
      obtain ⟨hp, hmin, rfl⟩ := (isRscSuccAt_def r s c ν ν' p).mp hsucc
      rw [critPlus_add_critMinus_addCorner_sub hr hs hp hmin, ← mrscSin_sub_south,
        show (mrscVertexMap r s c p).1 + (r : ℤ) + (s : ℤ) - (r : ℤ) =
          (mrscVertexMap r s c p).1 + (s : ℤ) by ring])
    h

/-! ### 2. Formula for $\mathrm{crit}^+ + \mathrm{crit}^-$ below $\lambda_{r,s,k}$ -/

/-- Every cell `b ∈ rskDiagram r s k` (`0 < r`, `0 < s`) satisfies
`-(s : ℤ) < s * armLength b - r * legLength b < r`. -/
theorem armLength_sub_legLength_mem_rskDiagram {r s k : ℕ} (hr : 0 < r) (hs : 0 < s)
    {b : ℕ × ℕ} (hb : b ∈ rskDiagram r s k) :
    -(s : ℤ) < (s : ℤ) * (rskDiagram r s k).armLength b -
        (r : ℤ) * (rskDiagram r s k).legLength b ∧
      (s : ℤ) * (rskDiagram r s k).armLength b -
        (r : ℤ) * (rskDiagram r s k).legLength b < (r : ℤ) := by
  set lam := rskDiagram r s k
  have hb_row : b.2 < lam.rowLen b.1 := mem_iff_lt_rowLen.mp hb
  have hb_col : b.1 < lam.colLen b.2 := mem_iff_lt_colLen.mp hb
  have harm : b.2 + 1 + lam.armLength b = lam.rowLen b.1 := by rw [armLength_def]; omega
  have hleg : b.1 + 1 + lam.legLength b = lam.colLen b.2 := by rw [legLength_def]; omega
  have hR_mem : s * lam.rowLen b.1 + r * (b.1 + 1) ≤ k := by
    have := (mem_rskDiagram_iff hr hs).mp (mem_iff_lt_rowLen.mpr (by omega : lam.rowLen b.1 - 1 <
      lam.rowLen b.1))
    dsimp only at this; rwa [show lam.rowLen b.1 - 1 + 1 = lam.rowLen b.1 by omega] at this
  have hR_out : k < s * (lam.rowLen b.1 + 1) + r * (b.1 + 1) := by
    by_contra hle; push Not at hle
    exact (mem_iff_lt_rowLen.not.mpr (lt_irrefl _)) ((mem_rskDiagram_iff hr hs).mpr hle)
  have hC_mem : s * (b.2 + 1) + r * lam.colLen b.2 ≤ k := by
    have := (mem_rskDiagram_iff hr hs).mp (mem_iff_lt_colLen.mpr (by omega : lam.colLen b.2 - 1 <
      lam.colLen b.2))
    dsimp only at this; rwa [show lam.colLen b.2 - 1 + 1 = lam.colLen b.2 by omega] at this
  have hC_out : k < s * (b.2 + 1) + r * (lam.colLen b.2 + 1) := by
    by_contra hle; push Not at hle
    exact (mem_iff_lt_colLen.not.mpr (lt_irrefl _)) ((mem_rskDiagram_iff hr hs).mpr hle)
  have hlow : r * lam.legLength b < s * (lam.armLength b + 1) := by
    have hlt : s * (b.2 + 1) + r * lam.colLen b.2 < s * (lam.rowLen b.1 + 1) + r * (b.1 + 1) :=
      hC_mem.trans_lt hR_out
    rw [← harm, ← hleg] at hlt; nlinarith
  have hhigh : s * lam.armLength b < r * (lam.legLength b + 1) := by
    have hlt : s * lam.rowLen b.1 + r * (b.1 + 1) < s * (b.2 + 1) + r * (lam.colLen b.2 + 1) :=
      hR_mem.trans_lt hC_out
    rw [← harm, ← hleg] at hlt; nlinarith
  exact ⟨by zify at hlow; linarith, by zify at hhigh; linarith⟩

/-- For `0 < r` and `0 < s`, `critPlus r s c (rskDiagram r s k) = 0`. -/
@[simp, grind =] theorem critPlus_rskDiagram_eq_zero {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (c k : ℕ) : critPlus r s c (rskDiagram r s k) = 0 := by
  rw [critPlus_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro b hb ⟨_, heq⟩
  have hlt := (armLength_sub_legLength_mem_rskDiagram hr hs ((mem_cells _).mp hb)).2
  have heqZ : (s : ℤ) * (rskDiagram r s k).armLength b =
      (r : ℤ) * ((rskDiagram r s k).legLength b + 1) := by exact_mod_cast heq
  linarith

/-- For `0 < r` and `0 < s`, `critMinus r s c (rskDiagram r s k) = 0`. -/
@[simp, grind =] theorem critMinus_rskDiagram_eq_zero {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (c k : ℕ) : critMinus r s c (rskDiagram r s k) = 0 := by
  rw [critMinus_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro b hb ⟨_, heq⟩
  have hlt := (armLength_sub_legLength_mem_rskDiagram hr hs ((mem_cells _).mp hb)).1
  have heqZ : (s : ℤ) * ((rskDiagram r s k).armLength b + 1) =
      (r : ℤ) * (rskDiagram r s k).legLength b := by exact_mod_cast heq
  linarith

/-- Base case of Proposition 6.7 at `lam = rskDiagram r s k`. -/
theorem critPlus_add_critMinus_rskDiagram {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s) [NeZero c]
    (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁) :
    ((critPlus r s c (rskDiagram r s k) + critMinus r s c (rskDiagram r s k) : ℕ) : ℤ) =
      (∑ v ∈ Finset.range (k + 1), ∑ i : ZMod c,
          mrscEin r s c (rskDiagram r s k) ((v : ℤ), i) *
            mrscSin r s c (rskDiagram r s k) ((v : ℤ), i) : ℕ) -
        ((k₁ * (r + s) / Nat.lcm c (r + s) : ℕ) : ℤ) := by
  have hc : 0 < c := NeZero.pos c
  rw [critPlus_rskDiagram_eq_zero hr hs, critMinus_rskDiagram_eq_zero hr hs, add_zero,
    Nat.cast_zero, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun v hv ↦ Finset.sum_eq_zero fun i _ ↦ ?_), zero_add]
  · rw [Finset.sum_eq_single (0 : ZMod c)
      (fun i _ hi ↦ by rw [mrscSin_rskDiagram_eq_zero_of_ne_zero hr hs hk hc_dvd hi, mul_zero])
      (fun h0 ↦ absurd (Finset.mem_univ 0) h0),
      mrscSin_rskDiagram_zero hr hs hk hc_dvd, mul_one,
      mrscEin_rskDiagram_zero hr hs hc hrs hk hc_dvd, sub_self]
  · have hv_lt : (v : ℤ) < (k : ℤ) := by exact_mod_cast Finset.mem_range.mp hv
    rcases le_or_gt (v : ℤ) ((k : ℤ) - r) with hv_le | hv_gt
    · rw [mrscEin_rskDiagram_eq_zero_of_le_sub hr hs c k hv_le i, zero_mul]
    · rw [mrscSin_rskDiagram_eq_zero_of_gt_sub_of_lt hr hs c ⟨s * k₁, by rw [hk]; ring⟩ hv_gt
        hv_lt i, mul_zero]

/-- Proposition 6.7 (`ctot formula`) for all `lam ≤ rskDiagram r s k`:
$\mathrm{crit}^+(\lambda) + \mathrm{crit}^-(\lambda) =
\sum_{v \le k} \mathrm{Ein}\,\mathrm{Sin}(v, [j]) -
\lfloor k_1 (r + s) / \mathrm{lcm}(c, r + s) \rfloor$. -/
theorem critPlus_add_critMinus_eq_of_le_rskDiagram {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    [NeZero c] (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁)
    {lam : YoungDiagram} (hle : lam ≤ rskDiagram r s k) :
    ((critPlus r s c lam + critMinus r s c lam : ℕ) : ℤ) =
      (∑ v ∈ Finset.range (k + 1), ∑ i : ZMod c,
          mrscEin r s c lam ((v : ℤ), i) * mrscSin r s c lam ((v : ℤ), i) : ℕ) -
        ((k₁ * (r + s) / Nat.lcm c (r + s) : ℕ) : ℤ) := by
  set lam_top := rskDiagram r s k
  suffices ∀ n : ℕ, ∀ ν : YoungDiagram, ν ≤ lam_top → lam_top.card - ν.card = n →
      ((critPlus r s c ν + critMinus r s c ν : ℕ) : ℤ) =
        (∑ v ∈ Finset.range (k + 1), ∑ i : ZMod c,
            mrscEin r s c ν ((v : ℤ), i) * mrscSin r s c ν ((v : ℤ), i) : ℕ) -
          ((k₁ * (r + s) / Nat.lcm c (r + s) : ℕ) : ℤ) from
    this (lam_top.card - lam.card) lam hle rfl
  intro n; induction n with
  | zero =>
    intro ν hν_le h0
    obtain rfl : ν = lam_top :=
      YoungDiagram.ext (Finset.eq_of_subset_of_card_le hν_le (Nat.le_of_sub_eq_zero h0))
    exact critPlus_add_critMinus_rskDiagram hr hs hrs hk hc_dvd
  | succ n ih =>
    intro ν hν_le hcard
    have hν_lt : ν < lam_top := lt_of_le_of_ne hν_le fun heq ↦ by
      rw [heq, Nat.sub_self] at hcard; cases hcard
    obtain ⟨ν', hsucc⟩ := exists_isRscSucc r s c ν
    have hν'_le : ν' ≤ lam_top := le_rskDiagram_of_lt_of_isRscSucc hr hs hν_lt hsucc
    have ihν' := ih ν' hν'_le (by rw [hsucc.card_eq]; omega)
    obtain ⟨p, hp, hmin, rfl, hdiff⟩ := hsucc.exists_critPlus_add_critMinus_sub hr hs
    set u := mrscVertexMap r s c p
    have hν'_mem : (p.2, p.1) ∈ lam_top := hν'_le ((mem_addCorner_iff hp).mpr (Or.inl rfl))
    have hp_wt : s * (p.1 + 1) + r * (p.2 + 1) ≤ k := (mem_rskDiagram_iff hr hs).mp hν'_mem
    have hu1_nn : 0 ≤ u.1 := mrscVertexMap_fst_nonneg r s c p
    have hu1_hi : u.1 + (r : ℤ) + (s : ℤ) ≤ (k : ℤ) := by
      have : (s : ℤ) * ((p.1 : ℤ) + 1) + (r : ℤ) * ((p.2 : ℤ) + 1) ≤ k := by exact_mod_cast hp_wt
      dsimp only [u, mrscVertexMap_apply]; linarith
    let v₁ : ℕ := (u.1 + (r : ℤ) + (s : ℤ)).toNat
    let v₂ : ℕ := (u.1 + (s : ℤ)).toNat
    have hv₁_eq : (v₁ : ℤ) = u.1 + (r : ℤ) + (s : ℤ) := Int.toNat_of_nonneg (by omega)
    have hv₂_eq : (v₂ : ℤ) = u.1 + (s : ℤ) := Int.toNat_of_nonneg (by omega)
    have hv₁_mem : v₁ ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hv₂_mem : v₂ ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hv₂_ne : v₂ ≠ v₁ := by omega
    have hE0 : mrscEin r s c ν u = 0 := mrscEin_eq_zero_of_min_addableCorner hs hmin
    have hS0 : mrscSout r s c ν u = 0 := mrscSout_eq_zero_of_min_addableCorner hr hmin
    have hEout_eq : mrscEout r s c ν u = mrscSin r s c ν u := by
      have := mrscEin_add_mrscSin_eq_mrscEout_add_mrscSout hr hs c ν u; omega
    have hterm_eq : ∀ w : ℤ × ZMod c, w ≠ (u.1 + (r : ℤ) + (s : ℤ), u.2) →
        w ≠ (u.1 + (s : ℤ), u.2 + 1) →
        (mrscEin r s c (addCorner ν p hp) w * mrscSin r s c (addCorner ν p hp) w : ℤ) -
          (mrscEin r s c ν w * mrscSin r s c ν w : ℤ) = 0 := fun w hw₁ hw₂ ↦ by
      have hE := mrscEin_addCorner hr hs hp w
      have hS := mrscSin_addCorner hr hs hp w
      rw [ite_eq_right hw₁, ite_eq_right hw₂] at hE
      rw [ite_eq_right hw₂] at hS
      by_cases hwu : w = u
      · rw [hwu] at hE ⊢; have hE' : mrscEin r s c (addCorner ν p hp) u = 0 := by omega
        rw [hE0, hE', Nat.cast_zero, zero_mul, zero_mul, sub_self]
      · rw [ite_eq_right hwu] at hS
        have h1 : mrscEin r s c (addCorner ν p hp) w = mrscEin r s c ν w := by omega
        have h2 : mrscSin r s c (addCorner ν p hp) w = mrscSin r s c ν w := by omega
        rw [h1, h2, sub_self]
    have hsum_diff :
        ((∑ v ∈ Finset.range (k + 1), ∑ j : ZMod c,
            mrscEin r s c (addCorner ν p hp) ((v : ℤ), j) *
              mrscSin r s c (addCorner ν p hp) ((v : ℤ), j) : ℕ) : ℤ) -
          ((∑ v ∈ Finset.range (k + 1), ∑ j : ZMod c,
              mrscEin r s c ν ((v : ℤ), j) * mrscSin r s c ν ((v : ℤ), j) : ℕ) : ℤ) =
          (mrscSin r s c ν u : ℤ) - 1 +
            ((mrscSin r s c ν (u.1 + (r : ℤ) + (s : ℤ), u.2) : ℤ) -
              (mrscSout r s c ν (u.1 + (r : ℤ) + (s : ℤ), u.2) : ℤ)) := by
      push_cast
      rw [← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase _ _ hv₁_mem,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hv₂_ne, hv₂_mem⟩),
        Finset.sum_eq_zero (fun v hv ↦ Finset.sum_eq_zero fun j _ ↦ by
          have hv1 : v ≠ v₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          have hv2 : v ≠ v₂ := (Finset.mem_erase.mp hv).1
          exact hterm_eq ((v : ℤ), j) (fun h ↦ hv1 (by have := congrArg Prod.fst h; omega))
            (fun h ↦ hv2 (by have := congrArg Prod.fst h; omega))),
        add_zero,
        Finset.sum_eq_single u.2 (fun j _ hj ↦ hterm_eq ((v₁ : ℤ), j)
          (fun h ↦ hj (congrArg Prod.snd h)) (fun h ↦ hv₂_ne (by
            have := congrArg Prod.fst h; omega))) (fun h ↦ absurd (Finset.mem_univ u.2) h),
        Finset.sum_eq_single (u.2 + 1) (fun j _ hj ↦ hterm_eq ((v₂ : ℤ), j)
          (fun h ↦ hv₂_ne (by have := congrArg Prod.fst h; omega))
          (fun h ↦ hj (congrArg Prod.snd h))) (fun h ↦ absurd (Finset.mem_univ _) h),
        hv₁_eq, hv₂_eq]
      set w₁ : ℤ × ZMod c := (u.1 + (r : ℤ) + (s : ℤ), u.2)
      set w₂ : ℤ × ZMod c := (u.1 + (s : ℤ), u.2 + 1)
      have hw₁₂ : w₁ ≠ w₂ := fun h ↦ by
        have := congrArg Prod.fst h; dsimp only [w₁, w₂] at this; omega
      have hw₁u : w₁ ≠ u := fun h ↦ by have := congrArg Prod.fst h; dsimp only [w₁] at this; omega
      have hw₂u : w₂ ≠ u := fun h ↦ by have := congrArg Prod.fst h; dsimp only [w₂] at this; omega
      have hEw₁ := mrscEin_addCorner hr hs hp w₁
      have hSw₁ := mrscSin_addCorner hr hs hp w₁
      rw [ite_eq_left rfl, ite_eq_right hw₁₂] at hEw₁
      rw [ite_eq_right hw₁u, ite_eq_right hw₁₂] at hSw₁
      have hEw₂ := mrscEin_addCorner hr hs hp w₂
      have hSw₂ := mrscSin_addCorner hr hs hp w₂
      rw [ite_eq_left rfl, ite_eq_right hw₁₂.symm] at hEw₂
      rw [ite_eq_left rfl, ite_eq_right hw₂u] at hSw₂
      have hEw₁' : (mrscEin r s c (addCorner ν p hp) w₁ : ℤ) = (mrscEin r s c ν w₁ : ℤ) + 1 := by
        exact_mod_cast hEw₁
      have hSw₁' : (mrscSin r s c (addCorner ν p hp) w₁ : ℤ) = (mrscSin r s c ν w₁ : ℤ) := by
        exact_mod_cast hSw₁
      have hEw₂' : (mrscEin r s c (addCorner ν p hp) w₂ : ℤ) = (mrscEin r s c ν w₂ : ℤ) - 1 := by
        have : mrscEin r s c (addCorner ν p hp) w₂ + 1 = mrscEin r s c ν w₂ := hEw₂
        omega
      have hSw₂' : (mrscSin r s c (addCorner ν p hp) w₂ : ℤ) = (mrscSin r s c ν w₂ : ℤ) + 1 := by
        exact_mod_cast hSw₂
      have hEin_w₂ : mrscEin r s c ν w₂ = mrscSin r s c ν u := by
        dsimp only [w₂]; rw [mrscEin_add_east, ← hEout_eq]
      have hSin_w₂ : mrscSin r s c ν w₂ = mrscSout r s c ν w₁ := by
        dsimp only [w₁, w₂]; rw [← mrscSin_sub_south, show u.1 + (r : ℤ) + (s : ℤ) - (r : ℤ) =
          u.1 + (s : ℤ) by ring]
      rw [hEw₁', hSw₁', hEw₂', hSw₂', hEin_w₂, hSin_w₂]; ring
    linarith

/-- Proposition 6.7 (`ctot formula`) for all `lam <_{r,s,c} rskDiagram r s k`. -/
theorem critPlus_add_critMinus_eq_of_rscLt_rskDiagram {r s c k k₁ : ℕ} (hr : 0 < r) (hs : 0 < s)
    [NeZero c] (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁)
    {lam : YoungDiagram} (hlt : RscLt r s c lam (rskDiagram r s k)) :
    ((critPlus r s c lam + critMinus r s c lam : ℕ) : ℤ) =
      (∑ v ∈ Finset.range (k + 1), ∑ i : ZMod c,
          mrscEin r s c lam ((v : ℤ), i) * mrscSin r s c lam ((v : ℤ), i) : ℕ) -
        ((k₁ * (r + s) / Nat.lcm c (r + s) : ℕ) : ℤ) :=
  critPlus_add_critMinus_eq_of_le_rskDiagram hr hs hrs hk hc_dvd hlt.lt.le

/-- Natural-number formulation of Proposition 6.7 using `(hc : 0 < c)` and `Finset.range c`. -/
theorem critPlus_add_critMinus_eq_nat_of_rscLt_rskDiagram {r s c k k₁ : ℕ} (hr : 0 < r)
    (hs : 0 < s) (hc : 0 < c) (hrs : Nat.Coprime r s) (hk : k = r * s * k₁) (hc_dvd : c ∣ k₁)
    {lam : YoungDiagram} (hlt : RscLt r s c lam (rskDiagram r s k)) :
    k₁ * (r + s) / Nat.lcm c (r + s) ≤
      ∑ v ∈ Finset.range (k + 1), ∑ i ∈ Finset.range c,
        mrscEin r s c lam ((v : ℤ), (i : ZMod c)) *
          mrscSin r s c lam ((v : ℤ), (i : ZMod c)) ∧
      critPlus r s c lam + critMinus r s c lam =
        (∑ v ∈ Finset.range (k + 1), ∑ i ∈ Finset.range c,
          mrscEin r s c lam ((v : ℤ), (i : ZMod c)) *
            mrscSin r s c lam ((v : ℤ), (i : ZMod c))) -
          k₁ * (r + s) / Nat.lcm c (r + s) := by
  have : NeZero c := ⟨hc.ne'⟩
  have hz := critPlus_add_critMinus_eq_of_rscLt_rskDiagram hr hs hrs hk hc_dvd hlt
  have hsum : (∑ v ∈ Finset.range (k + 1), ∑ i : ZMod c,
      mrscEin r s c lam ((v : ℤ), i) * mrscSin r s c lam ((v : ℤ), i)) =
      ∑ v ∈ Finset.range (k + 1), ∑ i ∈ Finset.range c,
        mrscEin r s c lam ((v : ℤ), (i : ZMod c)) *
          mrscSin r s c lam ((v : ℤ), (i : ZMod c)) :=
    Finset.sum_congr rfl fun v _ ↦ (Finset.sum_bij (fun (i : ℕ) _ ↦ (i : ZMod c))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb hab ↦ by
        have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
        have hval := congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hval)
      (fun j _ ↦ ⟨j.val, Finset.mem_range.mpr j.val_lt, ZMod.natCast_zmod_val j⟩)
      fun _ _ ↦ rfl).symm
  rw [hsum] at hz
  exact ⟨by omega, by omega⟩

/-! ### 3. Directed walks in $M_{r,s,c}(\lambda)$ and cylindrical winding numbers -/

/-- A directed walk from `u` to `w` in the ambient multigraph $M_{r,s,c}(\lambda)$. -/
inductive MrscDirectedWalk (r s c : ℕ) (lam : YoungDiagram) :
    ℤ × ZMod c → ℤ × ZMod c → Type
  | nil (u : ℤ × ZMod c) : MrscDirectedWalk r s c lam u u
  | cons {u v w : ℤ × ZMod c} (e : BoundaryEdge lam)
      (hs : (mrscAmbientGraph r s c lam).src e = u)
      (ht : (mrscAmbientGraph r s c lam).tgt e = v) :
      MrscDirectedWalk r s c lam v w → MrscDirectedWalk r s c lam u w

namespace MrscDirectedWalk

/-- Number of edges in a directed walk in $M_{r,s,c}(\lambda)$. -/
def length {r s c : ℕ} {lam : YoungDiagram} {u w : ℤ × ZMod c} :
    MrscDirectedWalk r s c lam u w → ℕ
  | .nil _ => 0
  | .cons _ _ _ p => p.length + 1

@[simp, grind =] theorem length_nil {r s c : ℕ} {lam : YoungDiagram} (u : ℤ × ZMod c) :
    (MrscDirectedWalk.nil (r := r) (s := s) (c := c) (lam := lam) u).length = 0 := by
  unfold length; rfl

@[simp, grind =] theorem length_cons {r s c : ℕ} {lam : YoungDiagram} {u v w : ℤ × ZMod c}
    (e : BoundaryEdge lam) (hs : (mrscAmbientGraph r s c lam).src e = u)
    (ht : (mrscAmbientGraph r s c lam).tgt e = v) (p : MrscDirectedWalk r s c lam v w) :
    (MrscDirectedWalk.cons e hs ht p).length = p.length + 1 := by
  cases p <;> (unfold length; rfl)

/-- Concatenation of two directed walks in $M_{r,s,c}(\lambda)$. -/
def append {r s c : ℕ} {lam : YoungDiagram} {u v w : ℤ × ZMod c} :
    MrscDirectedWalk r s c lam u v → MrscDirectedWalk r s c lam v w →
      MrscDirectedWalk r s c lam u w
  | .nil _, q => q
  | .cons e hs ht p, q => .cons e hs ht (p.append q)

@[simp] theorem nil_append {r s c : ℕ} {lam : YoungDiagram} {u w : ℤ × ZMod c}
    (q : MrscDirectedWalk r s c lam u w) : (MrscDirectedWalk.nil u).append q = q := by
  unfold append; rfl

@[simp] theorem cons_append {r s c : ℕ} {lam : YoungDiagram} {u v x w : ℤ × ZMod c}
    (e : BoundaryEdge lam) (hs : (mrscAmbientGraph r s c lam).src e = u)
    (ht : (mrscAmbientGraph r s c lam).tgt e = v) (p : MrscDirectedWalk r s c lam v x)
    (q : MrscDirectedWalk r s c lam x w) :
    (MrscDirectedWalk.cons e hs ht p).append q = MrscDirectedWalk.cons e hs ht (p.append q) := by
  cases p <;> (unfold append; rfl)

@[simp] theorem append_nil {r s c : ℕ} {lam : YoungDiagram} {u v : ℤ × ZMod c}
    (p : MrscDirectedWalk r s c lam u v) : p.append (MrscDirectedWalk.nil v) = p := by
  induction p with
  | nil _ => simp
  | cons e hs ht p ih => simp [ih]

@[simp, grind =] theorem length_append {r s c : ℕ} {lam : YoungDiagram} {u v w : ℤ × ZMod c}
    (p : MrscDirectedWalk r s c lam u v) (q : MrscDirectedWalk r s c lam v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp
  | cons _ _ _ _ ih => simp [ih, Nat.add_right_comm]

/-- Embeds a `DirectedMultigraph.DirectedWalk` in `mrscAmbientGraph r s c lam` into
`MrscDirectedWalk`. -/
def ofDirectedWalk {r s c : ℕ} {lam : YoungDiagram} {T : Finset (BoundaryEdge lam)}
    {u w : ℤ × ZMod c} :
    (mrscAmbientGraph r s c lam).toDirectedMultigraph.DirectedWalk T u w →
      MrscDirectedWalk r s c lam u w
  | .nil _ => .nil _
  | .cons e _ hs ht p => .cons e hs ht (ofDirectedWalk p)

@[simp, grind =] theorem length_ofDirectedWalk {r s c : ℕ} {lam : YoungDiagram}
    {T : Finset (BoundaryEdge lam)} {u w : ℤ × ZMod c}
    (p : (mrscAmbientGraph r s c lam).toDirectedMultigraph.DirectedWalk T u w) :
    (ofDirectedWalk p).length = p.length := by
  induction p with
  | nil _ => unfold ofDirectedWalk; simp
  | cons _ _ _ _ _ ih => unfold ofDirectedWalk; simp [ih]

/-- Embeds a `DirectedMultigraph.DirectedWalk` in `mrscGraph r s c lam` into
`MrscDirectedWalk`. -/
def ofMrscGraphWalk {r s c : ℕ} {lam : YoungDiagram} {T : Finset (BoundaryEdge lam)}
    {u w : MrscVert r s c lam} :
    (mrscGraph r s c lam).toDirectedMultigraph.DirectedWalk T u w →
      MrscDirectedWalk r s c lam u.1 w.1
  | .nil _ => .nil _
  | .cons e _ hs ht p =>
      .cons e (((mrscAmbientGraph_src r s c lam e).trans
          (mrscGraph_src_coe r s c lam e).symm).trans (congrArg Subtype.val hs))
        (((mrscAmbientGraph_tgt r s c lam e).trans
          (mrscGraph_tgt_coe r s c lam e).symm).trans (congrArg Subtype.val ht))
        (ofMrscGraphWalk p)

@[simp, grind =] theorem length_ofMrscGraphWalk {r s c : ℕ} {lam : YoungDiagram}
    {T : Finset (BoundaryEdge lam)} {u w : MrscVert r s c lam}
    (p : (mrscGraph r s c lam).toDirectedMultigraph.DirectedWalk T u w) :
    (ofMrscGraphWalk p).length = p.length := by
  induction p with
  | nil _ => unfold ofMrscGraphWalk; simp
  | cons e he hs ht rest ih =>
    unfold ofMrscGraphWalk
    rw [length_cons, ih]; rfl

end MrscDirectedWalk

/-- Shift characterization of lattice points in $\mathbb{Z}^2$ sharing the same projection under
`mrscIntVertexMap r s c`. -/
theorem mrscIntVertexMap_eq_iff_shift {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : Nat.Coprime r s) {p₀ p : ℤ × ℤ} :
    mrscIntVertexMap r s c p = mrscIntVertexMap r s c p₀ ↔
      ∃ k : ℤ,
        p.1 = p₀.1 + k * ((Nat.lcm c (r + s) / (r + s) : ℕ) : ℤ) * (r : ℤ) ∧
          p.2 = p₀.2 - k * ((Nat.lcm c (r + s) / (r + s) : ℕ) : ℤ) * (s : ℤ) := by
  set L : ℕ := Nat.lcm c (r + s)
  set d : ℕ := L / (r + s)
  have hd_mul : d * (r + s) = L := Nat.div_mul_cancel (Nat.dvd_lcm_right c (r + s))
  have hc_dvd_L : (c : ℤ) ∣ (L : ℤ) := Int.ofNat_dvd.mpr (Nat.dvd_lcm_left c (r + s))
  rw [mrscIntVertexMap_apply, mrscIntVertexMap_apply, Prod.mk.injEq]
  refine ⟨fun ⟨hv, hi⟩ ↦ ?_, fun ⟨k, hx, hy⟩ ↦ ?_⟩
  · have hlin : (s : ℤ) * (p.1 - p₀.1) = (r : ℤ) * (p₀.2 - p.2) := by linarith
    have hnat : r ∣ s * (p.1 - p₀.1).natAbs :=
      ⟨(p₀.2 - p.2).natAbs, by simpa [Int.natAbs_mul] using congrArg Int.natAbs hlin⟩
    obtain ⟨a, ha⟩ : (r : ℤ) ∣ p.1 - p₀.1 :=
      Int.ofNat_dvd_left.mpr (hrs.dvd_of_dvd_mul_left hnat)
    have hy_eq : p₀.2 - p.2 = (s : ℤ) * a :=
      mul_left_cancel₀ (by positivity : (r : ℤ) ≠ 0) <| by rw [← hlin, ha]; ring
    have hdiff : (p.1 - p.2) - (p₀.1 - p₀.2) = a * ((r + s : ℕ) : ℤ) := by push_cast; linarith
    have hcdvd : (c : ℤ) ∣ a * ((r + s : ℕ) : ℤ) := by
      rw [← hdiff]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub, hi, sub_self])
    have hLdvd : (L : ℤ) ∣ a * ((r + s : ℕ) : ℤ) := by
      rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast] at hcdvd ⊢
      refine Nat.lcm_dvd hcdvd ?_
      rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]; exact dvd_mul_left _ _
    obtain ⟨k, rfl⟩ : (d : ℤ) ∣ a :=
      (mul_dvd_mul_iff_right (by positivity : ((r + s : ℕ) : ℤ) ≠ 0)).mp
        (by rwa [← Nat.cast_mul, hd_mul])
    exact ⟨k, by linarith, by linarith⟩
  · refine ⟨by rw [hx, hy]; ring, ?_⟩
    have hd_int : (d : ℤ) * ((r + s : ℕ) : ℤ) = (L : ℤ) := by exact_mod_cast hd_mul
    have hsub : p.1 - p.2 = (p₀.1 - p₀.2) + k * (L : ℤ) := by
      rw [hx, hy]
      calc p₀.1 + k * (d : ℤ) * (r : ℤ) - (p₀.2 - k * (d : ℤ) * (s : ℤ))
          = (p₀.1 - p₀.2) + k * ((d : ℤ) * ((r : ℤ) + (s : ℤ))) := by ring
        _ = (p₀.1 - p₀.2) + k * (L : ℤ) := by rw [← Nat.cast_add, hd_int]
    obtain ⟨q, hq⟩ := hc_dvd_L
    rw [hsub, Int.cast_add, Int.cast_mul, hq, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, mul_zero, add_zero]

private def stepLattice (dir : SEDir) (p : ℤ × ℤ) : ℤ × ℤ :=
  match dir with
  | .east => (p.1 + 1, p.2)
  | .south => (p.1, p.2 - 1)

private theorem stepLattice_sub (dir : SEDir) (p : ℤ × ℤ) :
    (stepLattice dir p).1 - (stepLattice dir p).2 = p.1 - p.2 + 1 := by
  cases dir <;> simp [stepLattice] <;> ring

private theorem mrscIntVertexMap_stepLattice {r s c : ℕ} {lam : YoungDiagram}
    {e : BoundaryEdge lam} {p : ℤ × ℤ}
    (hp : mrscIntVertexMap r s c p = (mrscAmbientGraph r s c lam).src e) :
    mrscIntVertexMap r s c (stepLattice e.dir p) = (mrscAmbientGraph r s c lam).tgt e := by
  rcases SEDir.eq_south_or_eq_east e.dir with hS | hE
  · have ht := mrscAmbientGraph_tgt_of_dir_south (r := r) (s := s) (c := c) hS
    rw [hS, stepLattice, ht, ← hp, mrscIntVertexMap_apply, mrscIntVertexMap_apply]
    ext <;> dsimp only
    · ring
    · push_cast; ring
  · have ht := mrscAmbientGraph_tgt_of_dir_east (r := r) (s := s) (c := c) hE
    rw [hE, stepLattice, ht, ← hp, mrscIntVertexMap_apply, mrscIntVertexMap_apply]
    ext <;> dsimp only
    · ring
    · push_cast; ring

private def liftEnd (p₀ : ℤ × ℤ) {r s c : ℕ} {lam : YoungDiagram} :
    ∀ {u w : ℤ × ZMod c}, MrscDirectedWalk r s c lam u w → ℤ × ℤ
  | _, _, .nil _ => p₀
  | _, _, .cons e _ _ rest => liftEnd (stepLattice e.dir p₀) rest

private theorem liftEnd_sub {r s c : ℕ} {lam : YoungDiagram} {u w : ℤ × ZMod c}
    (p₀ : ℤ × ℤ) (p : MrscDirectedWalk r s c lam u w) :
    (liftEnd p₀ p).1 - (liftEnd p₀ p).2 = p₀.1 - p₀.2 + (p.length : ℤ) := by
  induction p generalizing p₀ with
  | nil _ => simp [liftEnd]
  | cons e _ _ _ ih =>
    rw [liftEnd, ih, stepLattice_sub, MrscDirectedWalk.length_cons]
    push_cast; ring

private theorem mrscIntVertexMap_liftEnd {r s c : ℕ} {lam : YoungDiagram} {u w : ℤ × ZMod c}
    {p₀ : ℤ × ℤ} (hp₀ : mrscIntVertexMap r s c p₀ = u) (p : MrscDirectedWalk r s c lam u w) :
    mrscIntVertexMap r s c (liftEnd p₀ p) = w := by
  induction p generalizing p₀ with
  | nil _ => exact hp₀
  | cons e hs ht _ ih =>
    rw [liftEnd]
    exact ih ((mrscIntVertexMap_stepLattice (hp₀.trans hs.symm)).trans ht)

/-- Proposition 6.8(1): any two directed walks `p₁`, `p₂` in $M_{r,s,c}(\lambda)$ between the
same endpoints `u` and `w` have lengths congruent modulo `Nat.lcm c (r + s)`. -/
theorem MrscDirectedWalk.lcm_dvd_length_sub {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : Nat.Coprime r s) {lam : YoungDiagram} {u w : ℤ × ZMod c}
    (p₁ p₂ : MrscDirectedWalk r s c lam u w) :
    (Nat.lcm c (r + s) : ℤ) ∣ (p₁.length : ℤ) - (p₂.length : ℤ) := by
  cases p₁ with
  | nil _ =>
    cases p₂ with
    | nil _ => simp
    | cons e₂ hs₂ ht₂ r₂ =>
      let p₀ : ℤ × ℤ := (e₂.srcPt.1, e₂.srcPt.2)
      have hp₀ : mrscIntVertexMap r s c p₀ = u := by
        simpa [p₀, mrscAmbientGraph_src] using hs₂
      have heq := (mrscIntVertexMap_eq_iff_shift hr hs hrs
        (p := liftEnd p₀ (.nil u : MrscDirectedWalk r s c lam u u))
        (p₀ := liftEnd p₀ (.cons e₂ hs₂ ht₂ r₂))).mp
        ((mrscIntVertexMap_liftEnd hp₀ (.nil u : MrscDirectedWalk r s c lam u u)).trans
          (mrscIntVertexMap_liftEnd hp₀ (.cons e₂ hs₂ ht₂ r₂)).symm)
      obtain ⟨k, hx, hy⟩ := heq
      have hsub1 := liftEnd_sub p₀ (.nil u : MrscDirectedWalk r s c lam u u)
      have hsub2 := liftEnd_sub p₀ (.cons e₂ hs₂ ht₂ r₂)
      set L := Nat.lcm c (r + s); set d := L / (r + s)
      have hd_mul : (d : ℤ) * ((r : ℤ) + (s : ℤ)) = (L : ℤ) := by
        exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_right c (r + s))
      refine ⟨k, ?_⟩
      calc (MrscDirectedWalk.length (.nil u) : ℤ) -
              (MrscDirectedWalk.length (.cons e₂ hs₂ ht₂ r₂) : ℤ)
          = ((liftEnd p₀ (.nil u)).1 - (liftEnd p₀ (.nil u)).2) -
              ((liftEnd p₀ (.cons e₂ hs₂ ht₂ r₂)).1 - (liftEnd p₀ (.cons e₂ hs₂ ht₂ r₂)).2) := by
            rw [hsub1, hsub2]; ring
        _ = k * ((d : ℤ) * ((r : ℤ) + (s : ℤ))) := by rw [hx, hy]; ring
        _ = (L : ℤ) * k := by rw [hd_mul, mul_comm]
  | cons e₁ hs₁ ht₁ r₁ =>
    let p₀ : ℤ × ℤ := (e₁.srcPt.1, e₁.srcPt.2)
    have hp₀ : mrscIntVertexMap r s c p₀ = u := by
      simpa [p₀, mrscAmbientGraph_src] using hs₁
    have heq := (mrscIntVertexMap_eq_iff_shift hr hs hrs
      (p := liftEnd p₀ (.cons e₁ hs₁ ht₁ r₁)) (p₀ := liftEnd p₀ p₂)).mp
      ((mrscIntVertexMap_liftEnd hp₀ (.cons e₁ hs₁ ht₁ r₁)).trans
        (mrscIntVertexMap_liftEnd hp₀ p₂).symm)
    obtain ⟨k, hx, hy⟩ := heq
    have hsub1 := liftEnd_sub p₀ (.cons e₁ hs₁ ht₁ r₁)
    have hsub2 := liftEnd_sub p₀ p₂
    set L := Nat.lcm c (r + s); set d := L / (r + s)
    have hd_mul : (d : ℤ) * ((r : ℤ) + (s : ℤ)) = (L : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_right c (r + s))
    refine ⟨k, ?_⟩
    calc (MrscDirectedWalk.length (.cons e₁ hs₁ ht₁ r₁) : ℤ) - (p₂.length : ℤ)
        = ((liftEnd p₀ (.cons e₁ hs₁ ht₁ r₁)).1 - (liftEnd p₀ (.cons e₁ hs₁ ht₁ r₁)).2) -
            ((liftEnd p₀ p₂).1 - (liftEnd p₀ p₂).2) := by
          rw [hsub1, hsub2]; ring
      _ = k * ((d : ℤ) * ((r : ℤ) + (s : ℤ))) := by rw [hx, hy]; ring
      _ = (L : ℤ) * k := by rw [hd_mul, mul_comm]

/-- Predicate that vertex `u : ℤ × ZMod c` lies on the cylinder boundary line `x - y ≡ n (mod L)`
for the cylinder strip `n ≤ x - y < n + lcm(c, r + s)`. -/
def IsUpperBoundaryVertex (r s c : ℕ) (n : ℤ) (u : ℤ × ZMod c) : Prop :=
  ∃ p : ℤ × ℤ, mrscIntVertexMap r s c p = u ∧ p.1 - p.2 = n

theorem isUpperBoundaryVertex_def (r s c : ℕ) (n : ℤ) (u : ℤ × ZMod c) :
    IsUpperBoundaryVertex r s c n u ↔
      ∃ p : ℤ × ℤ, mrscIntVertexMap r s c p = u ∧ p.1 - p.2 = n := Iff.rfl

/-- `u` lies on the boundary strip `x - y ≡ n (mod L)` iff any lattice representative `p` of `u`
satisfies `lcm(c, r + s) ∣ p.1 - p.2 - n`. -/
theorem isUpperBoundaryVertex_iff_dvd {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : Nat.Coprime r s) (n : ℤ) {u : ℤ × ZMod c} {p : ℤ × ℤ}
    (hp : mrscIntVertexMap r s c p = u) :
    IsUpperBoundaryVertex r s c n u ↔ (Nat.lcm c (r + s) : ℤ) ∣ p.1 - p.2 - n := by
  set L := Nat.lcm c (r + s); set d := L / (r + s)
  have hd_mul : (d : ℤ) * ((r : ℤ) + (s : ℤ)) = (L : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_right c (r + s))
  refine ⟨fun ⟨q, hqu, hqn⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨k, hx, hy⟩ := (mrscIntVertexMap_eq_iff_shift hr hs hrs).mp (hp.trans hqu.symm)
    refine ⟨k, ?_⟩
    calc p.1 - p.2 - n = (q.1 + k * (d : ℤ) * (r : ℤ)) - (q.2 - k * (d : ℤ) * (s : ℤ)) - n := by
            rw [hx, hy]
      _ = (q.1 - q.2 - n) + k * ((d : ℤ) * ((r : ℤ) + (s : ℤ))) := by ring
      _ = (L : ℤ) * k := by rw [hqn, sub_self, zero_add, hd_mul, mul_comm]
  · refine ⟨(p.1 - k * (d : ℤ) * (r : ℤ), p.2 + k * (d : ℤ) * (s : ℤ)), ?_, ?_⟩
    · rw [← hp]
      exact (mrscIntVertexMap_eq_iff_shift hr hs hrs).mpr
        ⟨-k, by dsimp only; ring, by dsimp only; ring⟩
    · dsimp only
      calc p.1 - k * (d : ℤ) * (r : ℤ) - (p.2 + k * (d : ℤ) * (s : ℤ))
          = (p.1 - p.2) - k * ((d : ℤ) * ((r : ℤ) + (s : ℤ))) := by ring
        _ = (p.1 - p.2) - (L : ℤ) * k := by rw [hd_mul, mul_comm]
        _ = n := by linarith

/-- Canonical cylindrical winding number of a directed walk in $M_{r,s,c}(\lambda)$ with respect
to the cylinder strip `n ≤ x - y < n + lcm(c, r + s)`: counts arrivals at the upper boundary
strip strictly after leaving the start vertex and on or before reaching the target vertex. -/
noncomputable def cylWindingNumber (r s c : ℕ) (n : ℤ) {lam : YoungDiagram} :
    ∀ {u w : ℤ × ZMod c}, MrscDirectedWalk r s c lam u w → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons (v := v) _ _ _ rest =>
      let _ := Classical.propDecidable
      (if IsUpperBoundaryVertex r s c n v then 1 else 0) + cylWindingNumber r s c n rest

@[simp, grind =] theorem cylWindingNumber_nil (r s c : ℕ) (n : ℤ) {lam : YoungDiagram}
    (u : ℤ × ZMod c) :
    cylWindingNumber r s c n (MrscDirectedWalk.nil (r := r) (s := s) (c := c) (lam := lam) u) =
      0 := by
  unfold cylWindingNumber; rfl

@[simp, grind =] theorem cylWindingNumber_cons (r s c : ℕ) (n : ℤ) {lam : YoungDiagram}
    {u v w : ℤ × ZMod c} (e : BoundaryEdge lam)
    (hs : (mrscAmbientGraph r s c lam).src e = u)
    (ht : (mrscAmbientGraph r s c lam).tgt e = v) (rest : MrscDirectedWalk r s c lam v w) :
    cylWindingNumber r s c n (MrscDirectedWalk.cons e hs ht rest) =
      (let _ := Classical.propDecidable; if IsUpperBoundaryVertex r s c n v then 1 else 0) +
        cylWindingNumber r s c n rest := by
  cases rest <;> (unfold cylWindingNumber; rfl)

@[simp, grind =] theorem cylWindingNumber_append (r s c : ℕ) (n : ℤ) {lam : YoungDiagram}
    {u v w : ℤ × ZMod c} (p : MrscDirectedWalk r s c lam u v)
    (q : MrscDirectedWalk r s c lam v w) :
    cylWindingNumber r s c n (p.append q) =
      cylWindingNumber r s c n p + cylWindingNumber r s c n q := by
  induction p with
  | nil _ => simp
  | cons _ _ _ _ ih => simp [ih, Nat.add_assoc]

/-- Exact division formula for `cylWindingNumber` starting from strip representative `p₀` with
`n ≤ p₀.1 - p₀.2 < n + lcm(c, r + s)`. -/
theorem cylWindingNumber_eq_div {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) {lam : YoungDiagram} {u w : ℤ × ZMod c} {n : ℤ} {p₀ : ℤ × ℤ}
    (hp₀ : mrscIntVertexMap r s c p₀ = u) (hlo : n ≤ p₀.1 - p₀.2)
    (hhi : p₀.1 - p₀.2 < n + (Nat.lcm c (r + s) : ℤ)) (p : MrscDirectedWalk r s c lam u w) :
    cylWindingNumber r s c n p =
      ((p₀.1 - p₀.2 - n).toNat + p.length) / Nat.lcm c (r + s) := by
  set L := Nat.lcm c (r + s)
  have hL : 0 < L := Nat.lcm_pos hc (by omega)
  induction p generalizing p₀ with
  | nil _ =>
    have ha : (p₀.1 - p₀.2 - n).toNat < L := by omega
    rw [cylWindingNumber_nil, MrscDirectedWalk.length_nil, add_zero, Nat.div_eq_of_lt ha]
  | @cons u v w e hs_e ht_e rest ih =>
    let a := (p₀.1 - p₀.2 - n).toNat
    have ha_eq : (a : ℤ) = p₀.1 - p₀.2 - n := Int.toNat_of_nonneg (by omega)
    have ha_lt : a < L := by omega
    let p₁ := stepLattice e.dir p₀
    have hp₁ : mrscIntVertexMap r s c p₁ = v :=
      (mrscIntVertexMap_stepLattice (hp₀.trans hs_e.symm)).trans ht_e
    have hp₁_sub : p₁.1 - p₁.2 = p₀.1 - p₀.2 + 1 := stepLattice_sub e.dir p₀
    have hbd_iff := isUpperBoundaryVertex_iff_dvd hr hs hrs n hp₁
    rw [cylWindingNumber_cons, MrscDirectedWalk.length_cons]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt ha_lt) with ha1_lt | ha1_eq
    · have hndvd : ¬ (L : ℤ) ∣ p₁.1 - p₁.2 - n := fun hdiv ↦ by
        have hpos : (0 : ℤ) < p₁.1 - p₁.2 - n := by omega
        have hle := Int.le_of_dvd hpos hdiv
        omega
      have ih' := ih hp₁ (by omega) (by omega)
      have ha1_toNat : (p₁.1 - p₁.2 - n).toNat = a + 1 := by omega
      split_ifs with hbd
      · exact absurd (hbd_iff.mp hbd) hndvd
      · rw [zero_add, ih', ha1_toNat]
        change (a + 1 + rest.length) / L = (a + (rest.length + 1)) / L
        rw [Nat.add_right_comm a 1 rest.length, Nat.add_assoc a rest.length 1]
    · set d := L / (r + s)
      have hd_mul : (d : ℤ) * ((r : ℤ) + (s : ℤ)) = (L : ℤ) := by
        exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_right c (r + s))
      let p₁' : ℤ × ℤ := (p₁.1 - (d : ℤ) * (r : ℤ), p₁.2 + (d : ℤ) * (s : ℤ))
      have hp₁' : mrscIntVertexMap r s c p₁' = v := by
        rw [← hp₁]
        exact (mrscIntVertexMap_eq_iff_shift hr hs hrs).mpr
          ⟨-1, by dsimp only [p₁']; ring, by dsimp only [p₁']; ring⟩
      have hp₁'_sub : p₁'.1 - p₁'.2 = n := by
        dsimp only [p₁']
        calc p₁.1 - (d : ℤ) * (r : ℤ) - (p₁.2 + (d : ℤ) * (s : ℤ))
            = (p₁.1 - p₁.2) - (d : ℤ) * ((r : ℤ) + (s : ℤ)) := by ring
          _ = n := by rw [hd_mul]; omega
      have hdvd : (L : ℤ) ∣ p₁.1 - p₁.2 - n := ⟨1, by omega⟩
      have ih' := ih hp₁' (by omega) (by omega)
      have h0 : (p₁'.1 - p₁'.2 - n).toNat = 0 := by omega
      split_ifs with hbd
      · rw [ih', h0, zero_add]
        change 1 + rest.length / L = (a + (rest.length + 1)) / L
        rw [show a + (rest.length + 1) = L + rest.length by omega,
          Nat.add_div_left rest.length hL]
        ring
      · exact absurd (hbd_iff.mpr hdvd) hbd

/-- Sharp repair of Proposition 6.8(2) in terms of steps `m = (n + lcm(c, r + s)) - (p₀.1 - p₀.2)`
below the upper boundary (`1 ≤ m ≤ lcm(c, r + s)`):
`cylWindingNumber r s c n p = q` iff `|p| = q * lcm(c, r + s) + u` with
`m - lcm(c, r + s) ≤ u < m`. -/
theorem cylWindingNumber_eq_iff {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) {lam : YoungDiagram} {u w : ℤ × ZMod c} {n : ℤ} {p₀ : ℤ × ℤ}
    (hp₀ : mrscIntVertexMap r s c p₀ = u) (hlo : n ≤ p₀.1 - p₀.2)
    (hhi : p₀.1 - p₀.2 < n + (Nat.lcm c (r + s) : ℤ))
    (p : MrscDirectedWalk r s c lam u w) (q : ℕ) :
    cylWindingNumber r s c n p = q ↔
      ∃ rem : ℤ,
        (p.length : ℤ) = (q : ℤ) * (Nat.lcm c (r + s) : ℤ) + rem ∧
          ((n + (Nat.lcm c (r + s) : ℤ) - (p₀.1 - p₀.2)) - (Nat.lcm c (r + s) : ℤ)) ≤ rem ∧
          rem < n + (Nat.lcm c (r + s) : ℤ) - (p₀.1 - p₀.2) := by
  set L := Nat.lcm c (r + s)
  have hL : 0 < L := Nat.lcm_pos hc (by omega)
  rw [cylWindingNumber_eq_div hr hs hc hrs hp₀ hlo hhi p]
  set a := (p₀.1 - p₀.2 - n).toNat
  have ha_eq : (a : ℤ) = p₀.1 - p₀.2 - n := Int.toNat_of_nonneg (by omega)
  constructor
  · intro hdiv
    have hlt := Nat.lt_div_mul_add hL (a := a + p.length)
    have hle := Nat.div_mul_le_self (a + p.length) L
    rw [hdiv] at hlt hle
    refine ⟨(p.length : ℤ) - (q : ℤ) * (L : ℤ), by ring, ?_, ?_⟩
    · have : (q : ℤ) * (L : ℤ) ≤ (a : ℤ) + (p.length : ℤ) := by exact_mod_cast hle
      omega
    · have : (a : ℤ) + (p.length : ℤ) < (q : ℤ) * (L : ℤ) + (L : ℤ) := by exact_mod_cast hlt
      omega
  · rintro ⟨rem, hlen, h1, h2⟩
    have hlo_Z : (q : ℤ) * (L : ℤ) ≤ (a : ℤ) + (p.length : ℤ) := by
      dsimp only [L] at *; omega
    have hhi_Z : (a : ℤ) + (p.length : ℤ) < ((q + 1 : ℕ) : ℤ) * (L : ℤ) := by
      dsimp only [L] at *; push_cast; nlinarith
    have hlo_nat : q * L ≤ a + p.length := by exact_mod_cast hlo_Z
    have hhi_nat : a + p.length < L * (q + 1) := by
      rw [mul_comm]; exact_mod_cast hhi_Z
    exact le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hhi_nat))
      ((Nat.le_div_iff_mul_le hL).mpr hlo_nat)

/-- Sharp repair of Proposition 6.8(2) in terms of steps `m_low = (p₀.1 - p₀.2) - n` above the
lower boundary (`0 ≤ m_low < lcm(c, r + s)`):
`cylWindingNumber r s c n p = q` iff `|p| = q * lcm(c, r + s) + u` with
`-m_low ≤ u < lcm(c, r + s) - m_low`. -/
theorem cylWindingNumber_eq_iff_stepsAbove {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) {lam : YoungDiagram} {u w : ℤ × ZMod c} {n : ℤ} {p₀ : ℤ × ℤ}
    (hp₀ : mrscIntVertexMap r s c p₀ = u) (hlo : n ≤ p₀.1 - p₀.2)
    (hhi : p₀.1 - p₀.2 < n + (Nat.lcm c (r + s) : ℤ))
    (p : MrscDirectedWalk r s c lam u w) (q : ℕ) :
    cylWindingNumber r s c n p = q ↔
      ∃ rem : ℤ,
        (p.length : ℤ) = (q : ℤ) * (Nat.lcm c (r + s) : ℤ) + rem ∧
          -(p₀.1 - p₀.2 - n) ≤ rem ∧ rem < (Nat.lcm c (r + s) : ℤ) - (p₀.1 - p₀.2 - n) := by
  rw [cylWindingNumber_eq_iff hr hs hc hrs hp₀ hlo hhi p q]
  refine exists_congr fun rem ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

/-- Two directed walks starting at the same vertex `u` (having a lattice representative) with
equal cylindrical winding number satisfy
`|(p₁.length : ℤ) - (p₂.length : ℤ)| < Nat.lcm c (r + s)`. -/
theorem abs_length_sub_lt_of_cylWindingNumber_eq {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hc : 0 < c) (hrs : Nat.Coprime r s) {lam : YoungDiagram} {u w₁ w₂ : ℤ × ZMod c} {n : ℤ}
    (hex : ∃ q₀ : ℤ × ℤ, mrscIntVertexMap r s c q₀ = u)
    (p₁ : MrscDirectedWalk r s c lam u w₁) (p₂ : MrscDirectedWalk r s c lam u w₂)
    (hw : cylWindingNumber r s c n p₁ = cylWindingNumber r s c n p₂) :
    |(p₁.length : ℤ) - (p₂.length : ℤ)| < (Nat.lcm c (r + s) : ℤ) := by
  have hex' : ∃ p : ℤ × ℤ, (s : ℤ) * p.1 + (r : ℤ) * p.2 = u.1 ∧
      ((p.1 - p.2 : ℤ) : ZMod c) = u.2 := by
    obtain ⟨q₀, hq₀⟩ := hex
    exact ⟨q₀, congrArg Prod.fst hq₀, congrArg Prod.snd hq₀⟩
  obtain ⟨p₀, ⟨hv₀, hi₀, hlo, hhi⟩, _⟩ :=
    existsUnique_lattice_point_mrsc_strip_int hr hs hc hrs hex' n
  have hp₀ : mrscIntVertexMap r s c p₀ = u := Prod.ext hv₀ hi₀
  obtain ⟨rem₁, hlen₁, h1_lo, h1_hi⟩ :=
    (cylWindingNumber_eq_iff hr hs hc hrs hp₀ hlo hhi p₁ _).mp rfl
  obtain ⟨rem₂, hlen₂, h2_lo, h2_hi⟩ :=
    (cylWindingNumber_eq_iff hr hs hc hrs hp₀ hlo hhi p₂ _).mp hw.symm
  rw [abs_lt]; constructor <;> linarith

/-- Compiling counterexample to Proposition 6.8(2)'s verbatim inequality `-m < u ≤ L - m` on
`lam = ⊥` with `(r, s, c) = (3, 2, 2)`, `L = lcm(2, 5) = 10`, and strip `-4 ≤ x - y < 6`:
1. At `(12, [0])` (`p₀ = (0, 4)`, `m = 10` steps below `x - y = 6`), the 1-step south walk `p₁`
   has `|p₁| = 1 * 10 + (-9)` with `-10 < -9 ≤ 10 - 10`, yet `cylWindingNumber = 0 ≠ 1`.
2. At `(10, [1])` (`p₀ = (5, 0)`, `m = 1` step below `x - y = 6`, `m_low = 9` steps above
   `x - y = -4`), the 1-step east walk `p₂` has `|p₂| = 0 * 10 + 1` with BOTH
   `-1 < 1 ≤ 10 - 1` and `-9 < 1 ≤ 10 - 9`, yet `cylWindingNumber = 1 ≠ 0`. -/
theorem windingNumber_verbatim_counterexample :
    let r := 3; let s := 2; let c := 2; let n : ℤ := -4; let L := Nat.lcm c (r + s)
    let p₁ : MrscDirectedWalk 3 2 2 (⊥ : YoungDiagram) (12, 0) (9, 1) :=
      .cons (v := (9, 1)) (.south 0 3 (isBoundarySouthStep_iff.mpr (by simp)))
        (by decide) (by decide) (.nil (9, 1))
    let p₂ : MrscDirectedWalk 3 2 2 (⊥ : YoungDiagram) (10, 1) (12, 0) :=
      .cons (v := (12, 0)) (.east 5 0 (isBoundaryEastStep_iff.mpr (by simp)))
        (by decide) (by decide) (.nil (12, 0))
    (0 < r ∧ 0 < s ∧ 0 < c ∧ Nat.Coprime r s ∧ L = 10) ∧
      (mrscIntVertexMap r s c (0, 4) = (12, 0) ∧ n ≤ (0 : ℤ) - 4 ∧ (0 : ℤ) - 4 < n + L ∧
        n + L - ((0 : ℤ) - 4) = 10 ∧
        (p₁.length : ℤ) = (1 : ℤ) * L + (-9) ∧ -(10 : ℤ) < (-9 : ℤ) ∧ (-9 : ℤ) ≤ L - 10 ∧
        cylWindingNumber r s c n p₁ = 0 ∧ cylWindingNumber r s c n p₁ ≠ 1) ∧
      (mrscIntVertexMap r s c (5, 0) = (10, 1) ∧ n ≤ (5 : ℤ) - 0 ∧ (5 : ℤ) - 0 < n + L ∧
        n + L - ((5 : ℤ) - 0) = 1 ∧ ((5 : ℤ) - 0) - n = 9 ∧
        (p₂.length : ℤ) = (0 : ℤ) * L + 1 ∧ -(1 : ℤ) < (1 : ℤ) ∧ (1 : ℤ) ≤ L - 1 ∧
        -(9 : ℤ) < (1 : ℤ) ∧ (1 : ℤ) ≤ L - 9 ∧
        cylWindingNumber r s c n p₂ = 1 ∧ cylWindingNumber r s c n p₂ ≠ 0) := by
  dsimp only
  let p₁ : MrscDirectedWalk 3 2 2 (⊥ : YoungDiagram) (12, 0) (9, 1) :=
    .cons (v := (9, 1)) (.south 0 3 (isBoundarySouthStep_iff.mpr (by simp)))
      (by decide) (by decide) (.nil (9, 1))
  let p₂ : MrscDirectedWalk 3 2 2 (⊥ : YoungDiagram) (10, 1) (12, 0) :=
    .cons (v := (12, 0)) (.east 5 0 (isBoundaryEastStep_iff.mpr (by simp)))
      (by decide) (by decide) (.nil (12, 0))
  have hw₁ : cylWindingNumber 3 2 2 (-4) p₁ = 0 := by
    rw [cylWindingNumber_eq_div (by omega) (by omega) (by omega) (by decide)
      (p₀ := (0, 4)) (by decide) (by omega) (by decide)]
    decide
  have hw₂ : cylWindingNumber 3 2 2 (-4) p₂ = 1 := by
    rw [cylWindingNumber_eq_div (by omega) (by omega) (by omega) (by decide)
      (p₀ := (5, 0)) (by decide) (by omega) (by decide)]
    decide
  refine ⟨⟨by omega, by omega, by omega, by decide, by decide⟩,
    ⟨by decide, by omega, by decide, by decide, by decide, by omega, by decide, hw₁,
      by rw [hw₁]; decide⟩,
    ⟨by decide, by omega, by decide, by decide, by decide, by decide, by omega, by decide,
      by omega, by decide, hw₂, by rw [hw₂]; decide⟩⟩

end Papers.arxiv_2208_09310
end
