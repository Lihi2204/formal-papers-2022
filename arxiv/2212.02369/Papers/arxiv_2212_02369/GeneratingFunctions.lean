module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wael Baalbaki, Thomas Garrity, "Generating
   New Partition Identities via a Generalized Continued Fraction Algorithm", arXiv:2212.02369,
   https://arxiv.org/abs/2212.02369, DOI: https://doi.org/10.37236/12178. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02369.GeneratingFunctionsCore

/-!
# Slow-Triangle Image Generating Functions and Bijection Identities

Completes Section 6 of `main.tex` on top of
`Papers.arxiv_2212_02369.GeneratingFunctionsCore`:
- Interior-multiplicity collapsing expansions (`subsetGenEval_eq_tsum_endpoint_two`) for $M_0$,
  $M_1$, first-iterate cylinder images `firstImage00`–`firstImage11`, and second-iterate
  cylinder images `secondImage00`–`secondImage11` (both repaired full sums and the dimension-`≥ 3`
  slice of `secondImage11`).
- Formal power series (`subsetGenSeries`) and real unit-disk analytic (`subsetGenEval` and
  `n ≥ 2` shifted) generating-function identities induced by the slow triangle bijections on
  $\triangle_0$, $\triangle_1$, positive-gap refinements, Gauss cylinders, and length-two
  cylinders.
- Explicit source erratum counterexample (`secondImage11_dim_two_erratum_witness`) at `n = 5`,
  `q = 1 / 2` and joint unit-disk non-vacuity witnesses (`unit_disk_generating_function_witnesses`).

## Main declarations

- **Endpoint-multiplicity collapsed expansions**:
  `subsetGenEval_eq_tsum_endpoint_two`,
  `subsetGenEval_imageM0_eq_tsum`, `subsetGenEval_imageM1_eq_tsum`,
  `subsetGenEval_firstImage00_eq_tsum` (`01`, `10`, `11`),
  `subsetGenEval_secondImage00_eq_tsum` (`01`, `10`, `11`),
  `subsetGenEval_secondImage11_ge_three_eq_tsum`.
- **Generating-function identities**:
  `subsetGenSeries_triangle0_eq_imageM0` (`triangle1`, `Gap`, `gaussCylinder`,
  `cylinder00`–`11`), `subsetGenEval_triangle0_eq_imageM0` (`triangle1`, `Gap`,
  `gaussCylinder`, `cylinder00`–`11`),
  `tsum_add_two_card_triangle0_eq_imageM0` (`triangle1`, `Gap`, `gaussCylinder`,
  `cylinder00`–`11`).
- **Counterexamples and unit-disk witnesses**:
  `secondImage11_dim_two_erratum_witness`,
  `unit_disk_generating_function_witnesses`.

## Source correspondence

Formalized under standard Lean axioms from `arXiv:2212.02369v1`:

`main.tex` (Section 6, lines 1067–1138):
- Image and second-image expansions (`lines 1067–1113`):
  `subsetGenEval_imageM0_eq_tsum`, `subsetGenEval_imageM1_eq_tsum`,
  `subsetGenEval_firstImage00_eq_tsum`, `subsetGenEval_firstImage01_eq_tsum`,
  `subsetGenEval_firstImage10_eq_tsum`, `subsetGenEval_firstImage11_eq_tsum`,
  `subsetGenEval_secondImage00_eq_tsum`, `subsetGenEval_secondImage01_eq_tsum`,
  `subsetGenEval_secondImage10_eq_tsum`, `subsetGenEval_secondImage11_eq_tsum`,
  `subsetGenEval_secondImage11_ge_three_eq_tsum`.
- Generating-function identities (`lines 1125–1138`):
  `subsetGenSeries_triangle0_eq_imageM0`, `subsetGenSeries_triangle1_eq_imageM1`,
  `subsetGenSeries_triangle0Gap_eq_imageM0Gap`, `subsetGenSeries_triangle1Gap_eq_imageM1Gap`,
  `subsetGenSeries_gaussCylinder_identities`, `subsetGenSeries_cylinder00_identities`,
  `subsetGenSeries_cylinder01_identities`, `subsetGenSeries_cylinder10_identities`,
  `subsetGenSeries_cylinder11_identities`, `subsetGenEval_triangle0_eq_imageM0`,
  `tsum_add_two_card_triangle0_eq_imageM0`, `subsetGenEval_triangle1_eq_imageM1`,
  `tsum_add_two_card_triangle1_eq_imageM1`, `subsetGenEval_triangle0Gap_eq_imageM0Gap`,
  `tsum_add_two_card_triangle0Gap_eq_imageM0Gap`, `subsetGenEval_triangle1Gap_eq_imageM1Gap`,
  `tsum_add_two_card_triangle1Gap_eq_imageM1Gap`, `subsetGenEval_gaussCylinder_identities`,
  `tsum_add_two_card_gaussCylinder_identities`, `subsetGenEval_cylinder00_identities`,
  `tsum_add_two_card_cylinder00_identities`, `subsetGenEval_cylinder01_identities`,
  `tsum_add_two_card_cylinder01_identities`, `subsetGenEval_cylinder10_identities`,
  `tsum_add_two_card_cylinder10_identities`, `subsetGenEval_cylinder11_identities`,
  `tsum_add_two_card_cylinder11_identities`.

## Formalization Notes

1. **Missing base $q$ in geometric denominators (`main.tex` lines 1067–1092)**: writes
   $1 - \lambda_i$ in place of $1 - q^{\lambda_i}$ in the interior multiplicity factors of
   $M_0$, $M_1$, $\triangle_{00}$–$\triangle_{11}$, and $T_i(\triangle_{ij})$.
2. **Redundant summation subscript (`main.tex` lines 1087–1092)**: writes
   $\sum_{k_1=2}^\infty \sum_{k_i > 0,\, i=1,\dots,m,\, k_m < k_1}$ (or $k_1 < k_m$) after
   already collapsing $k_2, \dots, k_{m-1}$ into $\prod_{i=2}^{m-1} q^{\lambda_i} /
   (1 - q^{\lambda_i})$; the remaining outer sum ranges over endpoint pairs $(k_1, k_m)$ with
   $0 < k_m < k_1$ (respectively $0 < k_1 < k_m$).
3. **Off-by-one product lower bound (`main.tex` lines 1100, 1104, 1108, 1112)**: writes
   $\prod_{i=1}^{m-2}$ (lines 1100, 1108) and $\prod_{i=1}^{m-1}$ (lines 1104, 1112) in place of
   $\prod_{i=2}^{m-2}$ and $\prod_{i=2}^{m-1}$, double-counting $\lambda_1$ alongside
   $q^{k_1 \lambda_1}$.
4. **Omitted $m = 2$ summand for $T_1(T_1(\triangle_{11}))$ (`main.tex` lines 1111–1112)**: sums
   only over $m \ge 3$ and omits $+\sum_{\lambda_1 > \lambda_2 > 0} \sum_{0 < 2 k_1 < k_2}
   q^{k_1 \lambda_1} q^{k_2 \lambda_2}$; at $n = 5$, $(2, 1) \times [1, 3] \in
   T_1(T_1(\triangle_{11}(5)))$ while the $m \ge 3$ locus is empty for $n < 8$
   (`secondImage11_dim_two_erratum_witness`).
-/

@[expose] public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2212_02369

open Nat.Partition

/-! ### Interior-Multiplicity Collapsing Helpers and Image Expansions (`main.tex` 1067–1113) -/

private def posMultSplitTwo (k : ℕ) :
    PosMultTuple (k + 2) ≃ {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2} × PosMultTuple k where
  toFun mv :=
    (⟨(mv.1 0, mv.1 (Fin.last (k + 1))), mv.2 0, mv.2 (Fin.last (k + 1))⟩,
     ⟨fun j ↦ mv.1 ⟨j.1 + 1, by omega⟩, fun j ↦ mv.2 ⟨j.1 + 1, by omega⟩⟩)
  invFun x :=
    ⟨fun i ↦ if h0 : i.1 = 0 then x.1.1.1 else if hk : i.1 = k + 1 then x.1.1.2
        else x.2.1 ⟨i.1 - 1, by have := i.isLt; omega⟩,
     fun i ↦ by
      dsimp only
      by_cases h0 : i.1 = 0
      · rw [dite_eq_left h0]; exact x.1.2.1
      · rw [dite_eq_right h0]
        by_cases hk : i.1 = k + 1
        · rw [dite_eq_left hk]; exact x.1.2.2
        · rw [dite_eq_right hk]; exact x.2.2 _⟩
  left_inv mv := by
    ext i; dsimp only
    split_ifs with h0 hk
    · exact congrArg mv.1 (Fin.ext h0.symm)
    · exact congrArg mv.1 (Fin.ext hk.symm)
    · exact congrArg mv.1 (Fin.ext (by dsimp; omega))
  right_inv x := by
    rcases x with ⟨⟨⟨k₁, km⟩, hk₁, hkm⟩, mid⟩
    refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) (Subtype.ext (funext fun j ↦ ?_))
    · simp
    · simp
    · dsimp only
      rw [dite_eq_right (by omega : j.1 + 1 ≠ 0), dite_eq_right (by omega : j.1 + 1 ≠ k + 1)]
      rfl

private theorem tsum_posMultTuple_endpoint_two {k : ℕ} (pv : StrictlyDecPosTuple (k + 2))
    (Q : ℕ × ℕ → Prop) [DecidablePred Q] {q : ℝ} (hq : |q| < 1)
    (hs : Summable fun mv : PosMultTuple (k + 2) ↦
      if Q (mv.1 0, mv.1 (Fin.last (k + 1))) then q ^ tupleWeight pv mv else 0) :
    (Summable fun km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ Q km} ↦
      q ^ (km.1.1 * pv.1 0) *
        (∏ j : Fin k, (q ^ pv.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1 ⟨j.1 + 1, by omega⟩))) *
        q ^ (km.1.2 * pv.1 (Fin.last (k + 1)))) ∧
    (∑' mv : PosMultTuple (k + 2),
      if Q (mv.1 0, mv.1 (Fin.last (k + 1))) then q ^ tupleWeight pv mv else 0) =
      ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ Q km},
        q ^ (km.1.1 * pv.1 0) *
          (∏ j : Fin k, (q ^ pv.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1 ⟨j.1 + 1, by omega⟩))) *
          q ^ (km.1.2 * pv.1 (Fin.last (k + 1))) := by
  have hrew : ∀ x : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2} × PosMultTuple k,
      (let mv := (posMultSplitTwo k).symm x
       if Q (mv.1 0, mv.1 (Fin.last (k + 1))) then q ^ tupleWeight pv mv else 0) =
      if Q x.1.1 then
        q ^ (x.1.1.1 * pv.1 0) *
          q ^ (∑ j : Fin k, x.2.1 j * pv.1 ⟨j.1 + 1, by omega⟩) *
          q ^ (x.1.1.2 * pv.1 (Fin.last (k + 1)))
      else 0 := by
    intro x
    have hx : ((posMultSplitTwo k).symm x).1 0 = x.1.1.1 ∧
        ((posMultSplitTwo k).symm x).1 (Fin.last (k + 1)) = x.1.1.2 := by
      have h1 := congrArg (fun p : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2} × PosMultTuple k ↦ p.1.1)
        ((posMultSplitTwo k).apply_symm_apply x)
      exact Prod.mk.inj h1
    have hmid : ∀ j : Fin k, ((posMultSplitTwo k).symm x).1 ⟨j.1 + 1, by omega⟩ = x.2.1 j :=
      congrFun (congrArg Subtype.val (congrArg Prod.snd ((posMultSplitTwo k).apply_symm_apply x)))
    dsimp only; rw [hx.1, hx.2]
    split_ifs
    · rw [tupleWeight_def, sum_fin_split_zero_last (by omega : 2 ≤ k + 2), pow_add, pow_add]
      have h0 : ((posMultSplitTwo k).symm x).1 ⟨0, by omega⟩ = x.1.1.1 := hx.1
      have hlast : ((posMultSplitTwo k).symm x).1 ⟨k + 2 - 1, by omega⟩ = x.1.1.2 := hx.2
      have hmid_s : (∑ j : Fin (k + 2 - 2),
          ((posMultSplitTwo k).symm x).1 ⟨j.1 + 1, by omega⟩ * pv.1 ⟨j.1 + 1, by omega⟩) =
          ∑ j : Fin k, x.2.1 j * pv.1 ⟨j.1 + 1, by omega⟩ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hmid j]
      rw [h0, hmid_s, hlast]; rfl
    · rfl
  have hsp := ((posMultSplitTwo k).symm.summable_iff.mpr hs).congr hrew
  have hcol : ∀ km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2},
      (∑' mid : PosMultTuple k,
        if Q km.1 then
          q ^ (km.1.1 * pv.1 0) *
            q ^ (∑ j : Fin k, mid.1 j * pv.1 ⟨j.1 + 1, by omega⟩) *
            q ^ (km.1.2 * pv.1 (Fin.last (k + 1)))
        else 0) =
      if Q km.1 then
        q ^ (km.1.1 * pv.1 0) *
          (∏ j : Fin k, (q ^ pv.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1 ⟨j.1 + 1, by omega⟩))) *
          q ^ (km.1.2 * pv.1 (Fin.last (k + 1)))
      else 0 := fun km ↦ by
    by_cases hQ : Q km.1
    · simp only [ite_eq_left hQ, tsum_mul_right, tsum_mul_left]
      rw [tsum_posMultTuple_pow (fun j : Fin k ↦ pv.1 ⟨j.1 + 1, by omega⟩) (fun j ↦ pv.2.2 _) hq]
    · simp [ite_eq_right hQ]
  let eSub : {km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2} // Q km.1} ≃
      {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ Q km} :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2.1, x.1.2.2, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1, y.2.2.1⟩, y.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hkm_ite : Summable fun km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2} ↦
      if Q km.1 then
        q ^ (km.1.1 * pv.1 0) *
          (∏ j : Fin k, (q ^ pv.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1 ⟨j.1 + 1, by omega⟩))) *
          q ^ (km.1.2 * pv.1 (Fin.last (k + 1)))
      else 0 := hsp.prod.congr hcol
  have hs_out : Summable fun km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ Q km} ↦
      q ^ (km.1.1 * pv.1 0) *
        (∏ j : Fin k, (q ^ pv.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1 ⟨j.1 + 1, by omega⟩))) *
        q ^ (km.1.2 * pv.1 (Fin.last (k + 1))) :=
    ((summable_subtype_of_ite hkm_ite).comp_injective eSub.symm.injective).congr fun _ ↦ rfl
  refine ⟨hs_out, ?_⟩
  rw [← (posMultSplitTwo k).symm.tsum_eq]
  simp_rw [hrew]; rw [hsp.tsum_prod]; simp_rw [hcol]
  rw [tsum_ite_eq_tsum_subtype (fun km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2} ↦ Q km.1)]
  let f : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ Q km} → ℝ := fun km ↦
    q ^ (km.1.1 * pv.1 0) *
      (∏ j : Fin k, (q ^ pv.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1 ⟨j.1 + 1, by omega⟩))) *
      q ^ (km.1.2 * pv.1 (Fin.last (k + 1)))
  exact Equiv.tsum_eq eSub f

/-- Master expansion collapsing interior multiplicities for `P` on parts and `Q (k₁, k_m)` on
endpoints over `|q| < 1`. -/
theorem subsetGenEval_eq_tsum_endpoint_two (S : ∀ n : ℕ, Finset n.Partition)
    (P : ∀ k : ℕ, StrictlyDecPosTuple (k + 2) → Prop) (Q : ℕ × ℕ → Prop)
    (hdim : ∀ n (p : n.Partition), p ∈ S n → 2 ≤ p.numDistinctParts)
    (hPQ : ∀ k (pv : StrictlyDecPosTuple (k + 2)) (mv : PosMultTuple (k + 2)),
      partitionOfTuple pv mv ∈ S (tupleWeight pv mv) ↔
        P k pv ∧ Q (mv.1 0, mv.1 (Fin.last (k + 1))))
    {q : ℝ} (hq : |q| < 1) :
    (Summable fun k : ℕ ↦ ∑' pv : Subtype (P k),
      ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ Q km},
        q ^ (km.1.1 * pv.1.1 0) *
          (∏ j : Fin k,
            (q ^ pv.1.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1.1 ⟨j.1 + 1, by omega⟩))) *
          q ^ (km.1.2 * pv.1.1 (Fin.last (k + 1)))) ∧
    subsetGenEval S q =
      ∑' k : ℕ, ∑' pv : Subtype (P k),
        ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ Q km},
          q ^ (km.1.1 * pv.1.1 0) *
            (∏ j : Fin k,
              (q ^ pv.1.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1.1 ⟨j.1 + 1, by omega⟩))) *
            q ^ (km.1.2 * pv.1.1 (Fin.last (k + 1))) := by
  classical
  let W : (Σ m : ℕ, StrictlyDecPosTuple m × PosMultTuple m) → Prop :=
    fun x ↦ partitionOfTuple x.2.1 x.2.2 ∈ S (tupleWeight x.2.1 x.2.2)
  obtain ⟨hf, heval⟩ := summable_and_subsetGenEval_eq_tsum_tuples S W (fun _ _ _ ↦ Iff.rfl) hq
  have hshift_s := hf.sigma.comp_injective (add_left_injective 2)
  have hterm : ∀ k : ℕ,
      (∑' pm : StrictlyDecPosTuple (k + 2) × PosMultTuple (k + 2),
        if W ⟨k + 2, pm⟩ then q ^ tupleWeight pm.1 pm.2 else 0) =
      ∑' pv : Subtype (P k),
        ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ Q km},
          q ^ (km.1.1 * pv.1.1 0) *
            (∏ j : Fin k,
              (q ^ pv.1.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1.1 ⟨j.1 + 1, by omega⟩))) *
            q ^ (km.1.2 * pv.1.1 (Fin.last (k + 1))) := fun k ↦ by
    have hk_fac : Summable fun pm : StrictlyDecPosTuple (k + 2) × PosMultTuple (k + 2) ↦
        if P k pm.1 ∧ Q (pm.2.1 0, pm.2.1 (Fin.last (k + 1))) then
          q ^ tupleWeight pm.1 pm.2 else 0 :=
      (hf.sigma_factor (k + 2)).congr fun pm ↦ by
        dsimp only [W]
        by_cases hm : partitionOfTuple pm.1 pm.2 ∈ S (tupleWeight pm.1 pm.2)
        · rw [ite_eq_left hm, ite_eq_left ((hPQ k pm.1 pm.2).mp hm)]
        · rw [ite_eq_right hm, ite_eq_right (fun h ↦ hm ((hPQ k pm.1 pm.2).mpr h))]
    have hW_eq : (∑' pm : StrictlyDecPosTuple (k + 2) × PosMultTuple (k + 2),
        if W ⟨k + 2, pm⟩ then q ^ tupleWeight pm.1 pm.2 else 0) =
        ∑' pm : StrictlyDecPosTuple (k + 2) × PosMultTuple (k + 2),
          if P k pm.1 ∧ Q (pm.2.1 0, pm.2.1 (Fin.last (k + 1))) then
            q ^ tupleWeight pm.1 pm.2 else 0 :=
      tsum_ite_congr_prop (fun pm : StrictlyDecPosTuple (k + 2) × PosMultTuple (k + 2) ↦
          q ^ tupleWeight pm.1 pm.2)
        (fun pm ↦ hPQ k pm.1 pm.2)
    rw [hW_eq, hk_fac.tsum_prod]
    have hcol : ∀ pv : StrictlyDecPosTuple (k + 2),
        (∑' mv : PosMultTuple (k + 2),
          if P k pv ∧ Q (mv.1 0, mv.1 (Fin.last (k + 1))) then
            q ^ tupleWeight pv mv else 0) =
        if P k pv then
          ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ Q km},
            q ^ (km.1.1 * pv.1 0) *
              (∏ j : Fin k,
                (q ^ pv.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1 ⟨j.1 + 1, by omega⟩))) *
              q ^ (km.1.2 * pv.1 (Fin.last (k + 1)))
        else 0 := fun pv ↦ by
      by_cases hPv : P k pv
      · simp only [hPv, true_and, ↓reduceIte]
        have hmv_s : Summable fun mv : PosMultTuple (k + 2) ↦
            if Q (mv.1 0, mv.1 (Fin.last (k + 1))) then q ^ tupleWeight pv mv else 0 :=
          (hk_fac.prod_factor pv).congr fun mv ↦ by simp [hPv]
        exact (tsum_posMultTuple_endpoint_two pv Q hq hmv_s).2
      · simp [hPv]
    simp_rw [hcol]; exact tsum_ite_eq_tsum_subtype (P k) _
  refine ⟨hshift_s.congr hterm, ?_⟩
  rw [heval, hf.tsum_sigma]
  rw [tsum_sigma_shift_eq (m₀ := 2)
    (F := fun m (pm : StrictlyDecPosTuple m × PosMultTuple m) ↦
      partitionOfTuple pm.1 pm.2 ∈ S (tupleWeight pm.1 pm.2))
    (fun m hm pm hmem ↦ by
      have hdim_m := hdim _ _ hmem
      have hnd : (partitionOfTuple pm.1 pm.2).numDistinctParts = m :=
        numDistinctParts_partitionOfTuple pm.1 pm.2
      omega) (q := q)]
  exact tsum_congr hterm

private theorem subsetGenEval_eq_tsum_unconstrained_endpoint_two
    (S : ∀ n : ℕ, Finset n.Partition) (Q : ℕ × ℕ → Prop)
    (hdim : ∀ n (p : n.Partition), p ∈ S n → 2 ≤ p.numDistinctParts)
    (hQ : ∀ k (pv : StrictlyDecPosTuple (k + 2)) (mv : PosMultTuple (k + 2)),
      partitionOfTuple pv mv ∈ S (tupleWeight pv mv) ↔ Q (mv.1 0, mv.1 (Fin.last (k + 1))))
    {q : ℝ} (hq : |q| < 1) :
    (Summable fun k : ℕ ↦ ∑' pv : StrictlyDecPosTuple (k + 2),
      ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ Q km},
        q ^ (km.1.1 * pv.1 0) *
          (∏ j : Fin k,
            (q ^ pv.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1 ⟨j.1 + 1, by omega⟩))) *
          q ^ (km.1.2 * pv.1 (Fin.last (k + 1)))) ∧
    subsetGenEval S q =
      ∑' k : ℕ, ∑' pv : StrictlyDecPosTuple (k + 2),
        ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ Q km},
          q ^ (km.1.1 * pv.1 0) *
            (∏ j : Fin k,
              (q ^ pv.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1 ⟨j.1 + 1, by omega⟩))) *
            q ^ (km.1.2 * pv.1 (Fin.last (k + 1))) := by
  obtain ⟨hs, heq⟩ := subsetGenEval_eq_tsum_endpoint_two S (fun _ _ ↦ True) Q hdim
    (fun k pv mv ↦ by simp [hQ k pv mv]) hq
  have hsub : ∀ k : ℕ,
      (∑' pv : Subtype (fun _ : StrictlyDecPosTuple (k + 2) ↦ True),
        ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ Q km},
          q ^ (km.1.1 * pv.1.1 0) *
            (∏ j : Fin k,
              (q ^ pv.1.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1.1 ⟨j.1 + 1, by omega⟩))) *
            q ^ (km.1.2 * pv.1.1 (Fin.last (k + 1)))) =
      ∑' pv : StrictlyDecPosTuple (k + 2),
        ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ Q km},
          q ^ (km.1.1 * pv.1 0) *
            (∏ j : Fin k,
              (q ^ pv.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1 ⟨j.1 + 1, by omega⟩))) *
            q ^ (km.1.2 * pv.1 (Fin.last (k + 1))) := fun k ↦ by
    let e : Subtype (fun _ : StrictlyDecPosTuple (k + 2) ↦ True) ≃
        StrictlyDecPosTuple (k + 2) := Equiv.subtypeUnivEquiv fun _ ↦ trivial
    rw [← e.symm.tsum_eq]; rfl
  exact ⟨hs.congr hsub, heq.trans (tsum_congr hsub)⟩

/-- Generating-function expansion for $M_0$ on `|q| < 1`. -/
theorem subsetGenEval_imageM0_eq_tsum {q : ℝ} (hq : |q| < 1) :
    subsetGenEval imageM0 q =
      ∑' m : ℕ, ∑' pv : StrictlyDecPosTuple (m + 2),
        ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ km.2 < km.1},
          q ^ (km.1.1 * pv.1 0) *
            (∏ j : Fin m,
              (q ^ pv.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1 ⟨j.1 + 1, by omega⟩))) *
            q ^ (km.1.2 * pv.1 (Fin.last (m + 1))) :=
  (subsetGenEval_eq_tsum_unconstrained_endpoint_two imageM0 (fun km ↦ km.2 < km.1)
    (fun _ _ hp ↦ two_le_numDistinctParts_of_mem_imageM0 hp) (fun m pv mv ↦ by
      rw [mem_imageM0, smallestMult_partitionOfTuple (by omega),
        largestMult_partitionOfTuple (by omega)]; rfl) hq).2

/-- Generating-function expansion for $M_1$ on `|q| < 1`. -/
theorem subsetGenEval_imageM1_eq_tsum {q : ℝ} (hq : |q| < 1) :
    subsetGenEval imageM1 q =
      ∑' m : ℕ, ∑' pv : StrictlyDecPosTuple (m + 2),
        ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ km.1 < km.2},
          q ^ (km.1.1 * pv.1 0) *
            (∏ j : Fin m,
              (q ^ pv.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1 ⟨j.1 + 1, by omega⟩))) *
            q ^ (km.1.2 * pv.1 (Fin.last (m + 1))) :=
  (subsetGenEval_eq_tsum_unconstrained_endpoint_two imageM1 (fun km ↦ km.1 < km.2)
    (fun _ _ hp ↦ two_le_numDistinctParts_of_mem_imageM1 hp) (fun m pv mv ↦ by
      rw [mem_imageM1, smallestMult_partitionOfTuple (by omega),
        largestMult_partitionOfTuple (by omega)]; rfl) hq).2

private theorem firstImage_partMult_iff {m : ℕ} (pv : StrictlyDecPosTuple (m + 2))
    (mv : PosMultTuple (m + 2)) (P : ℕ → ℕ → ℕ → Prop) (Q : ℕ → ℕ → Prop) :
    ((∃ hp : 2 ≤ (partitionOfTuple pv mv).numDistinctParts,
        P (partitionOfTuple pv mv).largestPart (secondLargestPart (partitionOfTuple pv mv) hp)
          (partitionOfTuple pv mv).smallestPart) ∧
      Q (largestMult (partitionOfTuple pv mv)) (smallestMult (partitionOfTuple pv mv))) ↔
    P (pv.1 0) (pv.1 1) (pv.1 (Fin.last (m + 1))) ∧ Q (mv.1 0) (mv.1 (Fin.last (m + 1))) := by
  have h2 : 2 ≤ (partitionOfTuple pv mv).numDistinctParts := by simp
  rw [largestMult_partitionOfTuple (by omega), smallestMult_partitionOfTuple (by omega)]
  refine and_congr_left' ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨h2, ?_⟩⟩
  · rwa [largestPart_partitionOfTuple (by omega), secondLargestPart_partitionOfTuple (by omega),
      smallestPart_partitionOfTuple (by omega)] at h
  · rwa [largestPart_partitionOfTuple (by omega), secondLargestPart_partitionOfTuple (by omega),
      smallestPart_partitionOfTuple (by omega)]

/-- Generating-function expansion for $T_0(\triangle_{00}) = \mathrm{firstImage00}$ on `|q| < 1`. -/
theorem subsetGenEval_firstImage00_eq_tsum {q : ℝ} (hq : |q| < 1) :
    subsetGenEval firstImage00 q =
      ∑' m : ℕ, ∑' pv : {pv : StrictlyDecPosTuple (m + 2) //
          pv.1 0 < pv.1 1 + pv.1 (Fin.last (m + 1))},
        ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ km.2 < km.1},
          q ^ (km.1.1 * pv.1.1 0) *
            (∏ j : Fin m,
              (q ^ pv.1.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1.1 ⟨j.1 + 1, by omega⟩))) *
            q ^ (km.1.2 * pv.1.1 (Fin.last (m + 1))) :=
  (subsetGenEval_eq_tsum_endpoint_two firstImage00
    (fun m pv ↦ pv.1 0 < pv.1 1 + pv.1 (Fin.last (m + 1))) (fun km ↦ km.2 < km.1)
    (fun n _ hp ↦ two_le_numDistinctParts_of_mem_triangle0 (firstImage00_subset_triangle0 n hp))
    (fun _ pv mv ↦ mem_firstImage00.trans
      (firstImage_partMult_iff pv mv (fun a b c ↦ a < b + c) fun k₁ km ↦ km < k₁)) hq).2

/-- Generating-function expansion for $T_0(\triangle_{01}) = \mathrm{firstImage01}$ on `|q| < 1`. -/
theorem subsetGenEval_firstImage01_eq_tsum {q : ℝ} (hq : |q| < 1) :
    subsetGenEval firstImage01 q =
      ∑' m : ℕ, ∑' pv : {pv : StrictlyDecPosTuple (m + 2) //
          pv.1 1 + pv.1 (Fin.last (m + 1)) < pv.1 0},
        ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ km.2 < km.1},
          q ^ (km.1.1 * pv.1.1 0) *
            (∏ j : Fin m,
              (q ^ pv.1.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1.1 ⟨j.1 + 1, by omega⟩))) *
            q ^ (km.1.2 * pv.1.1 (Fin.last (m + 1))) :=
  (subsetGenEval_eq_tsum_endpoint_two firstImage01
    (fun m pv ↦ pv.1 1 + pv.1 (Fin.last (m + 1)) < pv.1 0) (fun km ↦ km.2 < km.1)
    (fun n _ hp ↦ two_le_numDistinctParts_of_mem_triangle1 (firstImage01_subset_triangle1 n hp))
    (fun _ pv mv ↦ mem_firstImage01.trans
      (firstImage_partMult_iff pv mv (fun a b c ↦ b + c < a) fun k₁ km ↦ km < k₁)) hq).2

/-- Generating-function expansion for $T_1(\triangle_{10}) = \mathrm{firstImage10}$ on `|q| < 1`. -/
theorem subsetGenEval_firstImage10_eq_tsum {q : ℝ} (hq : |q| < 1) :
    subsetGenEval firstImage10 q =
      ∑' m : ℕ, ∑' pv : {pv : StrictlyDecPosTuple (m + 2) //
          pv.1 0 < pv.1 1 + pv.1 (Fin.last (m + 1))},
        ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ km.1 < km.2},
          q ^ (km.1.1 * pv.1.1 0) *
            (∏ j : Fin m,
              (q ^ pv.1.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1.1 ⟨j.1 + 1, by omega⟩))) *
            q ^ (km.1.2 * pv.1.1 (Fin.last (m + 1))) :=
  (subsetGenEval_eq_tsum_endpoint_two firstImage10
    (fun m pv ↦ pv.1 0 < pv.1 1 + pv.1 (Fin.last (m + 1))) (fun km ↦ km.1 < km.2)
    (fun n _ hp ↦ two_le_numDistinctParts_of_mem_triangle0 (firstImage10_subset_triangle0 n hp))
    (fun _ pv mv ↦ mem_firstImage10.trans
      (firstImage_partMult_iff pv mv (fun a b c ↦ a < b + c) fun k₁ km ↦ k₁ < km)) hq).2

/-- Generating-function expansion for $T_1(\triangle_{11}) = \mathrm{firstImage11}$ on `|q| < 1`. -/
theorem subsetGenEval_firstImage11_eq_tsum {q : ℝ} (hq : |q| < 1) :
    subsetGenEval firstImage11 q =
      ∑' m : ℕ, ∑' pv : {pv : StrictlyDecPosTuple (m + 2) //
          pv.1 1 + pv.1 (Fin.last (m + 1)) < pv.1 0},
        ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ km.1 < km.2},
          q ^ (km.1.1 * pv.1.1 0) *
            (∏ j : Fin m,
              (q ^ pv.1.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1.1 ⟨j.1 + 1, by omega⟩))) *
            q ^ (km.1.2 * pv.1.1 (Fin.last (m + 1))) :=
  (subsetGenEval_eq_tsum_endpoint_two firstImage11
    (fun m pv ↦ pv.1 1 + pv.1 (Fin.last (m + 1)) < pv.1 0) (fun km ↦ km.1 < km.2)
    (fun n _ hp ↦ two_le_numDistinctParts_of_mem_triangle1 (firstImage11_subset_triangle1 n hp))
    (fun _ pv mv ↦ mem_firstImage11.trans
      (firstImage_partMult_iff pv mv (fun a b c ↦ b + c < a) fun k₁ km ↦ k₁ < km)) hq).2

private def posMultSplitThree (k : ℕ) :
    PosMultTuple (k + 3) ≃
      {kt : ℕ × ℕ × ℕ // 0 < kt.1 ∧ 0 < kt.2.1 ∧ 0 < kt.2.2} × PosMultTuple k where
  toFun mv :=
    (⟨(mv.1 0, mv.1 (Fin.castSucc (Fin.last (k + 1))), mv.1 (Fin.last (k + 2))),
      mv.2 0, mv.2 _, mv.2 _⟩,
     ⟨fun j ↦ mv.1 ⟨j.1 + 1, by omega⟩, fun j ↦ mv.2 ⟨j.1 + 1, by omega⟩⟩)
  invFun x :=
    ⟨fun i ↦ if h0 : i.1 = 0 then x.1.1.1
        else if hk1 : i.1 = k + 1 then x.1.1.2.1
        else if hk2 : i.1 = k + 2 then x.1.1.2.2
        else x.2.1 ⟨i.1 - 1, by have := i.isLt; omega⟩,
     fun i ↦ by
      dsimp only
      by_cases h0 : i.1 = 0
      · rw [dite_eq_left h0]; exact x.1.2.1
      · rw [dite_eq_right h0]
        by_cases hk1 : i.1 = k + 1
        · rw [dite_eq_left hk1]; exact x.1.2.2.1
        · rw [dite_eq_right hk1]
          by_cases hk2 : i.1 = k + 2
          · rw [dite_eq_left hk2]; exact x.1.2.2.2
          · rw [dite_eq_right hk2]; exact x.2.2 _⟩
  left_inv mv := by
    ext i; dsimp only
    split_ifs with h0 hk1 hk2
    · exact congrArg mv.1 (Fin.ext h0.symm)
    · exact congrArg mv.1 (Fin.ext (by dsimp [Fin.val_castSucc]; omega))
    · exact congrArg mv.1 (Fin.ext hk2.symm)
    · exact congrArg mv.1 (Fin.ext (by dsimp; omega))
  right_inv x := by
    rcases x with ⟨⟨⟨k₁, kp, km⟩, hk₁, hkp, hkm⟩, mid⟩
    refine Prod.ext (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)))
      (Subtype.ext (funext fun j ↦ ?_))
    · simp
    · simp [Fin.val_castSucc]
    · simp
    · dsimp only
      rw [dite_eq_right (by omega : j.1 + 1 ≠ 0), dite_eq_right (by omega : j.1 + 1 ≠ k + 1),
        dite_eq_right (by omega : j.1 + 1 ≠ k + 2)]
      rfl

private theorem sum_fin_split_zero_penult_last {k : ℕ} (f : Fin (k + 3) → ℕ) :
    (∑ i : Fin (k + 3), f i) =
      f 0 + (∑ j : Fin k, f ⟨j.1 + 1, by omega⟩) +
        f (Fin.castSucc (Fin.last (k + 1))) + f (Fin.last (k + 2)) := by
  have h1 := sum_fin_split_zero_last (by omega : 2 ≤ k + 3) f
  have hmid : (∑ j : Fin (k + 3 - 2), f ⟨j.1 + 1, by omega⟩) =
      (∑ j : Fin k, f ⟨j.1 + 1, by omega⟩) + f (Fin.castSucc (Fin.last (k + 1))) := by
    change (∑ j : Fin (k + 1), f ⟨j.1 + 1, by omega⟩) = _
    rw [Fin.sum_univ_castSucc]; rfl
  rw [h1, hmid, ← add_assoc]; rfl

private theorem subsetGenEval_eq_tsum_split_three_two (S : ∀ n : ℕ, Finset n.Partition)
    (hS : ∀ n, S n ⊆ distinctPartSizesGe n 2)
    (Q₃ : ℕ × ℕ × ℕ → Prop) (Q₂ : ℕ × ℕ → Prop)
    (hQ₃ : ∀ k (pv : StrictlyDecPosTuple (k + 3)) (mv : PosMultTuple (k + 3)),
      partitionOfTuple pv mv ∈ S (tupleWeight pv mv) ↔
        Q₃ (mv.1 0, mv.1 (Fin.castSucc (Fin.last (k + 1))), mv.1 (Fin.last (k + 2))))
    (hQ₂ : ∀ (pv : StrictlyDecPosTuple 2) (mv : PosMultTuple 2),
      partitionOfTuple pv mv ∈ S (tupleWeight pv mv) ↔ Q₂ (mv.1 0, mv.1 1))
    {q : ℝ} (hq : |q| < 1) :
    subsetGenEval S q =
      (∑' k : ℕ, ∑' pv : StrictlyDecPosTuple (k + 3),
        ∑' kt : {kt : ℕ × ℕ × ℕ // 0 < kt.1 ∧ 0 < kt.2.1 ∧ 0 < kt.2.2 ∧ Q₃ kt},
          q ^ (kt.1.1 * pv.1 0) *
            (∏ j : Fin k,
              (q ^ pv.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1 ⟨j.1 + 1, by omega⟩))) *
            q ^ (kt.1.2.1 * pv.1 (Fin.castSucc (Fin.last (k + 1)))) *
            q ^ (kt.1.2.2 * pv.1 (Fin.last (k + 2)))) +
      ∑' pv : StrictlyDecPosTuple 2,
        ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ Q₂ km},
          q ^ (km.1.1 * pv.1 0) * q ^ (km.1.2 * pv.1 1) := by
  classical
  rw [split_dim_three_two S hS hq]
  congr 1
  · let S₃ : ∀ n : ℕ, Finset n.Partition := fun n ↦ S n ∩ distinctPartSizesGe n 3
    let W : (Σ m : ℕ, StrictlyDecPosTuple m × PosMultTuple m) → Prop :=
      fun x ↦ partitionOfTuple x.2.1 x.2.2 ∈ S₃ (tupleWeight x.2.1 x.2.2)
    obtain ⟨hf, heval⟩ := summable_and_subsetGenEval_eq_tsum_tuples S₃ W (fun _ _ _ ↦ Iff.rfl) hq
    rw [heval, hf.tsum_sigma]
    rw [tsum_sigma_shift_eq (m₀ := 3)
      (F := fun m (pm : StrictlyDecPosTuple m × PosMultTuple m) ↦
        partitionOfTuple pm.1 pm.2 ∈ S₃ (tupleWeight pm.1 pm.2))
      (fun m hm pm hmem ↦ by
        have hge := mem_distinctPartSizesGe.mp (Finset.mem_inter.mp hmem).2
        have hnd : (partitionOfTuple pm.1 pm.2).numDistinctParts = m :=
          numDistinctParts_partitionOfTuple pm.1 pm.2
        omega) (q := q)]
    refine tsum_congr fun k ↦ ?_
    have hk_iff : ∀ pm : StrictlyDecPosTuple (k + 3) × PosMultTuple (k + 3),
        W ⟨k + 3, pm⟩ ↔
          Q₃ (pm.2.1 0, pm.2.1 (Fin.castSucc (Fin.last (k + 1))), pm.2.1 (Fin.last (k + 2))) := by
      intro ⟨pv, mv⟩; dsimp only [W, S₃]
      rw [Finset.mem_inter, mem_distinctPartSizesGe, numDistinctParts_partitionOfTuple,
        and_iff_left (by omega), hQ₃ k pv mv]
    have hk_fac : Summable fun pm : StrictlyDecPosTuple (k + 3) × PosMultTuple (k + 3) ↦
        if Q₃ (pm.2.1 0, pm.2.1 (Fin.castSucc (Fin.last (k + 1))), pm.2.1 (Fin.last (k + 2))) then
          q ^ tupleWeight pm.1 pm.2 else 0 :=
      (hf.sigma_factor (k + 3)).congr fun pm ↦ by
        by_cases hm : W ⟨k + 3, pm⟩
        · rw [ite_eq_left hm, ite_eq_left ((hk_iff pm).mp hm)]
        · rw [ite_eq_right hm, ite_eq_right (fun hq3 ↦ hm ((hk_iff pm).mpr hq3))]
    have hW_eq : (∑' pm : StrictlyDecPosTuple (k + 3) × PosMultTuple (k + 3),
        if W ⟨k + 3, pm⟩ then q ^ tupleWeight pm.1 pm.2 else 0) =
        ∑' pm : StrictlyDecPosTuple (k + 3) × PosMultTuple (k + 3),
          if Q₃ (pm.2.1 0, pm.2.1 (Fin.castSucc (Fin.last (k + 1))), pm.2.1 (Fin.last (k + 2))) then
            q ^ tupleWeight pm.1 pm.2 else 0 :=
      tsum_ite_congr_prop (fun pm : StrictlyDecPosTuple (k + 3) × PosMultTuple (k + 3) ↦
          q ^ tupleWeight pm.1 pm.2) hk_iff
    rw [hW_eq, hk_fac.tsum_prod]
    refine tsum_congr fun pv ↦ ?_
    have hmv_s := hk_fac.prod_factor pv
    have hrew : ∀ x :
        {kt : ℕ × ℕ × ℕ // 0 < kt.1 ∧ 0 < kt.2.1 ∧ 0 < kt.2.2} × PosMultTuple k,
        (let mv := (posMultSplitThree k).symm x
         if Q₃ (mv.1 0, mv.1 (Fin.castSucc (Fin.last (k + 1))), mv.1 (Fin.last (k + 2))) then
           q ^ tupleWeight pv mv else 0) =
        if Q₃ x.1.1 then
          q ^ (x.1.1.1 * pv.1 0) *
            q ^ (∑ j : Fin k, x.2.1 j * pv.1 ⟨j.1 + 1, by omega⟩) *
            q ^ (x.1.1.2.1 * pv.1 (Fin.castSucc (Fin.last (k + 1)))) *
            q ^ (x.1.1.2.2 * pv.1 (Fin.last (k + 2)))
        else 0 := by
      intro x
      have hx := congrArg Subtype.val
        (congrArg Prod.fst ((posMultSplitThree k).apply_symm_apply x))
      have hx1 : ((posMultSplitThree k).symm x).1 0 = x.1.1.1 := (Prod.mk.inj hx).1
      have hx2 : ((posMultSplitThree k).symm x).1 (Fin.castSucc (Fin.last (k + 1))) = x.1.1.2.1 :=
        (Prod.mk.inj (Prod.mk.inj hx).2).1
      have hx3 : ((posMultSplitThree k).symm x).1 (Fin.last (k + 2)) = x.1.1.2.2 :=
        (Prod.mk.inj (Prod.mk.inj hx).2).2
      have hmid : ∀ j : Fin k, ((posMultSplitThree k).symm x).1 ⟨j.1 + 1, by omega⟩ = x.2.1 j :=
        congrFun (congrArg Subtype.val
          (congrArg Prod.snd ((posMultSplitThree k).apply_symm_apply x)))
      dsimp only; rw [hx1, hx2, hx3]
      split_ifs
      · rw [tupleWeight_def, sum_fin_split_zero_penult_last, pow_add, pow_add, pow_add]
        have h0 : ((posMultSplitThree k).symm x).1 0 = x.1.1.1 := hx1
        have hpen : ((posMultSplitThree k).symm x).1 (Fin.castSucc (Fin.last (k + 1))) =
            x.1.1.2.1 := hx2
        have hlast : ((posMultSplitThree k).symm x).1 (Fin.last (k + 2)) = x.1.1.2.2 := hx3
        have hmid_s : (∑ j : Fin k,
            ((posMultSplitThree k).symm x).1 ⟨j.1 + 1, by omega⟩ *
              pv.1 ⟨j.1 + 1, by omega⟩) =
            ∑ j : Fin k, x.2.1 j * pv.1 ⟨j.1 + 1, by omega⟩ :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hmid j]
        rw [h0, hmid_s, hpen, hlast]
      · rfl
    have hsp := ((posMultSplitThree k).symm.summable_iff.mpr hmv_s).congr hrew
    rw [← (posMultSplitThree k).symm.tsum_eq]; simp_rw [hrew]; rw [hsp.tsum_prod]
    have hcol : ∀ kt : {kt : ℕ × ℕ × ℕ // 0 < kt.1 ∧ 0 < kt.2.1 ∧ 0 < kt.2.2},
        (∑' mid : PosMultTuple k,
          if Q₃ kt.1 then
            q ^ (kt.1.1 * pv.1 0) *
              q ^ (∑ j : Fin k, mid.1 j * pv.1 ⟨j.1 + 1, by omega⟩) *
              q ^ (kt.1.2.1 * pv.1 (Fin.castSucc (Fin.last (k + 1)))) *
              q ^ (kt.1.2.2 * pv.1 (Fin.last (k + 2)))
          else 0) =
        if Q₃ kt.1 then
          q ^ (kt.1.1 * pv.1 0) *
            (∏ j : Fin k,
              (q ^ pv.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1 ⟨j.1 + 1, by omega⟩))) *
            q ^ (kt.1.2.1 * pv.1 (Fin.castSucc (Fin.last (k + 1)))) *
            q ^ (kt.1.2.2 * pv.1 (Fin.last (k + 2)))
        else 0 := fun kt ↦ by
      by_cases hQ : Q₃ kt.1
      · simp only [ite_eq_left hQ, tsum_mul_right, tsum_mul_left]
        rw [tsum_posMultTuple_pow (fun j : Fin k ↦ pv.1 ⟨j.1 + 1, by omega⟩) (fun j ↦ pv.2.2 _) hq]
      · simp [ite_eq_right hQ]
    simp_rw [hcol]
    let eSub : {kt : {kt : ℕ × ℕ × ℕ // 0 < kt.1 ∧ 0 < kt.2.1 ∧ 0 < kt.2.2} // Q₃ kt.1} ≃
        {kt : ℕ × ℕ × ℕ // 0 < kt.1 ∧ 0 < kt.2.1 ∧ 0 < kt.2.2 ∧ Q₃ kt} :=
      { toFun := fun x ↦ ⟨x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1⟩, y.2.2.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [tsum_ite_eq_tsum_subtype
      (fun kt : {kt : ℕ × ℕ × ℕ // 0 < kt.1 ∧ 0 < kt.2.1 ∧ 0 < kt.2.2} ↦ Q₃ kt.1),
      ← eSub.symm.tsum_eq]; rfl
  · let S₂ : ∀ n : ℕ, Finset n.Partition := fun n ↦ S n ∩ distinctPartSizes n 2
    have heq2 := (subsetGenEval_eq_tsum_endpoint_two S₂ (fun k _ ↦ k = 0) Q₂
      (fun _ _ hp ↦ (mem_distinctPartSizes.mp (Finset.mem_inter.mp hp).2).ge)
      (fun k pv mv ↦ by
        rw [Finset.mem_inter, mem_distinctPartSizes, numDistinctParts_partitionOfTuple]
        by_cases hk : k = 0
        · subst hk; simpa using hQ₂ pv mv
        · simp [hk]) hq).2
    rw [heq2, tsum_eq_single 0]
    · let e0 : Subtype (fun _ : StrictlyDecPosTuple 2 ↦ (0 : ℕ) = 0) ≃
          StrictlyDecPosTuple 2 := Equiv.subtypeUnivEquiv fun _ ↦ rfl
      rw [← e0.symm.tsum_eq]
      exact tsum_congr fun pv ↦ tsum_congr fun km ↦ by simp [e0]
    · intro k hk
      have hemp : IsEmpty (Subtype fun _ : StrictlyDecPosTuple (k + 2) ↦ k = 0) := ⟨fun x ↦ hk x.2⟩
      simp

private theorem secondImage_split3_iff {m : ℕ} (pv : StrictlyDecPosTuple (m + 3))
    (mv : PosMultTuple (m + 3)) (P₃ : ℕ → ℕ → ℕ → Prop) (P₂ : ℕ → ℕ → Prop) :
      ((∃ hq3 : 3 ≤ (partitionOfTuple pv mv).numDistinctParts,
        P₃ (largestMult (partitionOfTuple pv mv))
          (penultimateMult (partitionOfTuple pv mv) (by omega))
          (smallestMult (partitionOfTuple pv mv))) ∨
      ((partitionOfTuple pv mv).numDistinctParts = 2 ∧
        P₂ (largestMult (partitionOfTuple pv mv)) (smallestMult (partitionOfTuple pv mv)))) ↔
    P₃ (mv.1 0) (mv.1 (Fin.castSucc (Fin.last (m + 1)))) (mv.1 (Fin.last (m + 2))) := by
  have h3 : 3 ≤ (partitionOfTuple pv mv).numDistinctParts := by simp
  have hidx : (⟨m + 3 - 2, by omega⟩ : Fin (m + 3)) = Fin.castSucc (Fin.last (m + 1)) :=
    Fin.ext (by dsimp [Fin.val_castSucc]; omega)
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨h3, ?_⟩⟩
  · rcases h with ⟨_, h⟩ | ⟨h2, _⟩
    · rw [largestMult_partitionOfTuple (by omega), penultimateMult_partitionOfTuple (by omega),
        smallestMult_partitionOfTuple (by omega), hidx] at h
      exact h
    · simp at h2
  · rw [largestMult_partitionOfTuple (by omega), penultimateMult_partitionOfTuple (by omega),
      smallestMult_partitionOfTuple (by omega), hidx]
    exact h

private theorem secondImage_split2_iff (pv : StrictlyDecPosTuple 2) (mv : PosMultTuple 2)
    (P₃ : ∀ _ : 3 ≤ (partitionOfTuple pv mv).numDistinctParts, Prop) (P₂ : ℕ → ℕ → Prop) :
    ((∃ hq3 : 3 ≤ (partitionOfTuple pv mv).numDistinctParts, P₃ hq3) ∨
      ((partitionOfTuple pv mv).numDistinctParts = 2 ∧
        P₂ (largestMult (partitionOfTuple pv mv)) (smallestMult (partitionOfTuple pv mv)))) ↔
    P₂ (mv.1 0) (mv.1 1) := by
  have h2 : (partitionOfTuple pv mv).numDistinctParts = 2 := by simp
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨h2, ?_⟩⟩
  · rcases h with ⟨hp3, _⟩ | ⟨_, h⟩
    · simp at hp3
    · rwa [largestMult_partitionOfTuple (by omega), smallestMult_partitionOfTuple (by omega)] at h
  · rwa [largestMult_partitionOfTuple (by omega), smallestMult_partitionOfTuple (by omega)]

/-- Generating-function expansion for $T_0(T_0(\triangle_{00})) = \mathrm{secondImage00}$ on
`|q| < 1`. -/
theorem subsetGenEval_secondImage00_eq_tsum {q : ℝ} (hq : |q| < 1) :
    subsetGenEval secondImage00 q =
      (∑' m : ℕ, ∑' pv : StrictlyDecPosTuple (m + 3),
        ∑' kt : {kt : ℕ × ℕ × ℕ //
            0 < kt.1 ∧ 0 < kt.2.1 ∧ 0 < kt.2.2 ∧ kt.2.1 < kt.2.2 ∧ kt.2.2 < kt.1},
          q ^ (kt.1.1 * pv.1 0) *
            (∏ j : Fin m,
              (q ^ pv.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1 ⟨j.1 + 1, by omega⟩))) *
            q ^ (kt.1.2.1 * pv.1 (Fin.castSucc (Fin.last (m + 1)))) *
            q ^ (kt.1.2.2 * pv.1 (Fin.last (m + 2)))) +
      ∑' pv : StrictlyDecPosTuple 2,
        ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ km.2 < km.1 ∧ km.1 < 2 * km.2},
          q ^ (km.1.1 * pv.1 0) * q ^ (km.1.2 * pv.1 1) :=
  subsetGenEval_eq_tsum_split_three_two secondImage00
    (fun n ↦ (secondImage00_subset_imageM0 n).trans (Finset.filter_subset _ _))
    (fun kt ↦ kt.2.1 < kt.2.2 ∧ kt.2.2 < kt.1) (fun km ↦ km.2 < km.1 ∧ km.1 < 2 * km.2)
    (fun _ pv mv ↦ mem_secondImage00.trans
      (secondImage_split3_iff pv mv (fun k₁ kp km ↦ kp < km ∧ km < k₁)
        (fun k₁ km ↦ km < k₁ ∧ k₁ < 2 * km)))
    (fun pv mv ↦ mem_secondImage00.trans
      (secondImage_split2_iff pv mv _ fun k₁ km ↦ km < k₁ ∧ k₁ < 2 * km)) hq

/-- Generating-function expansion for $T_1(T_0(\triangle_{01})) = \mathrm{secondImage01}$ on
`|q| < 1`. -/
theorem subsetGenEval_secondImage01_eq_tsum {q : ℝ} (hq : |q| < 1) :
    subsetGenEval secondImage01 q =
      (∑' m : ℕ, ∑' pv : StrictlyDecPosTuple (m + 3),
        ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ km.1 < km.2 ∧ km.2 < 2 * km.1},
          q ^ (km.1.1 * pv.1 0) *
            (∏ j : Fin (m + 1),
              (q ^ pv.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1 ⟨j.1 + 1, by omega⟩))) *
            q ^ (km.1.2 * pv.1 (Fin.last (m + 2)))) +
      ∑' pv : StrictlyDecPosTuple 2,
        ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ km.1 < km.2 ∧ km.2 < 2 * km.1},
          q ^ (km.1.1 * pv.1 0) * q ^ (km.1.2 * pv.1 1) := by
  obtain ⟨hs, heq⟩ := subsetGenEval_eq_tsum_unconstrained_endpoint_two secondImage01
    (fun km ↦ km.1 < km.2 ∧ km.2 < 2 * km.1)
    (fun n _ hp ↦ two_le_numDistinctParts_of_mem_imageM1 (secondImage01_subset_imageM1 n hp))
    (fun m pv mv ↦ by
      rw [mem_secondImage01, largestMult_partitionOfTuple (by omega),
        smallestMult_partitionOfTuple (by omega)]; rfl) hq
  rw [heq, hs.tsum_eq_zero_add, add_comm]
  refine congrArg₂ (· + ·) rfl ?_
  exact tsum_congr fun pv ↦ tsum_congr fun km ↦ by simp

/-- Generating-function expansion for $T_0(T_1(\triangle_{10})) = \mathrm{secondImage10}$ on
`|q| < 1`. -/
theorem subsetGenEval_secondImage10_eq_tsum {q : ℝ} (hq : |q| < 1) :
    subsetGenEval secondImage10 q =
      (∑' m : ℕ, ∑' pv : StrictlyDecPosTuple (m + 3),
        ∑' kt : {kt : ℕ × ℕ × ℕ //
            0 < kt.1 ∧ 0 < kt.2.1 ∧ 0 < kt.2.2 ∧ kt.2.2 < kt.1 ∧ kt.2.2 < kt.2.1},
          q ^ (kt.1.1 * pv.1 0) *
            (∏ j : Fin m,
              (q ^ pv.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1 ⟨j.1 + 1, by omega⟩))) *
            q ^ (kt.1.2.1 * pv.1 (Fin.castSucc (Fin.last (m + 1)))) *
            q ^ (kt.1.2.2 * pv.1 (Fin.last (m + 2)))) +
      ∑' pv : StrictlyDecPosTuple 2,
        ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ 2 * km.2 < km.1},
          q ^ (km.1.1 * pv.1 0) * q ^ (km.1.2 * pv.1 1) :=
  subsetGenEval_eq_tsum_split_three_two secondImage10
    (fun n ↦ by
      rw [secondImage10_def]
      exact Finset.union_subset
        ((Finset.filter_subset _ _).trans fun _ hp ↦
          mem_distinctPartSizesGe.mpr (by have hge := mem_distinctPartSizesGe.mp hp; omega))
        ((Finset.filter_subset _ _).trans fun _ hp ↦
          mem_distinctPartSizesGe.mpr (mem_distinctPartSizes.mp hp).ge))
    (fun kt ↦ kt.2.2 < kt.1 ∧ kt.2.2 < kt.2.1) (fun km ↦ 2 * km.2 < km.1)
    (fun _ pv mv ↦ mem_secondImage10.trans
      (secondImage_split3_iff pv mv (fun k₁ kp km ↦ km < kp ∧ km < k₁) (fun k₁ km ↦ 2 * km < k₁)
        |>.trans (by tauto)))
    (fun pv mv ↦ mem_secondImage10.trans
      (secondImage_split2_iff pv mv _ fun k₁ km ↦ 2 * km < k₁)) hq

/-- Generating-function expansion for $T_1(T_1(\triangle_{11})) = \mathrm{secondImage11}$ on
`|q| < 1`. -/
theorem subsetGenEval_secondImage11_eq_tsum {q : ℝ} (hq : |q| < 1) :
    subsetGenEval secondImage11 q =
      (∑' m : ℕ, ∑' pv : StrictlyDecPosTuple (m + 3),
        ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ 2 * km.1 < km.2},
          q ^ (km.1.1 * pv.1 0) *
            (∏ j : Fin (m + 1),
              (q ^ pv.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1 ⟨j.1 + 1, by omega⟩))) *
            q ^ (km.1.2 * pv.1 (Fin.last (m + 2)))) +
      ∑' pv : StrictlyDecPosTuple 2,
        ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ 2 * km.1 < km.2},
          q ^ (km.1.1 * pv.1 0) * q ^ (km.1.2 * pv.1 1) := by
  obtain ⟨hs, heq⟩ := subsetGenEval_eq_tsum_unconstrained_endpoint_two secondImage11
    (fun km ↦ 2 * km.1 < km.2)
    (fun _ _ hp ↦ mem_distinctPartSizesGe.mp (Finset.filter_subset _ _ hp))
    (fun m pv mv ↦ by
      rw [mem_secondImage11, largestMult_partitionOfTuple (by omega),
        smallestMult_partitionOfTuple (by omega)]; rfl) hq
  rw [heq, hs.tsum_eq_zero_add, add_comm]
  refine congrArg₂ (· + ·) rfl ?_
  exact tsum_congr fun pv ↦ tsum_congr fun km ↦ by simp

/-- Generating-function expansion for `secondImage11 n ∩ distinctPartSizesGe n 3` over dimensions
$m \ge 3$ with interior geometric product over $2 \le i \le m - 1$. -/
theorem subsetGenEval_secondImage11_ge_three_eq_tsum {q : ℝ} (hq : |q| < 1) :
    subsetGenEval (fun n ↦ secondImage11 n ∩ distinctPartSizesGe n 3) q =
      ∑' m : ℕ, ∑' pv : StrictlyDecPosTuple (m + 3),
        ∑' km : {km : ℕ × ℕ // 0 < km.1 ∧ 0 < km.2 ∧ 2 * km.1 < km.2},
          q ^ (km.1.1 * pv.1 0) *
            (∏ j : Fin (m + 1),
              (q ^ pv.1 ⟨j.1 + 1, by omega⟩ / (1 - q ^ pv.1 ⟨j.1 + 1, by omega⟩))) *
            q ^ (km.1.2 * pv.1 (Fin.last (m + 2))) := by
  obtain ⟨hs, heq⟩ := subsetGenEval_eq_tsum_endpoint_two
    (fun n ↦ secondImage11 n ∩ distinctPartSizesGe n 3)
    (fun k _ ↦ 1 ≤ k) (fun km ↦ 2 * km.1 < km.2)
    (fun _ _ hp ↦ by have hge := mem_distinctPartSizesGe.mp (Finset.mem_inter.mp hp).2; omega)
    (fun k pv mv ↦ by
      rw [Finset.mem_inter, mem_secondImage11, mem_distinctPartSizesGe,
        numDistinctParts_partitionOfTuple, largestMult_partitionOfTuple (by omega),
        smallestMult_partitionOfTuple (by omega)]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h1⟩, fun ⟨hk, h1⟩ ↦ ⟨h1, by omega⟩⟩) hq
  rw [heq, hs.tsum_eq_zero_add]
  have hemp : IsEmpty (Subtype fun _ : StrictlyDecPosTuple 2 ↦ 1 ≤ 0) :=
    ⟨fun x ↦ Nat.not_succ_le_zero 0 x.2⟩
  simp only [tsum_empty, zero_add]
  refine tsum_congr fun m ↦ ?_
  let em : Subtype (fun _ : StrictlyDecPosTuple (m + 3) ↦ 1 ≤ m + 1) ≃
      StrictlyDecPosTuple (m + 3) := Equiv.subtypeUnivEquiv fun _ ↦ Nat.succ_pos m
  rw [← em.symm.tsum_eq]; rfl

/-! ### Generating-Function Identities (`main.tex` lines 1125–1138) -/

section FormalIdentities
variable (R : Type*) [Semiring R]

/-- Formal generating series identity $P_{\triangle_0}(X) = P_{M_0}(X)$. -/
theorem subsetGenSeries_triangle0_eq_imageM0 :
    subsetGenSeries R triangle0 = subsetGenSeries R imageM0 :=
  subsetGenSeries_eq_of_card_eq R card_triangle0_eq_card_imageM0

/-- Formal generating series identity $P_{\triangle_1}(X) = P_{M_1}(X)$. -/
theorem subsetGenSeries_triangle1_eq_imageM1 :
    subsetGenSeries R triangle1 = subsetGenSeries R imageM1 :=
  subsetGenSeries_eq_of_card_eq R card_triangle1_eq_card_imageM1

/-- Formal generating series identity for $\triangle_0(d)$ and $M_0(d)$ (`0 < d`). -/
theorem subsetGenSeries_triangle0Gap_eq_imageM0Gap {d : ℕ} (hd : 0 < d) :
    subsetGenSeries R (triangle0Gap d) = subsetGenSeries R (imageM0Gap d) :=
  subsetGenSeries_eq_of_card_eq R (card_triangle0Gap_eq_card_imageM0Gap hd)

/-- Formal generating series identity for $\triangle_1(d)$ and $M_1(d)$ (`0 < d`). -/
theorem subsetGenSeries_triangle1Gap_eq_imageM1Gap {d : ℕ} (hd : 0 < d) :
    subsetGenSeries R (triangle1Gap d) = subsetGenSeries R (imageM1Gap d) :=
  subsetGenSeries_eq_of_card_eq R (card_triangle1Gap_eq_card_imageM1Gap hd)

/-- Formal generating series identities for the `d`-th Gauss cylinder ($r \le d$). -/
theorem subsetGenSeries_gaussCylinder_identities (d r : ℕ) (hr : r ≤ d) :
    subsetGenSeries R (fun n ↦ gaussCylinder n d) =
      subsetGenSeries R (fun n ↦ gaussIterTarget n d r) ∧
    subsetGenSeries R (fun n ↦ gaussCylinder n d) =
      subsetGenSeries R (fun n ↦ gaussCompositeTarget n d) :=
  ⟨subsetGenSeries_eq_of_card_eq R fun n ↦ card_gaussCylinder_eq_gaussIterTarget n d r hr,
   subsetGenSeries_eq_of_card_eq R fun n ↦ card_gaussCylinder_eq_gaussCompositeTarget n d⟩

/-- Formal 3-way generating series identity for $\triangle_{00}$. -/
theorem subsetGenSeries_cylinder00_identities :
    subsetGenSeries R triangle00 = subsetGenSeries R firstImage00 ∧
      subsetGenSeries R firstImage00 = subsetGenSeries R secondImage00 :=
  ⟨subsetGenSeries_eq_of_card_eq R card_triangle00_eq_card_firstImage00,
   (subsetGenSeries_eq_of_card_eq R card_triangle00_eq_card_firstImage00).symm.trans
     (subsetGenSeries_eq_of_card_eq R card_triangle00_eq_card_secondImage00)⟩

/-- Formal 3-way generating series identity for $\triangle_{01}$. -/
theorem subsetGenSeries_cylinder01_identities :
    subsetGenSeries R triangle01 = subsetGenSeries R firstImage01 ∧
      subsetGenSeries R firstImage01 = subsetGenSeries R secondImage01 :=
  ⟨subsetGenSeries_eq_of_card_eq R card_triangle01_eq_card_firstImage01,
   (subsetGenSeries_eq_of_card_eq R card_triangle01_eq_card_firstImage01).symm.trans
     (subsetGenSeries_eq_of_card_eq R card_triangle01_eq_card_secondImage01)⟩

/-- Formal 3-way generating series identity for $\triangle_{10}$. -/
theorem subsetGenSeries_cylinder10_identities :
    subsetGenSeries R triangle10 = subsetGenSeries R firstImage10 ∧
      subsetGenSeries R firstImage10 = subsetGenSeries R secondImage10 :=
  ⟨subsetGenSeries_eq_of_card_eq R card_triangle10_eq_card_firstImage10,
   (subsetGenSeries_eq_of_card_eq R card_triangle10_eq_card_firstImage10).symm.trans
     (subsetGenSeries_eq_of_card_eq R card_triangle10_eq_card_secondImage10)⟩

/-- Formal 3-way generating series identity for $\triangle_{11}$. -/
theorem subsetGenSeries_cylinder11_identities :
    subsetGenSeries R triangle11 = subsetGenSeries R firstImage11 ∧
      subsetGenSeries R firstImage11 = subsetGenSeries R secondImage11 :=
  ⟨subsetGenSeries_eq_of_card_eq R card_triangle11_eq_card_firstImage11,
   (subsetGenSeries_eq_of_card_eq R card_triangle11_eq_card_firstImage11).symm.trans
     (subsetGenSeries_eq_of_card_eq R card_triangle11_eq_card_secondImage11)⟩

end FormalIdentities

section AnalyticIdentities

/-- Summability and analytic generating-function identity for $\triangle_0$ and $M_0$ on
`|q| < 1`. -/
theorem subsetGenEval_triangle0_eq_imageM0 {q : ℝ} (hq : |q| < 1) :
    Summable (fun n ↦ ((triangle0 n).card : ℝ) * q ^ n) ∧
      subsetGenEval triangle0 q = subsetGenEval imageM0 q :=
  ⟨summable_subsetGenEval triangle0 hq,
   subsetGenEval_eq_of_card_eq card_triangle0_eq_card_imageM0 q⟩

/-- Shifted $n \ge 2$ analytic generating-function identity for $\triangle_0$ and $M_0$. -/
theorem tsum_add_two_card_triangle0_eq_imageM0 {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, ((triangle0 (n + 2)).card : ℝ) * q ^ (n + 2)) =
      ∑' n : ℕ, ((imageM0 (n + 2)).card : ℝ) * q ^ (n + 2) := by
  rw [← subsetGenEval_eq_tsum_add_two_of_subset (fun n _ hp ↦
      mem_distinctPartSizesGe.mpr (two_le_numDistinctParts_of_mem_triangle0 hp)) hq,
    ← subsetGenEval_eq_tsum_add_two_of_subset (fun n _ hp ↦
      mem_distinctPartSizesGe.mpr (two_le_numDistinctParts_of_mem_imageM0 hp)) hq,
    (subsetGenEval_triangle0_eq_imageM0 hq).2]

/-- Summability and analytic generating-function identity for $\triangle_1$ and $M_1$ on
`|q| < 1`. -/
theorem subsetGenEval_triangle1_eq_imageM1 {q : ℝ} (hq : |q| < 1) :
    Summable (fun n ↦ ((triangle1 n).card : ℝ) * q ^ n) ∧
      subsetGenEval triangle1 q = subsetGenEval imageM1 q :=
  ⟨summable_subsetGenEval triangle1 hq,
   subsetGenEval_eq_of_card_eq card_triangle1_eq_card_imageM1 q⟩

/-- Shifted $n \ge 2$ analytic generating-function identity for $\triangle_1$ and $M_1$. -/
theorem tsum_add_two_card_triangle1_eq_imageM1 {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, ((triangle1 (n + 2)).card : ℝ) * q ^ (n + 2)) =
      ∑' n : ℕ, ((imageM1 (n + 2)).card : ℝ) * q ^ (n + 2) := by
  rw [← subsetGenEval_eq_tsum_add_two_of_subset (fun n _ hp ↦
      mem_distinctPartSizesGe.mpr (two_le_numDistinctParts_of_mem_triangle1 hp)) hq,
    ← subsetGenEval_eq_tsum_add_two_of_subset (fun n _ hp ↦
      mem_distinctPartSizesGe.mpr (two_le_numDistinctParts_of_mem_imageM1 hp)) hq,
    (subsetGenEval_triangle1_eq_imageM1 hq).2]

/-- Summability and analytic generating-function identity for `triangle0Gap d` and `imageM0Gap d`
(`0 < d`) on `|q| < 1`. -/
theorem subsetGenEval_triangle0Gap_eq_imageM0Gap {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : |q| < 1) :
    Summable (fun n ↦ ((triangle0Gap d n).card : ℝ) * q ^ n) ∧
      subsetGenEval (triangle0Gap d) q = subsetGenEval (imageM0Gap d) q :=
  ⟨summable_subsetGenEval (triangle0Gap d) hq,
   subsetGenEval_eq_of_card_eq (card_triangle0Gap_eq_card_imageM0Gap hd) q⟩

/-- Shifted $n \ge 2$ generating-function identity for `triangle0Gap d` and `imageM0Gap d`. -/
theorem tsum_add_two_card_triangle0Gap_eq_imageM0Gap {d : ℕ} (hd : 0 < d) {q : ℝ}
    (hq : |q| < 1) :
    (∑' n : ℕ, ((triangle0Gap d (n + 2)).card : ℝ) * q ^ (n + 2)) =
      ∑' n : ℕ, ((imageM0Gap d (n + 2)).card : ℝ) * q ^ (n + 2) := by
  rw [← subsetGenEval_eq_tsum_add_two_of_subset
      (fun _ ↦ (triangle0Gap_subset_triangle0 hd).trans (Finset.filter_subset _ _)) hq,
    ← subsetGenEval_eq_tsum_add_two_of_subset
      (fun n ↦ (imageM0Gap_subset_imageM0 d n).trans (Finset.filter_subset _ _)) hq,
    (subsetGenEval_triangle0Gap_eq_imageM0Gap hd hq).2]

/-- Summability and analytic generating-function identity for `triangle1Gap d` and `imageM1Gap d`
(`0 < d`) on `|q| < 1`. -/
theorem subsetGenEval_triangle1Gap_eq_imageM1Gap {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : |q| < 1) :
    Summable (fun n ↦ ((triangle1Gap d n).card : ℝ) * q ^ n) ∧
      subsetGenEval (triangle1Gap d) q = subsetGenEval (imageM1Gap d) q :=
  ⟨summable_subsetGenEval (triangle1Gap d) hq,
   subsetGenEval_eq_of_card_eq (card_triangle1Gap_eq_card_imageM1Gap hd) q⟩

/-- Shifted $n \ge 2$ generating-function identity for `triangle1Gap d` and `imageM1Gap d`. -/
theorem tsum_add_two_card_triangle1Gap_eq_imageM1Gap {d : ℕ} (hd : 0 < d) {q : ℝ}
    (hq : |q| < 1) :
    (∑' n : ℕ, ((triangle1Gap d (n + 2)).card : ℝ) * q ^ (n + 2)) =
      ∑' n : ℕ, ((imageM1Gap d (n + 2)).card : ℝ) * q ^ (n + 2) := by
  rw [← subsetGenEval_eq_tsum_add_two_of_subset
      (fun _ ↦ (triangle1Gap_subset_triangle1 hd).trans (Finset.filter_subset _ _)) hq,
    ← subsetGenEval_eq_tsum_add_two_of_subset
      (fun n ↦ (imageM1Gap_subset_imageM1 d n).trans (Finset.filter_subset _ _)) hq,
    (subsetGenEval_triangle1Gap_eq_imageM1Gap hd hq).2]

/-- Summability and analytic generating-function identities for Gauss cylinders (`r ≤ d`) on
`|q| < 1`. -/
theorem subsetGenEval_gaussCylinder_identities (d r : ℕ) (hr : r ≤ d) {q : ℝ} (hq : |q| < 1) :
    Summable (fun n ↦ ((gaussCylinder n d).card : ℝ) * q ^ n) ∧
      subsetGenEval (fun n ↦ gaussCylinder n d) q =
        subsetGenEval (fun n ↦ gaussIterTarget n d r) q ∧
      subsetGenEval (fun n ↦ gaussCylinder n d) q =
        subsetGenEval (fun n ↦ gaussCompositeTarget n d) q :=
  ⟨summable_subsetGenEval (fun n ↦ gaussCylinder n d) hq,
   subsetGenEval_eq_of_card_eq (fun n ↦ card_gaussCylinder_eq_gaussIterTarget n d r hr) q,
   subsetGenEval_eq_of_card_eq (fun n ↦ card_gaussCylinder_eq_gaussCompositeTarget n d) q⟩

/-- Shifted $n \ge 2$ generating-function identities for Gauss cylinders (`r ≤ d`) on `|q| < 1`. -/
theorem tsum_add_two_card_gaussCylinder_identities (d r : ℕ) (hr : r ≤ d) {q : ℝ}
    (hq : |q| < 1) :
    (∑' n : ℕ, ((gaussCylinder (n + 2) d).card : ℝ) * q ^ (n + 2)) =
      (∑' n : ℕ, ((gaussIterTarget (n + 2) d r).card : ℝ) * q ^ (n + 2)) ∧
    (∑' n : ℕ, ((gaussCylinder (n + 2) d).card : ℝ) * q ^ (n + 2)) =
      ∑' n : ℕ, ((gaussCompositeTarget (n + 2) d).card : ℝ) * q ^ (n + 2) := by
  have hG : ∀ n, gaussCylinder n d ⊆ distinctPartSizesGe n 2 := fun _ ↦ Finset.filter_subset _ _
  have hI : ∀ n, gaussIterTarget n d r ⊆ distinctPartSizesGe n 2 :=
    fun _ ↦ (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hC : ∀ n, gaussCompositeTarget n d ⊆ distinctPartSizesGe n 2 := fun n p hp ↦ by
    rw [← triangle0Image_gaussIterTarget_self] at hp
    exact (triangle0Image_subset_imageM0 _ hp |> Finset.filter_subset _ _)
  obtain ⟨_, h1, h2⟩ := subsetGenEval_gaussCylinder_identities d r hr hq
  rw [← subsetGenEval_eq_tsum_add_two_of_subset hG hq,
    ← subsetGenEval_eq_tsum_add_two_of_subset hI hq,
    ← subsetGenEval_eq_tsum_add_two_of_subset hC hq]
  exact ⟨h1, h2⟩

/-- Summability and analytic 3-way generating-function identity for $\triangle_{00}$ on
`|q| < 1`. -/
theorem subsetGenEval_cylinder00_identities {q : ℝ} (hq : |q| < 1) :
    Summable (fun n ↦ ((triangle00 n).card : ℝ) * q ^ n) ∧
      subsetGenEval triangle00 q = subsetGenEval firstImage00 q ∧
      subsetGenEval firstImage00 q = subsetGenEval secondImage00 q := by
  have h1 := subsetGenEval_eq_of_card_eq card_triangle00_eq_card_firstImage00 q
  have h2 := subsetGenEval_eq_of_card_eq card_triangle00_eq_card_secondImage00 q
  exact ⟨summable_subsetGenEval triangle00 hq, h1, h1.symm.trans h2⟩

/-- Shifted $n \ge 2$ 3-way analytic generating-function identity for $\triangle_{00}$. -/
theorem tsum_add_two_card_cylinder00_identities {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, ((triangle00 (n + 2)).card : ℝ) * q ^ (n + 2)) =
      (∑' n : ℕ, ((firstImage00 (n + 2)).card : ℝ) * q ^ (n + 2)) ∧
    (∑' n : ℕ, ((firstImage00 (n + 2)).card : ℝ) * q ^ (n + 2)) =
      ∑' n : ℕ, ((secondImage00 (n + 2)).card : ℝ) * q ^ (n + 2) := by
  rw [← subsetGenEval_eq_tsum_add_two_of_subset
      (fun n ↦ (triangle00_subset_triangle0 n).trans (Finset.filter_subset _ _)) hq,
    ← subsetGenEval_eq_tsum_add_two_of_subset
      (fun n ↦ (firstImage00_subset_imageM0 n).trans (Finset.filter_subset _ _)) hq,
    ← subsetGenEval_eq_tsum_add_two_of_subset
      (fun n ↦ (secondImage00_subset_imageM0 n).trans (Finset.filter_subset _ _)) hq]
  exact (subsetGenEval_cylinder00_identities hq).2

/-- Summability and analytic 3-way generating-function identity for $\triangle_{01}$ on
`|q| < 1`. -/
theorem subsetGenEval_cylinder01_identities {q : ℝ} (hq : |q| < 1) :
    Summable (fun n ↦ ((triangle01 n).card : ℝ) * q ^ n) ∧
      subsetGenEval triangle01 q = subsetGenEval firstImage01 q ∧
      subsetGenEval firstImage01 q = subsetGenEval secondImage01 q := by
  have h1 := subsetGenEval_eq_of_card_eq card_triangle01_eq_card_firstImage01 q
  have h2 := subsetGenEval_eq_of_card_eq card_triangle01_eq_card_secondImage01 q
  exact ⟨summable_subsetGenEval triangle01 hq, h1, h1.symm.trans h2⟩

/-- Shifted $n \ge 2$ 3-way analytic generating-function identity for $\triangle_{01}$. -/
theorem tsum_add_two_card_cylinder01_identities {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, ((triangle01 (n + 2)).card : ℝ) * q ^ (n + 2)) =
      (∑' n : ℕ, ((firstImage01 (n + 2)).card : ℝ) * q ^ (n + 2)) ∧
    (∑' n : ℕ, ((firstImage01 (n + 2)).card : ℝ) * q ^ (n + 2)) =
      ∑' n : ℕ, ((secondImage01 (n + 2)).card : ℝ) * q ^ (n + 2) := by
  rw [← subsetGenEval_eq_tsum_add_two_of_subset
      (fun n ↦ (triangle01_subset_triangle0 n).trans (Finset.filter_subset _ _)) hq,
    ← subsetGenEval_eq_tsum_add_two_of_subset
      (fun n ↦ (firstImage01_subset_imageM0 n).trans (Finset.filter_subset _ _)) hq,
    ← subsetGenEval_eq_tsum_add_two_of_subset
      (fun n ↦ (secondImage01_subset_imageM1 n).trans (Finset.filter_subset _ _)) hq]
  exact (subsetGenEval_cylinder01_identities hq).2

/-- Summability and analytic 3-way generating-function identity for $\triangle_{10}$ on
`|q| < 1`. -/
theorem subsetGenEval_cylinder10_identities {q : ℝ} (hq : |q| < 1) :
    Summable (fun n ↦ ((triangle10 n).card : ℝ) * q ^ n) ∧
      subsetGenEval triangle10 q = subsetGenEval firstImage10 q ∧
      subsetGenEval firstImage10 q = subsetGenEval secondImage10 q := by
  have h1 := subsetGenEval_eq_of_card_eq card_triangle10_eq_card_firstImage10 q
  have h2 := subsetGenEval_eq_of_card_eq card_triangle10_eq_card_secondImage10 q
  exact ⟨summable_subsetGenEval triangle10 hq, h1, h1.symm.trans h2⟩

/-- Shifted $n \ge 2$ 3-way analytic generating-function identity for $\triangle_{10}$. -/
theorem tsum_add_two_card_cylinder10_identities {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, ((triangle10 (n + 2)).card : ℝ) * q ^ (n + 2)) =
      (∑' n : ℕ, ((firstImage10 (n + 2)).card : ℝ) * q ^ (n + 2)) ∧
    (∑' n : ℕ, ((firstImage10 (n + 2)).card : ℝ) * q ^ (n + 2)) =
      ∑' n : ℕ, ((secondImage10 (n + 2)).card : ℝ) * q ^ (n + 2) := by
  have hS10 : ∀ n, secondImage10 n ⊆ distinctPartSizesGe n 2 := fun n ↦ by
    rw [secondImage10_def]
    exact Finset.union_subset
      ((Finset.filter_subset _ _).trans fun _ hp ↦
        mem_distinctPartSizesGe.mpr (by have hge := mem_distinctPartSizesGe.mp hp; omega))
      ((Finset.filter_subset _ _).trans fun _ hp ↦
        mem_distinctPartSizesGe.mpr (mem_distinctPartSizes.mp hp).ge)
  rw [← subsetGenEval_eq_tsum_add_two_of_subset
      (fun n ↦ (triangle10_subset_triangle1 n).trans (Finset.filter_subset _ _)) hq,
    ← subsetGenEval_eq_tsum_add_two_of_subset
      (fun n ↦ (firstImage10_subset_imageM1 n).trans (Finset.filter_subset _ _)) hq,
    ← subsetGenEval_eq_tsum_add_two_of_subset hS10 hq]
  exact (subsetGenEval_cylinder10_identities hq).2

/-- Summability and analytic 3-way generating-function identity for $\triangle_{11}$ on
`|q| < 1`. -/
theorem subsetGenEval_cylinder11_identities {q : ℝ} (hq : |q| < 1) :
    Summable (fun n ↦ ((triangle11 n).card : ℝ) * q ^ n) ∧
      subsetGenEval triangle11 q = subsetGenEval firstImage11 q ∧
      subsetGenEval firstImage11 q = subsetGenEval secondImage11 q := by
  have h1 := subsetGenEval_eq_of_card_eq card_triangle11_eq_card_firstImage11 q
  have h2 := subsetGenEval_eq_of_card_eq card_triangle11_eq_card_secondImage11 q
  exact ⟨summable_subsetGenEval triangle11 hq, h1, h1.symm.trans h2⟩

/-- Shifted $n \ge 2$ 3-way analytic generating-function identity for $\triangle_{11}$. -/
theorem tsum_add_two_card_cylinder11_identities {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, ((triangle11 (n + 2)).card : ℝ) * q ^ (n + 2)) =
      (∑' n : ℕ, ((firstImage11 (n + 2)).card : ℝ) * q ^ (n + 2)) ∧
    (∑' n : ℕ, ((firstImage11 (n + 2)).card : ℝ) * q ^ (n + 2)) =
      ∑' n : ℕ, ((secondImage11 (n + 2)).card : ℝ) * q ^ (n + 2) := by
  rw [← subsetGenEval_eq_tsum_add_two_of_subset
      (fun n ↦ (triangle11_subset_triangle1 n).trans (Finset.filter_subset _ _)) hq,
    ← subsetGenEval_eq_tsum_add_two_of_subset
      (fun n ↦ (firstImage11_subset_imageM1 n).trans (Finset.filter_subset _ _)) hq,
    ← subsetGenEval_eq_tsum_add_two_of_subset (fun n _ hp ↦
      mem_distinctPartSizesGe.mpr (two_le_numDistinctParts_of_mem_imageM1
        (mem_imageM1.mpr (by have h := mem_secondImage11.mp hp; omega)))) hq]
  exact (subsetGenEval_cylinder11_identities hq).2

end AnalyticIdentities

/-! ### Source Erratum Counterexample and Unit-Disk Non-Vacuity Witnesses -/

/-- Counterexample showing `(2, 1) × [1, 3] ∈ secondImage11 5` while the dimension-`≥ 3` locus
`secondImage11 5 ∩ distinctPartSizesGe 5 3` is empty, so its unit-disk series at `q = 1 / 2` is
strictly smaller than `subsetGenEval secondImage11 (1 / 2)`. -/
theorem secondImage11_dim_two_erratum_witness :
    (secondImage11 5 ∩ distinctPartSizesGe 5 3 = ∅) ∧
      0 < (secondImage11 5).card ∧
      subsetGenEval (fun n ↦ secondImage11 n ∩ distinctPartSizesGe n 3) (1 / 2) <
        subsetGenEval secondImage11 (1 / 2) := by
  have h5_empty : secondImage11 5 ∩ distinctPartSizesGe 5 3 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hmult := mem_secondImage11.mp (Finset.mem_inter.mp hp).1
    have hp3 := mem_distinctPartSizesGe.mp (Finset.mem_inter.mp hp).2
    have hsum := congrArg Multiset.sum (parts_split_zero_one_last hp3)
    rw [p.parts_sum, Multiset.sum_add, Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate,
      Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      at hsum
    have hlm := largestMult_pos (by omega) p
    have hsm2 := secondLargestMult_pos (p := p) (by omega)
    have hsp_pos := smallestPart_pos (by omega) p
    have hsp_lt : p.smallestPart < secondLargestPart p (by omega) := by
      rw [← partAt_last_eq_smallestPart p (by omega), secondLargestPart_def]
      exact strictAnti_partAt p (by change 1 < p.numDistinctParts - 1; omega)
    have hlp_gt : secondLargestPart p (by omega) < p.largestPart :=
      secondLargestPart_lt_largestPart (by omega)
    have h1 : largestMult p * 3 ≤ largestMult p * p.largestPart :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 ≤ secondLargestMult p (by omega) * secondLargestPart p (by omega) := by nlinarith
    have h3 : smallestMult p ≤ smallestMult p * p.smallestPart :=
      Nat.le_mul_of_pos_right (smallestMult p) hsp_pos
    have h4 : 2 * largestMult p + 1 ≤ smallestMult p := by omega
    have h5 : largestMult p * p.largestPart +
        secondLargestMult p (by omega) * secondLargestPart p (by omega) +
        smallestMult p * p.smallestPart ≤ 5 := by omega
    nlinarith
  let pv : Fin 2 → ℕ := ![2, 1]
  let mv : Fin 2 → ℕ := ![1, 3]
  have hA : StrictAnti pv := by decide
  have hmP : ∀ i, 0 < mv i := by decide
  let q5 : (5 : ℕ).Partition := ofPartMult pv mv hA (by decide) hmP (by decide)
  have hmem : q5 ∈ secondImage11 5 := by
    rw [mem_secondImage11, largestMult_eq_of_parts_sum pv mv (by omega) hA hmP rfl,
      smallestMult_eq_of_parts_sum pv mv (by omega) hA hmP rfl]
    decide
  have hpos : 0 < (secondImage11 5).card := Finset.card_pos.mpr ⟨q5, hmem⟩
  have hq : |(1 / 2 : ℝ)| < 1 := by norm_num
  refine ⟨h5_empty, hpos, ?_⟩
  rw [subsetGenEval_def, subsetGenEval_def]
  refine (summable_subsetGenEval _ hq).tsum_lt_tsum (i := 5) (fun n ↦ ?_) ?_
    (summable_subsetGenEval _ hq)
  · exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)) (by positivity)
  · rw [h5_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact mul_pos (Nat.cast_pos.mpr hpos) (by positivity)

/-- Concrete unit-disk evaluation and strict-positivity witnesses at `q = 1 / 2` (`|1 / 2| < 1`). -/
theorem unit_disk_generating_function_witnesses :
    |(1 / 2 : ℝ)| < 1 ∧
      0 < subsetGenEval triangle01 (1 / 2) ∧
      subsetGenEval triangle01 (1 / 2) = subsetGenEval firstImage01 (1 / 2) ∧
      subsetGenEval firstImage01 (1 / 2) = subsetGenEval secondImage01 (1 / 2) ∧
      0 < subsetGenEval (fun n ↦ gaussCylinder n 1) (1 / 2) ∧
      subsetGenEval (fun n ↦ gaussCylinder n 1) (1 / 2) =
        subsetGenEval (fun n ↦ gaussCompositeTarget n 1) (1 / 2) := by
  have hq : |(1 / 2 : ℝ)| < 1 := by norm_num
  obtain ⟨_, hc1, hc2⟩ := subsetGenEval_cylinder01_identities hq
  obtain ⟨_, _, hg2⟩ := subsetGenEval_gaussCylinder_identities 1 1 le_rfl hq
  have hpos01 : 0 < subsetGenEval triangle01 (1 / 2) := by
    have hle := (summable_subsetGenEval triangle01 hq).sum_le_tsum {11} fun _ _ ↦ by positivity
    rw [Finset.sum_singleton, card_triangle01_eleven, ← subsetGenEval_def] at hle
    exact lt_of_lt_of_le (by positivity) hle
  have hposG : 0 < subsetGenEval (fun n ↦ gaussCylinder n 1) (1 / 2) := by
    obtain ⟨p, _, hpG, _⟩ := gaussCylinder_eleven_one_witness
    have hcard : 1 ≤ (gaussCylinder 11 1).card :=
      Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨p, hpG⟩)
    have hle := (summable_subsetGenEval (fun n ↦ gaussCylinder n 1) hq).sum_le_tsum {11}
      fun _ _ ↦ by positivity
    rw [Finset.sum_singleton, ← subsetGenEval_def] at hle
    have hterm : (0 : ℝ) < ((gaussCylinder 11 1).card : ℝ) * (1 / 2 : ℝ) ^ 11 :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (by positivity)
    exact lt_of_lt_of_le hterm hle
  exact ⟨hq, hpos01, hc1, hc2, hposG, hg2⟩

end Papers.arxiv_2212_02369
