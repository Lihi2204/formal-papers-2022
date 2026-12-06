module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Thomas Karam,
   "Equidistribution of high-rank polynomials with variables restricted to subsets of
   $\mathbb{F}_p$", arXiv:2209.04932, https://arxiv.org/abs/2209.04932. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2209_04932.LinearBilinear

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.Basic

/-!
# Verified Source Discrepancy Counterexamples

Genuine-carrier counterexamples under all standing/local assumptions of `arXiv:2209.04932`:
1. Unbounded restricted rank (`polyRankOnRaw` vs `polyRankDegOn`) at $p = 3$, $S = \{0, 1\}$,
   $n \in \{6, 10\}$;
2. Constant-polynomial discrepancy (`polyRankOn` vs `polyRankDegOn`) for every prime $p \ge 3$ on
   $X_0^2 - X_0 + 1$, $S = \{0, 1\}$;
3. Missing square root in root-of-unity and linear-form bounds for every prime $p \ge 3$.
-/

public section

open scoped BigOperators Matrix Real

namespace Papers.arxiv_2209_04932

/-! ### Erratum 1a: Unbounded-degree `polyRankOnRaw` vs `polyRankDegOn` -/

private noncomputable def quadDiffBilin {F : Type*} [CommRing F] {n : ℕ}
    (Q : MvPolynomial (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦ MvPolynomial.eval (Pi.single i 1 + Pi.single j 1) Q -
    MvPolynomial.eval (Pi.single i 1) Q - MvPolynomial.eval (Pi.single j 1) Q +
    MvPolynomial.eval 0 Q

private lemma eval_add_of_totalDegree_le_one {F : Type*} [CommRing F] {n : ℕ}
    {f : MvPolynomial (Fin n) F} (hf : f.totalDegree ≤ 1) (x y : Fin n → F) :
    MvPolynomial.eval (x + y) f =
      MvPolynomial.eval x f + MvPolynomial.eval y f - MvPolynomial.eval 0 f := by
  have hmon : ∀ m ∈ f.support,
      MvPolynomial.eval (x + y) (MvPolynomial.monomial m (f.coeff m)) =
        MvPolynomial.eval x (MvPolynomial.monomial m (f.coeff m)) +
          MvPolynomial.eval y (MvPolynomial.monomial m (f.coeff m)) -
          MvPolynomial.eval 0 (MvPolynomial.monomial m (f.coeff m)) := fun m hm ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ((MvPolynomial.le_totalDegree hm).trans hf) with
      h0 | h1
    · have hm0 : m = 0 := Finsupp.ext fun i ↦ if hi : i ∈ m.support then
        Finset.sum_eq_zero_iff.mp h0 i hi else by simp_all
      subst hm0; simp only [MvPolynomial.eval_monomial, Finsupp.prod_zero_index, mul_one]; ring
    · obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff m).mp h1
      rw [← MvPolynomial.C_mul_X_eq_monomial]
      simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.add_apply, Pi.zero_apply]
      ring
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp_rw [map_sum]
  rw [Finset.sum_congr rfl hmon, Finset.sum_sub_distrib, Finset.sum_add_distrib]

private lemma matrix_rank_add_le {K : Type*} [Field K] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) K) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  have := Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)
  have := Submodule.finrank_sup_add_finrank_inf_eq A.mulVecLin.range B.mulVecLin.range; omega

private lemma matrix_rank_vecMulVec_le {K : Type*} [Field K] {m n : ℕ}
    (u : Fin m → K) (v : Fin n → K) : (Matrix.vecMulVec u v).rank ≤ 1 := by
  rw [Matrix.rank]
  have hle : (Matrix.vecMulVec u v).mulVecLin.range ≤
      Submodule.span K ({u} : Set (Fin m → K)) := by
    rintro _ ⟨x, rfl⟩
    have hmul : (Matrix.vecMulVec u v).mulVecLin x = (v ⬝ᵥ x) • u := by
      ext i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      exact mul_comm (u i) _
    rw [hmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  exact (Submodule.finrank_mono hle).trans
    ((finrank_span_le_card ({u} : Set (Fin m → K))).trans (by simp))

private lemma rank_quadDiffBilin_le_two_mul {F : Type*} [Field F] {n k : ℕ}
    {Q : MvPolynomial (Fin n) F} (hQ : HasPolyRankDegLe 2 k Q) :
    (quadDiffBilin Q).rank ≤ 2 * k := by
  rw [hasPolyRankDegLe_iff_of_two_le le_rfl] at hQ; rcases hQ with ⟨q, r, hq, hr, _, rfl⟩
  have hmat : quadDiffBilin (∑ i : Fin k, q i * r i) = ∑ i : Fin k, quadDiffBilin (q i * r i) := by
    ext a b; simp [quadDiffBilin, Matrix.sum_apply, map_sum, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  rw [hmat]; classical
  suffices h : ∀ s : Finset (Fin k), (∑ i ∈ s, quadDiffBilin (q i * r i)).rank ≤ 2 * s.card by
    simpa using h Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp [Matrix.rank_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    let u := fun i ↦ MvPolynomial.eval (Pi.single i 1) (q a) - MvPolynomial.eval 0 (q a)
    let v := fun j ↦ MvPolynomial.eval (Pi.single j 1) (r a) - MvPolynomial.eval 0 (r a)
    have hmul : quadDiffBilin (q a * r a) = Matrix.vecMulVec u v + Matrix.vecMulVec v u := by
      ext i j; simp only [quadDiffBilin, Matrix.of_apply, Matrix.add_apply,
        Matrix.vecMulVec_apply, u, v, map_mul,
        eval_add_of_totalDegree_le_one (Nat.lt_succ_iff.mp (hq a)),
        eval_add_of_totalDegree_le_one (Nat.lt_succ_iff.mp (hr a))]; ring
    have hterm : (quadDiffBilin (q a * r a)).rank ≤ 2 := hmul ▸ (matrix_rank_add_le _ _).trans
      (add_le_add (matrix_rank_vecMulVec_le u v) (matrix_rank_vecMulVec_le v u))
    exact (matrix_rank_add_le _ _).trans (by omega)

private noncomputable def pairSum (m : ℕ) : MvPolynomial (Fin (2 * m)) (ZMod 3) :=
  ∑ r : Fin m, MvPolynomial.X ⟨2 * r.1, by omega⟩ * MvPolynomial.X ⟨2 * r.1 + 1, by omega⟩

private lemma pairSum_totalDegree_le (m : ℕ) : (pairSum m).totalDegree ≤ 2 :=
  MvPolynomial.totalDegree_finsetSum_le fun _ _ ↦ (MvPolynomial.totalDegree_mul _ _).trans (by simp)

private lemma pairSum_coeff_base {m : ℕ} (hm : 1 ≤ m) :
    (pairSum m).coeff (Finsupp.single ⟨0, by omega⟩ 1 + Finsupp.single ⟨1, by omega⟩ 1) = 1 := by
  rw [pairSum, MvPolynomial.coeff_sum, Finset.sum_eq_single ⟨0, hm⟩]
  · simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]
  · intro r _ hr
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      MvPolynomial.coeff_monomial, ite_eq_right_iff]; intro heq
    have hr0 : r.1 ≠ 0 := fun h ↦ hr (Fin.ext h)
    have h0 := congrArg (fun f : Fin (2 * m) →₀ ℕ ↦ f ⟨2 * r.1, by omega⟩) heq
    simp [Fin.ext_iff, show 2 * r.1 ≠ 0 by omega, show 2 * r.1 ≠ 1 by omega] at h0
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma pairSum_totalDegree_eq {m : ℕ} (hm : 1 ≤ m) : (pairSum m).totalDegree = 2 :=
  le_antisymm (pairSum_totalDegree_le m) ((MvPolynomial.le_totalDegree
    (MvPolynomial.mem_support_iff.mpr (by rw [pairSum_coeff_base hm]; decide))).trans_eq'
    (by simp [Finsupp.sum_add_index', Finsupp.sum_single_index]))

private lemma eval_const_of_polyRank_eq_zero {F : Type*} [CommRing F] {n : ℕ}
    {Q : MvPolynomial (Fin n) F} (hQ : polyRank Q = 0) (x : Fin n → F) :
    MvPolynomial.eval x Q = MvPolynomial.eval 0 Q := by
  classical
  rw [polyRank_def] at hQ
  match hd : Q.totalDegree with
  | 0 => rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd]; simp
  | 1 =>
    rw [hd] at hQ
    have hle0 := (hasPolyRankDegLe_one_iff 0 Q).mp (hQ ▸ hasPolyRankDegLe_polyRankDeg (hd ▸ le_rfl))
    have hne : Q.support.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      have : Q.totalDegree = 0 := by simp [MvPolynomial.totalDegree, he]
      omega
    obtain ⟨s, hs, hsup⟩ := Q.support.exists_mem_eq_sup hne fun s ↦ s.sum fun _ e ↦ e
    obtain ⟨j, rfl⟩ := (Finsupp.sum_eq_one_iff s).mp (hsup.symm.trans hd)
    have hpos : 0 < (Finset.univ.filter (fun i : Fin n ↦
        Q.coeff (Finsupp.single i 1) ≠ 0)).card := Finset.card_pos.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, MvPolynomial.mem_support_iff.mp hs⟩⟩
    omega
  | k + 2 =>
    rw [hd] at hQ
    rcases (hasPolyRankDegLe_iff_of_two_le (by omega) 0 Q).mp
      (hQ ▸ hasPolyRankDegLe_polyRankDeg hd.le) with ⟨_, _, _, _, _, hQ0⟩
    have : Q = 0 := by simpa using hQ0
    simp [this] at hd

private lemma pairSum_polyRankOnRaw_eq_one {m : ℕ} (hm : 1 ≤ m) :
    polyRankOnRaw ({0, 1} : Finset (ZMod 3)) (pairSum m) = 1 := by
  let S : Finset (ZMod 3) := {0, 1}; let P := pairSum m
  let i₀ : Fin (2 * m) := ⟨0, by omega⟩; let i₁ : Fin (2 * m) := ⟨1, by omega⟩
  let P' : MvPolynomial (Fin (2 * m)) (ZMod 3) := (MvPolynomial.X i₀ + 1) ^ 2 * P
  have hag : AgreesOn S P P' := agreesOn_iff.mpr fun x hx ↦ by
    have hsq : (x i₀ + 1) ^ 2 = 1 := by
      have h0 := hx i₀; simp only [S, Finset.mem_insert, Finset.mem_singleton] at h0
      rcases h0 with h | h <;> rw [h] <;> decide
    simp [P', hsq]
  have hlin : (MvPolynomial.X i₀ + 1 : MvPolynomial (Fin (2 * m)) (ZMod 3)).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ 1).trans (max_le (by simp) (by simp))
  have hP_deg : P.totalDegree ≤ 2 := pairSum_totalDegree_le m
  let mon : Fin (2 * m) →₀ ℕ := Finsupp.single i₀ 2 + (Finsupp.single i₀ 1 + Finsupp.single i₁ 1)
  have hmon_sum : (∑ i ∈ mon.support, mon i) = 4 := by
    change (mon.sum fun _ e ↦ e) = 4; simp [mon, Finsupp.sum_add_index', Finsupp.sum_single_index]
  have hcoeff : P'.coeff mon = 1 := by
    have hexp :
        P' = MvPolynomial.X i₀ ^ 2 * P + MvPolynomial.C 2 * (MvPolynomial.X i₀ * P) + P := by
      rw [show MvPolynomial.C (2 : ZMod 3) = (2 : MvPolynomial (Fin (2 * m)) (ZMod 3)) from
        map_ofNat _ 2]; dsimp only [P']; ring
    have hc1 : (MvPolynomial.X i₀ ^ 2 * P).coeff mon = 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul, one_mul]
      exact pairSum_coeff_base hm
    have h1 : (MvPolynomial.X i₀ * P).totalDegree ≤ 3 :=
      (MvPolynomial.totalDegree_mul (MvPolynomial.X i₀) P).trans (by simp; omega)
    have hc2 : (MvPolynomial.C 2 * (MvPolynomial.X i₀ * P)).totalDegree < 4 :=
      (MvPolynomial.totalDegree_mul _ _).trans_lt (by simp; omega)
    rw [hexp, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hc1, MvPolynomial.coeff_eq_zero_of_totalDegree_lt (hmon_sum ▸ hc2),
      MvPolynomial.coeff_eq_zero_of_totalDegree_lt (hmon_sum ▸ hP_deg.trans_lt (by norm_num)),
      add_zero, add_zero]
  have hdeg : P'.totalDegree = 4 := le_antisymm
    ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
      (by rw [pow_two]; exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)) hP_deg))
    ((MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr
      (by rw [hcoeff]; decide))).trans_eq' hmon_sum)
  have hrank_le : polyRank P' ≤ 1 := by
    rw [polyRank_def, hdeg, polyRankDeg_le_iff hdeg.le, hasPolyRankDegLe_iff_of_two_le (by omega)]
    have hmul : ((MvPolynomial.X i₀ + 1) * P).totalDegree ≤ 3 :=
      (MvPolynomial.totalDegree_mul (MvPolynomial.X i₀ + 1) P).trans (by omega)
    exact ⟨fun _ ↦ MvPolynomial.X i₀ + 1, fun _ ↦ (MvPolynomial.X i₀ + 1) * P,
      fun _ ↦ by dsimp only; omega, fun _ ↦ by dsimp only; omega,
      fun _ ↦ by dsimp only; omega, by simp [P', pow_two, mul_assoc]⟩
  have hge : 1 ≤ polyRankOnRaw S P := by
    by_contra hlt; have hzero : polyRankOnRaw S P = 0 := by omega
    rw [polyRankOnRaw_def] at hzero
    obtain ⟨Q, hPQ, hQrk⟩ := hzero ▸ Nat.sInf_mem (s := {k | ∃ Q, AgreesOn S P Q ∧ polyRank Q = k})
      ⟨polyRank P, P, agreesOn_refl S P, rfl⟩
    let x : Fin (2 * m) → ZMod 3 := fun i ↦ if i.1 < 2 then 1 else 0
    have hxS : ∀ i, x i ∈ S := fun i ↦ by dsimp only [x]; split_ifs <;> simp [S]
    have hx1 : MvPolynomial.eval x P = 1 := by
      rw [show P = pairSum m from rfl, pairSum, map_sum, Finset.sum_eq_single ⟨0, hm⟩]
      · simp [x]
      · intro r _ hr
        have hr1 : 1 ≤ r.1 := Nat.one_le_iff_ne_zero.mpr fun h ↦ hr (Fin.ext h)
        have hna : x ⟨2 * r.1, by omega⟩ = 0 := by
          dsimp [x]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]
        rw [map_mul, MvPolynomial.eval_X, hna, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have heq := (agreesOn_iff.mp hPQ x hxS).trans ((eval_const_of_polyRank_eq_zero hQrk x).trans
      (agreesOn_iff.mp hPQ 0 (fun _ ↦ by simp [S])).symm)
    rw [hx1, show MvPolynomial.eval (0 : Fin (2 * m) → ZMod 3) P = 0 by simp [P, pairSum]] at heq
    exact absurd heq (by decide)
  exact le_antisymm ((polyRankOnRaw_le_of_agreesOn hag).trans hrank_le) hge

private lemma two_mul_polyRankDegOn_pairSum_ge (m : ℕ) :
    m ≤ 2 * polyRankDegOn 2 ({0, 1} : Finset (ZMod 3)) (pairSum m) := by
  let S : Finset (ZMod 3) := {0, 1}
  obtain ⟨Q, hQdeg, hPQ, hQrk⟩ := exists_polyRankDegOn S (pairSum_totalDegree_le m)
  let evenIdx : Fin m → Fin (2 * m) := fun r ↦ ⟨2 * r.1, by omega⟩
  let oddIdx : Fin m → Fin (2 * m) := fun r ↦ ⟨2 * r.1 + 1, by omega⟩
  have hsub : (quadDiffBilin Q).submatrix evenIdx oddIdx = 1 := by
    apply Matrix.ext; intro r s
    let fr : Fin (2 * m) → ZMod 3 := Pi.single (evenIdx r) 1
    let gs : Fin (2 * m) → ZMod 3 := Pi.single (oddIdx s) 1
    have heo : evenIdx r ≠ oddIdx s := by simp [evenIdx, oddIdx, Fin.ext_iff]; omega
    have hmem_add : ∀ i, (fr + gs) i ∈ S := fun i ↦ by
      by_cases hi1 : i = evenIdx r
      · subst hi1; simp [fr, gs, S, heo]
      · by_cases hi2 : i = oddIdx s
        · subst hi2; simp [fr, gs, S, heo.symm]
        · simp [fr, gs, S, hi1, hi2]
    have hmem_e : ∀ i, fr i ∈ S := fun i ↦ by by_cases hi : i = evenIdx r <;> simp [fr, S, hi]
    have hmem_o : ∀ i, gs i ∈ S := fun i ↦ by by_cases hi : i = oddIdx s <;> simp [gs, S, hi]
    rw [Matrix.submatrix_apply, quadDiffBilin, Matrix.of_apply, Matrix.one_apply,
      ← agreesOn_iff.mp hPQ _ hmem_add, ← agreesOn_iff.mp hPQ _ hmem_e,
      ← agreesOn_iff.mp hPQ _ hmem_o, ← agreesOn_iff.mp hPQ _ (fun _ ↦ by simp [S])]
    simp only [pairSum, map_sum, map_mul, MvPolynomial.eval_X, Pi.add_apply, Pi.zero_apply]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hsum : ∀ t : Fin m,
        (fr ⟨2 * t.1, by omega⟩ + gs ⟨2 * t.1, by omega⟩) *
            (fr ⟨2 * t.1 + 1, by omega⟩ + gs ⟨2 * t.1 + 1, by omega⟩) -
          fr ⟨2 * t.1, by omega⟩ * fr ⟨2 * t.1 + 1, by omega⟩ -
          gs ⟨2 * t.1, by omega⟩ * gs ⟨2 * t.1 + 1, by omega⟩ + (0 : ZMod 3) * 0 =
        if t = r ∧ t = s then (1 : ZMod 3) else 0 := fun t ↦ by
      have he1 : oddIdx s ≠ ⟨2 * t.1, by omega⟩ := by simp [oddIdx, Fin.ext_iff]; omega
      have he2 : evenIdx r ≠ ⟨2 * t.1 + 1, by omega⟩ := by simp [evenIdx, Fin.ext_iff]; omega
      have hr : (⟨2 * t.1, by omega⟩ : Fin (2 * m)) = evenIdx r ↔ t = r := by
        simp [evenIdx, Fin.ext_iff]
      have hs : (⟨2 * t.1 + 1, by omega⟩ : Fin (2 * m)) = oddIdx s ↔ t = s := by
        simp [oddIdx, Fin.ext_iff]
      simp only [fr, gs, Pi.single_eq_of_ne' he1, Pi.single_eq_of_ne' he2, Pi.single_apply, hr, hs]
      by_cases htr : t = r <;> by_cases hts : t = s <;> simp [htr, hts]
    rw [Finset.sum_congr rfl fun t _ ↦ hsum t]
    by_cases hrs : r = s
    · subst hrs; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrs]
      exact Finset.sum_eq_zero fun t _ ↦
        ite_eq_right_iff.mpr fun ⟨ht1, ht2⟩ ↦ absurd (ht1.symm.trans ht2) hrs
  have hrank_one : (1 : Matrix (Fin m) (Fin m) (ZMod 3)).rank = m := by
    rw [Matrix.rank_one, Fintype.card_fin]
  have hsub_le := hsub ▸ Matrix.rank_submatrix_le (quadDiffBilin Q) evenIdx oddIdx
  have hbil_le := rank_quadDiffBilin_le_two_mul (hasPolyRankDegLe_polyRankDeg hQdeg)
  dsimp only [S] at hQrk; omega

private lemma pairSum_bias_pos (m : ℕ) :
    0 < ‖biasSet (1 : ZMod 3) ({0, 1} : Finset (ZMod 3))
      (fun x ↦ MvPolynomial.eval x (pairSum m))‖ := by
  let S : Finset (ZMod 3) := {0, 1}; have hS : S.Nonempty := by simp [S]
  rw [biasSet_eq_biasPMF_uniform 1 hS, biasPMF_def]; set D := pmfUniformFinset S hS
  let eIdx : Fin m × Fin 2 ≃ Fin (2 * m) :=
    ⟨fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩,
     fun k ↦ (⟨k.1 / 2, Nat.div_lt_of_lt_mul k.2⟩, ⟨k.1 % 2, Nat.mod_lt _ (by omega)⟩),
     fun ⟨r, j⟩ ↦ Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)),
     fun k ↦ Fin.ext (Nat.div_add_mod k.1 2)⟩
  let e : (Fin m → Fin 2 → ZMod 3) ≃ (Fin (2 * m) → ZMod 3) :=
    ⟨fun y k ↦ y (eIdx.symm k).1 (eIdx.symm k).2, fun x r j ↦ x (eIdx (r, j)),
     fun y ↦ funext fun r ↦ funext fun j ↦ by dsimp only; rw [eIdx.symm_apply_apply],
     fun x ↦ funext fun k ↦ by dsimp only; rw [eIdx.apply_symm_apply]⟩
  have he : ∀ (y : Fin m → Fin 2 → ZMod 3) (r : Fin m) (j : Fin 2),
      e y (eIdx (r, j)) = y r j := fun y r j ↦ by
    change y (eIdx.symm (eIdx (r, j))).1 (eIdx.symm (eIdx (r, j))).2 = y r j
    rw [eIdx.symm_apply_apply]
  have hterm : ∀ y : Fin m → Fin 2 → ZMod 3,
      (∏ i : Fin (2 * m), ((D (e y i)).toReal : ℂ)) *
          charOf 3 1 (MvPolynomial.eval (e y) (pairSum m)) =
        ∏ r : Fin m, ((D (y r 0)).toReal : ℂ) * ((D (y r 1)).toReal : ℂ) *
          charOf 3 1 (y r 0 * y r 1) := fun y ↦ by
    have hprod : (∏ i : Fin (2 * m), ((D (e y i)).toReal : ℂ)) =
        ∏ r : Fin m, ((D (y r 0)).toReal : ℂ) * ((D (y r 1)).toReal : ℂ) := by
      rw [← eIdx.prod_comp, Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun r _ ↦ by rw [Fin.prod_univ_two, he, he]
    have heval : MvPolynomial.eval (e y) (pairSum m) = ∑ r : Fin m, y r 0 * y r 1 := by
      simp only [pairSum, map_sum, map_mul, MvPolynomial.eval_X]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show (⟨2 * r.1, by omega⟩ : Fin (2 * m)) = eIdx (r, 0) from Fin.ext rfl,
        show (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * m)) = eIdx (r, 1) from Fin.ext rfl, he, he]
    rw [hprod, heval, charOf_sum, ← Finset.prod_mul_distrib]
  rw [← e.sum_comp]; simp_rw [hterm]
  rw [← Fintype.prod_sum fun (_ : Fin m) (u : Fin 2 → ZMod 3) ↦
    ((D (u 0)).toReal : ℂ) * ((D (u 1)).toReal : ℂ) * charOf 3 1 (u 0 * u 1)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_pow]
  let e2 : ZMod 3 × ZMod 3 ≃ (Fin 2 → ZMod 3) :=
    ⟨fun p ↦ ![p.1, p.2], fun u ↦ (u 0, u 1), fun ⟨_, _⟩ ↦ rfl,
     fun u ↦ funext fun i ↦ by fin_cases i <;> rfl⟩
  have hsplit : ∑ u : Fin 2 → ZMod 3,
      ((D (u 0)).toReal : ℂ) * ((D (u 1)).toReal : ℂ) * charOf 3 1 (u 0 * u 1) =
      ((3 : ℂ) + charOf 3 1 1) / 4 := by
    have hc : S.card = 2 := by decide
    have h0 : (D 0).toReal = 2⁻¹ := by
      rw [show D = pmfUniformFinset S hS from rfl,
        pmfUniformFinset_toReal_of_mem hS (by decide), hc]; norm_num
    have h1 : (D 1).toReal = 2⁻¹ := by
      rw [show D = pmfUniformFinset S hS from rfl,
        pmfUniformFinset_toReal_of_mem hS (by decide), hc]; norm_num
    have h2 : (D 2).toReal = 0 := pmfUniformFinset_toReal_of_notMem hS (by decide)
    rw [← e2.sum_comp, Fintype.sum_prod_type]
    have hfin : ∀ g : ZMod 3 → ℂ, ∑ a : ZMod 3, g a = g 0 + g 1 + g 2 := fun g ↦ by
      rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]
    simp_rw [hfin]; simp [e2, h0, h1, h2]; ring
  rw [hsplit, norm_div, Complex.norm_ofNat]
  have h := norm_sub_le ((3 : ℂ) + charOf 3 1 1) (charOf 3 1 1)
  rw [add_sub_cancel_right, Complex.norm_ofNat, norm_charOf] at h; exact pow_pos (by linarith) m

private lemma totalDegree_aff_le {n : ℕ} (c : ZMod 3) (a : Fin n → ZMod 3) :
    (MvPolynomial.C c + ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X i).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (MvPolynomial.totalDegree_finsetSum_le
    fun i _ ↦ by
      rw [MvPolynomial.C_mul_X_eq_monomial]
      exact (MvPolynomial.totalDegree_monomial_le _ _).trans_eq (Finsupp.sum_single_index rfl)))

/-- Counterexample to Definition `\label{rank of a polynomial}` and Theorem `\label{Main theorem}`
for `polyRankOnRaw` at $p = 3$, $S = \{0, 1\}$, $n = 6$, and $P = X_0 X_1 + X_2 X_3 + X_4 X_5$. -/
theorem errata_polyRankOnRaw_lt_polyRankDegOn_six :
    let S : Finset (ZMod 3) := {0, 1}
    let P : MvPolynomial (Fin 6) (ZMod 3) :=
      MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2 * MvPolynomial.X 3 +
        MvPolynomial.X 4 * MvPolynomial.X 5
    S.Nonempty ∧ 2 ≤ S.card ∧ S ≠ Finset.univ ∧ P.totalDegree = 2 ∧
      0 < ‖biasSet (1 : ZMod 3) S (fun x ↦ MvPolynomial.eval x P)‖ ∧
      polyRankOnRaw S P = 1 ∧ polyRankDegOn 2 S P = 2 ∧
      ¬ (polyRankDegOn 2 S P ≤ polyRankOnRaw S P) := by
  intro S P
  have hP_eq : P = pairSum 3 := by simp only [P, pairSum, Fin.sum_univ_three]; rfl
  have hraw : polyRankOnRaw S P = 1 := hP_eq ▸ pairSum_polyRankOnRaw_eq_one (by norm_num)
  have hrk_ge : 2 ≤ polyRankDegOn 2 S P := by
    have h := hP_eq ▸ two_mul_polyRankDegOn_pairSum_ge 3; dsimp only [S, P] at *; omega
  have hrk_le : polyRankDegOn 2 S P ≤ 2 := by
    let Q₁ : MvPolynomial (Fin 6) (ZMod 3) :=
      MvPolynomial.C 2 + ∑ i : Fin 6, MvPolynomial.C (![0, 0, 1, 1, 1, 1] i) * MvPolynomial.X i
    let Q₂ : MvPolynomial (Fin 6) (ZMod 3) :=
      MvPolynomial.C 1 + ∑ i : Fin 6, MvPolynomial.C (![1, 1, 1, 1, 2, 2] i) * MvPolynomial.X i
    let R₂ : MvPolynomial (Fin 6) (ZMod 3) :=
      MvPolynomial.C 2 + ∑ i : Fin 6, MvPolynomial.C (![2, 2, 1, 1, 2, 2] i) * MvPolynomial.X i
    let Q := Q₁ * Q₁ + Q₂ * R₂
    have hQ₁_deg : Q₁.totalDegree ≤ 1 := totalDegree_aff_le _ _
    have hQ₂_deg : Q₂.totalDegree ≤ 1 := totalDegree_aff_le _ _
    have hR₂_deg : R₂.totalDegree ≤ 1 := totalDegree_aff_le _ _
    have hQdeg : Q.totalDegree ≤ 2 := (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_mul _ _).trans (by omega))
      ((MvPolynomial.totalDegree_mul _ _).trans (by omega)))
    have hQag : AgreesOn S P Q := agreesOn_iff.mpr fun x hx ↦ by
      have hsq : ∀ i : Fin 6, x i ^ 2 = x i := fun i ↦ by
        have hi := hx i; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with h | h <;> rw [h] <;> decide
      have hpair : ∀ u v : ZMod 3, u ^ 2 = u → v ^ 2 = v → u * v = -(u + v) ^ 2 + (u + v) :=
        fun u v hu hv ↦ by
          have h3 : (3 : ZMod 3) = 0 := rfl
          calc u * v = -(u + v) ^ 2 + (u + v) + (u ^ 2 - u) + (v ^ 2 - v) + 3 * (u * v) := by
                ring
            _ = -(u + v) ^ 2 + (u + v) := by rw [hu, hv, sub_self, h3]; ring
      set a := x 0 + x 1; set b := x 2 + x 3; set c := x 4 + x 5
      have h3 : (3 : ZMod 3) = 0 := rfl
      have hQeval : MvPolynomial.eval x Q = (2 + (b + c)) * (2 + (b + c)) +
          (1 + (a + b + 2 * c)) * (2 + (2 * a + b + 2 * c)) := by
        simp only [Q, Q₁, Q₂, R₂, Fin.sum_univ_six, map_add, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, a, b, c]
        ring
      have hPeval : MvPolynomial.eval x P = -(a ^ 2) + a + (-(b ^ 2) + b) + (-(c ^ 2) + c) := by
        simp only [P, map_add, map_mul, MvPolynomial.eval_X]
        rw [hpair _ _ (hsq 0) (hsq 1), hpair _ _ (hsq 2) (hsq 3), hpair _ _ (hsq 4) (hsq 5)]
      rw [hPeval, hQeval]
      calc -(a ^ 2) + a + (-(b ^ 2) + b) + (-(c ^ 2) + c)
          = (-(a ^ 2) + a + (-(b ^ 2) + b) + (-(c ^ 2) + c)) + 3 * (2 + a + 2 * b + 3 * c +
              a ^ 2 + b ^ 2 + 2 * c ^ 2 + a * b + 2 * a * c + 2 * b * c) := by rw [h3]; ring
        _ = (2 + (b + c)) * (2 + (b + c)) +
              (1 + (a + b + 2 * c)) * (2 + (2 * a + b + 2 * c)) := by ring
    have hQrk : polyRankDeg 2 Q ≤ 2 := by
      rw [polyRankDeg_le_iff hQdeg, hasPolyRankDegLe_iff_of_two_le le_rfl]
      refine ⟨![Q₁, Q₂], ![Q₁, R₂], ?_, ?_, ?_, by simp [Q, Fin.sum_univ_two]⟩
      · intro i; fin_cases i <;> exact Nat.lt_succ_of_le (by assumption)
      · intro i; fin_cases i <;> exact Nat.lt_succ_of_le (by assumption)
      · intro i; fin_cases i <;> simp <;> omega
    exact (polyRankDegOn_le_of_agreesOn hQdeg hQag).trans hQrk
  exact ⟨by simp [S], by decide, by decide, hP_eq ▸ pairSum_totalDegree_eq (by norm_num),
    hP_eq ▸ pairSum_bias_pos 3, hraw, le_antisymm hrk_le hrk_ge, fun _ ↦ by omega⟩

/-- Counterexample to Definition `\label{rank of a polynomial}` and Theorem `\label{Main theorem}`
for `polyRankOnRaw` at $p = 3$, $S = \{0, 1\}$, $n = 10$ ($5$ pairs), refuting even $+1$ slack. -/
theorem errata_polyRankOnRaw_lt_polyRankDegOn_ten :
    let S : Finset (ZMod 3) := {0, 1}
    let P : MvPolynomial (Fin 10) (ZMod 3) :=
      ∑ r : Fin 5, MvPolynomial.X ⟨2 * r.1, by omega⟩ * MvPolynomial.X ⟨2 * r.1 + 1, by omega⟩
    S.Nonempty ∧ 2 ≤ S.card ∧ S ≠ Finset.univ ∧ P.totalDegree = 2 ∧
      0 < ‖biasSet (1 : ZMod 3) S (fun x ↦ MvPolynomial.eval x P)‖ ∧
      polyRankOnRaw S P = 1 ∧ 3 ≤ polyRankDegOn 2 S P ∧
      ¬ (polyRankDegOn 2 S P ≤ polyRankOnRaw S P) ∧
      ¬ (polyRankDegOn 2 S P ≤ polyRankOnRaw S P + 1) := by
  intro S P
  have hP_eq : P = pairSum 5 := rfl
  have hraw : polyRankOnRaw S P = 1 := hP_eq ▸ pairSum_polyRankOnRaw_eq_one (by norm_num)
  have hrk : 3 ≤ polyRankDegOn 2 S P := by
    have h := hP_eq ▸ two_mul_polyRankDegOn_pairSum_ge 5; dsimp only [S, P] at *; omega
  refine ⟨by simp [S], by decide, by decide, hP_eq ▸ pairSum_totalDegree_eq (by norm_num),
    hP_eq ▸ pairSum_bias_pos 5, hraw, hrk, fun _ ↦ by omega, fun _ ↦ by omega⟩

/-! ### Erratum 1b: Constant-polynomial discrepancy (`polyRankOn` vs `polyRankDegOn`) -/

/-- Counterexample to Theorem `\label{Main theorem}` (`rk_{d, S} P ≤ rk_S P`): for every prime
$p \ge 3$, $S = \{0, 1\} \subseteq \mathbb{Z}/p\mathbb{Z}$, and $P = X_0^2 - X_0 + 1$,
`polyRankOn S P = 0` while `polyRankDegOn 2 S P = 1`. -/
theorem errata_const_polyRankOn_lt_polyRankDegOn {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    let S : Finset (ZMod p) := {0, 1}
    let P : MvPolynomial (Fin 1) (ZMod p) := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0 + 1
    2 < p ∧ S.Nonempty ∧ 2 ≤ S.card ∧ S ≠ Finset.univ ∧ P.totalDegree = 2 ∧
      ‖biasSet (1 : ZMod p) S (fun x ↦ MvPolynomial.eval x P)‖ = 1 ∧
      polyRankOn S P = 0 ∧ polyRankOnRaw S P = 0 ∧ polyRankDegOn 2 S P = 1 ∧
      ¬ (polyRankDegOn 2 S P ≤ polyRankOn S P) := by
  intro S P
  have _ : Fact (1 < p) := ⟨by omega⟩
  have hcard : S.card = 2 := Finset.card_pair zero_ne_one
  have hS_ne : S ≠ Finset.univ := fun heq ↦ by
    have hc := congrArg Finset.card heq; rw [hcard, Finset.card_univ, ZMod.card] at hc; omega
  have hdeg : P.totalDegree = 2 := by
    have hle : P.totalDegree ≤ 2 := (MvPolynomial.totalDegree_add _ _).trans (max_le
      (by rw [sub_eq_add_neg]; refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
          rw [MvPolynomial.X_pow_eq_monomial]
          exact (MvPolynomial.totalDegree_monomial_le _ _).trans_eq (Finsupp.sum_single_index rfl))
      (by rw [show (1 : MvPolynomial (Fin 1) (ZMod p)) = MvPolynomial.C 1 from rfl,
          MvPolynomial.totalDegree_C]; omega))
    let m2 : Fin 1 →₀ ℕ := Finsupp.single 0 2
    have hsum2 : (∑ i ∈ m2.support, m2 i) = 2 := by
      change (m2.sum fun _ e ↦ e) = 2; simp [m2, Finsupp.sum_single_index]
    have hx2 : ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod p)) ^ 2).coeff m2 = 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]; simp [m2]
    have hcoeff : P.coeff m2 = 1 := by
      dsimp only [P]; rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
        Finsupp.add_apply, Finsupp.sub_apply, hx2,
        MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by rw [hsum2]; simp),
        MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by rw [hsum2]; simp), sub_zero, add_zero]
    exact le_antisymm hle ((MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr
      (by rw [hcoeff]; exact one_ne_zero))).trans_eq' hsum2)
  have hag : AgreesOn S P (MvPolynomial.C 1) := agreesOn_iff.mpr fun x hx ↦ by
    have h0 := hx 0; simp only [S, Finset.mem_insert, Finset.mem_singleton] at h0
    rcases h0 with h | h <;> simp [P, h]
  have hbias : ‖biasSet (1 : ZMod p) S (fun x ↦ MvPolynomial.eval x P)‖ = 1 := by
    rw [biasSet_congr (1 : ZMod p) S (g := fun _ ↦ (1 : ZMod p))
      (fun x hx ↦ by simpa using agreesOn_iff.mp hag x hx), biasSet_def]
    have hpi : (Fintype.piFinset (fun _ : Fin 1 ↦ S)).card = 2 := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
        hcard]
    rw [Finset.sum_const, hpi, nsmul_eq_mul, hcard, pow_one, ← mul_assoc,
      show ((2 : ℕ) : ℂ)⁻¹ * ((2 : ℕ) : ℂ) = 1 by norm_num, one_mul, norm_charOf]
  have hon : polyRankOn S P = 0 := by
    have hC1 : polyRank (MvPolynomial.C (1 : ZMod p) : MvPolynomial (Fin 1) (ZMod p)) = 0 := by
      rw [polyRank_def, MvPolynomial.totalDegree_C, polyRankDeg_zero_deg]
    exact Nat.eq_zero_of_le_zero (hC1 ▸ polyRankOn_le_of_agreesOn
      (by rw [MvPolynomial.totalDegree_C, hdeg]; omega) hag)
  have hraw : polyRankOnRaw S P = 0 :=
    Nat.eq_zero_of_le_zero (hon ▸ polyRankOnRaw_le_polyRankOn S P)
  have hrk_le : polyRankDegOn 2 S P ≤ 1 := (polyRankDegOn_le_of_agreesOn (by simp) hag).trans
    (polyRankDeg_of_totalDegree_lt le_rfl (by simp))
  have hrk_ge : 1 ≤ polyRankDegOn 2 S P := by
    by_contra hlt; have hzero : polyRankDegOn 2 S P = 0 := by omega
    obtain ⟨Q, hQdeg, hPQ, hQrk⟩ := exists_polyRankDegOn S (by omega : P.totalDegree ≤ 2)
    have hle0 := (hzero ▸ hQrk) ▸ hasPolyRankDegLe_polyRankDeg hQdeg
    rw [hasPolyRankDegLe_iff_of_two_le le_rfl] at hle0
    rcases hle0 with ⟨_, _, _, _, _, hQ0⟩
    have hev := agreesOn_iff.mp hPQ (fun _ ↦ 0) (fun _ ↦ by simp [S])
    rw [show Q = 0 by simpa using hQ0, map_zero] at hev
    exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa [P] using hev.symm)
  exact ⟨by omega, by simp [S], by omega, hS_ne, hdeg, hbias, hon, hraw,
    le_antisymm hrk_le hrk_ge, fun _ ↦ by omega⟩

/-! ### Erratum 2: Missing square root in root-of-unity and linear-form bounds -/

private lemma expect_charOf_pair_norm_eq {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    let S : Finset (ZMod p) := {0, 1}
    let D : PMF (ZMod p) := pmfUniformFinset S (by simp [S])
    (∀ x : ZMod p, (D x).toReal ≤ 1 - (1 / 2 : ℝ)) ∧
      ‖∑ x : ZMod p, ((D x).toReal : ℂ) * charOf p 1 x‖ = Real.cos (Real.pi / p) := by
  intro S D; have _ : Fact (1 < p) := ⟨by omega⟩
  have hS : S.Nonempty := by simp [S]
  have hcard : S.card = 2 := Finset.card_pair zero_ne_one
  have hD : ∀ x : ZMod p, (D x).toReal ≤ 1 - (1 / 2 : ℝ) := fun x ↦ by
    by_cases hx : x ∈ S
    · rw [pmfUniformFinset_toReal_of_mem hS hx, hcard]; norm_num
    · rw [pmfUniformFinset_toReal_of_notMem hS hx]; norm_num
  have hsum : ∑ x : ZMod p, ((D x).toReal : ℂ) * charOf p 1 x =
      (1 / 2 : ℂ) * (1 + Complex.exp (((2 * Real.pi / p : ℝ) : ℂ) * Complex.I)) := by
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx ↦ by
        rw [pmfUniformFinset_toReal_of_notMem hS hx, Complex.ofReal_zero, zero_mul]),
      Finset.sum_pair zero_ne_one, pmfUniformFinset_toReal_of_mem hS (by simp [S]),
      pmfUniformFinset_toReal_of_mem hS (by simp [S]), hcard]
    have hc1 : charOf p 1 1 = Complex.exp (((2 * Real.pi / p : ℝ) : ℂ) * Complex.I) := by
      rw [charOf_apply, mul_one, ← Int.cast_one (R := ZMod p), ZMod.stdAddChar_coe]
      push_cast; ring_nf
    rw [AddChar.map_zero_eq_one, hc1]; push_cast; ring
  have hnorm_sq : ‖∑ x : ZMod p, ((D x).toReal : ℂ) * charOf p 1 x‖ ^ 2 =
      Real.cos (Real.pi / p) ^ 2 := by
    rw [hsum, ← Complex.normSq_eq_norm_sq, Complex.normSq_mul]
    have hhalf : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.normSq_ofReal]; norm_num
    set θ : ℝ := Real.pi / p
    have hexp : Complex.normSq (1 + Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)) =
        2 + 2 * Real.cos (2 * θ) := by
      rw [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_add]
      have hsc := Real.cos_sq_add_sin_sq (2 * θ); nlinarith
    rw [hhalf, show (2 * Real.pi / (p : ℝ)) = 2 * θ by simp only [θ]; ring, hexp,
      Real.cos_two_mul θ]; ring
  have hp_pos : (0 : ℝ) < p := by positivity
  have hle : Real.pi / p ≤ Real.pi / 3 :=
    (div_le_div_iff_of_pos_left Real.pi_pos hp_pos (by norm_num)).mpr (by exact_mod_cast hp)
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi / p) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hp_pos], by linarith [Real.pi_pos]⟩
  exact ⟨hD, by nlinarith [norm_nonneg (∑ x : ZMod p, ((D x).toReal : ℂ) * charOf p 1 x)]⟩

/-- Counterexample to Lemma `\label{average of roots of unity}` for every prime $p \ge 3$,
$c = 1/2$, and $D = \mathrm{Unif}(\{0, 1\})$. -/
theorem errata_average_roots_of_unity_counterexample {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    let c : ℝ := 1 / 2
    let D : PMF (ZMod p) := pmfUniformFinset ({0, 1} : Finset (ZMod p)) (by simp)
    0 < c ∧ c ≤ 1 / 2 ∧ (∀ x : ZMod p, (D x).toReal ≤ 1 - c) ∧
      ‖∑ x : ZMod p, ((D x).toReal : ℂ) * charOf p 1 x‖ = Real.cos (Real.pi / p) ∧
      1 - c * Real.pi ^ 2 / (p : ℝ) ^ 2 < ‖∑ x : ZMod p, ((D x).toReal : ℂ) * charOf p 1 x‖ := by
  intro c D
  obtain ⟨hD, hnorm⟩ := expect_charOf_pair_norm_eq hp
  have hlt : 1 - c * Real.pi ^ 2 / (p : ℝ) ^ 2 < Real.cos (Real.pi / p) :=
    (show 1 - c * Real.pi ^ 2 / (p : ℝ) ^ 2 = 1 - (Real.pi / p) ^ 2 / 2 by
      simp only [c]; ring).trans_lt (Real.one_sub_sq_div_two_lt_cos (by positivity))
  exact ⟨by norm_num, le_rfl, hD, hnorm, hnorm ▸ hlt⟩

/-- Counterexample to Proposition `\label{Equidistribution of high support linear forms}` for
every prime $p \ge 3$, $c = 1/2$, $D = \mathrm{Unif}(\{0, 1\})$, and $l(x) = x_0$. -/
theorem errata_linearForm_equidistribution_counterexample {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    let c : ℝ := 1 / 2
    let D : PMF (ZMod p) := pmfUniformFinset ({0, 1} : Finset (ZMod p)) (by simp)
    let l : (Fin 1 → ZMod p) →ₗ[ZMod p] ZMod p := LinearMap.proj 0
    let t : ZMod p := 1
    0 < c ∧ c ≤ 1 / 2 ∧ (∀ x : ZMod p, (D x).toReal ≤ 1 - c) ∧ t ≠ 0 ∧
      linearFormRank l = 1 ∧ polyRankDeg 1 (linearFormToMvPolynomial l) = 1 ∧
      ‖biasPMF t D l‖ = Real.cos (Real.pi / p) ∧
      (1 - c * Real.pi ^ 2 / (p : ℝ) ^ 2) ^ linearFormRank l < ‖biasPMF t D l‖ := by
  intro c D l t; have _ : Fact (1 < p) := ⟨by omega⟩
  have hrk : linearFormRank l = 1 := by
    rw [linearFormRank_def, show Finset.univ.filter (fun i : Fin 1 ↦ l (Pi.single i 1) ≠ 0) =
      {0} by ext i; fin_cases i; simp [l], Finset.card_singleton]
  have hbias : biasPMF t D l = ∑ x : ZMod p, ((D x).toReal : ℂ) * charOf p 1 x := by
    have hl : (l : (Fin 1 → ZMod p) → ZMod p) = fun x ↦ ∑ i : Fin 1, x i := by ext x; simp [l]
    rw [show t = 1 from rfl, hl, biasPMF_sum 1 D (fun (_ : Fin 1) (u : ZMod p) ↦ u),
      Fin.prod_univ_one]
  obtain ⟨hc0, hc1, hD, hnorm, hlt⟩ := errata_average_roots_of_unity_counterexample (p := p) hp
  rw [hbias]
  exact ⟨hc0, hc1, hD, one_ne_zero, hrk, (linearFormRank_eq_polyRankDeg_one l).symm.trans hrk,
    hnorm, by rw [hrk, pow_one]; exact hlt⟩

/-- Counterexample to Proposition `\label{Equidistribution of multi-alphabet linear forms}` for
every prime $p \ge 3$, $C_0 = 2$, $\Sigma = \{0, 1\}$, $\pi_1 = \mathrm{id}$, and $l_1(x) = x_0$. -/
theorem errata_multiAlphabet_linearForm_counterexample {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    let C₀ : ℕ := 2
    let Sig : Finset (ZMod p) := {0, 1}
    let π₁ : ↥Sig → ZMod p := Subtype.val
    let l₁ : (Fin 1 → ZMod p) →ₗ[ZMod p] ZMod p := LinearMap.proj 0
    let a₁ : ZMod p := 1
    let t : ZMod p := 1
    1 ≤ C₀ ∧ Sig.Nonempty ∧ Sig.card ≤ C₀ ∧ (∀ b : ZMod p, ∃ u : ↥Sig, π₁ u ≠ b) ∧
      a₁ ≠ 0 ∧ t ≠ 0 ∧ linearFormRank l₁ = 1 ∧
      ‖biasUniform t (fun x : Fin 1 → ↥Sig ↦ a₁ * l₁ (fun j ↦ π₁ (x j)))‖ =
        Real.cos (Real.pi / p) ∧
      (1 - Real.pi ^ 2 / ((C₀ : ℝ) * (p : ℝ) ^ 2)) ^ linearFormRank l₁ <
        ‖biasUniform t (fun x : Fin 1 → ↥Sig ↦ a₁ * l₁ (fun j ↦ π₁ (x j)))‖ := by
  intro C₀ Sig π₁ l₁ a₁ t; have _ : Fact (1 < p) := ⟨by omega⟩
  have hcard : Sig.card = 2 := Finset.card_pair zero_ne_one
  have hnonconst : ∀ b : ZMod p, ∃ u : ↥Sig, π₁ u ≠ b := fun b ↦ by
    by_cases hb : b = 0
    · exact ⟨⟨1, by simp [Sig]⟩, fun h ↦ zero_ne_one (hb ▸ h.symm)⟩
    · exact ⟨⟨0, by simp [Sig]⟩, fun h ↦ hb h.symm⟩
  have hrk : linearFormRank l₁ = 1 := by
    rw [linearFormRank_def, show Finset.univ.filter (fun i : Fin 1 ↦ l₁ (Pi.single i 1) ≠ 0) =
      {0} by ext i; fin_cases i; simp [l₁], Finset.card_singleton]
  have hS : Sig.Nonempty := by simp [Sig]
  let D := pmfUniformFinset Sig hS
  have hbias_eq : biasUniform t (fun x : Fin 1 → ↥Sig ↦ a₁ * l₁ (fun j ↦ π₁ (x j))) =
      ∑ x : ZMod p, ((D x).toReal : ℂ) * charOf p 1 x := by
    rw [biasUniform_def, Fintype.card_fun, Fintype.card_fin, pow_one, Fintype.card_coe, hcard,
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) ↥Sig) _ (fun u ↦ charOf p 1 u.1)
        (fun x ↦ by simp [t, a₁, l₁, π₁]), Finset.sum_coe_sort Sig, Finset.sum_pair zero_ne_one,
      ← Finset.sum_subset (Finset.subset_univ Sig) (fun x _ hx ↦ by
        rw [pmfUniformFinset_toReal_of_notMem hS hx, Complex.ofReal_zero, zero_mul]),
      Finset.sum_pair zero_ne_one, pmfUniformFinset_toReal_of_mem hS (by simp [Sig]),
      pmfUniformFinset_toReal_of_mem hS (by simp [Sig]), hcard]; push_cast; ring
  obtain ⟨_, _, _, hnorm, hlt⟩ := errata_average_roots_of_unity_counterexample (p := p) hp
  rw [hbias_eq]
  refine ⟨by norm_num, hS, by omega, hnonconst, one_ne_zero, one_ne_zero, hrk, hnorm, ?_⟩
  rw [hrk, pow_one, show 1 - Real.pi ^ 2 / ((C₀ : ℝ) * (p : ℝ) ^ 2) =
    1 - (1 / 2 : ℝ) * Real.pi ^ 2 / (p : ℝ) ^ 2 by simp only [C₀]; ring]
  exact hlt

end Papers.arxiv_2209_04932
