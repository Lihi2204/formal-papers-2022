module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Lu, Xianchang Meng, "Asymptotic
   estimate on the distance energy of lattices", arXiv:2211.12682,
   https://arxiv.org/abs/2211.12682, DOI: https://doi.org/10.55016/ojs/cdm.v20i2.76744. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2211_12682/README.md.
-/

public import PaperLib.Geometry.Euclidean.DistanceSet.Energy
public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2211_12682.DirichletFactorization
public import Papers.arxiv_2211_12682.MeanValueAsymptotics
public import Papers.arxiv_2211_12682.PerronFormula

import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.DivisorSum
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Higher Distance Moments of Planar Square Grids

This module formalizes Sections 1–3 of Zhipeng Lu and Xianchang Meng, *Asymptotic estimate on
the distance energy of lattices* (`arXiv:2211.12682v1`), under standard Lean axioms, re-exporting
the Dirichlet-series factorization (`DirichletFactorization`), truncated Perron formula
(`PerronFormula`), and mean-value asymptotics (`MeanValueAsymptotics`) of $r(n)^k$, and proving the
Hölder distinct-distances reduction, the sharp order
$E_k([\sqrt{N}] \times [\sqrt{N}]) = \Theta_k\bigl(N^{k+1} (\log N)^{2^{k-1}-1}\bigr)$, and the
refutation of the planar higher-moment bound for all $k \ge 2$.

## Main declarations

* `Papers.arxiv_2211_12682.planarSquareGrid`: planar integer square grid $[\sqrt{N}]^2 \subset
  \mathbb{R}^2$.
* `Papers.arxiv_2211_12682.holder_distinctDistances_bound`,
  `Papers.arxiv_2211_12682.erdosPlanarConjecture_of_higherMomentBound`: Hölder distinct-distances
  bound and Erdős planar conjecture reduction.
* `Papers.arxiv_2211_12682.planarSquareGrid_distanceEnergy_sandwich`: two-sided sum-of-two-squares
  sandwich for $E_k([\sqrt{N}]^2)$.
* `Papers.arxiv_2211_12682.planarSquareGrid_distanceEnergy_isTheta`,
  `Papers.arxiv_2211_12682.planarSquareGrid_allPairsDistanceEnergy_isTheta`: exact asymptotic
  order $E_k([\sqrt{N}]^2) = \Theta_k\bigl(N^{k+1} (\log N)^{2^{k-1}-1}\bigr)$.
* `Papers.arxiv_2211_12682.not_erdosHigherMomentPlanarBound`: refutation of
  `EuclideanGeometry.ErdosHigherMomentPlanarBound k` for every integer $k \ge 2$.

## Source correspondence

* Section 2, Lemma 2.1 (`\label{lem-Holder}`, `main.tex:129-136`) and Eq. (2.1)
  (`\label{eq-conjecture}`, `main.tex:138-142`): `holder_distinctDistances_bound`,
  `holder_allPairs_distinctDistances_bound`, `erdosPlanarConjecture_of_higherMomentBound`,
  `not_erdosHigherMomentPlanarBound`.
* Section 3, Eq. (3.1) (`\label{eq-energy estimate}`, `main.tex:147-150`) and Theorem 3.4
  (`main.tex:190-194`): `planarSquareGrid`, `planarSquareGrid_distanceEnergy_sandwich`,
  `planarSquareGrid_distanceEnergy_isTheta`, `planarSquareGrid_allPairsDistanceEnergy_isTheta`.

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Finset
open scoped Topology Real

namespace Papers.arxiv_2211_12682

/-! ### Part 1: Planar Square Grids -/

/-- The integer square root `Nat.sqrt N` agrees with the real floor `⌊√N⌋₊`. -/
theorem nat_sqrt_eq_floor_real_sqrt (N : ℕ) : Nat.sqrt N = ⌊Real.sqrt (N : ℝ)⌋₊ := by
  refine le_antisymm (Nat.le_floor ?_) (Nat.le_sqrt.mpr ?_)
  · rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_pow, sq]
    exact_mod_cast Nat.sqrt_le N
  · have hsq : (⌊Real.sqrt (N : ℝ)⌋₊ : ℝ) ^ 2 ≤ (N : ℝ) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg _)) 2).trans_eq
        (Real.sq_sqrt (Nat.cast_nonneg _))
    rw [← sq]; exact_mod_cast hsq

/-- Embedding `(a, b) ↦ (a, b)` of `ℕ × ℕ` into the Euclidean plane `ℝ²`. -/
noncomputable def natPairToPlane : ℕ × ℕ ↪ EuclideanSpace ℝ (Fin 2) where
  toFun pq := !₂[(pq.1 : ℝ), (pq.2 : ℝ)]
  inj' := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)
      (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h)

@[simp]
private theorem natPairToPlane_apply (pq : ℕ × ℕ) :
    natPairToPlane pq = !₂[(pq.1 : ℝ), (pq.2 : ℝ)] := rfl

/-- The planar integer square grid $[\sqrt{N}] \times [\sqrt{N}] \subset \mathbb{R}^2$ of points
$(a, b)$ with integer coordinates $1 \le a, b \le \lfloor\sqrt{N}\rfloor$. -/
noncomputable def planarSquareGrid (N : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.Icc 1 (Nat.sqrt N) ×ˢ Finset.Icc 1 (Nat.sqrt N)).map natPairToPlane

/-- Defining equation of `planarSquareGrid`. -/
theorem planarSquareGrid_def (N : ℕ) :
    planarSquareGrid N =
      (Finset.Icc 1 (Nat.sqrt N) ×ˢ Finset.Icc 1 (Nat.sqrt N)).map natPairToPlane := by rfl

/-- `Finset.image` representation of `planarSquareGrid N`. -/
theorem planarSquareGrid_eq_image [DecidableEq (EuclideanSpace ℝ (Fin 2))] (N : ℕ) :
    planarSquareGrid N =
      (Finset.Icc 1 (Nat.sqrt N) ×ˢ Finset.Icc 1 (Nat.sqrt N)).image
        (fun pq : ℕ × ℕ ↦ !₂[(pq.1 : ℝ), (pq.2 : ℝ)]) := by ext x; simp [planarSquareGrid_def]

@[simp]
theorem card_planarSquareGrid (N : ℕ) : (planarSquareGrid N).card = Nat.sqrt N ^ 2 := by
  simp [planarSquareGrid_def, sq]

/-- The planar square grid `planarSquareGrid N` contains at most `N` points. -/
theorem card_planarSquareGrid_le (N : ℕ) : (planarSquareGrid N).card ≤ N := by
  rw [card_planarSquareGrid, sq]; exact Nat.sqrt_le N

/-- Coordinate membership characterization of `planarSquareGrid N`. -/
@[simp, grind =]
theorem mem_planarSquareGrid_iff {N : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarSquareGrid N ↔
      ∃ a ∈ Finset.Icc 1 ⌊Real.sqrt (N : ℝ)⌋₊,
        ∃ b ∈ Finset.Icc 1 ⌊Real.sqrt (N : ℝ)⌋₊, x = !₂[(a : ℝ), (b : ℝ)] := by
  rw [planarSquareGrid_def, nat_sqrt_eq_floor_real_sqrt]
  simp only [Finset.mem_map, Finset.mem_product, Prod.exists, natPairToPlane_apply]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h.symm⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h.symm⟩⟩


/-! ### Part 2: Hölder Distinct-Distances Bound and Erdős Higher-Moment Reduction -/

section HolderSection

variable {M : Type*}

/-- Hölder lower bound on the number of distinct pairwise distances of a finite point set $P$ in a
pseudometric space in terms of its $k$-th off-diagonal distance energy ($k \ge 2$). -/
theorem holder_distinctDistances_bound [PseudoMetricSpace M] {k : ℕ} (hk : 2 ≤ k) (P : Finset M) :
    (((P.card : ℝ) ^ 2 - (P.card : ℝ)) ^ ((k : ℝ) / ((k : ℝ) - 1))) /
        ((P.distanceEnergy k : ℝ) ^ (1 / ((k : ℝ) - 1))) ≤
      (P.distinctDistances.card : ℝ) :=
  Finset.holder_le_card_distinctDistances hk P

/-- All-pairs Hölder lower bound on the number of distinct pairwise distances ($k \ge 2$). -/
theorem holder_allPairs_distinctDistances_bound [MetricSpace M] {k : ℕ} (hk : 2 ≤ k)
    (P : Finset M) :
    (((P.card : ℝ) ^ 2 - (P.card : ℝ)) ^ ((k : ℝ) / ((k : ℝ) - 1))) /
        ((P.allPairsDistanceEnergy k : ℝ) ^ (1 / ((k : ℝ) - 1))) ≤
      (P.distinctDistances.card : ℝ) :=
  Finset.holder_allPairs_le_card_distinctDistances hk P

end HolderSection

/-- If the higher-moment planar distance-energy bound holds for some integer $k \ge 2$, then
Erdős's planar distinct-distances conjecture follows. -/
theorem erdosPlanarConjecture_of_higherMomentBound {k : ℕ} (hk : 2 ≤ k)
    (h : EuclideanGeometry.ErdosHigherMomentPlanarBound k) :
    EuclideanGeometry.ErdosPlanarDistinctDistancesConjecture :=
  EuclideanGeometry.erdosPlanarDistinctDistancesConjecture_of_higherMoment hk h


/-! ### Part 7: Planar Square Grid Distance Energy and Refutation of Erdős's Bound -/

/-- Two-sided sum-of-two-squares sandwich for the $k$-th off-diagonal distance energy of
`planarSquareGrid N` ($k \ge 1$):
for all $N$, $E_k([\sqrt{N}]^2) \le N^k \sum_{1 \le n \le 2N} r(n)^k$, and for $N \ge 64$,
$(N / 36)^k \sum_{1 \le n \le N / 2} r(n)^k \le E_k([\sqrt{N}]^2)$. -/
theorem planarSquareGrid_distanceEnergy_sandwich {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    ((planarSquareGrid N).distanceEnergy k : ℝ) ≤
      (N : ℝ) ^ k * ∑ n ∈ Finset.Icc 1 (2 * N), (twoSqReprCount n : ℝ) ^ k ∧
    (64 ≤ N →
      ((N : ℝ) / 36) ^ k * ∑ n ∈ Finset.Icc 1 (N / 2), (twoSqReprCount n : ℝ) ^ k ≤
        ((planarSquareGrid N).distanceEnergy k : ℝ)) := by
  classical
  set P := planarSquareGrid N
  set M := Nat.sqrt N
  have hM_sq : M ^ 2 ≤ N := by rw [sq]; exact Nat.sqrt_le N
  have hdist_grid : ∀ p q : ℕ × ℕ,
      dist (natPairToPlane p) (natPairToPlane q) =
        Real.sqrt ((((p.1 : ℤ) - (q.1 : ℤ)) ^ 2 + ((p.2 : ℤ) - (q.2 : ℤ)) ^ 2 : ℤ) : ℝ) := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [natPairToPlane_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.dist_eq, sq_abs]
    congr 1; push_cast; ring
  have hsqrt_inj : Set.InjOn (fun n : ℕ ↦ Real.sqrt (n : ℝ)) Set.univ := fun a _ b _ hab ↦ by
    have := congrArg (· ^ 2) hab
    dsimp at this
    rw [Real.sq_sqrt (Nat.cast_nonneg a), Real.sq_sqrt (Nat.cast_nonneg b)] at this
    exact_mod_cast this
  have hsub_dist : P.distinctDistances ⊆
      (Finset.Icc 1 (2 * N)).image (fun n : ℕ ↦ Real.sqrt (n : ℝ)) := by
    intro r hr
    obtain ⟨x, hx, y, hy, hxy, rfl⟩ := Finset.mem_distinctDistances_iff.mp hr
    dsimp only [P] at hx hy; rw [planarSquareGrid_def] at hx hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
    obtain ⟨hp1_lo, hp1_hi⟩ := Finset.mem_Icc.mp hp1
    obtain ⟨hp2_lo, hp2_hi⟩ := Finset.mem_Icc.mp hp2
    obtain ⟨hq1_lo, hq1_hi⟩ := Finset.mem_Icc.mp hq1
    obtain ⟨hq2_lo, hq2_hi⟩ := Finset.mem_Icc.mp hq2
    let nZ : ℤ := ((p.1 : ℤ) - (q.1 : ℤ)) ^ 2 + ((p.2 : ℤ) - (q.2 : ℤ)) ^ 2
    have hnZ_pos : 1 ≤ nZ := by
      by_contra hlt; have hz0 : nZ ≤ 0 := by omega
      have h1 : (p.1 : ℤ) - (q.1 : ℤ) = 0 :=
        by nlinarith [sq_nonneg ((p.1 : ℤ) - q.1), sq_nonneg ((p.2 : ℤ) - q.2)]
      have h2 : (p.2 : ℤ) - (q.2 : ℤ) = 0 :=
        by nlinarith [sq_nonneg ((p.1 : ℤ) - q.1), sq_nonneg ((p.2 : ℤ) - q.2)]
      exact hxy (congrArg natPairToPlane (Prod.ext (by omega) (by omega)))
    have hnZ_le : nZ ≤ 2 * (N : ℤ) := by
      have h1 : ((p.1 : ℤ) - (q.1 : ℤ)) ^ 2 ≤ (M : ℤ) ^ 2 := by nlinarith
      have h2 : ((p.2 : ℤ) - (q.2 : ℤ)) ^ 2 ≤ (M : ℤ) ^ 2 := by nlinarith
      have hMN : (M : ℤ) ^ 2 ≤ (N : ℤ) := by exact_mod_cast hM_sq
      dsimp [nZ]; linarith
    refine Finset.mem_image.mpr ⟨nZ.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [hdist_grid]; congr 1
    have hZ : (nZ.toNat : ℤ) = nZ := Int.toNat_of_nonneg (by omega)
    have hR := congrArg (Int.cast (R := ℝ)) hZ
    simpa only [Int.cast_natCast] using hR
  have hcount_ub : ∀ n : ℕ, 1 ≤ n →
      P.distPairCount (Real.sqrt (n : ℝ)) ≤ N * twoSqReprCount n := by
    intro n hn1
    rw [Finset.distPairCount_eq_card_filter_offDiag]
    have ha_pos : 0 < (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).a := by decide
    have hD_neg : (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).discrim < 0 := by
      norm_num [TauCeti.BinaryQuadraticForm.discrim_def, _root_.discrim]
    let shell := (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprShell n
    let φ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) × (ℤ × ℤ) := fun xy ↦
      (xy.1, (⌊xy.1 0 - xy.2 0⌋, ⌊xy.1 1 - xy.2 1⌋))
    have hfloor_pair : ∀ a b : ℕ, ⌊(a : ℝ) - (b : ℝ)⌋ = (a : ℤ) - (b : ℤ) := fun a b ↦ by
      rw [show (a : ℝ) - (b : ℝ) = (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) by push_cast; rfl,
        Int.floor_intCast]
    have hmaps : Set.MapsTo φ
        ((P.offDiag.filter fun pq ↦ dist pq.1 pq.2 = Real.sqrt (n : ℝ)) : Set _)
        ((P ×ˢ shell : Finset _) : Set _) := by
      intro xy hxy
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag] at hxy
      obtain ⟨⟨hxP, hyP, _⟩, hd⟩ := hxy
      dsimp only [P] at hxP hyP; rw [planarSquareGrid_def] at hxP hyP
      obtain ⟨p, hp, hxp⟩ := Finset.mem_map.mp hxP
      obtain ⟨q, _, hyq⟩ := Finset.mem_map.mp hyP
      change (xy.1, (⌊xy.1 0 - xy.2 0⌋, ⌊xy.1 1 - xy.2 1⌋)) ∈ ((P ×ˢ shell : Finset _) : Set _)
      rw [← hxp, ← hyq] at hd ⊢
      have hd_sq := congrArg (· ^ 2) (hdist_grid p q |>.symm.trans hd)
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg n)] at hd_sq
      have hdZ : ((p.1 : ℤ) - (q.1 : ℤ)) ^ 2 + ((p.2 : ℤ) - (q.2 : ℤ)) ^ 2 = (n : ℤ) := by
        exact_mod_cast hd_sq
      have hf0 : ⌊(natPairToPlane p) 0 - (natPairToPlane q) 0⌋ = (p.1 : ℤ) - (q.1 : ℤ) :=
        hfloor_pair p.1 q.1
      have hf1 : ⌊(natPairToPlane p) 1 - (natPairToPlane q) 1⌋ = (p.2 : ℤ) - (q.2 : ℤ) :=
        hfloor_pair p.2 q.2
      rw [Finset.mem_coe, Finset.mem_product]
      refine ⟨Finset.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
      dsimp only [shell]
      rw [hf0, hf1, TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef ha_pos hD_neg,
        TauCeti.BinaryQuadraticForm.eval_def]
      simpa using hdZ
    have hinj : Set.InjOn φ (P.offDiag.filter fun pq ↦ dist pq.1 pq.2 = Real.sqrt (n : ℝ)) := by
      intro xy₁ h₁ xy₂ h₂ heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag] at h₁ h₂
      have hx_eq : xy₁.1 = xy₂.1 := by simpa [φ] using congrArg Prod.fst heq
      obtain ⟨p₁, _, hxp₁⟩ := Finset.mem_map.mp h₁.1.1
      obtain ⟨q₁, _, hyq₁⟩ := Finset.mem_map.mp h₁.1.2.1
      obtain ⟨q₂, _, hyq₂⟩ := Finset.mem_map.mp h₂.1.2.1
      have hxp₂ : natPairToPlane p₁ = xy₂.1 := hxp₁.trans hx_eq
      have huv := congrArg Prod.snd heq
      dsimp [φ] at huv
      rw [← hxp₁, ← hyq₁, ← hxp₂, ← hyq₂] at huv
      have hf01 : ⌊(natPairToPlane p₁) 0 - (natPairToPlane q₁) 0⌋ = (p₁.1 : ℤ) - (q₁.1 : ℤ) :=
        hfloor_pair p₁.1 q₁.1
      have hf11 : ⌊(natPairToPlane p₁) 1 - (natPairToPlane q₁) 1⌋ = (p₁.2 : ℤ) - (q₁.2 : ℤ) :=
        hfloor_pair p₁.2 q₁.2
      have hf02 : ⌊(natPairToPlane p₁) 0 - (natPairToPlane q₂) 0⌋ = (p₁.1 : ℤ) - (q₂.1 : ℤ) :=
        hfloor_pair p₁.1 q₂.1
      have hf12 : ⌊(natPairToPlane p₁) 1 - (natPairToPlane q₂) 1⌋ = (p₁.2 : ℤ) - (q₂.2 : ℤ) :=
        hfloor_pair p₁.2 q₂.2
      rw [hf01, hf11, hf02, hf12] at huv
      have hq_eq : q₁ = q₂ := Prod.ext
        (by have := congrArg Prod.fst huv; omega)
        (by have := congrArg Prod.snd huv; omega)
      exact Prod.ext hx_eq (hyq₁.symm.trans ((congrArg natPairToPlane hq_eq).trans hyq₂))
    calc (P.offDiag.filter fun pq ↦ dist pq.1 pq.2 = Real.sqrt (n : ℝ)).card
        ≤ (P ×ˢ shell).card := Finset.card_le_card_of_injOn φ hmaps hinj
      _ = P.card * twoSqReprCount n := by
          rw [Finset.card_product, twoSqReprCount_def, TauCeti.BinaryQuadraticForm.reprCount_def]
      _ ≤ N * twoSqReprCount n := Nat.mul_le_mul_right _ (card_planarSquareGrid_le N)
  refine ⟨?_, fun hN64 ↦ ?_⟩
  · have hE_nat : P.distanceEnergy k ≤
        N ^ k * ∑ n ∈ Finset.Icc 1 (2 * N), twoSqReprCount n ^ k := by
      rw [Finset.distanceEnergy_def]
      calc ∑ r ∈ P.distinctDistances, P.distPairCount r ^ k
          ≤ ∑ r ∈ (Finset.Icc 1 (2 * N)).image (fun n : ℕ ↦ Real.sqrt (n : ℝ)),
              P.distPairCount r ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_dist fun _ _ _ ↦ Nat.zero_le _
        _ = ∑ n ∈ Finset.Icc 1 (2 * N), P.distPairCount (Real.sqrt (n : ℝ)) ^ k :=
            Finset.sum_image (hsqrt_inj.mono (Set.subset_univ _))
        _ ≤ ∑ n ∈ Finset.Icc 1 (2 * N), (N * twoSqReprCount n) ^ k :=
            Finset.sum_le_sum fun n hn ↦
              Nat.pow_le_pow_left (hcount_ub n (Finset.mem_Icc.mp hn).1) k
        _ = N ^ k * ∑ n ∈ Finset.Icc 1 (2 * N), twoSqReprCount n ^ k := by
            simp_rw [mul_pow, ← Finset.mul_sum]
    exact_mod_cast hE_nat
  · have hsqN_ge8 : (8 : ℝ) ≤ Real.sqrt (N : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 64 ≤ N))
    have hM_gt : Real.sqrt (N : ℝ) - 1 < (M : ℝ) := by
      rw [show M = ⌊Real.sqrt (N : ℝ)⌋₊ from nat_sqrt_eq_floor_real_sqrt N]
      linarith [Nat.lt_floor_add_one (Real.sqrt (N : ℝ))]
    have hcount_lb : ∀ n ∈ Finset.Icc 1 (N / 2),
        ((N : ℝ) / 36) * (twoSqReprCount n : ℝ) ≤
          (P.distPairCount (Real.sqrt (n : ℝ)) : ℝ) := by
      intro n hn
      obtain ⟨hn1, hn_hi⟩ := Finset.mem_Icc.mp hn
      rw [Finset.distPairCount_eq_card_filter_offDiag]
      have ha_pos : 0 < (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).a := by decide
      have hD_neg : (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).discrim < 0 := by
        norm_num [TauCeti.BinaryQuadraticForm.discrim_def, _root_.discrim]
      let shell := (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprShell n
      let box1 (u : ℤ) : Finset ℕ :=
        if 0 ≤ u then Finset.Icc (u.natAbs + 1) M else Finset.Icc 1 (M - u.natAbs)
      have hcard_box1 : ∀ {u : ℤ}, u ^ 2 ≤ (n : ℤ) →
          ((N : ℝ) ^ (1 / 2 : ℝ) / 6) ≤ ((box1 u).card : ℝ) ∧ u.natAbs < M := by
        intro u hu_sq
        have hn_le_half : (n : ℝ) ≤ (N : ℝ) / 2 := by
          have : 2 * n ≤ N := by omega
          have : (2 * n : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
          linarith
        have hu_abs_sq : (u.natAbs : ℝ) ^ 2 ≤ (N : ℝ) / 2 := by
          have h1 : ((u.natAbs : ℤ) ^ 2 : ℤ) = u ^ 2 := Int.natAbs_sq u
          have h2 : ((u ^ 2 : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hu_sq
          have h3 : ((u.natAbs : ℝ) ^ 2) = ((u ^ 2 : ℤ) : ℝ) := by
            rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq]
          linarith
        have hu_le : (u.natAbs : ℝ) ≤ (17 / 24 : ℝ) * Real.sqrt (N : ℝ) := by
          have hsq : (u.natAbs : ℝ) * (u.natAbs : ℝ) ≤
              ((17 / 24 : ℝ) * Real.sqrt (N : ℝ)) * ((17 / 24 : ℝ) * Real.sqrt (N : ℝ)) := by
            rw [← sq, ← sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; nlinarith
          exact nonneg_le_nonneg_of_sq_le_sq (by positivity) hsq
        have hdiff_ge : Real.sqrt (N : ℝ) / 6 < (M : ℝ) - (u.natAbs : ℝ) := by linarith
        have hu_lt_M : u.natAbs < M := by
          have : (u.natAbs : ℝ) < (M : ℝ) := by linarith [Real.sqrt_nonneg (N : ℝ)]
          exact_mod_cast this
        have hcard_eq : (box1 u).card = M - u.natAbs := by
          dsimp [box1]; split_ifs <;> simp
        refine ⟨?_, hu_lt_M⟩
        rw [hcard_eq, Nat.cast_sub hu_lt_M.le, ← Real.sqrt_eq_rpow]
        exact hdiff_ge.le
      let S_valid : Finset (Sigma fun _ : ℤ × ℤ ↦ ℕ × ℕ) :=
        shell.sigma fun uv ↦ box1 uv.1 ×ˢ box1 uv.2
      let ψ : (Sigma fun _ : ℤ × ℤ ↦ ℕ × ℕ) →
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
        fun ⟨uv, ab⟩ ↦
          (natPairToPlane ab,
            natPairToPlane (((ab.1 : ℤ) - uv.1).toNat, ((ab.2 : ℤ) - uv.2).toNat))
      have hψ_maps : Set.MapsTo ψ S_valid
          (P.offDiag.filter fun pq ↦ dist pq.1 pq.2 = Real.sqrt (n : ℝ)) := by
        rintro ⟨⟨u, v⟩, ⟨a, b⟩⟩ hmem
        dsimp only [S_valid] at hmem
        rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product] at hmem
        obtain ⟨huv_sh, ha_box, hb_box⟩ := hmem
        have huv_eq : u ^ 2 + v ^ 2 = (n : ℤ) := by
          rw [TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef ha_pos hD_neg,
            TauCeti.BinaryQuadraticForm.eval_def] at huv_sh
          simpa using huv_sh
        have hu_lt := (hcard_box1 (u := u) (by nlinarith [sq_nonneg v])).2
        have hv_lt := (hcard_box1 (u := v) (by nlinarith [sq_nonneg u])).2
        have ha_bounds : 1 ≤ a ∧ a ≤ M ∧ 1 ≤ (a : ℤ) - u ∧ (a : ℤ) - u ≤ (M : ℤ) := by
          dsimp [box1] at ha_box; split_ifs at ha_box with hu0
          · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ha_box
            have hu_eq : (u.natAbs : ℤ) = u := Int.natAbs_of_nonneg hu0
            exact ⟨by omega, h2, by omega, by omega⟩
          · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ha_box
            have hu_eq : (u.natAbs : ℤ) = -u := by omega
            exact ⟨h1, by omega, by omega, by omega⟩
        have hb_bounds : 1 ≤ b ∧ b ≤ M ∧ 1 ≤ (b : ℤ) - v ∧ (b : ℤ) - v ≤ (M : ℤ) := by
          dsimp [box1] at hb_box; split_ifs at hb_box with hv0
          · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hb_box
            have hv_eq : (v.natAbs : ℤ) = v := Int.natAbs_of_nonneg hv0
            exact ⟨by omega, h2, by omega, by omega⟩
          · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hb_box
            have hv_eq : (v.natAbs : ℤ) = -v := by omega
            exact ⟨h1, by omega, by omega, by omega⟩
        set a' := ((a : ℤ) - u).toNat
        set b' := ((b : ℤ) - v).toNat
        have ha'_Z : (a' : ℤ) = (a : ℤ) - u := Int.toNat_of_nonneg (by omega)
        have hb'_Z : (b' : ℤ) = (b : ℤ) - v := Int.toNat_of_nonneg (by omega)
        have hp_mem : natPairToPlane (a, b) ∈ P :=
          Finset.mem_map.mpr ⟨(a, b), Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨ha_bounds.1, ha_bounds.2.1⟩,
              Finset.mem_Icc.mpr ⟨hb_bounds.1, hb_bounds.2.1⟩⟩, rfl⟩
        have hq_mem : natPairToPlane (a', b') ∈ P :=
          Finset.mem_map.mpr ⟨(a', b'), Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, rfl⟩
        have hd_eq : dist (natPairToPlane (a, b)) (natPairToPlane (a', b')) =
            Real.sqrt (n : ℝ) := by
          rw [hdist_grid, ha'_Z, hb'_Z]
          have : ((a : ℤ) - ((a : ℤ) - u)) ^ 2 + ((b : ℤ) - ((b : ℤ) - v)) ^ 2 = (n : ℤ) := by
            linarith
          rw [this]; simp
        have hne_pq : natPairToPlane (a, b) ≠ natPairToPlane (a', b') := fun heq ↦ by
          rw [heq, dist_self] at hd_eq
          exact (Real.sqrt_pos.mpr (by exact_mod_cast hn1)).ne' hd_eq.symm
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag]
        exact ⟨⟨hp_mem, hq_mem, hne_pq⟩, hd_eq⟩
      have hψ_inj : Set.InjOn ψ S_valid := by
        rintro ⟨⟨u₁, v₁⟩, ⟨a₁, b₁⟩⟩ h₁ ⟨⟨u₂, v₂⟩, ⟨a₂, b₂⟩⟩ h₂ heq
        dsimp only [S_valid] at h₁ h₂
        rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product] at h₁ h₂
        have hab : (a₁, b₁) = (a₂, b₂) := natPairToPlane.injective (congrArg Prod.fst heq)
        cases hab
        have ha'b' := natPairToPlane.injective (congrArg Prod.snd heq)
        have ha1_pos : 0 ≤ (a₁ : ℤ) - u₁ := by
          have hb := h₁.2.1; dsimp [box1] at hb; split_ifs at hb with h0
          · have := (Finset.mem_Icc.mp hb).1
            have : (u₁.natAbs : ℤ) = u₁ := Int.natAbs_of_nonneg h0; omega
          · have := (Finset.mem_Icc.mp hb).1; omega
        have hb1_pos : 0 ≤ (b₁ : ℤ) - v₁ := by
          have hb := h₁.2.2; dsimp [box1] at hb; split_ifs at hb with h0
          · have := (Finset.mem_Icc.mp hb).1
            have : (v₁.natAbs : ℤ) = v₁ := Int.natAbs_of_nonneg h0; omega
          · have := (Finset.mem_Icc.mp hb).1; omega
        have ha2_pos : 0 ≤ (a₁ : ℤ) - u₂ := by
          have hb := h₂.2.1; dsimp [box1] at hb; split_ifs at hb with h0
          · have := (Finset.mem_Icc.mp hb).1
            have : (u₂.natAbs : ℤ) = u₂ := Int.natAbs_of_nonneg h0; omega
          · have := (Finset.mem_Icc.mp hb).1; omega
        have hb2_pos : 0 ≤ (b₁ : ℤ) - v₂ := by
          have hb := h₂.2.2; dsimp [box1] at hb; split_ifs at hb with h0
          · have := (Finset.mem_Icc.mp hb).1
            have : (v₂.natAbs : ℤ) = v₂ := Int.natAbs_of_nonneg h0; omega
          · have := (Finset.mem_Icc.mp hb).1; omega
        have hu_eq : u₁ = u₂ := by
          have := congrArg (Int.ofNat ∘ Prod.fst) ha'b'; dsimp at this
          rw [Int.toNat_of_nonneg ha1_pos, Int.toNat_of_nonneg ha2_pos] at this; omega
        have hv_eq : v₁ = v₂ := by
          have := congrArg (Int.ofNat ∘ Prod.snd) ha'b'; dsimp at this
          rw [Int.toNat_of_nonneg hb1_pos, Int.toNat_of_nonneg hb2_pos] at this; omega
        subst hu_eq hv_eq; rfl
      have hcard_S : ((N : ℝ) / 36) * (twoSqReprCount n : ℝ) ≤ (S_valid.card : ℝ) := by
        dsimp only [S_valid]
        rw [Finset.card_sigma, Nat.cast_sum, twoSqReprCount_def,
          TauCeti.BinaryQuadraticForm.reprCount_def, Finset.card_eq_sum_ones, Nat.cast_sum,
          Finset.mul_sum]
        refine Finset.sum_le_sum fun uv huv ↦ ?_
        have huv_eq : uv.1 ^ 2 + uv.2 ^ 2 = (n : ℤ) := by
          rw [TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef ha_pos hD_neg,
            TauCeti.BinaryQuadraticForm.eval_def] at huv; simpa using huv
        have hc1 := (hcard_box1 (u := uv.1) (by nlinarith [sq_nonneg uv.2])).1
        have hc2 := (hcard_box1 (u := uv.2) (by nlinarith [sq_nonneg uv.1])).1
        rw [Finset.card_product, Nat.cast_mul, Nat.cast_one, mul_one]
        calc (N : ℝ) / 36
            = ((N : ℝ) ^ (1 / 2 : ℝ) / 6) * ((N : ℝ) ^ (1 / 2 : ℝ) / 6) := by
              rw [← Real.sqrt_eq_rpow, div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg N)]
              norm_num
          _ ≤ ((box1 uv.1).card : ℝ) * ((box1 uv.2).card : ℝ) :=
              mul_le_mul hc1 hc2 (by positivity) (Nat.cast_nonneg _)
      exact hcard_S.trans (by exact_mod_cast Finset.card_le_card_of_injOn ψ hψ_maps hψ_inj)
    let S_pos := (Finset.Icc 1 (N / 2)).filter fun n ↦ twoSqReprCount n ≠ 0
    have hsum_eq_pos : (∑ n ∈ Finset.Icc 1 (N / 2), (twoSqReprCount n : ℝ) ^ k) =
        ∑ n ∈ S_pos, (twoSqReprCount n : ℝ) ^ k := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun n ↦ twoSqReprCount n ≠ 0) _)]
      intro n hn hnot
      simp only [Finset.mem_filter, hn, true_and, Classical.not_not] at hnot
      rw [hnot, Nat.cast_zero, zero_pow (by omega : k ≠ 0)]
    have himg_sub : S_pos.image (fun n : ℕ ↦ Real.sqrt (n : ℝ)) ⊆ P.distinctDistances := by
      intro r hr
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨hnIcc, hnr0⟩ := Finset.mem_filter.mp hn
      have hlb := hcount_lb n hnIcc
      have hpos : (0 : ℝ) < (P.distPairCount (Real.sqrt (n : ℝ)) : ℝ) :=
        lt_of_lt_of_le (mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnr0))) hlb
      have hcnt_pos : 0 < P.distPairCount (Real.sqrt (n : ℝ)) := by exact_mod_cast hpos
      rw [Finset.distPairCount_eq_card_filter_offDiag, Finset.card_pos] at hcnt_pos
      obtain ⟨pq, hpq⟩ := hcnt_pos
      rw [Finset.mem_filter, Finset.mem_offDiag] at hpq
      exact Finset.mem_distinctDistances_iff.mpr ⟨pq.1, hpq.1.1, pq.2, hpq.1.2.1, hpq.1.2.2, hpq.2⟩
    rw [hsum_eq_pos, Finset.mul_sum, Finset.distanceEnergy_def, Nat.cast_sum]
    calc ∑ n ∈ S_pos, ((N : ℝ) / 36) ^ k * (twoSqReprCount n : ℝ) ^ k
        ≤ ∑ n ∈ S_pos, ((P.distPairCount (Real.sqrt (n : ℝ)) : ℝ) ^ k) :=
          Finset.sum_le_sum fun n hn ↦ by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (by positivity) (hcount_lb n (Finset.mem_filter.mp hn).1) k
      _ = ∑ r ∈ S_pos.image (fun n : ℕ ↦ Real.sqrt (n : ℝ)), (P.distPairCount r : ℝ) ^ k :=
          (Finset.sum_image (f := fun r ↦ (P.distPairCount r : ℝ) ^ k)
            (hsqrt_inj.mono (Set.subset_univ _))).symm
      _ ≤ ∑ r ∈ P.distinctDistances, ((P.distPairCount r ^ k : ℕ) : ℝ) := by
          simp_rw [Nat.cast_pow]
          exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ by positivity

/-- Sharp asymptotic order of the $k$-th off-diagonal distance energy of the planar square grid
($k \ge 1$, and in particular $k \ge 2$):
$E_k([\sqrt{N}] \times [\sqrt{N}]) = \Theta_k\bigl(N^{k+1} (\log N)^{2^{k-1}-1}\bigr)$ as
$N \to \infty$. -/
theorem planarSquareGrid_distanceEnergy_isTheta {k : ℕ} (hk : 1 ≤ k) :
    (fun N : ℕ ↦ ((planarSquareGrid N).distanceEnergy k : ℝ))
      =Θ[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ (k + 1) * (Real.log (N : ℝ)) ^ (2 ^ (k - 1) - 1)) := by
  set d := 2 ^ (k - 1) - 1
  obtain ⟨ck, hck, heq⟩ := sum_twoSqReprCount_pow_isEquivalent_const_mul_log_pow hk
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff] at heq
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (heq (hck |> fun _ ↦ (by norm_num : (0 : ℝ) < 1 / 2)))
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨4 * ck * (2 : ℝ) ^ d, ?_⟩
    filter_upwards [eventually_ge_atTop (max 4 (⌈X₀⌉₊ + 1))] with N hN
    have hN4 : 4 ≤ N := le_trans (le_max_left _ _) hN
    have hNX : X₀ ≤ (2 * N : ℝ) := by
      have : ⌈X₀⌉₊ + 1 ≤ N := le_trans (le_max_right _ _) hN
      have : X₀ ≤ (⌈X₀⌉₊ : ℝ) := Nat.le_ceil X₀
      have : (⌈X₀⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast ‹⌈X₀⌉₊ + 1 ≤ N›
      linarith
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have h2N_ge1 : (1 : ℝ) ≤ (2 * N : ℝ) := by
      have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
      linarith
    have hlog2N_nn : 0 ≤ Real.log (2 * N : ℝ) := Real.log_nonneg h2N_ge1
    have h2N := hX₀ (2 * N : ℝ) hNX
    dsimp only [Pi.sub_apply] at h2N
    have hfl_2N : ⌊(2 * N : ℝ)⌋₊ = 2 * N := by
      rw [show (2 * N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
    rw [hfl_2N, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h2N
    have hsum_ub : (∑ n ∈ Finset.Icc 1 (2 * N), (twoSqReprCount n : ℝ) ^ k) ≤
        3 * ck * (N : ℝ) * (Real.log (2 * N : ℝ)) ^ d := by
      have := (le_abs_self _).trans h2N; linarith
    have hlog2N : Real.log (2 * N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      rw [Real.log_mul two_ne_zero (by positivity)]
      have : Real.log 2 ≤ Real.log (N : ℝ) :=
        Real.log_le_log two_pos (by exact_mod_cast (by omega : 2 ≤ N))
      linarith
    have hpow_2N : (Real.log (2 * N : ℝ)) ^ d ≤ (2 : ℝ) ^ d * (Real.log (N : ℝ)) ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hlog2N_nn hlog2N d
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    calc ((planarSquareGrid N).distanceEnergy k : ℝ)
        ≤ (N : ℝ) ^ k * ∑ n ∈ Finset.Icc 1 (2 * N), (twoSqReprCount n : ℝ) ^ k :=
          (planarSquareGrid_distanceEnergy_sandwich hk N).1
      _ ≤ (N : ℝ) ^ k * (3 * ck * (N : ℝ) * ((2 : ℝ) ^ d * (Real.log (N : ℝ)) ^ d)) :=
          mul_le_mul_of_nonneg_left
            (hsum_ub.trans (mul_le_mul_of_nonneg_left hpow_2N (by positivity))) (by positivity)
      _ = 3 * ck * (2 : ℝ) ^ d * ((N : ℝ) ^ (k + 1) * (Real.log (N : ℝ)) ^ d) := by
          rw [pow_succ]; ring
      _ ≤ 4 * ck * (2 : ℝ) ^ d * ((N : ℝ) ^ (k + 1) * (Real.log (N : ℝ)) ^ d) := by
          gcongr; norm_num
  · rw [Asymptotics.isBigO_iff]
    refine ⟨(36 : ℝ) ^ k * (8 * (2 : ℝ) ^ d) / ck, ?_⟩
    filter_upwards [eventually_ge_atTop (max 64 (2 * ⌈X₀⌉₊ + 4))] with N hN
    have hN64 : 64 ≤ N := le_trans (le_max_left _ _) hN
    set H := N / 2
    have hH_ge : X₀ ≤ (H : ℝ) := by
      have : 2 * ⌈X₀⌉₊ + 4 ≤ N := le_trans (le_max_right _ _) hN
      have h1 : ⌈X₀⌉₊ + 1 ≤ H := by omega
      have h2 : X₀ ≤ (⌈X₀⌉₊ : ℝ) := Nat.le_ceil X₀
      have h3 : (⌈X₀⌉₊ : ℝ) + 1 ≤ (H : ℝ) := by exact_mod_cast h1
      linarith
    have hH_lb_N : (N : ℝ) / 4 ≤ (H : ℝ) := by
      have : N ≤ 2 * H + 1 := by omega
      have : (N : ℝ) ≤ 2 * (H : ℝ) + 1 := by exact_mod_cast this
      have : (64 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN64
      linarith
    have hlogH_ge : Real.log (N : ℝ) / 2 ≤ Real.log (H : ℝ) := by
      have hsq_le : Real.sqrt (N : ℝ) ≤ (H : ℝ) := by
        refine Real.sqrt_le_iff.mpr ⟨by linarith [hH_lb_N], ?_⟩
        have : (64 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN64
        nlinarith
      have h1 := Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) hsq_le
      rwa [Real.log_sqrt (Nat.cast_nonneg N)] at h1
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hH_asymp := hX₀ (H : ℝ) hH_ge
    dsimp only [Pi.sub_apply] at hH_asymp
    rw [Nat.floor_natCast, Real.norm_eq_abs,
      Real.norm_of_nonneg (by
        have : 0 ≤ Real.log (H : ℝ) := by linarith
        positivity)] at hH_asymp
    have hsum_lb : (ck / 2) * (H : ℝ) * (Real.log (H : ℝ)) ^ d ≤
        ∑ n ∈ Finset.Icc 1 H, (twoSqReprCount n : ℝ) ^ k := by
      have := (neg_le_abs _).trans hH_asymp; linarith
    have hpow_H : (Real.log (N : ℝ)) ^ d / (2 : ℝ) ^ d ≤ (Real.log (H : ℝ)) ^ d := by
      rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hlogH_ge d
    have hE_lb : (ck / ((36 : ℝ) ^ k * (8 * (2 : ℝ) ^ d))) *
        ((N : ℝ) ^ (k + 1) * (Real.log (N : ℝ)) ^ d) ≤
        ((planarSquareGrid N).distanceEnergy k : ℝ) := by
      refine (?_ : _ ≤ ((N : ℝ) / 36) ^ k *
        ∑ n ∈ Finset.Icc 1 H, (twoSqReprCount n : ℝ) ^ k).trans
        ((planarSquareGrid_distanceEnergy_sandwich hk N).2 hN64)
      calc (ck / ((36 : ℝ) ^ k * (8 * (2 : ℝ) ^ d))) *
            ((N : ℝ) ^ (k + 1) * (Real.log (N : ℝ)) ^ d)
          = ((N : ℝ) / 36) ^ k * ((ck / 2) * ((N : ℝ) / 4) *
              ((Real.log (N : ℝ)) ^ d / (2 : ℝ) ^ d)) := by
            rw [div_pow, pow_succ]; field_simp; ring
        _ ≤ ((N : ℝ) / 36) ^ k * ((ck / 2) * (H : ℝ) * (Real.log (H : ℝ)) ^ d) :=
            mul_le_mul_of_nonneg_left (mul_le_mul
              (mul_le_mul_of_nonneg_left hH_lb_N (by positivity)) hpow_H
              (by positivity) (by positivity)) (by positivity)
        _ ≤ ((N : ℝ) / 36) ^ k * ∑ n ∈ Finset.Icc 1 H, (twoSqReprCount n : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left hsum_lb (by positivity)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hc_pos : 0 < ck / ((36 : ℝ) ^ k * (8 * (2 : ℝ) ^ d)) := by positivity
    calc (N : ℝ) ^ (k + 1) * (Real.log (N : ℝ)) ^ d
        = ((36 : ℝ) ^ k * (8 * (2 : ℝ) ^ d) / ck) *
            ((ck / ((36 : ℝ) ^ k * (8 * (2 : ℝ) ^ d))) *
              ((N : ℝ) ^ (k + 1) * (Real.log (N : ℝ)) ^ d)) := by
          field_simp [hck.ne']
      _ ≤ ((36 : ℝ) ^ k * (8 * (2 : ℝ) ^ d) / ck) *
            ((planarSquareGrid N).distanceEnergy k : ℝ) :=
          mul_le_mul_of_nonneg_left hE_lb (by positivity)

/-- All-pairs counterpart of `planarSquareGrid_distanceEnergy_isTheta` ($k \ge 1$):
$\widetilde{E}_k([\sqrt{N}] \times [\sqrt{N}]) =
\Theta_k\bigl(N^{k+1} (\log N)^{2^{k-1}-1}\bigr)$. -/
theorem planarSquareGrid_allPairsDistanceEnergy_isTheta {k : ℕ} (hk : 1 ≤ k) :
    (fun N : ℕ ↦ ((planarSquareGrid N).allPairsDistanceEnergy k : ℝ))
      =Θ[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ (k + 1) * (Real.log (N : ℝ)) ^ (2 ^ (k - 1) - 1)) := by
  have hθ := planarSquareGrid_distanceEnergy_isTheta hk
  have hdiag : (fun N : ℕ ↦ (((planarSquareGrid N).card ^ k : ℕ) : ℝ)) =O[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ (k + 1) * (Real.log (N : ℝ)) ^ (2 ^ (k - 1) - 1)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with N hN
    have hexp_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hlog1 : 1 ≤ Real.log (N : ℝ) := by
      rw [← Real.log_exp 1]
      exact (Real.log_lt_log (Real.exp_pos 1) (hexp_lt3.trans_le (by exact_mod_cast hN))).le
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), one_mul,
      Nat.cast_pow]
    calc ((planarSquareGrid N).card : ℝ) ^ k
        ≤ (N : ℝ) ^ k * 1 * 1 := by
          rw [mul_one, mul_one]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _)
            (by exact_mod_cast card_planarSquareGrid_le N) k
      _ ≤ (N : ℝ) ^ k * (N : ℝ) * (Real.log (N : ℝ)) ^ (2 ^ (k - 1) - 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : 1 ≤ N))
            (by positivity)) (one_le_pow₀ hlog1) zero_le_one (by positivity)
      _ = (N : ℝ) ^ (k + 1) * (Real.log (N : ℝ)) ^ (2 ^ (k - 1) - 1) := by rw [pow_succ]
  constructor
  · refine (hdiag.add hθ.1).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 0] with N _
    rw [Finset.allPairsDistanceEnergy_eq_pow_add_distanceEnergy hk, Nat.cast_add]
  · refine hθ.2.trans (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
    filter_upwards [eventually_ge_atTop 0] with N _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact_mod_cast Finset.distanceEnergy_le_allPairsDistanceEnergy hk (planarSquareGrid N)

/-- **Refutation of the higher-moment planar distance-energy bound for all $k \ge 2$**: the planar
square grid $[\sqrt{N}] \times [\sqrt{N}]$ has $k$-th distance energy of order
$N^{k+1} (\log N)^{2^{k-1}-1}$, which strictly exceeds $N^{k+1} (\log N)^{(k-1)/2}$ for every
integer $k \ge 2$. -/
theorem not_erdosHigherMomentPlanarBound {k : ℕ} (hk : 2 ≤ k) :
    ¬ EuclideanGeometry.ErdosHigherMomentPlanarBound k := by
  rintro ⟨C, hC_pos, hbound⟩
  set d := 2 ^ (k - 1) - 1
  have hexp_gap : ((k : ℝ) - 1) / 2 < (d : ℝ) := by
    have hind : ∀ j : ℕ, 2 ≤ j → j ≤ 2 * (2 ^ (j - 1) - 1) := fun j hj ↦ by
      induction j, hj using Nat.le_induction with
      | base => decide
      | succ j hj ihj =>
        have hpow_ge2 : 2 ≤ 2 ^ (j - 1) := by
          simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ j - 1)
        have h2 : 2 ^ (j + 1 - 1) = 2 * 2 ^ (j - 1) := by
          rw [Nat.add_sub_cancel, ← pow_succ', show j - 1 + 1 = j by omega]
        omega
    have hnat := hind k hk
    have hcast : (k : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hnat
    linarith
  let expGap : ℝ := (d : ℝ) - ((k : ℝ) - 1) / 2
  have hexpGap_pos : 0 < expGap := sub_pos.mpr hexp_gap
  obtain ⟨c_inv, hc_inv_pos, hc_ev⟩ := (planarSquareGrid_distanceEnergy_isTheta
    (by omega : 1 ≤ k)).2.exists_pos
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hc_ev.bound
  have hlim : Tendsto (fun m : ℕ ↦ (Real.log ((m ^ 2 : ℕ) : ℝ)) ^ expGap) atTop atTop :=
    (tendsto_rpow_atTop hexpGap_pos).comp (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0))))
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp
    (hlim.eventually_gt_atTop (c_inv * C + 1))
  let m : ℕ := max 3 (max N₀ m₀)
  have hm3 : 3 ≤ m := le_max_left _ _
  have hmN₀_lin : N₀ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hmN₀ : N₀ ≤ m ^ 2 := hmN₀_lin.trans (by nlinarith)
  have hmm₀ : m₀ ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  let P := planarSquareGrid (m ^ 2)
  have hcard : P.card = m ^ 2 := by
    rw [card_planarSquareGrid, show (m ^ 2).sqrt = m by rw [sq, Nat.sqrt_eq], sq]
  have hcard2 : 2 ≤ P.card := by rw [hcard]; nlinarith
  have hlog_pos : 0 < Real.log ((m ^ 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by nlinarith : 1 < m ^ 2))
  have hub := hbound P hcard2
  rw [hcard] at hub
  have hlb := hN₀ (m ^ 2) hmN₀
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hlb
  have hcomb : ((m ^ 2 : ℕ) : ℝ) ^ (k + 1) * (Real.log ((m ^ 2 : ℕ) : ℝ)) ^ d ≤
      (c_inv * C) * ((m ^ 2 : ℕ) : ℝ) ^ (k + 1) *
        (Real.log ((m ^ 2 : ℕ) : ℝ)) ^ (((k : ℝ) - 1) / 2) :=
    hlb.trans ((mul_le_mul_of_nonneg_left hub hc_inv_pos.le).trans_eq (by ring))
  have hrpow_split : (Real.log ((m ^ 2 : ℕ) : ℝ)) ^ (d : ℝ) =
      (Real.log ((m ^ 2 : ℕ) : ℝ)) ^ expGap *
        (Real.log ((m ^ 2 : ℕ) : ℝ)) ^ (((k : ℝ) - 1) / 2) := by
    rw [← Real.rpow_add hlog_pos]; dsimp [expGap]; ring_nf
  rw [← Real.rpow_natCast (Real.log _) d, hrpow_split] at hcomb
  have hpos_fac : 0 < ((m ^ 2 : ℕ) : ℝ) ^ (k + 1) *
      (Real.log ((m ^ 2 : ℕ) : ℝ)) ^ (((k : ℝ) - 1) / 2) := by positivity
  have hle_c : (Real.log ((m ^ 2 : ℕ) : ℝ)) ^ expGap ≤ c_inv * C :=
    le_of_mul_le_mul_right (by linarith) hpos_fac
  linarith [hm₀ m hmm₀]

end Papers.arxiv_2211_12682
