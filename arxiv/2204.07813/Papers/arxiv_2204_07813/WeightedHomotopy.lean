module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Muranov, A. Szczepkowska, V. Vershinin,
   "Homology of weighted path complexes and directed hypergraphs", arXiv:2204.07813,
   https://arxiv.org/abs/2204.07813. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07813.WeightedPathHomology

/-!
# Cylinder Prism Operator and Homotopy Invariance (Lemma 2.5 and Theorem 2.6)

This module formalizes the cylinder prism operator `\tau_n`, the prism identity Lemma 2.5, and
the weighted homotopy invariance theorem Theorem 2.6 of
Muranov, Szczepkowska, and Vershinin (`arXiv:2204.07813`).

## Main declarations

- `Papers.arxiv_2204_07813.prismRaw`, `Papers.arxiv_2204_07813.prismReg`:
  cylinder prism operator `\tau_n`.
- `Papers.arxiv_2204_07813.lemma_2_5_raw`, `Papers.arxiv_2204_07813.lemma_2_5`:
  `\partial^w \tau(v) + \tau(\partial^w v) = v' - v`.
- `Papers.arxiv_2204_07813.omegaWeightedPrism`: restriction of `\tau_n` to `\Omega_n^w`.
- `Papers.arxiv_2204_07813.theorem_2_6_chainHomotopy`,
  `Papers.arxiv_2204_07813.theorem_2_6`:
  homotopy invariance of weighted path homology.
-/

@[expose] public section

namespace Papers.arxiv_2204_07813

universe u v

open CategoryTheory

section PrismAndHomotopyInvariance

/-- Cylinder prism operator `\tau_n : \mathcal{R}_n(V) \to \mathcal{R}_{n+1}(V \oplus V)`
defined on basis elements by
`\tau(e_{i_0 \dots i_n}) = \sum_{k=0}^n (-1)^k \gamma(i_k) e_{q^\#_k}`. -/
noncomputable def prismRaw {V R : Type*} [CommRing R] (γ : V → R) (n : ℕ) :
    RawPathModule V R n →ₗ[R] RawPathModule (V ⊕ V) R (n + 1) :=
  liftPathMap fun p ↦
    ∑ k : Fin (n + 1), (altSign R k.val * γ (p k)) • basisPath (PathComplex.cylBridge p k)

lemma prismRaw_basisPath {V R : Type*} [CommRing R] (γ : V → R) (n : ℕ) (p : ElemPath V n) :
    prismRaw γ n (basisPath p) =
      ∑ k : Fin (n + 1), (altSign R k.val * γ (p k)) • basisPath (PathComplex.cylBridge p k) :=
  liftPathMap_basisPath _ p

private lemma removeNth_cylBridge_zero {V : Type*} {n : ℕ} (p : ElemPath V n) :
    Fin.removeNth 0 (PathComplex.cylBridge p 0) = mapElemPath Sum.inr p := by
  ext j
  simp only [Fin.removeNth, Fin.succAbove_zero, mapElemPath_apply]
  rw [PathComplex.cylBridge_of_gt p 0 (by simp)]
  rfl

private lemma removeNth_cylBridge_last {V : Type*} {n : ℕ} (p : ElemPath V n) :
    Fin.removeNth (Fin.last (n + 1)) (PathComplex.cylBridge p (Fin.last n)) =
      mapElemPath Sum.inl p := by
  ext j
  simp only [Fin.removeNth, Fin.succAbove_last, mapElemPath_apply]
  rw [PathComplex.cylBridge_of_le p (Fin.last n) (by dsimp [Fin.last]; omega)]
  rfl

private lemma removeNth_cylBridge_diag {V : Type*} {m : ℕ} (p : ElemPath V (m + 1))
    (k : Fin (m + 1)) :
    Fin.removeNth k.succ.castSucc (PathComplex.cylBridge p k.succ) =
      Fin.removeNth k.castSucc.succ (PathComplex.cylBridge p k.castSucc) := by
  ext r
  simp only [Fin.removeNth]
  have hr_cast : (r.castSucc : ℕ) = r.val := Fin.val_castSucc r
  have hr_succ : (r.succ : ℕ) = r.val + 1 := Fin.val_succ r
  have hk_cast : (k.castSucc : ℕ) = k.val := Fin.val_castSucc k
  have hk_succ : (k.succ : ℕ) = k.val + 1 := Fin.val_succ k
  have hk_sc : (k.succ.castSucc : ℕ) = k.val + 1 := by simp [Fin.val_castSucc, Fin.val_succ]
  have hk_cs : (k.castSucc.succ : ℕ) = k.val + 1 := by simp [Fin.val_castSucc, Fin.val_succ]
  by_cases h1 : r.val < k.val + 1
  · have hsa1 : k.succ.castSucc.succAbove r = r.castSucc :=
      Fin.succAbove_of_castSucc_lt k.succ.castSucc r (by rw [Fin.lt_def, hr_cast, hk_sc]; omega)
    have hsa2 : k.castSucc.succ.succAbove r = r.castSucc :=
      Fin.succAbove_of_castSucc_lt k.castSucc.succ r (by rw [Fin.lt_def, hr_cast, hk_cs]; omega)
    rw [hsa1, hsa2, PathComplex.cylBridge_of_le p k.succ (by rw [hr_cast, hk_succ]; omega),
      PathComplex.cylBridge_of_le p k.castSucc (by rw [hr_cast, hk_cast]; omega)]
  · have hsa1 : k.succ.castSucc.succAbove r = r.succ :=
      Fin.succAbove_of_le_castSucc k.succ.castSucc r (by rw [Fin.le_def, hr_cast, hk_sc]; omega)
    have hsa2 : k.castSucc.succ.succAbove r = r.succ :=
      Fin.succAbove_of_le_castSucc k.castSucc.succ r (by rw [Fin.le_def, hr_cast, hk_cs]; omega)
    rw [hsa1, hsa2,
      PathComplex.cylBridge_of_gt p k.succ (by rw [hr_succ, hk_succ]; omega),
      PathComplex.cylBridge_of_gt p k.castSucc (by rw [hr_succ, hk_cast]; omega)]

private lemma removeNth_cylBridge_of_le {V : Type*} {m : ℕ} (p : ElemPath V (m + 1))
    (k : Fin (m + 1)) (j : Fin (m + 2)) (hjk : j.val ≤ k.val) :
    Fin.removeNth j.castSucc (PathComplex.cylBridge p k.succ) =
      PathComplex.cylBridge (Fin.removeNth j p) k := by
  ext r
  simp only [Fin.removeNth]
  by_cases hrj : r.val < j.val
  · have hc1 : (j.castSucc.succAbove r).val ≤ k.succ.val := by
      simp [Fin.succAbove, Fin.lt_def, hrj]; omega
    have hc2 : r.val ≤ k.val := by omega
    rw [PathComplex.cylBridge_of_le p k.succ hc1,
      PathComplex.cylBridge_of_le (Fin.removeNth j p) k hc2]
    simp [Fin.removeNth, Fin.succAbove, Fin.lt_def, hrj]
  · by_cases hrk : r.val ≤ k.val
    · have hc1 : (j.castSucc.succAbove r).val ≤ k.succ.val := by
        simp [Fin.succAbove, Fin.lt_def, hrj]; omega
      rw [PathComplex.cylBridge_of_le p k.succ hc1,
        PathComplex.cylBridge_of_le (Fin.removeNth j p) k hrk]
      simp [Fin.removeNth, Fin.succAbove, Fin.lt_def, hrj]
    · have hc1 : k.succ.val < (j.castSucc.succAbove r).val := by
        simp [Fin.succAbove, Fin.lt_def, hrj]; omega
      rw [PathComplex.cylBridge_of_gt p k.succ hc1,
        PathComplex.cylBridge_of_gt (Fin.removeNth j p) k (Nat.lt_of_not_ge hrk)]
      simp only [Fin.removeNth, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, hrj, ↓reduceIte,
        Sum.inr.injEq]
      split_ifs with hlt
      · omega
      · congr 1; ext; dsimp; omega

private lemma removeNth_cylBridge_of_gt {V : Type*} {m : ℕ} (p : ElemPath V (m + 1))
    (k : Fin (m + 1)) (j : Fin (m + 2)) (hkj : k.val < j.val) :
    Fin.removeNth j.succ (PathComplex.cylBridge p k.castSucc) =
      PathComplex.cylBridge (Fin.removeNth j p) k := by
  ext r
  simp only [Fin.removeNth]
  have hr_cast : (r.castSucc : ℕ) = r.val := Fin.val_castSucc r
  have hr_succ : (r.succ : ℕ) = r.val + 1 := Fin.val_succ r
  have hk_cast : (k.castSucc : ℕ) = k.val := Fin.val_castSucc k
  have hj_succ : (j.succ : ℕ) = j.val + 1 := Fin.val_succ j
  by_cases hrk : r.val ≤ k.val
  · have hlt : r.castSucc < j.succ := by rw [Fin.lt_def, hr_cast, hj_succ]; omega
    have hsa : j.succ.succAbove r = r.castSucc := Fin.succAbove_of_castSucc_lt j.succ r hlt
    have hsa2 : j.succAbove ⟨r.val, by omega⟩ = ⟨r.val, by omega⟩ := by
      have hlt2 : (⟨r.val, by omega⟩ : Fin (m + 1)).castSucc < j := by
        simp only [Fin.lt_def, Fin.val_castSucc]; omega
      rw [Fin.succAbove_of_castSucc_lt j ⟨r.val, by omega⟩ hlt2]
      rfl
    rw [hsa]
    rw [PathComplex.cylBridge_of_le p k.castSucc (by rw [hr_cast, hk_cast]; omega),
      PathComplex.cylBridge_of_le (Fin.removeNth j p) k hrk]
    simp only [Fin.removeNth, Fin.val_castSucc, hsa2]
  · by_cases hrj : r.val < j.val + 1
    · have hlt : r.castSucc < j.succ := by rw [Fin.lt_def, hr_cast, hj_succ]; omega
      have hsa : j.succ.succAbove r = r.castSucc := Fin.succAbove_of_castSucc_lt j.succ r hlt
      have hsa2 : j.succAbove ⟨r.val - 1, by omega⟩ = ⟨r.val - 1, by omega⟩ := by
        have hlt2 : (⟨r.val - 1, by omega⟩ : Fin (m + 1)).castSucc < j := by
          simp only [Fin.lt_def, Fin.val_castSucc]; omega
        rw [Fin.succAbove_of_castSucc_lt j ⟨r.val - 1, by omega⟩ hlt2]
        rfl
      rw [hsa]
      rw [PathComplex.cylBridge_of_gt p k.castSucc (by rw [hr_cast, hk_cast]; omega),
        PathComplex.cylBridge_of_gt (Fin.removeNth j p) k (Nat.lt_of_not_ge hrk)]
      simp only [Fin.removeNth, Fin.val_castSucc, hsa2]
    · have hle : j.succ ≤ r.castSucc := by rw [Fin.le_def, hr_cast, hj_succ]; omega
      have hsa : j.succ.succAbove r = r.succ := Fin.succAbove_of_le_castSucc j.succ r hle
      have hsa2 : j.succAbove ⟨r.val - 1, by omega⟩ = ⟨r.val, by omega⟩ := by
        have hle2 : j ≤ (⟨r.val - 1, by omega⟩ : Fin (m + 1)).castSucc := by
          simp only [Fin.le_def, Fin.val_castSucc]; omega
        rw [Fin.succAbove_of_le_castSucc j ⟨r.val - 1, by omega⟩ hle2]
        ext; dsimp; omega
      rw [hsa]
      rw [PathComplex.cylBridge_of_gt p k.castSucc (by rw [hr_succ, hk_cast]; omega),
        PathComplex.cylBridge_of_gt (Fin.removeNth j p) k (Nat.lt_of_not_ge hrk)]
      simp only [Fin.removeNth, hsa2]
      congr 2

/-- Lemma 2.5 (, raw form): for all `n ≥ 0` and `v \in \mathcal{R}_n(V)`,
`\partial_{n+1}^w(\tau_n(v)) + \tau_{n-1}(\partial_n^w(v)) = v' - v` in
`\mathcal{R}_n(V \oplus V)`. -/
theorem lemma_2_5_raw {V R : Type*} [CommRing R] (δ γ : V → R)
    (hγ : ∀ i : V, δ i * γ i = 1) :
    (∀ x : RawPathModule V R 0,
      weightedBoundaryRaw (Sum.elim δ δ) 0 (prismRaw γ 0 x) =
        pushRaw Sum.inr 0 x - pushRaw Sum.inl 0 x) ∧
    (∀ (m : ℕ) (x : RawPathModule V R (m + 1)),
      weightedBoundaryRaw (Sum.elim δ δ) (m + 1) (prismRaw γ (m + 1) x) +
        prismRaw γ m (weightedBoundaryRaw δ m x) =
          pushRaw Sum.inr (m + 1) x - pushRaw Sum.inl (m + 1) x) := by
  constructor
  · intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy, sub_add_sub_comm]
    | single p r =>
      have h1 : Finsupp.single p r = r • basisPath (R := R) p :=
        (smul_basisPath r p).symm
      rw [h1, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
      congr 1
      rw [prismRaw_basisPath, pushRaw_basisPath, pushRaw_basisPath]
      simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
        Fin.val_zero, altSign_zero, one_mul]
      rw [map_smul, weightedBoundaryRaw_basisPath, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, altSign_zero, altSign_succ, one_mul, neg_mul]
      have h0 : PathComplex.cylBridge p 0 0 = Sum.inl (p 0) :=
        PathComplex.cylBridge_of_le p 0 (le_refl 0)
      have h1' : PathComplex.cylBridge p 0 1 = Sum.inr (p 0) :=
        PathComplex.cylBridge_of_gt p 0 (by simp)
      have hr1 : Fin.removeNth (1 : Fin 2) (PathComplex.cylBridge p 0) =
          mapElemPath Sum.inl p :=
        removeNth_cylBridge_last p
      rw [h0, h1', removeNth_cylBridge_zero, hr1]
      simp only [Sum.elim_inl, Sum.elim_inr, smul_add, smul_smul, mul_neg,
        mul_comm (γ (p 0)) (δ (p 0)), hγ (p 0), one_smul, neg_one_smul, sub_eq_add_neg]
  · intro m x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      calc
        weightedBoundaryRaw (Sum.elim δ δ) (m + 1) (prismRaw γ (m + 1) (x + y)) +
            prismRaw γ m (weightedBoundaryRaw δ m (x + y))
        _ = (weightedBoundaryRaw (Sum.elim δ δ) (m + 1) (prismRaw γ (m + 1) x) +
              prismRaw γ m (weightedBoundaryRaw δ m x)) +
            (weightedBoundaryRaw (Sum.elim δ δ) (m + 1) (prismRaw γ (m + 1) y) +
              prismRaw γ m (weightedBoundaryRaw δ m y)) := by
            simp only [map_add]; abel
        _ = pushRaw Sum.inr (m + 1) (x + y) - pushRaw Sum.inl (m + 1) (x + y) := by
            rw [hx, hy]
            simp only [map_add]; abel
    | single p r =>
      have h1 : Finsupp.single p r = r • basisPath (R := R) p :=
        (smul_basisPath r p).symm
      suffices h : weightedBoundaryRaw (Sum.elim δ δ) (m + 1) (prismRaw γ (m + 1) (basisPath p)) +
          prismRaw γ m (weightedBoundaryRaw δ m (basisPath p)) =
            pushRaw Sum.inr (m + 1) (basisPath p) - pushRaw Sum.inl (m + 1) (basisPath p) by
        rw [h1]
        simp only [map_smul, ← smul_add, ← smul_sub, h]
      rw [prismRaw_basisPath, weightedBoundaryRaw_basisPath, pushRaw_basisPath,
        pushRaw_basisPath, map_sum, map_sum]
      simp only [map_smul, weightedBoundaryRaw_basisPath, prismRaw_basisPath,
        Finset.smul_sum, smul_smul]
      have hterm1 :
          (∑ k : Fin (m + 2), ∑ j : Fin (m + 3),
            ((altSign R k.val * γ (p k)) *
              (altSign R j.val * Sum.elim δ δ (PathComplex.cylBridge p k j))) •
              basisPath (R := R) (Fin.removeNth j (PathComplex.cylBridge p k))) =
          (basisPath (R := R) (mapElemPath Sum.inr p) -
            basisPath (R := R) (mapElemPath Sum.inl p)) +
          (∑ k : Fin (m + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) ↦ j.val < k.val),
            ((altSign R k.val * γ (p k)) *
              (altSign R j.val * δ (p ⟨min j.val (m + 1), by omega⟩))) •
              basisPath (R := R) (Fin.removeNth j (PathComplex.cylBridge p k))) +
          (∑ k : Fin (m + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) ↦ k.val + 1 < j.val),
            ((altSign R k.val * γ (p k)) * (altSign R j.val * δ (p ⟨j.val - 1, by omega⟩))) •
              basisPath (R := R) (Fin.removeNth j (PathComplex.cylBridge p k))) := by
        have hinner : ∀ k : Fin (m + 2),
            (∑ j : Fin (m + 3),
              ((altSign R k.val * γ (p k)) *
                (altSign R j.val * Sum.elim δ δ (PathComplex.cylBridge p k j))) •
                basisPath (R := R) (Fin.removeNth j (PathComplex.cylBridge p k))) =
            basisPath (R := R) (Fin.removeNth k.castSucc (PathComplex.cylBridge p k)) -
            basisPath (R := R) (Fin.removeNth k.succ (PathComplex.cylBridge p k)) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) ↦ j.val < k.val),
              ((altSign R k.val * γ (p k)) *
                (altSign R j.val * δ (p ⟨min j.val (m + 1), by omega⟩))) •
                basisPath (R := R) (Fin.removeNth j (PathComplex.cylBridge p k))) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) ↦ k.val + 1 < j.val),
              ((altSign R k.val * γ (p k)) * (altSign R j.val * δ (p ⟨j.val - 1, by omega⟩))) •
                basisPath (R := R) (Fin.removeNth j (PathComplex.cylBridge p k))) := by
          intro k
          have hne : k.castSucc ≠ k.succ := by
            intro h; have := congrArg Fin.val h; simp at this
          have s1 := Finset.add_sum_erase Finset.univ
            (fun j : Fin (m + 3) ↦
              ((altSign R k.val * γ (p k)) *
                (altSign R j.val * Sum.elim δ δ (PathComplex.cylBridge p k j))) •
                basisPath (R := R) (Fin.removeNth j (PathComplex.cylBridge p k)))
            (Finset.mem_univ k.castSucc)
          have s2 := Finset.add_sum_erase (Finset.univ.erase k.castSucc)
            (fun j : Fin (m + 3) ↦
              ((altSign R k.val * γ (p k)) *
                (altSign R j.val * Sum.elim δ δ (PathComplex.cylBridge p k j))) •
                basisPath (R := R) (Fin.removeNth j (PathComplex.cylBridge p k)))
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k.succ⟩)
          rw [← s1, ← s2]
          have hc1 : PathComplex.cylBridge p k k.castSucc = Sum.inl (p k) :=
            PathComplex.cylBridge_of_le p k (le_refl k.val)
          have hc2 : PathComplex.cylBridge p k k.succ = Sum.inr (p k) :=
            PathComplex.cylBridge_of_gt p k (by simp)
          have hcoeff1 : (altSign R k.val * γ (p k)) *
              (altSign R k.castSucc.val *
                Sum.elim δ δ (PathComplex.cylBridge p k k.castSucc)) = 1 := by
            rw [hc1, Sum.elim_inl, Fin.val_castSucc]
            calc (altSign R k.val * γ (p k)) * (altSign R k.val * δ (p k))
              _ = (altSign R k.val * altSign R k.val) * (δ (p k) * γ (p k)) := by ring
              _ = 1 * 1 := by simp [altSign_def, ← pow_add, ← two_mul, hγ]
              _ = 1 := one_mul 1
          have hcoeff2 : (altSign R k.val * γ (p k)) *
              (altSign R k.succ.val * Sum.elim δ δ (PathComplex.cylBridge p k k.succ)) = -1 := by
            rw [hc2, Sum.elim_inr, Fin.val_succ, altSign_succ]
            calc (altSign R k.val * γ (p k)) * (-altSign R k.val * δ (p k))
              _ = -(altSign R k.val * altSign R k.val) * (δ (p k) * γ (p k)) := by ring
              _ = -(1) * 1 := by simp [altSign_def, ← pow_add, ← two_mul, hγ]
              _ = -1 := by ring
          rw [hcoeff1, one_smul, hcoeff2, neg_one_smul, ← add_assoc, ← sub_eq_add_neg]
          refine Eq.trans (congrArg _ (Finset.sum_filter_add_sum_filter_not
            ((Finset.univ.erase k.castSucc).erase k.succ)
            (fun j : Fin (m + 3) ↦ j.val < k.val)
            (fun j : Fin (m + 3) ↦
              ((altSign R k.val * γ (p k)) *
                (altSign R j.val * Sum.elim δ δ (PathComplex.cylBridge p k j))) •
                basisPath (R := R) (Fin.removeNth j (PathComplex.cylBridge p k)))).symm) ?_
          refine Eq.trans (add_assoc _ _ _).symm ?_
          congr 1
          · congr 1
            have hf1 : ((Finset.univ.erase k.castSucc).erase k.succ).filter
                (fun j : Fin (m + 3) ↦ j.val < k.val) =
                Finset.univ.filter (fun j : Fin (m + 3) ↦ j.val < k.val) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
              constructor
              · exact fun h ↦ h.2
              · intro hj
                refine ⟨⟨?_, ?_, trivial⟩, hj⟩
                · intro h; have := congrArg Fin.val h; simp at this; omega
                · intro h; have := congrArg Fin.val h; simp at this; omega
            rw [hf1]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hmin : (⟨min j.val (m + 1), by omega⟩ : Fin (m + 2)) = ⟨j.val, by omega⟩ := by
              ext; dsimp; omega
            rw [PathComplex.cylBridge_of_le p k (by omega), Sum.elim_inl, hmin]
          · have hf2 : ((Finset.univ.erase k.castSucc).erase k.succ).filter
                (fun j : Fin (m + 3) ↦ ¬ j.val < k.val) =
                Finset.univ.filter (fun j : Fin (m + 3) ↦ k.val + 1 < j.val) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
                not_lt]
              constructor
              · rintro ⟨⟨hne1, hne2, -⟩, hle⟩
                have h1 : j.val ≠ k.val + 1 := fun h ↦ hne1 (Fin.ext h)
                have h2 : j.val ≠ k.val := fun h ↦ hne2 (Fin.ext h)
                omega
              · intro hgt
                refine ⟨⟨?_, ?_, trivial⟩, by omega⟩
                · intro h; have := congrArg Fin.val h; simp at this; omega
                · intro h; have := congrArg Fin.val h; simp at this; omega
            rw [hf2]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [PathComplex.cylBridge_of_gt p k (by omega), Sum.elim_inr]
        simp_rw [hinner, Finset.sum_add_distrib]
        congr 1
        congr 1
        have htele :
            (∑ k : Fin (m + 2),
              (basisPath (R := R) (Fin.removeNth k.castSucc (PathComplex.cylBridge p k)) -
                basisPath (R := R) (Fin.removeNth k.succ (PathComplex.cylBridge p k)))) =
            basisPath (R := R) (mapElemPath Sum.inr p) -
              basisPath (R := R) (mapElemPath Sum.inl p) :=
          calc (∑ k : Fin (m + 2),
                (basisPath (R := R) (Fin.removeNth k.castSucc (PathComplex.cylBridge p k)) -
                  basisPath (R := R) (Fin.removeNth k.succ (PathComplex.cylBridge p k))))
            _ = (∑ k : Fin (m + 2),
                  basisPath (R := R) (Fin.removeNth k.castSucc (PathComplex.cylBridge p k))) -
                (∑ k : Fin (m + 2),
                  basisPath (R := R) (Fin.removeNth k.succ (PathComplex.cylBridge p k))) := by
              rw [Finset.sum_sub_distrib]
            _ = (basisPath (R := R)
                  (Fin.removeNth (0 : Fin (m + 3)) (PathComplex.cylBridge p 0)) +
                ∑ i : Fin (m + 1),
                  basisPath (R := R)
                    (Fin.removeNth i.succ.castSucc (PathComplex.cylBridge p i.succ))) -
                ((∑ i : Fin (m + 1),
                  basisPath (R := R)
                    (Fin.removeNth i.castSucc.succ (PathComplex.cylBridge p i.castSucc))) +
                basisPath (R := R)
                  (Fin.removeNth (Fin.last (m + 1)).succ
                    (PathComplex.cylBridge p (Fin.last (m + 1))))) := by
              rw [Fin.sum_univ_succ (fun k : Fin (m + 2) ↦
                    basisPath (R := R) (Fin.removeNth k.castSucc (PathComplex.cylBridge p k))),
                  Fin.sum_univ_castSucc (fun k : Fin (m + 2) ↦
                    basisPath (R := R) (Fin.removeNth k.succ (PathComplex.cylBridge p k)))]
              rfl
            _ = (basisPath (R := R) (mapElemPath Sum.inr p) +
                ∑ i : Fin (m + 1),
                  basisPath (R := R)
                    (Fin.removeNth i.castSucc.succ (PathComplex.cylBridge p i.castSucc))) -
                ((∑ i : Fin (m + 1),
                  basisPath (R := R)
                    (Fin.removeNth i.castSucc.succ (PathComplex.cylBridge p i.castSucc))) +
                basisPath (R := R) (mapElemPath Sum.inl p)) := by
              rw [removeNth_cylBridge_zero, Fin.succ_last, removeNth_cylBridge_last]
              simp_rw [removeNth_cylBridge_diag]
            _ = basisPath (R := R) (mapElemPath Sum.inr p) -
                  basisPath (R := R) (mapElemPath Sum.inl p) := by
              abel
        exact htele
      have hterm2 :
          (∑ s : Fin (m + 2), ∑ k : Fin (m + 1),
            ((altSign R s.val * δ (p s)) * (altSign R k.val * γ (Fin.removeNth s p k))) •
              basisPath (R := R) (PathComplex.cylBridge (Fin.removeNth s p) k)) =
          (∑ s : Fin (m + 2), ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ k.val < s.val),
            ((altSign R s.val * δ (p s)) * (altSign R k.val * γ (Fin.removeNth s p k))) •
              basisPath (R := R) (PathComplex.cylBridge (Fin.removeNth s p) k)) +
          (∑ s : Fin (m + 2), ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ s.val ≤ k.val),
            ((altSign R s.val * δ (p s)) * (altSign R k.val * γ (Fin.removeNth s p k))) •
              basisPath (R := R) (PathComplex.cylBridge (Fin.removeNth s p) k)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun k : Fin (m + 1) ↦ k.val < s.val)]
        congr 2
        ext k
        simp [not_lt]
      rw [hterm1, hterm2]
      have hcancel_left :
          (∑ k : Fin (m + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) ↦ j.val < k.val),
            ((altSign R k.val * γ (p k)) *
              (altSign R j.val * δ (p ⟨min j.val (m + 1), by omega⟩))) •
              basisPath (R := R) (Fin.removeNth j (PathComplex.cylBridge p k))) +
          (∑ s : Fin (m + 2), ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ s.val ≤ k.val),
            ((altSign R s.val * δ (p s)) * (altSign R k.val * γ (Fin.removeNth s p k))) •
              basisPath (R := R) (PathComplex.cylBridge (Fin.removeNth s p) k)) = 0 := by
        have hsig1 :
            (∑ k : Fin (m + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) ↦ j.val < k.val),
              ((altSign R k.val * γ (p k)) *
                (altSign R j.val * δ (p ⟨min j.val (m + 1), by omega⟩))) •
                basisPath (R := R) (Fin.removeNth j (PathComplex.cylBridge p k))) =
            ∑ x ∈ (Finset.univ : Finset (Fin (m + 2))).sigma
              (fun k : Fin (m + 2) ↦ Finset.univ.filter (fun j : Fin (m + 3) ↦ j.val < k.val)),
              ((altSign R x.1.val * γ (p x.1)) *
                (altSign R x.2.val * δ (p ⟨min x.2.val (m + 1), by omega⟩))) •
                basisPath (R := R) (Fin.removeNth x.2 (PathComplex.cylBridge p x.1)) :=
          Finset.sum_sigma' (s := Finset.univ)
            (t := fun k : Fin (m + 2) ↦ Finset.univ.filter (fun j : Fin (m + 3) ↦ j.val < k.val))
            (f := fun k j ↦ ((altSign R k.val * γ (p k)) *
              (altSign R j.val * δ (p ⟨min j.val (m + 1), by omega⟩))) •
              basisPath (R := R) (Fin.removeNth j (PathComplex.cylBridge p k)))
        have hsig2 :
            (∑ s : Fin (m + 2), ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ s.val ≤ k.val),
              ((altSign R s.val * δ (p s)) * (altSign R k.val * γ (Fin.removeNth s p k))) •
                basisPath (R := R) (PathComplex.cylBridge (Fin.removeNth s p) k)) =
            ∑ y ∈ (Finset.univ : Finset (Fin (m + 2))).sigma
              (fun s : Fin (m + 2) ↦ Finset.univ.filter (fun k : Fin (m + 1) ↦ s.val ≤ k.val)),
              ((altSign R y.1.val * δ (p y.1)) *
                (altSign R y.2.val * γ (Fin.removeNth y.1 p y.2))) •
                basisPath (R := R) (PathComplex.cylBridge (Fin.removeNth y.1 p) y.2) :=
          Finset.sum_sigma' (s := Finset.univ)
            (t := fun s : Fin (m + 2) ↦ Finset.univ.filter (fun k : Fin (m + 1) ↦ s.val ≤ k.val))
            (f := fun s k ↦ ((altSign R s.val * δ (p s)) *
              (altSign R k.val * γ (Fin.removeNth s p k))) •
              basisPath (R := R) (PathComplex.cylBridge (Fin.removeNth s p) k))
        rw [hsig1, hsig2, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
        refine Finset.sum_nbij
          (fun x : Σ _ : Fin (m + 2), Fin (m + 3) ↦
            (⟨⟨min x.2.val (m + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
              ⟨x.1.val - 1, by omega⟩⟩ : Σ _ : Fin (m + 2), Fin (m + 1)))
          ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx ⊢
          omega
        · intro x₁ hx₁ x₂ hx₂ h
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
            true_and] at hx₁ hx₂
          have hfst : min x₁.2.val (m + 1) = min x₂.2.val (m + 1) := congrArg (fun z ↦ z.1.val) h
          have hsnd : x₁.1.val - 1 = x₂.1.val - 1 := congrArg (fun z ↦ z.2.val) h
          have h1 : x₁.1 = x₂.1 := by ext; omega
          have h2 : x₁.2 = x₂.2 := by ext; omega
          exact Sigma.ext h1 (heq_of_eq h2)
        · intro y hy
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
            true_and] at hy
          refine ⟨⟨y.2.succ, y.1.castSucc⟩, ?_, ?_⟩
          · simp; omega
          · exact Sigma.ext (by ext; simp; have := y.1.isLt; omega) (heq_of_eq (by ext; simp))
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx
          set j : Fin (m + 2) := ⟨x.2.val, by omega⟩
          set k' : Fin (m + 1) := ⟨x.1.val - 1, by omega⟩
          have hjk : j.val ≤ k'.val := by dsimp [j, k']; omega
          have hx1 : x.1 = k'.succ := by ext; simp [k']; omega
          have hx2 : x.2 = j.castSucc := by ext; dsimp [j]
          have hp2 : (⟨min x.2.val (m + 1),
              Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (m + 2)) = j := by
            ext; dsimp [j]; omega
          dsimp only
          rw [hp2, hx1, hx2]
          have hrem : Fin.removeNth j.castSucc (PathComplex.cylBridge p k'.succ) =
              PathComplex.cylBridge (Fin.removeNth j p) k' :=
            removeNth_cylBridge_of_le p k' j hjk
          have hp1 : Fin.removeNth j p k' = p k'.succ := by
            dsimp [Fin.removeNth, Fin.succAbove]
            split_ifs with hlt
            · simp [Fin.lt_def] at hlt; omega
            · rfl
          have hmin : min j.val (m + 1) = j.val := by omega
          rw [hrem, hp1, ← neg_smul]
          congr 1
          simp only [Fin.val_succ, Fin.val_castSucc, altSign_succ, hmin]
          ring
      have hcancel_right :
          (∑ k : Fin (m + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) ↦ k.val + 1 < j.val),
            ((altSign R k.val * γ (p k)) * (altSign R j.val * δ (p ⟨j.val - 1, by omega⟩))) •
              basisPath (R := R) (Fin.removeNth j (PathComplex.cylBridge p k))) +
          (∑ s : Fin (m + 2), ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ k.val < s.val),
            ((altSign R s.val * δ (p s)) * (altSign R k.val * γ (Fin.removeNth s p k))) •
              basisPath (R := R) (PathComplex.cylBridge (Fin.removeNth s p) k)) = 0 := by
        have hsig1 :
            (∑ k : Fin (m + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) ↦ k.val + 1 < j.val),
              ((altSign R k.val * γ (p k)) * (altSign R j.val * δ (p ⟨j.val - 1, by omega⟩))) •
                basisPath (R := R) (Fin.removeNth j (PathComplex.cylBridge p k))) =
            ∑ x ∈ (Finset.univ : Finset (Fin (m + 2))).sigma
              (fun k : Fin (m + 2) ↦
                Finset.univ.filter (fun j : Fin (m + 3) ↦ k.val + 1 < j.val)),
              ((altSign R x.1.val * γ (p x.1)) *
                (altSign R x.2.val * δ (p ⟨x.2.val - 1, by omega⟩))) •
                basisPath (R := R) (Fin.removeNth x.2 (PathComplex.cylBridge p x.1)) :=
          Finset.sum_sigma' (s := Finset.univ)
            (t := fun k : Fin (m + 2) ↦
              Finset.univ.filter (fun j : Fin (m + 3) ↦ k.val + 1 < j.val))
            (f := fun k j ↦ ((altSign R k.val * γ (p k)) *
              (altSign R j.val * δ (p ⟨j.val - 1, by omega⟩))) •
              basisPath (R := R) (Fin.removeNth j (PathComplex.cylBridge p k)))
        have hsig2 :
            (∑ s : Fin (m + 2), ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ k.val < s.val),
              ((altSign R s.val * δ (p s)) * (altSign R k.val * γ (Fin.removeNth s p k))) •
                basisPath (R := R) (PathComplex.cylBridge (Fin.removeNth s p) k)) =
            ∑ y ∈ (Finset.univ : Finset (Fin (m + 2))).sigma
              (fun s : Fin (m + 2) ↦ Finset.univ.filter (fun k : Fin (m + 1) ↦ k.val < s.val)),
              ((altSign R y.1.val * δ (p y.1)) *
                (altSign R y.2.val * γ (Fin.removeNth y.1 p y.2))) •
                basisPath (R := R) (PathComplex.cylBridge (Fin.removeNth y.1 p) y.2) :=
          Finset.sum_sigma' (s := Finset.univ)
            (t := fun s : Fin (m + 2) ↦ Finset.univ.filter (fun k : Fin (m + 1) ↦ k.val < s.val))
            (f := fun s k ↦ ((altSign R s.val * δ (p s)) *
              (altSign R k.val * γ (Fin.removeNth s p k))) •
              basisPath (R := R) (PathComplex.cylBridge (Fin.removeNth s p) k))
        rw [hsig1, hsig2, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
        refine Finset.sum_nbij
          (fun x : Σ _ : Fin (m + 2), Fin (m + 3) ↦
            (⟨⟨x.2.val - 1, by omega⟩,
              ⟨min x.1.val m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩⟩ :
              Σ _ : Fin (m + 2), Fin (m + 1)))
          ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx ⊢
          omega
        · intro x₁ hx₁ x₂ hx₂ h
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
            true_and] at hx₁ hx₂
          have hfst : x₁.2.val - 1 = x₂.2.val - 1 := congrArg (fun z ↦ z.1.val) h
          have hsnd : min x₁.1.val m = min x₂.1.val m := congrArg (fun z ↦ z.2.val) h
          have h1 : x₁.1 = x₂.1 := by ext; omega
          have h2 : x₁.2 = x₂.2 := by ext; omega
          exact Sigma.ext h1 (heq_of_eq h2)
        · intro y hy
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
            true_and] at hy
          refine ⟨⟨y.2.castSucc, y.1.succ⟩, ?_, ?_⟩
          · simp; omega
          · exact Sigma.ext (by ext; simp) (heq_of_eq (by ext; simp; have := y.2.isLt; omega))
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx
          set k' : Fin (m + 1) := ⟨x.1.val, by omega⟩
          set j : Fin (m + 2) := ⟨x.2.val - 1, by omega⟩
          have hkj : k'.val < j.val := by dsimp [k', j]; omega
          have hx1 : x.1 = k'.castSucc := by ext; dsimp [k']
          have hx2 : x.2 = j.succ := by ext; simp [j]; omega
          have hp2 : (⟨min x.1.val m,
              Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (m + 1)) = k' := by
            ext; dsimp [k']; omega
          dsimp only
          rw [hp2, hx1, hx2]
          have hrem : Fin.removeNth j.succ (PathComplex.cylBridge p k'.castSucc) =
              PathComplex.cylBridge (Fin.removeNth j p) k' :=
            removeNth_cylBridge_of_gt p k' j hkj
          have hp1 : Fin.removeNth j p k' = p k'.castSucc := by
            simp [Fin.removeNth, Fin.succAbove, Fin.lt_def, hkj]
          have hmin : min k'.val m = k'.val := by omega
          rw [hrem, hp1, ← neg_smul]
          congr 1
          simp only [Fin.val_succ, Fin.val_castSucc, altSign_succ, hmin]
          ring
      calc
        ((basisPath (R := R) (mapElemPath Sum.inr p) - basisPath (R := R) (mapElemPath Sum.inl p)) +
            (∑ k : Fin (m + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) ↦ j.val < k.val),
              ((altSign R k.val * γ (p k)) *
                (altSign R j.val * δ (p ⟨min j.val (m + 1), by omega⟩))) •
                basisPath (R := R) (Fin.removeNth j (PathComplex.cylBridge p k))) +
            (∑ k : Fin (m + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) ↦ k.val + 1 < j.val),
              ((altSign R k.val * γ (p k)) * (altSign R j.val * δ (p ⟨j.val - 1, by omega⟩))) •
                basisPath (R := R) (Fin.removeNth j (PathComplex.cylBridge p k)))) +
          ((∑ s : Fin (m + 2), ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ k.val < s.val),
              ((altSign R s.val * δ (p s)) * (altSign R k.val * γ (Fin.removeNth s p k))) •
                basisPath (R := R) (PathComplex.cylBridge (Fin.removeNth s p) k)) +
            (∑ s : Fin (m + 2), ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ s.val ≤ k.val),
              ((altSign R s.val * δ (p s)) * (altSign R k.val * γ (Fin.removeNth s p k))) •
                basisPath (R := R) (PathComplex.cylBridge (Fin.removeNth s p) k)))
        _ = (basisPath (R := R) (mapElemPath Sum.inr p) -
              basisPath (R := R) (mapElemPath Sum.inl p)) +
            ((∑ k : Fin (m + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) ↦ j.val < k.val),
                ((altSign R k.val * γ (p k)) *
                  (altSign R j.val * δ (p ⟨min j.val (m + 1), by omega⟩))) •
                  basisPath (R := R) (Fin.removeNth j (PathComplex.cylBridge p k))) +
              (∑ s : Fin (m + 2), ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ s.val ≤ k.val),
                ((altSign R s.val * δ (p s)) * (altSign R k.val * γ (Fin.removeNth s p k))) •
                  basisPath (R := R) (PathComplex.cylBridge (Fin.removeNth s p) k))) +
            ((∑ k : Fin (m + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) ↦ k.val + 1 < j.val),
                ((altSign R k.val * γ (p k)) * (altSign R j.val * δ (p ⟨j.val - 1, by omega⟩))) •
                  basisPath (R := R) (Fin.removeNth j (PathComplex.cylBridge p k))) +
              (∑ s : Fin (m + 2), ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ k.val < s.val),
                ((altSign R s.val * δ (p s)) * (altSign R k.val * γ (Fin.removeNth s p k))) •
                  basisPath (R := R) (PathComplex.cylBridge (Fin.removeNth s p) k))) := by abel
        _ = basisPath (R := R) (mapElemPath Sum.inr p) -
              basisPath (R := R) (mapElemPath Sum.inl p) := by
          rw [hcancel_left, hcancel_right, add_zero, add_zero]

private lemma not_isRegularPath_cylBridge_of_not_regular {V : Type*} {n : ℕ} {p : ElemPath V n}
    (hp : ¬ IsRegularPath p) (k : Fin (n + 1)) :
    ¬ IsRegularPath (PathComplex.cylBridge p k) := by
  simp only [isRegularPath_iff, not_forall, not_ne_iff] at hp
  rcases hp with ⟨j, hj⟩
  intro hreg
  by_cases hjk : j.succ.val ≤ k.val
  · have h := hreg j.castSucc
    have hc1 : j.castSucc.castSucc.val ≤ k.val := by
      simp only [Fin.val_castSucc, Fin.val_succ] at hjk ⊢; omega
    have hc2 : j.castSucc.succ.val ≤ k.val := by
      simp only [Fin.val_castSucc, Fin.val_succ] at hjk ⊢; omega
    rw [PathComplex.cylBridge_of_le p k hc1, PathComplex.cylBridge_of_le p k hc2] at h
    exact h (congrArg Sum.inl hj)
  · have h := hreg j.succ
    have hc1 : k.val < j.succ.castSucc.val := by
      simp only [Fin.val_castSucc, Fin.val_succ] at hjk ⊢; omega
    have hc2 : k.val < j.succ.succ.val := by
      simp only [Fin.val_succ] at hjk ⊢; omega
    rw [PathComplex.cylBridge_of_gt p k hc1, PathComplex.cylBridge_of_gt p k hc2] at h
    have hidx0 : (⟨j.succ.castSucc.val - 1, by omega⟩ : Fin (n + 1)) = j.castSucc := by
      ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
    have hidx1 : (⟨j.succ.succ.val - 1, by omega⟩ : Fin (n + 1)) = j.succ := by
      ext; simp only [Fin.val_succ]; omega
    rw [hidx0, hidx1] at h
    exact h (congrArg Sum.inr hj)

lemma regProj_prismRaw_regProj {V R : Type*} [CommRing R] (γ : V → R) (n : ℕ)
    (x : RawPathModule V R n) :
    regProj (V ⊕ V) R (n + 1) (prismRaw γ n (regProj V R n x)) =
      regProj (V ⊕ V) R (n + 1) (prismRaw γ n x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single p r =>
    have h1 : Finsupp.single p r = r • basisPath (R := R) p :=
      (smul_basisPath r p).symm
    suffices h : regProj (V ⊕ V) R (n + 1) (prismRaw γ n (regProj V R n (basisPath p))) =
        regProj (V ⊕ V) R (n + 1) (prismRaw γ n (basisPath p)) by
      rw [h1]
      simp only [map_smul, h]
    classical
    by_cases hp : IsRegularPath p
    · rw [regProj_basisPath_of_regular hp]
    · rw [regProj_basisPath_of_not_regular hp, map_zero, map_zero, prismRaw_basisPath, map_sum,
        Finset.sum_eq_zero]
      intro k _
      rw [map_smul,
        regProj_basisPath_of_not_regular (not_isRegularPath_cylBridge_of_not_regular hp k),
        smul_zero]

/-- Regular cylinder prism `\tau_n : \mathcal{R}_n(V) \to \mathcal{R}_{n+1}(V \oplus V)`. -/
noncomputable def prismReg {V R : Type*} [CommRing R] (γ : V → R) (n : ℕ) :
    RawPathModule V R n →ₗ[R] RawPathModule (V ⊕ V) R (n + 1) :=
  (regProj (V ⊕ V) R (n + 1)).comp ((prismRaw γ n).comp (regProj V R n))

/-- Lemma 2.5: for all `n ≥ 0` and regular `v \in \mathcal{R}_n^{\mathrm{reg}}(V)`,
`\partial_{n+1}^w(\tau_n(v)) + \tau_{n-1}(\partial_n^w(v)) = v' - v`. -/
theorem lemma_2_5 {V R : Type*} [CommRing R] (δ γ : V → R)
    (hγ : ∀ i : V, δ i * γ i = 1) :
    (∀ x : RawPathModule V R 0,
      regBoundary (Sum.elim δ δ) 0 (prismReg γ 0 x) =
        pushReg Sum.inr 0 x - pushReg Sum.inl 0 x) ∧
    (∀ (m : ℕ) (x : RawPathModule V R (m + 1)),
      regBoundary (Sum.elim δ δ) (m + 1) (prismReg γ (m + 1) x) +
        prismReg γ m (regBoundary δ m x) =
          pushReg Sum.inr (m + 1) x - pushReg Sum.inl (m + 1) x) := by
  rcases lemma_2_5_raw δ γ hγ with ⟨h0, hsucc⟩
  constructor
  · intro x
    simp only [regBoundary_apply, prismReg, pushReg_apply, LinearMap.coe_comp, Function.comp_apply]
    rw [regProj_weightedBoundaryRaw_regProj, h0, map_sub]
  · intro m x
    simp only [regBoundary_apply, prismReg, pushReg_apply, LinearMap.coe_comp, Function.comp_apply]
    rw [regProj_weightedBoundaryRaw_regProj, regProj_idem, regProj_prismRaw_regProj,
      ← regProj_prismRaw_regProj γ m (weightedBoundaryRaw δ m x),
      ← regProj_weightedBoundaryRaw_regProj δ m x,
      regProj_prismRaw_regProj γ m (weightedBoundaryRaw δ m (regProj V R (m + 1) x)),
      ← map_add, hsucc, map_sub]

private lemma mem_cylinderPaths_of_mem_prismRaw_support {V R : Type*} [CommRing R]
    (P : WeightedPathComplex V R) (γ : V → R) {n : ℕ} {x : RawPathModule V R n}
    (hx : ∀ p ∈ x.support, p ∈ P.paths n) {q : ElemPath (V ⊕ V) (n + 1)}
    (hq : q ∈ (prismRaw γ n x).support) :
    q ∈ P.cylinder.paths (n + 1) := by
  classical
  rw [prismRaw, liftPathMap_apply, Finsupp.linearCombination_apply] at hq
  rcases Finset.mem_biUnion.mp (Finsupp.support_sum hq) with ⟨p, hp, hqp⟩
  have hqp' := Finsupp.support_smul hqp
  have hex : ∃ k : Fin (n + 1), q = PathComplex.cylBridge p k := by
    revert hqp'
    refine Finset.induction_on (Finset.univ : Finset (Fin (n + 1))) ?_ ?_
    · intro h
      simp at h
    · intro k s _ ih h
      rw [Finset.sum_insert ‹k ∉ s›] at h
      rcases Finset.mem_union.mp (Finsupp.support_add h) with hk | hs
      · exact ⟨k, Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hk))⟩
      · exact ih hs
  rcases hex with ⟨k, rfl⟩
  exact PathComplex.cylBridge_mem_cylinderPaths P.toPathComplex (hx p hp) k

/-- Prism operator restricted to
`\Omega_n^w(\Pi^\delta) \to \Omega_{n+1}^w({\Pi^\uparrow}^\delta)`. -/
noncomputable def omegaWeightedPrism {V R : Type*} [CommRing R]
    (P : WeightedPathComplex V R) (γ : V → R) (hγ : ∀ i : V, P.weight i * γ i = 1)
    (n : ℕ) :
    omegaWeightedSubmodule P n →ₗ[R] omegaWeightedSubmodule P.cylinder (n + 1) where
  toFun x := ⟨prismReg γ n x.1, by
    classical
    have hx_reg : x.1 ∈ allowedRegularSubmodule P n :=
      omegaWeightedSubmodule_le_allowedRegular P n x.2
    have hx_reg' := (mem_allowedRegularSubmodule_iff P n x.1).mp hx_reg
    have hprism_mem : prismReg γ n x.1 ∈ allowedRegularSubmodule P.cylinder (n + 1) := by
      have heq : prismReg γ n x.1 = regProj (V ⊕ V) R (n + 1) (prismRaw γ n x.1) := by
        simp [prismReg, regProj_eq_self_of_mem_allowedRegular hx_reg]
      rw [heq]
      exact regProj_mem_allowedRegular_of_support P.cylinder fun q hq ↦
        mem_cylinderPaths_of_mem_prismRaw_support P γ (fun p hp ↦ (hx_reg' p hp).2) hq
    refine ⟨hprism_mem, ?_⟩
    rcases lemma_2_5 P.weight γ hγ with ⟨h0, hsucc⟩
    cases n with
    | zero =>
      change regBoundary (Sum.elim P.weight P.weight) 0 (prismReg γ 0 x.1) ∈
        allowedRegularSubmodule P.cylinder 0
      rw [h0]
      exact Submodule.sub_mem _
        (pushReg_mem_allowedRegular P.inrHom 0 hx_reg)
        (pushReg_mem_allowedRegular P.inlHom 0 hx_reg)
    | succ m =>
      have hbd : regBoundary P.cylinder.weight (m + 1) (prismReg γ (m + 1) x.1) =
          (pushReg Sum.inr (m + 1) x.1 - pushReg Sum.inl (m + 1) x.1) -
            prismReg γ m (regBoundary P.weight m x.1) :=
        eq_sub_of_add_eq (hsucc m x.1)
      rw [hbd]
      refine Submodule.sub_mem _
        (Submodule.sub_mem _
          (pushReg_mem_allowedRegular P.inrHom (m + 1) hx_reg)
          (pushReg_mem_allowedRegular P.inlHom (m + 1) hx_reg)) ?_
      have hdx : regBoundary P.weight m x.1 ∈ allowedRegularSubmodule P m := x.2.2
      have hdx' := (mem_allowedRegularSubmodule_iff P m (regBoundary P.weight m x.1)).mp hdx
      have heq2 : prismReg γ m (regBoundary P.weight m x.1) =
          regProj (V ⊕ V) R (m + 1) (prismRaw γ m (regBoundary P.weight m x.1)) := by
        simp [prismReg, regProj_eq_self_of_mem_allowedRegular hdx]
      rw [heq2]
      exact regProj_mem_allowedRegular_of_support P.cylinder fun q hq ↦
        mem_cylinderPaths_of_mem_prismRaw_support P γ (fun p hp ↦ (hdx' p hp).2) hq⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul _ r x.1)

/-- Theorem 2.6 (, chain homotopy): if
`f^\delta \simeq g^\delta : \Pi^\delta \to \Sigma^\delta` are weighted homotopic morphisms and
`\delta_V(i)` is invertible in `R` for all `i \in V`, then `f_*^\delta` and `g_*^\delta` are chain
homotopic morphisms `\Omega_*^w(\Pi^\delta) \to \Omega_*^w(\Sigma^\delta)`. -/
theorem theorem_2_6_chainHomotopy {V W : Type u} {R : Type v} [CommRing R]
    {P : WeightedPathComplex V R} {Q : WeightedPathComplex W R}
    {f g : WeightedPathComplex.Hom P Q}
    (hfg : WeightedHomotopic f g)
    (hunit : ∀ i : V, IsUnit (P.weight i)) :
    Nonempty (Homotopy (weightedPathChainMap g) (weightedPathChainMap f)) := by
  choose u hu using hunit
  let γ : V → R := fun i ↦ (u i)⁻¹.val
  have hγ : ∀ i : V, P.weight i * γ i = 1 := fun i ↦ by
    simp [γ, ← hu i]
  induction hfg with
  | rel f' g' hstep =>
    rcases hstep with ⟨F, hF0, hF1⟩
    let L : ∀ n : ℕ, (weightedPathChainComplex P).X n ⟶ (weightedPathChainComplex Q).X (n + 1) :=
      fun n ↦ ModuleCat.ofHom ((omegaWeightedPush F (n + 1)).comp (omegaWeightedPrism P γ hγ n))
    have hL0 : (weightedPathChainMap g' - weightedPathChainMap f').f 0 =
        L 0 ≫ (weightedPathChainComplex Q).d 1 0 := by
      change (weightedPathChainMap g' - weightedPathChainMap f').f 0 =
        L 0 ≫ (weightedPathChainComplex Q).d (0 + 1) 0
      simp only [weightedPathChainComplex_d, L]
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext ?_)
      change pushReg g' 0 x.1 - pushReg f' 0 x.1 =
        regBoundary Q.weight 0 (pushReg F 1 (prismReg γ 0 x.1))
      rw [regBoundary_pushReg F F.weight_comp 0]
      change pushReg g' 0 x.1 - pushReg f' 0 x.1 =
        pushReg F 0 (regBoundary (Sum.elim P.weight P.weight) 0 (prismReg γ 0 x.1))
      rw [(lemma_2_5 P.weight γ hγ).1 x.1, map_sub]
      have hF0' : (F : V ⊕ V → W) ∘ Sum.inl = f' :=
        congrArg (fun φ : WeightedPathComplex.Hom P Q ↦ (φ : V → W)) hF0
      have hF1' : (F : V ⊕ V → W) ∘ Sum.inr = g' :=
        congrArg (fun φ : WeightedPathComplex.Hom P Q ↦ (φ : V → W)) hF1
      rw [pushReg_comp, pushReg_comp, hF0', hF1']
    have hLsucc : ∀ n : ℕ, (weightedPathChainMap g' - weightedPathChainMap f').f (n + 1) =
        (weightedPathChainComplex P).d (n + 1) n ≫ L n +
          L (n + 1) ≫ (weightedPathChainComplex Q).d (n + 2) (n + 1) := by
      intro n
      change (weightedPathChainMap g' - weightedPathChainMap f').f (n + 1) =
        (weightedPathChainComplex P).d (n + 1) n ≫ L n +
          L (n + 1) ≫ (weightedPathChainComplex Q).d ((n + 1) + 1) (n + 1)
      simp only [weightedPathChainComplex_d, L]
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext ?_)
      change pushReg g' (n + 1) x.1 - pushReg f' (n + 1) x.1 =
        pushReg F (n + 1) (prismReg γ n (regBoundary P.weight n x.1)) +
          regBoundary Q.weight (n + 1) (pushReg F (n + 2) (prismReg γ (n + 1) x.1))
      have hF0' : (F : V ⊕ V → W) ∘ Sum.inl = f' :=
        congrArg (fun φ : WeightedPathComplex.Hom P Q ↦ (φ : V → W)) hF0
      have hF1' : (F : V ⊕ V → W) ∘ Sum.inr = g' :=
        congrArg (fun φ : WeightedPathComplex.Hom P Q ↦ (φ : V → W)) hF1
      have hcomm := regBoundary_pushReg F F.weight_comp (n + 1) (prismReg γ (n + 1) x.1)
      have hsum :
          pushReg F (n + 1) (prismReg γ n (regBoundary P.weight n x.1)) +
            regBoundary Q.weight (n + 1) (pushReg F (n + 2) (prismReg γ (n + 1) x.1)) =
          pushReg F (n + 1) (regBoundary (Sum.elim P.weight P.weight) (n + 1)
            (prismReg γ (n + 1) x.1) + prismReg γ n (regBoundary P.weight n x.1)) := by
        rw [hcomm]
        exact (map_add (pushReg (R := R) F (n + 1)) _ _).symm.trans
          (congrArg (pushReg (R := R) F (n + 1)) (add_comm _ _))
      have h25 := (lemma_2_5 P.weight γ hγ).2 n x.1
      have hpush :
          pushReg F (n + 1) (regBoundary (Sum.elim P.weight P.weight) (n + 1)
            (prismReg γ (n + 1) x.1) + prismReg γ n (regBoundary P.weight n x.1)) =
          pushReg g' (n + 1) x.1 - pushReg f' (n + 1) x.1 := by
        rw [h25, map_sub, pushReg_comp, pushReg_comp, hF0', hF1']
      exact hpush.symm.trans hsum.symm
    let h0 : Homotopy (weightedPathChainMap g' - weightedPathChainMap f') 0 :=
      Homotopy.mkChainComplex (weightedPathChainMap g' - weightedPathChainMap f') L hL0 hLsucc
    refine ⟨(Homotopy.ofEq (sub_add_cancel (weightedPathChainMap g')
      (weightedPathChainMap f'))).symm.trans
      ((h0.add (Homotopy.refl (weightedPathChainMap f'))).trans
        (Homotopy.ofEq (zero_add (weightedPathChainMap f'))))⟩
  | refl f' =>
    exact ⟨Homotopy.refl (weightedPathChainMap f')⟩
  | symm f' g' _ ih =>
    rcases ih with ⟨h⟩
    exact ⟨h.symm⟩
  | trans f' g' k' _ _ ih1 ih2 =>
    rcases ih1 with ⟨h1⟩
    rcases ih2 with ⟨h2⟩
    exact ⟨h2.trans h1⟩

/-- Theorem 2.6: weighted homotopic morphisms `f^\delta \simeq g^\delta`
induce equal homomorphisms
`f_*^\delta = g_*^\delta : H_n^{\mathbf{w}}(\Pi^\delta) \to H_n^{\mathbf{w}}(\Sigma^\delta)`
for every `n ≥ 0` whenever `\delta_V(i)` is invertible in `R` for all `i \in V`. -/
theorem theorem_2_6 {V W : Type u} {R : Type v} [CommRing R]
    {P : WeightedPathComplex V R} {Q : WeightedPathComplex W R}
    {f g : WeightedPathComplex.Hom P Q}
    (hfg : WeightedHomotopic f g)
    (hunit : ∀ i : V, IsUnit (P.weight i))
    (n : ℕ) :
    weightedPathHomologyMap f n = weightedPathHomologyMap g n := by
  rcases theorem_2_6_chainHomotopy hfg hunit with ⟨h⟩
  exact (h.homologyMap_eq n).symm

end PrismAndHomotopyInvariance

end Papers.arxiv_2204_07813
