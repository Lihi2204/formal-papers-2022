module

public import Papers.arxiv_2211_16254.ShiftedEnergyConcavity
public import TauCeti.LinearAlgebra.Matrix.Minor

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Principal Minors of the Shifted Internal Energy Hessian

Formalizes the principal minor analysis of $\mathcal{H} = d^2(\rho u^*)/dz^2$ in Appendix B of
Eric J. Ching, Ryan F. Johnson, and
Andrew D. Kercher, *"Positivity-preserving and entropy-bounded discontinuous Galerkin method for the
chemically reacting, compressible Euler equations. Part I: The one-dimensional case"*
(`arXiv:2211.16254`, *J. Comput. Phys.* 505 (2024) 112881) under standard Lean axioms.

## Main declarations

* `hessian_principalMinor_singleton_nonpos`: first-order principal minors $\mathcal{M}_1 \le 0$.
* `hessian_principalMinor_with_energy_eq_zero`: total-energy minors $\mathcal{M}_l^0 = 0$.
* `hessian_principalMinor_momentum`, `hessian_principalMinor_momentum_sign`: pure momentum minors
  $\mathcal{M}_l^1 = (-1/\rho)^l$ and alternating signs.
* `hessian_principalMinor_species_eq_zero`: pure species minors $\mathcal{M}_l^2 = 0$ ($l \ge 2$).
* `hessian_principalMinor_mixed_multi_species_eq_zero`: mixed minors $\mathcal{M}_l^3 = 0$ with
  $q \ge 2$ distinct species indices.
* `hessian_principalMinor_mixed_single_species`, `hessian_principalMinor_mixed_single_species_sign`,
  `hessian_principalMinor_mixed_two`, `hessian_principalMinor_mixed_three`,
  `hessian_principalMinor_mixed_full_mom`: exact closed form and alternating signs for all mixed
  single-species minors $\mathcal{M}_l^3$ ($q = 1$, arbitrary $d$).

## Source correspondence

* `manuscript_pt1.tex`:
  - Eqs.–: all minor theorems above.

## Formalization Notes

None (Appendix B prints $\mathcal{M}_4^3$ for $l=3$ and "$q \ge 1$" for "$q \ge 2$"; both the
general-$d$ and $q \ge 2$ formulas are proved here).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2211_16254

section HessianPrincipalMinors

variable {d n_s : ℕ} (mix : ThermallyPerfectMixture n_s)

/-- First-order principal minors $\mathcal{M}_1$ of $\mathcal{H}$ are nonpositive. -/
theorem hessian_principalMinor_singleton_nonpos
    {y : State d n_s} (hρ : 0 < density mix y) (idx : Fin (d + n_s + 1)) :
    (shiftedInternalEnergyHessian mix y).principalMinor {idx} ≤ 0 := by
  rw [Matrix.principalMinor_def]
  have h1 : (((shiftedInternalEnergyHessian mix y).submatrix
      (Subtype.val : ({idx} : Finset _) → Fin (d + n_s + 1)) Subtype.val).det) =
      shiftedInternalEnergyHessian mix y idx idx := by
    have hcard : Fintype.card ({idx} : Finset (Fin (d + n_s + 1))) = 1 := Finset.card_singleton idx
    let e : Fin 1 ≃ ({idx} : Finset (Fin (d + n_s + 1))) :=
      (Fintype.equivFinOfCardEq hcard).symm
    rw [← Matrix.det_submatrix_equiv_self e]
    simp [Subsingleton.elim (e 0) ⟨idx, Finset.mem_singleton_self idx⟩]
  rw [h1, shiftedInternalEnergyHessian_apply]
  split_ifs with hp1 hq1 hpq
  · have : 0 ≤ 1 / density mix y := div_nonneg zero_le_one hρ.le
    linarith
  · exact le_rfl
  · exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)) hρ.le
  · exact le_rfl

/-- Principal minors $\mathcal{M}_l^0$ involving the total energy index $\rho e_t$ vanish
(Equation `eq:principal-minor-specific-form-0`). -/
theorem hessian_principalMinor_with_energy_eq_zero
    (y : State d n_s) {s : Finset (Fin (d + n_s + 1))}
    (hs : ⟨d + n_s, by omega⟩ ∈ s) :
    (shiftedInternalEnergyHessian mix y).principalMinor s = 0 := by
  refine Matrix.principalMinor_eq_zero_of_row_eq_zero hs fun j _ ↦ ?_
  have hp1 : ¬ ((⟨d + n_s, by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d := by dsimp; omega
  have hp2 : ¬ ((⟨d + n_s, by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d + n_s := by dsimp; omega
  simp only [shiftedInternalEnergyHessian_apply, hp1, hp2, ↓reduceDIte, ↓reduceIte]

/-- Pure momentum principal minors $\mathcal{M}_l^1 = (-1/\rho)^l$
(Equation `eq:principal-minor-specific-form-1`). -/
theorem hessian_principalMinor_momentum
    (y : State d n_s) {s : Finset (Fin (d + n_s + 1))}
    (hs : ∀ idx ∈ s, (idx : ℕ) < d) :
    (shiftedInternalEnergyHessian mix y).principalMinor s =
      (-(1 / density mix y)) ^ s.card := by
  rw [Matrix.principalMinor_def]
  have hdiag : ((shiftedInternalEnergyHessian mix y).submatrix
      (Subtype.val : s → Fin (d + n_s + 1)) Subtype.val) =
      Matrix.diagonal (fun _ : s ↦ -(1 / density mix y)) := by
    ext p q
    simp only [Matrix.submatrix_apply, shiftedInternalEnergyHessian_apply, Matrix.diagonal_apply]
    have hp : (p.1 : ℕ) < d := hs p.1 p.2
    have hq : (q.1 : ℕ) < d := hs q.1 q.2
    simp only [hp, hq, ↓reduceDIte, Subtype.ext_iff]
  rw [hdiag, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_coe]

/-- Sign of pure momentum principal minors $\mathcal{M}_l^1$ for $\rho > 0$:
nonpositive for odd $l$ and nonnegative for even $l$. -/
theorem hessian_principalMinor_momentum_sign
    {y : State d n_s} (hρ : 0 < density mix y) {s : Finset (Fin (d + n_s + 1))}
    (hs : ∀ idx ∈ s, (idx : ℕ) < d) :
    (Odd s.card → (shiftedInternalEnergyHessian mix y).principalMinor s ≤ 0) ∧
      (Even s.card → 0 ≤ (shiftedInternalEnergyHessian mix y).principalMinor s) := by
  rw [hessian_principalMinor_momentum mix y hs]
  have hpos : 0 ≤ 1 / density mix y := div_nonneg zero_le_one hρ.le
  constructor
  · intro hodd
    rw [hodd.neg_pow]
    exact neg_nonpos.mpr (pow_nonneg hpos _)
  · intro heven
    rw [heven.neg_pow]
    exact pow_nonneg hpos _

/-- Pure species principal minors $\mathcal{M}_l^2$ of order $l \ge 2$ vanish due to repeated rows
(Equation `eq:principal-minor-specific-form-2`). -/
theorem hessian_principalMinor_species_eq_zero
    (y : State d n_s) {s : Finset (Fin (d + n_s + 1))}
    (hs : ∀ idx ∈ s, d ≤ (idx : ℕ) ∧ (idx : ℕ) < d + n_s)
    (hcard : 2 ≤ s.card) :
    (shiftedInternalEnergyHessian mix y).principalMinor s = 0 := by
  rw [Matrix.principalMinor_def]
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hcard
  refine Matrix.det_zero_of_row_eq (i := ⟨p, hp⟩) (j := ⟨q, hq⟩)
    (fun h ↦ hpq (Subtype.ext_iff.mp h)) ?_
  ext r
  simp only [Matrix.submatrix_apply, shiftedInternalEnergyHessian_apply]
  obtain ⟨hp1, hp2⟩ := hs p hp
  obtain ⟨hq1, hq2⟩ := hs q hq
  obtain ⟨hr1, hr2⟩ := hs r.1 r.2
  have hp1' : ¬ (p : ℕ) < d := Nat.not_lt.mpr hp1
  have hq1' : ¬ (q : ℕ) < d := Nat.not_lt.mpr hq1
  have hr1' : ¬ (r.1 : ℕ) < d := Nat.not_lt.mpr hr1
  simp [hp1', hp2, hq1', hq2, hr1', hr2]

private theorem principalMinor_univ_eq_det {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    M.principalMinor Finset.univ = M.det := by
  let e : Fin m ≃ (Finset.univ : Finset (Fin m)) :=
    { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Matrix.principalMinor_def, ← Matrix.det_submatrix_equiv_self e]
  rfl

/-- Mixed momentum-species principal minors $\mathcal{M}_l^3$ containing $q \ge 2$ distinct species
indices vanish due to identical species rows (Equation `eq:principal-minor-specific-form-3`,
general $q \ge 2$). -/
theorem hessian_principalMinor_mixed_multi_species_eq_zero
    (y : State d n_s) {s : Finset (Fin (d + n_s + 1))}
    (hs : ∀ idx ∈ s, (idx : ℕ) < d + n_s)
    {i j : Fin n_s} (hij : i ≠ j)
    (hi : ⟨d + (i : ℕ), by omega⟩ ∈ s)
    (hj : ⟨d + (j : ℕ), by omega⟩ ∈ s) :
    (shiftedInternalEnergyHessian mix y).principalMinor s = 0 := by
  rw [Matrix.principalMinor_def]
  let pi : s := ⟨⟨d + (i : ℕ), by omega⟩, hi⟩
  let pj : s := ⟨⟨d + (j : ℕ), by omega⟩, hj⟩
  have hpij : pi ≠ pj := by
    intro h
    have hv := congrArg (fun x : s ↦ (x.1 : ℕ)) h
    dsimp [pi, pj] at hv
    exact hij (Fin.ext (by omega))
  refine Matrix.det_zero_of_row_eq (i := pi) (j := pj) hpij ?_
  ext r
  simp only [Matrix.submatrix_apply, shiftedInternalEnergyHessian_apply, pi, pj]
  have hi1 : ¬ ((⟨d + (i : ℕ), by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d := by dsimp; omega
  have hi2 : ((⟨d + (i : ℕ), by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d + n_s := by dsimp; omega
  have hj1 : ¬ ((⟨d + (j : ℕ), by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d := by dsimp; omega
  have hj2 : ((⟨d + (j : ℕ), by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d + n_s := by dsimp; omega
  have hr : (r.1 : ℕ) < d + n_s := hs r.1 r.2
  simp [hi1, hi2, hj1, hj2, hr]

private theorem det_updateRow_add_linear_comb {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (r : Fin m) (t : Finset (Fin m)) (hr : r ∉ t) (c : Fin m → ℝ) :
    (Matrix.updateRow M r (M r + ∑ k ∈ t, c k • M k)).det = M.det := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hra : r ≠ a := fun h ↦ hr (h ▸ Finset.mem_insert_self a s)
    have hrs' : r ∉ s := fun h ↦ hr (Finset.mem_insert_of_mem h)
    have hupd : Matrix.updateRow M r (M r + ∑ k ∈ insert a s, c k • M k) =
        Matrix.updateRow (Matrix.updateRow M r (M r + ∑ k ∈ s, c k • M k)) r
          ((Matrix.updateRow M r (M r + ∑ k ∈ s, c k • M k)) r +
            c a • (Matrix.updateRow M r (M r + ∑ k ∈ s, c k • M k)) a) := by
      ext p q
      simp only [Matrix.updateRow_apply, Pi.add_apply, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul]
      by_cases hp : p = r
      · subst hp
        simp only [↓reduceIte, hra.symm, Finset.sum_insert ha]
        ring
      · simp only [hp, ↓reduceIte]
    rw [hupd, Matrix.det_updateRow_add_smul_self _ hra, ih hrs']

/-- Exact closed-form evaluation of mixed momentum-species principal minors $\mathcal{M}_l^3$ with
$q = 1$ species and an arbitrary subset $S_{\mathrm{mom}} \subseteq \mathrm{Fin}\ d$ of momentum
directions ($l = |S_{\mathrm{mom}}| + 1$):
$\mathcal{M}_l^3 = (-1/\rho)^{|S_{\mathrm{mom}}|} \bigl(-(|v|^2 - \sum_{k \in S_{\mathrm{mom}}}
v_k^2) / \rho\bigr)$ (Equation `eq:principal-minor-specific-form-3`, general $d$ and $q = 1$). -/
theorem hessian_principalMinor_mixed_single_species
    (y : State d n_s) (sMom : Finset (Fin d)) (i : Fin n_s) :
    (shiftedInternalEnergyHessian mix y).principalMinor
      ((sMom.image (fun k : Fin d ↦ (⟨(k : ℕ), by omega⟩ : Fin (d + n_s + 1)))) ∪
        {⟨d + (i : ℕ), by omega⟩}) =
      (-(1 / density mix y)) ^ sMom.card *
        (-((∑ m : Fin d, velocity mix y m ^ 2) - ∑ k ∈ sMom, velocity mix y k ^ 2) /
          density mix y) := by
  let eMom : Fin sMom.card ↪ Fin d := (sMom.orderEmbOfFin rfl).toEmbedding
  have hmapMom : Finset.univ.map eMom = sMom := Finset.map_orderEmbOfFin_univ sMom rfl
  let embFun : Fin (sMom.card + 1) → Fin (d + n_s + 1) := fun r ↦
    if h : (r : ℕ) < sMom.card then ⟨(eMom ⟨(r : ℕ), h⟩ : ℕ), by omega⟩
    else ⟨d + (i : ℕ), by omega⟩
  let emb : Fin (sMom.card + 1) ↪ Fin (d + n_s + 1) :=
    ⟨embFun,
      fun a b hab ↦ by
        dsimp only [embFun] at hab
        split_ifs at hab with ha hb hb
        · have hv := congrArg Fin.val hab
          dsimp at hv
          have heq : eMom ⟨(a : ℕ), ha⟩ = eMom ⟨(b : ℕ), hb⟩ := Fin.ext hv
          have hinj := congrArg Fin.val (eMom.injective heq)
          exact Fin.ext hinj
        · have hv := congrArg Fin.val hab; dsimp at hv; omega
        · have hv := congrArg Fin.val hab; dsimp at hv; omega
        · ext; omega⟩
  have hcoe : ∀ r, emb r = embFun r := fun _ ↦ rfl
  have he_last : emb (Fin.last sMom.card) = ⟨d + (i : ℕ), by omega⟩ := by
    rw [hcoe]
    dsimp only [embFun]
    split_ifs with h
    · simp at h
    · rfl
  have he_cast : ∀ r : Fin sMom.card, emb (Fin.castSucc r) = ⟨(eMom r : ℕ), by omega⟩ := by
    intro r
    rw [hcoe]
    dsimp only [embFun]
    split_ifs with h
    · simp [Fin.eta]
    · exact absurd r.2 h
  have hmap : (Finset.univ : Finset (Fin (sMom.card + 1))).map emb =
      (sMom.image (fun k : Fin d ↦ (⟨(k : ℕ), by omega⟩ : Fin (d + n_s + 1)))) ∪
        {⟨d + (i : ℕ), by omega⟩} := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
      Finset.mem_singleton]
    constructor
    · rintro ⟨r, rfl⟩
      induction r using Fin.lastCases with
      | last => right; rw [he_last]
      | cast u =>
        left
        refine ⟨eMom u, ?_, ?_⟩
        · have hu : eMom u ∈ Finset.univ.map eMom := Finset.mem_map_of_mem eMom (Finset.mem_univ _)
          rw [hmapMom] at hu
          exact hu
        · rw [he_cast u]
    · rintro (⟨k, hk, rfl⟩ | rfl)
      · rw [← hmapMom] at hk
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hk
        exact ⟨Fin.castSucc u, he_cast u⟩
      · exact ⟨Fin.last sMom.card, he_last⟩
  rw [← hmap, ← Matrix.principalMinor_submatrix, principalMinor_univ_eq_det]
  set M := (shiftedInternalEnergyHessian mix y).submatrix emb emb
  let momIdx : Finset (Fin (sMom.card + 1)) :=
    Finset.univ.image (Fin.castSucc : Fin sMom.card → Fin (sMom.card + 1))
  have hlast_not_mem : Fin.last sMom.card ∉ momIdx := by
    simp only [momIdx, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_last]
    rintro ⟨r, hr⟩
    omega
  let c : Fin (sMom.card + 1) → ℝ := fun r ↦
    if h : (r : ℕ) < sMom.card then velocity mix y (eMom ⟨(r : ℕ), h⟩) else 0
  have hdet_eq := det_updateRow_add_linear_comb M (Fin.last sMom.card) momIdx hlast_not_mem c
  set M' := Matrix.updateRow M (Fin.last sMom.card)
    (M (Fin.last sMom.card) + ∑ k ∈ momIdx, c k • M k)
  rw [← hdet_eq, ← Matrix.det_submatrix_equiv_self finSumFinEquiv M']
  let A : Matrix (Fin sMom.card) (Fin sMom.card) ℝ :=
    Matrix.diagonal (fun _ : Fin sMom.card ↦ -(1 / density mix y))
  let B : Matrix (Fin sMom.card) (Fin 1) ℝ := fun r _ ↦ velocity mix y (eMom r) / density mix y
  let D : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦
    -((∑ k : Fin d, velocity mix y k ^ 2) - ∑ k ∈ sMom, velocity mix y k ^ 2) / density mix y
  have hblock : M'.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks A B 0 D := by
    have hsum_cast : (∑ k ∈ momIdx, c k • M k) =
        ∑ r : Fin sMom.card, velocity mix y (eMom r) • M (Fin.castSucc r) := by
      rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castSucc_injective sMom.card h)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [c, r.2]
    ext p q
    rcases p with p1 | p2 <;> rcases q with q1 | q2
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, Matrix.fromBlocks_apply₁₁, A,
        Matrix.diagonal_apply]
      have hp_eq : (Fin.castAdd 1 p1 : Fin (sMom.card + 1)) = Fin.castSucc p1 := rfl
      have hq_eq : (Fin.castAdd 1 q1 : Fin (sMom.card + 1)) = Fin.castSucc q1 := rfl
      have hne : Fin.castSucc p1 ≠ Fin.last sMom.card := Fin.castSucc_ne_last p1
      rw [hp_eq, hq_eq]
      simp only [M', Matrix.updateRow_apply, hne, ↓reduceIte, M, Matrix.submatrix_apply, he_cast]
      have hp_lt : (eMom p1 : ℕ) < d := (eMom p1).2
      have hq_lt : (eMom q1 : ℕ) < d := (eMom q1).2
      simp only [shiftedInternalEnergyHessian_apply, hp_lt, hq_lt, ↓reduceDIte]
      by_cases hpq : p1 = q1
      · subst hpq; simp
      · have hne2 : (⟨(eMom p1 : ℕ), by omega⟩ : Fin (d + n_s + 1)) ≠
            ⟨(eMom q1 : ℕ), by omega⟩ := by
          intro h; apply hpq
          exact eMom.injective (Fin.ext (Fin.mk.inj h))
        simp [hpq, hne2]
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Matrix.fromBlocks_apply₁₂]
      have hp_eq : (Fin.castAdd 1 p1 : Fin (sMom.card + 1)) = Fin.castSucc p1 := rfl
      have hq_eq : (Fin.natAdd sMom.card q2 : Fin (sMom.card + 1)) = Fin.last sMom.card :=
        Fin.ext (by simp)
      have hne : Fin.castSucc p1 ≠ Fin.last sMom.card := Fin.castSucc_ne_last p1
      rw [hp_eq, hq_eq]
      simp only [M', Matrix.updateRow_apply, hne, ↓reduceIte, M, Matrix.submatrix_apply,
        he_cast, he_last]
      have hp_lt : (eMom p1 : ℕ) < d := (eMom p1).2
      have hi1 : ¬ ((⟨d + (i : ℕ), by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d := by dsimp; omega
      have hi2 : ((⟨d + (i : ℕ), by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d + n_s := by dsimp; omega
      simp [shiftedInternalEnergyHessian_apply, hp_lt, hi1, hi2, B]
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hp_eq : (Fin.natAdd sMom.card p2 : Fin (sMom.card + 1)) = Fin.last sMom.card :=
        Fin.ext (by simp)
      have hq_eq : (Fin.castAdd 1 q1 : Fin (sMom.card + 1)) = Fin.castSucc q1 := rfl
      rw [hp_eq, hq_eq]
      simp only [M', Matrix.updateRow_self, Pi.add_apply, hsum_cast, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, M, Matrix.submatrix_apply, he_last, he_cast]
      have hi1 : ¬ ((⟨d + (i : ℕ), by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d := by dsimp; omega
      have hi2 : ((⟨d + (i : ℕ), by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d + n_s := by dsimp; omega
      have hq_lt : (eMom q1 : ℕ) < d := (eMom q1).2
      have hlast_entry :
          shiftedInternalEnergyHessian mix y ⟨d + (i : ℕ), by omega⟩
            ⟨(eMom q1 : ℕ), by omega⟩ = velocity mix y (eMom q1) / density mix y := by
        simp [shiftedInternalEnergyHessian_apply, hi1, hi2, hq_lt]
      rw [hlast_entry]
      have hcol : (∑ r : Fin sMom.card, velocity mix y (eMom r) *
          shiftedInternalEnergyHessian mix y ⟨(eMom r : ℕ), by omega⟩
            ⟨(eMom q1 : ℕ), by omega⟩) =
          -(velocity mix y (eMom q1) / density mix y) := by
        rw [Finset.sum_eq_single q1]
        · simp only [shiftedInternalEnergyHessian_apply, hq_lt, ↓reduceDIte, ↓reduceIte]
          ring
        · intro r _ hr
          have hr_lt : (eMom r : ℕ) < d := (eMom r).2
          have hne : (⟨(eMom r : ℕ), by omega⟩ : Fin (d + n_s + 1)) ≠
              ⟨(eMom q1 : ℕ), by omega⟩ := by
            intro h; apply hr
            exact eMom.injective (Fin.ext (Fin.mk.inj h))
          simp [shiftedInternalEnergyHessian_apply, hr_lt, hq_lt, hne]
        · intro hm; exact absurd (Finset.mem_univ q1) hm
      rw [hcol]
      ring
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₂]
      have hp_eq : (Fin.natAdd sMom.card p2 : Fin (sMom.card + 1)) = Fin.last sMom.card :=
        Fin.ext (by simp)
      have hq_eq : (Fin.natAdd sMom.card q2 : Fin (sMom.card + 1)) = Fin.last sMom.card :=
        Fin.ext (by simp)
      rw [hp_eq, hq_eq]
      simp only [M', Matrix.updateRow_self, Pi.add_apply, hsum_cast, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, M, Matrix.submatrix_apply, he_last, he_cast]
      have hi1 : ¬ ((⟨d + (i : ℕ), by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d := by dsimp; omega
      have hi2 : ((⟨d + (i : ℕ), by omega⟩ : Fin (d + n_s + 1)) : ℕ) < d + n_s := by dsimp; omega
      have hlast_entry :
          shiftedInternalEnergyHessian mix y ⟨d + (i : ℕ), by omega⟩
            ⟨d + (i : ℕ), by omega⟩ =
            -(∑ k : Fin d, velocity mix y k ^ 2) / density mix y := by
        simp [shiftedInternalEnergyHessian_apply, hi1, hi2]
      have hmap_sum : (∑ r : Fin sMom.card, velocity mix y (eMom r) ^ 2) =
          ∑ k ∈ sMom, velocity mix y k ^ 2 := by
        simpa [hmapMom] using (Finset.sum_map Finset.univ eMom (fun k ↦ velocity mix y k ^ 2)).symm
      have hsum_terms : (∑ r : Fin sMom.card, velocity mix y (eMom r) *
          shiftedInternalEnergyHessian mix y ⟨(eMom r : ℕ), by omega⟩
            ⟨d + (i : ℕ), by omega⟩) =
          (∑ k ∈ sMom, velocity mix y k ^ 2) / density mix y := by
        rw [← hmap_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hr_lt : (eMom r : ℕ) < d := (eMom r).2
        simp [shiftedInternalEnergyHessian_apply, hr_lt, hi1, hi2]
        ring
      rw [hlast_entry, hsum_terms]
      dsimp only [D]
      ring
  rw [hblock, Matrix.det_fromBlocks_zero₂₁]
  have hAdet : A.det = (-(1 / density mix y)) ^ sMom.card := by
    simp [A, Matrix.det_diagonal]
  have hDdet : D.det =
      -((∑ k : Fin d, velocity mix y k ^ 2) - ∑ k ∈ sMom, velocity mix y k ^ 2) /
        density mix y := by
    rw [Matrix.det_fin_one]
  rw [hAdet, hDdet]

/-- Sign of mixed single-species principal minors $\mathcal{M}_l^3$ ($q = 1$,
$l = |S_{\mathrm{mom}}| + 1$) for $\rho > 0$: nonnegative when $l$ is even and nonpositive when
$l$ is odd. -/
theorem hessian_principalMinor_mixed_single_species_sign
    {y : State d n_s} (hρ : 0 < density mix y) (sMom : Finset (Fin d)) (i : Fin n_s) :
    let s : Finset (Fin (d + n_s + 1)) :=
      (sMom.image (fun k : Fin d ↦ (⟨(k : ℕ), by omega⟩ : Fin (d + n_s + 1)))) ∪
        {⟨d + (i : ℕ), by omega⟩}
    (Odd sMom.card → 0 ≤ (shiftedInternalEnergyHessian mix y).principalMinor s) ∧
      (Even sMom.card → (shiftedInternalEnergyHessian mix y).principalMinor s ≤ 0) := by
  intro s
  rw [hessian_principalMinor_mixed_single_species mix y sMom i]
  have hrem_nn : 0 ≤ (∑ m : Fin d, velocity mix y m ^ 2) - ∑ k ∈ sMom, velocity mix y k ^ 2 := by
    have hle : ∑ k ∈ sMom, velocity mix y k ^ 2 ≤ ∑ m : Fin d, velocity mix y m ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun m ↦ sq_nonneg _
    linarith
  have hfac_nonpos :
      -((∑ m : Fin d, velocity mix y m ^ 2) - ∑ k ∈ sMom, velocity mix y k ^ 2) /
        density mix y ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrem_nn) hρ.le
  have hρpos : 0 ≤ 1 / density mix y := div_nonneg zero_le_one hρ.le
  constructor
  · intro hodd
    have hpow : (-(1 / density mix y)) ^ sMom.card ≤ 0 := by
      rw [hodd.neg_pow]
      exact neg_nonpos.mpr (pow_nonneg hρpos _)
    exact mul_nonneg_of_nonpos_of_nonpos hpow hfac_nonpos
  · intro heven
    have hpow : 0 ≤ (-(1 / density mix y)) ^ sMom.card := by
      rw [heven.neg_pow]
      exact pow_nonneg hρpos _
    exact mul_nonpos_of_nonneg_of_nonpos hpow hfac_nonpos

/-- Mixed momentum-species principal minor of order $2$
(Equation `eq:principal-minor-specific-form-3`, $q = 1, l = 2$). -/
theorem hessian_principalMinor_mixed_two
    (y : State d n_s) (k : Fin d) (i : Fin n_s) :
    (shiftedInternalEnergyHessian mix y).principalMinor
      ({⟨(k : ℕ), by omega⟩, ⟨d + (i : ℕ), by omega⟩} : Finset (Fin (d + n_s + 1))) =
      ((∑ m : Fin d, velocity mix y m ^ 2) - velocity mix y k ^ 2) / density mix y ^ 2 := by
  have hset :
      (({k} : Finset (Fin d)).image
        (fun m : Fin d ↦ (⟨(m : ℕ), by omega⟩ : Fin (d + n_s + 1)))) ∪
          {⟨d + (i : ℕ), by omega⟩} =
        ({⟨(k : ℕ), by omega⟩, ⟨d + (i : ℕ), by omega⟩} : Finset (Fin (d + n_s + 1))) := by
    ext x; simp
  have h := hessian_principalMinor_mixed_single_species mix y {k} i
  rw [hset] at h
  rw [h]
  simp only [Finset.card_singleton, pow_one, Finset.sum_singleton]
  ring

/-- Mixed momentum-species principal minor of order $3$ for distinct momentum directions $j \ne k$
(Equation `eq:principal-minor-specific-form-3`, $q = 1, l = 3$). -/
theorem hessian_principalMinor_mixed_three
    (y : State d n_s) {j k : Fin d} (hjk : j ≠ k) (i : Fin n_s) :
    (shiftedInternalEnergyHessian mix y).principalMinor
      ({⟨(j : ℕ), by omega⟩, ⟨(k : ℕ), by omega⟩, ⟨d + (i : ℕ), by omega⟩} :
        Finset (Fin (d + n_s + 1))) =
      -((∑ m : Fin d, velocity mix y m ^ 2) - velocity mix y j ^ 2 - velocity mix y k ^ 2) /
        density mix y ^ 3 := by
  have hset :
      (({j, k} : Finset (Fin d)).image
        (fun m : Fin d ↦ (⟨(m : ℕ), by omega⟩ : Fin (d + n_s + 1)))) ∪
          {⟨d + (i : ℕ), by omega⟩} =
        ({⟨(j : ℕ), by omega⟩, ⟨(k : ℕ), by omega⟩, ⟨d + (i : ℕ), by omega⟩} :
          Finset (Fin (d + n_s + 1))) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨m, rfl | rfl, rfl⟩ | rfl)
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    · rintro (rfl | rfl | rfl)
      · left; exact ⟨j, Or.inl rfl, rfl⟩
      · left; exact ⟨k, Or.inr rfl, rfl⟩
      · right; rfl
  have h := hessian_principalMinor_mixed_single_species mix y {j, k} i
  rw [hset, Finset.card_pair hjk, Finset.sum_pair hjk] at h
  rw [h]
  ring

/-- Mixed principal minor $\mathcal{M}_{d+1}^3$ including all $d$ momentum indices and one
species index vanishes because $R_{d+1} = -\sum_{k=1}^d v_k R_k$
(Equation `eq:principal-minor-specific-form-3`, $q = 1, l = d + 1$). -/
theorem hessian_principalMinor_mixed_full_mom
    (y : State d n_s) (i : Fin n_s) :
    (shiftedInternalEnergyHessian mix y).principalMinor
      ((Finset.univ.image (fun k : Fin d ↦
        (⟨(k : ℕ), by omega⟩ : Fin (d + n_s + 1)))) ∪
        {⟨d + (i : ℕ), by omega⟩}) = 0 := by
  rw [hessian_principalMinor_mixed_single_species mix y Finset.univ i, sub_self, neg_zero, zero_div,
    mul_zero]

end HessianPrincipalMinors

end Papers.arxiv_2211_16254
