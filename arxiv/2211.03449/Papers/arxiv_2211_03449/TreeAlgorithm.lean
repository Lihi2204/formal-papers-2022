module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Ali Sedaghat, Ali Bereyhi, Saba
   Asaad, Ralf R. Mueller, "How to Coordinate Edge Devices for Over-the-Air Federated
   Learning?", arXiv:2211.03449 (v2), https://arxiv.org/abs/2211.03449. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03449.Defs
public import Papers.arxiv_2211_03449.ZF
public import Papers.arxiv_2211_03449.MMSESubset

/-!
# Tree-Based Subset Search and Rank-1 Inverse Downdate for AZF and AMMSE

Formalization of the feasible-subset tree structure, leaf optimality, Hager rank-1 matrix inverse
downdate for single-device removal, greedy tree search algorithms (AZF and AMMSE), and the
`L (L + 1) / 2` worst-case subset evaluation complexity bound.

## Main declarations

* `Papers.«arxiv-2211.03449».submatrixInvDowndate`,
  `Papers.«arxiv-2211.03449».inv_submatrix_eq_downdate`,
  `Papers.«arxiv-2211.03449».subsetReceiver_erase_downdate`: Hager (1989) rank-1 inverse downdate
  for principal submatrices and the resulting rank-1 receiver update upon removing one device.
* `Papers.«arxiv-2211.03449».IsMinimalFeasible`,
  `Papers.«arxiv-2211.03449».exists_minimalFeasible_opt`,
  `Papers.«arxiv-2211.03449».treeParent`,
  `Papers.«arxiv-2211.03449».card_lt_treeParent`: feasible-subset tree parent map, strict
  cardinality ascent to `Finset.univ`, and minimal-leaf optimality under subset monotonicity.
* `Papers.«arxiv-2211.03449».greedyTreeSearch`,
  `Papers.«arxiv-2211.03449».greedyTreeSearch_checks_le`,
  `Papers.«arxiv-2211.03449».azfSearch`,
  `Papers.«arxiv-2211.03449».ammseSearch`: greedy tree search algorithms for approximate ZF (AZF)
  and approximate MMSE (AMMSE) with feasibility, cost descent, and `L (L + 1) / 2` complexity.

## Source correspondence

Corresponds to `CoordinationOTAFL.tex` (`arXiv:2211.03449v2`),
Sections IV-B, IV-C, and VI-B (`sec:treeZF`, `ammse_sec`).
-/

public section

namespace Papers.arxiv_2211_03449

open Matrix
open scoped ComplexOrder InnerProductSpace

section HagerRankOneDowndate

private lemma sum_subtype_ne_eq_sub {S : Type*} [Fintype S] [DecidableEq S]
    (r : S) (f : S → ℂ) :
    (∑ j : {x : S // x ≠ r}, f j.1) = (∑ x : S, f x) - f r := by
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun x : S ↦ x = r) f
  have huniq :
      (∑ x ∈ @Finset.univ {x : S // x = r} (Subtype.fintype fun x : S ↦ x = r), f x.1) = f r := by
    rw [Subsingleton.elim (Subtype.fintype fun x : S ↦ x = r) (Fintype.subtypeEq r)]
    exact (Fintype.sum_unique (fun x : {x : S // x = r} ↦ f x.1)).trans
      (congrArg (fun x : {x : S // x = r} ↦ f x.1) (Subsingleton.elim default ⟨r, rfl⟩))
  exact eq_sub_of_add_eq'
    ((congrArg (· + ∑ j : {x : S // x ≠ r}, f j.1) huniq).symm.trans hsplit)

/-- Hager (1989) rank-1 inverse downdate matrix for deleting row and column `r` from `M`:
`(M_{S \ {r}, S \ {r}})⁻¹_{i, j} = (M⁻¹)_{i, j} - (M⁻¹)_{i, r} (M⁻¹)_{r, j} / (M⁻¹)_{r, r}`. -/
noncomputable def submatrixInvDowndate {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℂ) (r : S) :
    Matrix {x : S // x ≠ r} {x : S // x ≠ r} ℂ :=
  Matrix.of fun i j ↦ M⁻¹ i.1 j.1 - M⁻¹ i.1 r * M⁻¹ r j.1 / M⁻¹ r r

lemma submatrixInvDowndate_def {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℂ) (r : S) :
    submatrixInvDowndate M r =
      Matrix.of fun i j ↦ M⁻¹ i.1 j.1 - M⁻¹ i.1 r * M⁻¹ r j.1 / M⁻¹ r r := by
  rfl

@[simp]
lemma submatrixInvDowndate_apply {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℂ) (r : S) (i j : {x : S // x ≠ r}) :
    submatrixInvDowndate M r i j = M⁻¹ i.1 j.1 - M⁻¹ i.1 r * M⁻¹ r j.1 / M⁻¹ r r := by
  rfl

/-- Right-inverse identity `(M.submatrix (↑) (↑)) * submatrixInvDowndate M r = 1` whenever `M` is
invertible and `(M⁻¹)_{r, r} ≠ 0` (Hager 1989). -/
theorem submatrix_mul_submatrixInvDowndate
    {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℂ} (hM : IsUnit M) {r : S} (hdiag : M⁻¹ r r ≠ 0) :
    M.submatrix (↑) (↑) * submatrixInvDowndate M r = 1 := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  ext i k
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, submatrixInvDowndate_apply,
    Matrix.one_apply]
  let f : S → ℂ := fun x ↦ M i.1 x * (M⁻¹ x k.1 - M⁻¹ x r * M⁻¹ r k.1 / M⁻¹ r r)
  have hfr : f r = 0 := by
    dsimp [f]
    rw [mul_div_cancel_left₀ _ hdiag, sub_self, mul_zero]
  change ∑ j : {x : S // x ≠ r}, f j.1 = if i = k then 1 else 0
  rw [sum_subtype_ne_eq_sub r f, hfr, sub_zero]
  have hsub_fn :
      (∑ x : S, (M i.1 x * M⁻¹ x k.1 - M i.1 x * M⁻¹ x r * (M⁻¹ r k.1 / M⁻¹ r r))) =
        (∑ x : S, M i.1 x * M⁻¹ x k.1) -
          ∑ x : S, M i.1 x * M⁻¹ x r * (M⁻¹ r k.1 / M⁻¹ r r) :=
    Finset.sum_sub_distrib (fun x : S ↦ M i.1 x * M⁻¹ x k.1)
      (fun x : S ↦ M i.1 x * M⁻¹ x r * (M⁻¹ r k.1 / M⁻¹ r r))
  have hsum :
      ∑ x : S, f x =
        (∑ x : S, M i.1 x * M⁻¹ x k.1) -
          (∑ x : S, M i.1 x * M⁻¹ x r) * (M⁻¹ r k.1 / M⁻¹ r r) := by
    calc
      ∑ x : S, f x
        = ∑ x : S, (M i.1 x * M⁻¹ x k.1 - M i.1 x * M⁻¹ x r * (M⁻¹ r k.1 / M⁻¹ r r)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          dsimp [f]
          ring
      _ = (∑ x : S, M i.1 x * M⁻¹ x k.1) -
            ∑ x : S, M i.1 x * M⁻¹ x r * (M⁻¹ r k.1 / M⁻¹ r r) := hsub_fn
      _ = (∑ x : S, M i.1 x * M⁻¹ x k.1) -
            (∑ x : S, M i.1 x * M⁻¹ x r) * (M⁻¹ r k.1 / M⁻¹ r r) := by
          rw [← Finset.sum_mul]
  have h1 : (∑ x : S, M i.1 x * M⁻¹ x k.1) = (1 : Matrix S S ℂ) i.1 k.1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hMM i.1) k.1
  have h2 : (∑ x : S, M i.1 x * M⁻¹ x r) = (1 : Matrix S S ℂ) i.1 r := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hMM i.1) r
  rw [hsum, h1, h2]
  simp [Matrix.one_apply, i.2, Subtype.ext_iff]

/-- Principal submatrix invertibility under `IsUnit M` and `M⁻¹ r r ≠ 0`. -/
theorem isUnit_submatrix_of_inv_diag_ne_zero
    {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℂ} (hM : IsUnit M) {r : S} (hdiag : M⁻¹ r r ≠ 0) :
    IsUnit (M.submatrix (↑) (↑) : Matrix {x : S // x ≠ r} {x : S // x ≠ r} ℂ) := by
  have hmul := submatrix_mul_submatrixInvDowndate hM hdiag
  exact ⟨⟨M.submatrix (↑) (↑), submatrixInvDowndate M r, hmul,
    mul_eq_one_comm.mp hmul⟩, rfl⟩

/-- Hager (1989) rank-1 inverse downdate identity
`(M.submatrix (↑) (↑))⁻¹ = submatrixInvDowndate M r`. -/
theorem inv_submatrix_eq_downdate
    {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℂ} (hM : IsUnit M) {r : S} (hdiag : M⁻¹ r r ≠ 0) :
    (M.submatrix (↑) (↑) : Matrix {x : S // x ≠ r} {x : S // x ≠ r} ℂ)⁻¹ =
      submatrixInvDowndate M r :=
  Matrix.inv_eq_right_inv (submatrix_mul_submatrixInvDowndate hM hdiag)

private lemma inv_submatrix_apply
    {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℂ} (hM : IsUnit M) {r : S} (hdiag : M⁻¹ r r ≠ 0)
    (i j : {x : S // x ≠ r}) :
    (M.submatrix (↑) (↑) : Matrix {x : S // x ≠ r} {x : S // x ≠ r} ℂ)⁻¹ i j =
      M⁻¹ i.1 j.1 - M⁻¹ i.1 r * M⁻¹ r j.1 / M⁻¹ r r := by
  rw [inv_submatrix_eq_downdate hM hdiag, submatrixInvDowndate_apply]

/-- For a positive-definite Hermitian matrix `M`, every diagonal entry of `M⁻¹` is nonzero. -/
theorem inv_diag_ne_zero_of_posDef
    {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℂ} (hpos : M.PosDef) (r : S) :
    M⁻¹ r r ≠ 0 := by
  have hinv : M⁻¹.PosDef := hpos.inv
  have hv : (Finsupp.single r (1 : ℂ)) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hpos_entry :
      (0 : ℂ) < (Finsupp.single r (1 : ℂ)).sum fun i xi ↦
        (Finsupp.single r (1 : ℂ)).sum fun j xj ↦ star xi * M⁻¹ i j * xj :=
    hinv.2 hv
  simp only [Finsupp.sum_single_index, star_zero, zero_mul, mul_zero, star_one, one_mul,
    mul_one] at hpos_entry
  intro h0
  rw [h0] at hpos_entry
  exact lt_irrefl (0 : ℂ) hpos_entry

/-- Principal submatrix invertibility and rank-1 inverse downdate for positive-definite `M`. -/
theorem inv_submatrix_of_posDef
    {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℂ} (hpos : M.PosDef) (r : S) :
    IsUnit (M.submatrix (↑) (↑) : Matrix {x : S // x ≠ r} {x : S // x ≠ r} ℂ) ∧
      (M.submatrix (↑) (↑) : Matrix {x : S // x ≠ r} {x : S // x ≠ r} ℂ)⁻¹ =
        submatrixInvDowndate M r :=
  ⟨isUnit_submatrix_of_inv_diag_ne_zero hpos.isUnit (inv_diag_ne_zero_of_posDef hpos r),
    inv_submatrix_eq_downdate hpos.isUnit (inv_diag_ne_zero_of_posDef hpos r)⟩

section SubsetReceiverDowndate

variable {N L : ℕ}

private def eraseEquiv (S : Finset (Fin L)) (r : S) :
    {x : S // x ≠ r} ≃ S.erase r.1 where
  toFun x := ⟨x.1.1, Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr x.2, x.1.2⟩⟩
  invFun y := ⟨⟨y.1, Finset.mem_of_mem_erase y.2⟩,
    fun hEq ↦ (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val hEq)⟩
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl

/-- Entrywise rank-1 inverse downdate for `gramConj h S + reg • 1` when deleting element
`r : S`. -/
theorem gramConj_add_smul_erase_inv_apply
    (h : Fin L → EuclideanSpace ℂ (Fin N)) (reg : ℝ) (S : Finset (Fin L)) (r : S)
    (hM : IsUnit (gramConj h S + (reg : ℂ) • (1 : Matrix S S ℂ)))
    (hdiag : (gramConj h S + (reg : ℂ) • (1 : Matrix S S ℂ))⁻¹ r r ≠ 0)
    (y z : S.erase r.1) :
    let M := gramConj h S + (reg : ℂ) • (1 : Matrix S S ℂ)
    let M' := gramConj h (S.erase r.1) + (reg : ℂ) • (1 : Matrix (S.erase r.1) (S.erase r.1) ℂ)
    let yS : S := ⟨y.1, Finset.mem_of_mem_erase y.2⟩
    let zS : S := ⟨z.1, Finset.mem_of_mem_erase z.2⟩
    M'⁻¹ y z = M⁻¹ yS zS - M⁻¹ yS r * M⁻¹ r zS / M⁻¹ r r := by
  dsimp only
  let M := gramConj h S + (reg : ℂ) • (1 : Matrix S S ℂ)
  let M' := gramConj h (S.erase r.1) + (reg : ℂ) • (1 : Matrix (S.erase r.1) (S.erase r.1) ℂ)
  let e := eraseEquiv S r
  let B' : Matrix (S.erase r.1) (S.erase r.1) ℂ :=
    (submatrixInvDowndate M r).submatrix e.symm e.symm
  have hmul : M' * B' = 1 := by
    have hsub : M' = (M.submatrix (↑) (↑)).submatrix e.symm e.symm := by
      ext a b
      simp only [M, M', e, eraseEquiv, Equiv.coe_fn_symm_mk, Matrix.submatrix_apply,
        Matrix.add_apply, Matrix.smul_apply, gramConj_apply, Matrix.one_apply, smul_eq_mul,
        Subtype.ext_iff]
    rw [hsub]
    dsimp only [M, B']
    ext a b
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    have hrow := congrFun
      (congrFun (submatrix_mul_submatrixInvDowndate hM hdiag) (e.symm a)) (e.symm b)
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply] at hrow
    refine (Equiv.sum_comp e.symm
      (fun j : {x : S // x ≠ r} ↦
        (gramConj h S + (reg : ℂ) • 1) (e.symm a).1 j.1 *
          submatrixInvDowndate (gramConj h S + (reg : ℂ) • 1) r j (e.symm b))).trans ?_
    simpa [Equiv.symm_apply_eq] using hrow
  have hinv : M'⁻¹ = B' := Matrix.inv_eq_right_inv hmul
  rw [hinv]
  simp only [B', e, eraseEquiv, Equiv.coe_fn_symm_mk, Matrix.submatrix_apply,
    submatrixInvDowndate_apply]
  dsimp only [M]

/-- Rank-1 downdate of the linear system solution `a' = M_{S \ {r}}⁻¹ *ᵥ v_{S \ {r}}` from
`a = M_S⁻¹ *ᵥ v_S`. -/
theorem subsetReceiver_coeff_erase_downdate
    (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ) (reg : ℝ)
    (S : Finset (Fin L)) (r : S) (u : S → ℂ)
    (hM : IsUnit (gramConj h S + (reg : ℂ) • (1 : Matrix S S ℂ)))
    (hdiag : (gramConj h S + (reg : ℂ) • (1 : Matrix S S ℂ))⁻¹ r r ≠ 0)
    (y : S.erase r.1) :
    let M := gramConj h S + (reg : ℂ) • (1 : Matrix S S ℂ)
    let M' := gramConj h (S.erase r.1) + (reg : ℂ) • (1 : Matrix (S.erase r.1) (S.erase r.1) ℂ)
    let v : S → ℂ := fun ℓ ↦ star (u ℓ) * phi ℓ.1
    let u' : S.erase r.1 → ℂ := fun ℓ ↦ u ⟨ℓ.1, Finset.mem_of_mem_erase ℓ.2⟩
    let v' : S.erase r.1 → ℂ := fun ℓ ↦ star (u' ℓ) * phi ℓ.1
    let a : S → ℂ := M⁻¹ *ᵥ v
    let a' : S.erase r.1 → ℂ := M'⁻¹ *ᵥ v'
    let yS : S := ⟨y.1, Finset.mem_of_mem_erase y.2⟩
    a' y = a yS - (M⁻¹ yS r / M⁻¹ r r) * a r := by
  dsimp only
  let M := gramConj h S + (reg : ℂ) • (1 : Matrix S S ℂ)
  let M' := gramConj h (S.erase r.1) + (reg : ℂ) • (1 : Matrix (S.erase r.1) (S.erase r.1) ℂ)
  let v : S → ℂ := fun ℓ ↦ star (u ℓ) * phi ℓ.1
  let u' : S.erase r.1 → ℂ := fun ℓ ↦ u ⟨ℓ.1, Finset.mem_of_mem_erase ℓ.2⟩
  let v' : S.erase r.1 → ℂ := fun ℓ ↦ star (u' ℓ) * phi ℓ.1
  let a : S → ℂ := M⁻¹ *ᵥ v
  let a' : S.erase r.1 → ℂ := M'⁻¹ *ᵥ v'
  let yS : S := ⟨y.1, Finset.mem_of_mem_erase y.2⟩
  let e := eraseEquiv S r
  have hsum_split : ∀ g : S → ℂ, (∑ z : S.erase r.1, g ⟨z.1, Finset.mem_of_mem_erase z.2⟩) =
      (∑ x : S, g x) - g r := by
    intro g
    have hreindex : (∑ z : S.erase r.1, g ⟨z.1, Finset.mem_of_mem_erase z.2⟩) =
        ∑ w : {x : S // x ≠ r}, g w.1 := by
      rw [← Equiv.sum_comp e]
      rfl
    rw [hreindex, sum_subtype_ne_eq_sub r g]
  have hsum1 :
      (∑ z : S.erase r.1, M⁻¹ yS ⟨z.1, Finset.mem_of_mem_erase z.2⟩ * v' z) =
        a yS - M⁻¹ yS r * v r := by
    simpa [a, Matrix.mulVec, dotProduct, v, v', u'] using
      hsum_split (fun x : S ↦ M⁻¹ yS x * v x)
  have hsum2 :
      (∑ z : S.erase r.1, M⁻¹ r ⟨z.1, Finset.mem_of_mem_erase z.2⟩ * v' z) =
        a r - M⁻¹ r r * v r := by
    simpa [a, Matrix.mulVec, dotProduct, v, v', u'] using
      hsum_split (fun x : S ↦ M⁻¹ r x * v x)
  change ∑ z : S.erase r.1, M'⁻¹ y z * v' z = a yS - (M⁻¹ yS r / M⁻¹ r r) * a r
  have hrew :
      (∑ z : S.erase r.1, M'⁻¹ y z * v' z) =
        (∑ z : S.erase r.1, M⁻¹ yS ⟨z.1, Finset.mem_of_mem_erase z.2⟩ * v' z) -
          (M⁻¹ yS r / M⁻¹ r r) *
            (∑ z : S.erase r.1, M⁻¹ r ⟨z.1, Finset.mem_of_mem_erase z.2⟩ * v' z) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [gramConj_add_smul_erase_inv_apply h reg S r hM hdiag y z]
    dsimp only [M, yS]
    ring
  rw [hrew, hsum1, hsum2]
  have hcancel : (M⁻¹ yS r / M⁻¹ r r) * (M⁻¹ r r * v r) = M⁻¹ yS r * v r := by
    dsimp only [M, yS]
    calc
      (gramConj h S + (reg : ℂ) • 1)⁻¹ ⟨y.1, Finset.mem_of_mem_erase y.2⟩ r /
          (gramConj h S + (reg : ℂ) • 1)⁻¹ r r *
          ((gramConj h S + (reg : ℂ) • 1)⁻¹ r r * v r)
        = (gramConj h S + (reg : ℂ) • 1)⁻¹ ⟨y.1, Finset.mem_of_mem_erase y.2⟩ r *
            ((gramConj h S + (reg : ℂ) • 1)⁻¹ r r / (gramConj h S + (reg : ℂ) • 1)⁻¹ r r) *
            v r := by ring
      _ = (gramConj h S + (reg : ℂ) • 1)⁻¹ ⟨y.1, Finset.mem_of_mem_erase y.2⟩ r * 1 *
            v r := by rw [div_self hdiag]
      _ = (gramConj h S + (reg : ℂ) • 1)⁻¹ ⟨y.1, Finset.mem_of_mem_erase y.2⟩ r * v r := by
          ring
  linear_combination hcancel

/-- Rank-1 receiver vector downdate when removing device `r : S` from active subset `S`. -/
theorem subsetReceiver_erase_downdate
    (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ) (P reg : ℝ)
    (S : Finset (Fin L)) (r : S) (u : S → ℂ)
    (hM : IsUnit (gramConj h S + (reg : ℂ) • (1 : Matrix S S ℂ)))
    (hdiag : (gramConj h S + (reg : ℂ) • (1 : Matrix S S ℂ))⁻¹ r r ≠ 0) :
    let M := gramConj h S + (reg : ℂ) • (1 : Matrix S S ℂ)
    let v : S → ℂ := fun ℓ ↦ star (u ℓ) * phi ℓ.1
    let a : S → ℂ := M⁻¹ *ᵥ v
    let u' : S.erase r.1 → ℂ := fun ℓ ↦ u ⟨ℓ.1, Finset.mem_of_mem_erase ℓ.2⟩
    subsetReceiver h phi P reg (S.erase r.1) u' =
      subsetReceiver h phi P reg S u -
        (a r / ((Real.sqrt P : ℂ) * M⁻¹ r r)) •
          WithLp.toLp 2 (((subChannelMatrix h S).map star) *ᵥ (fun j : S ↦ M⁻¹ j r)) := by
  dsimp only
  let e := eraseEquiv S r
  ext n
  rw [subsetReceiver_def, subsetReceiver_def]
  simp only [PiLp.sub_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Matrix.map_apply, subChannelMatrix_apply]
  have hsum_a :
      (∑ j : S, star (h j.1 n) *
          ∑ x : S, (gramConj h S + (reg : ℂ) • 1)⁻¹ j x * (star (u x) * phi x.1)) =
        star (h r.1 n) *
            (∑ x : S, (gramConj h S + (reg : ℂ) • 1)⁻¹ r x * (star (u x) * phi x.1)) +
          ∑ z : S.erase r.1, star (h z.1 n) *
            ∑ x : S, (gramConj h S + (reg : ℂ) • 1)⁻¹ ⟨z.1, Finset.mem_of_mem_erase z.2⟩ x *
              (star (u x) * phi x.1) := by
    have hreindex :
        (∑ z : S.erase r.1, star (h z.1 n) *
            ∑ x : S, (gramConj h S + (reg : ℂ) • 1)⁻¹ ⟨z.1, Finset.mem_of_mem_erase z.2⟩ x *
              (star (u x) * phi x.1)) =
          ∑ w : {j : S // j ≠ r}, star (h w.1.1 n) *
            ∑ x : S, (gramConj h S + (reg : ℂ) • 1)⁻¹ w.1 x * (star (u x) * phi x.1) := by
      rw [← Equiv.sum_comp e]
      rfl
    rw [hreindex, sum_subtype_ne_eq_sub r (fun j : S ↦ star (h j.1 n) *
      ∑ x : S, (gramConj h S + (reg : ℂ) • 1)⁻¹ j x * (star (u x) * phi x.1))]
    ring
  have hsum_col :
      (∑ j : S, star (h j.1 n) * (gramConj h S + (reg : ℂ) • 1)⁻¹ j r) =
        star (h r.1 n) * (gramConj h S + (reg : ℂ) • 1)⁻¹ r r +
          ∑ z : S.erase r.1, star (h z.1 n) *
            (gramConj h S + (reg : ℂ) • 1)⁻¹ ⟨z.1, Finset.mem_of_mem_erase z.2⟩ r := by
    have hreindex :
        (∑ z : S.erase r.1, star (h z.1 n) *
            (gramConj h S + (reg : ℂ) • 1)⁻¹ ⟨z.1, Finset.mem_of_mem_erase z.2⟩ r) =
          ∑ w : {j : S // j ≠ r}, star (h w.1.1 n) *
            (gramConj h S + (reg : ℂ) • 1)⁻¹ w.1 r := by
      rw [← Equiv.sum_comp e]
      rfl
    rw [hreindex, sum_subtype_ne_eq_sub r (fun j : S ↦ star (h j.1 n) *
      (gramConj h S + (reg : ℂ) • 1)⁻¹ j r)]
    ring
  have ha'_sum :
      (∑ z : S.erase r.1, star (h z.1 n) *
          ∑ x : S.erase r.1, (gramConj h (S.erase r.1) + (reg : ℂ) • 1)⁻¹ z x *
            (star (u ⟨x.1, Finset.mem_of_mem_erase x.2⟩) * phi x.1)) =
        (∑ z : S.erase r.1, star (h z.1 n) *
            ∑ x : S, (gramConj h S + (reg : ℂ) • 1)⁻¹ ⟨z.1, Finset.mem_of_mem_erase z.2⟩ x *
              (star (u x) * phi x.1)) -
          ((∑ x : S, (gramConj h S + (reg : ℂ) • 1)⁻¹ r x * (star (u x) * phi x.1)) /
              (gramConj h S + (reg : ℂ) • 1)⁻¹ r r) *
            (∑ z : S.erase r.1, star (h z.1 n) *
              (gramConj h S + (reg : ℂ) • 1)⁻¹ ⟨z.1, Finset.mem_of_mem_erase z.2⟩ r) := by
    calc
      (∑ z : S.erase r.1, star (h z.1 n) *
          ∑ x : S.erase r.1, (gramConj h (S.erase r.1) + (reg : ℂ) • 1)⁻¹ z x *
            (star (u ⟨x.1, Finset.mem_of_mem_erase x.2⟩) * phi x.1))
        = ∑ z : S.erase r.1,
            (star (h z.1 n) *
              (∑ x : S, (gramConj h S + (reg : ℂ) • 1)⁻¹ ⟨z.1, Finset.mem_of_mem_erase z.2⟩ x *
                (star (u x) * phi x.1)) -
              star (h z.1 n) *
                (((∑ x : S, (gramConj h S + (reg : ℂ) • 1)⁻¹ r x * (star (u x) * phi x.1)) /
                    (gramConj h S + (reg : ℂ) • 1)⁻¹ r r) *
                  (gramConj h S + (reg : ℂ) • 1)⁻¹ ⟨z.1, Finset.mem_of_mem_erase z.2⟩ r)) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          have hcoeff := subsetReceiver_coeff_erase_downdate h phi reg S r u hM hdiag z
          simp only [Matrix.mulVec, dotProduct] at hcoeff
          rw [hcoeff]
          ring
      _ = (∑ z : S.erase r.1, star (h z.1 n) *
              ∑ x : S, (gramConj h S + (reg : ℂ) • 1)⁻¹ ⟨z.1, Finset.mem_of_mem_erase z.2⟩ x *
                (star (u x) * phi x.1)) -
            ∑ z : S.erase r.1, star (h z.1 n) *
              (((∑ x : S, (gramConj h S + (reg : ℂ) • 1)⁻¹ r x * (star (u x) * phi x.1)) /
                  (gramConj h S + (reg : ℂ) • 1)⁻¹ r r) *
                (gramConj h S + (reg : ℂ) • 1)⁻¹ ⟨z.1, Finset.mem_of_mem_erase z.2⟩ r) :=
          Finset.sum_sub_distrib _ _
      _ = (∑ z : S.erase r.1, star (h z.1 n) *
              ∑ x : S, (gramConj h S + (reg : ℂ) • 1)⁻¹ ⟨z.1, Finset.mem_of_mem_erase z.2⟩ x *
                (star (u x) * phi x.1)) -
            ((∑ x : S, (gramConj h S + (reg : ℂ) • 1)⁻¹ r x * (star (u x) * phi x.1)) /
                (gramConj h S + (reg : ℂ) • 1)⁻¹ r r) *
              (∑ z : S.erase r.1, star (h z.1 n) *
                (gramConj h S + (reg : ℂ) • 1)⁻¹ ⟨z.1, Finset.mem_of_mem_erase z.2⟩ r) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          ring
  rw [ha'_sum, hsum_a, hsum_col]
  set ar := ∑ x : S, (gramConj h S + (reg : ℂ) • 1)⁻¹ r x * (star (u x) * phi x.1)
  set drr := (gramConj h S + (reg : ℂ) • 1)⁻¹ r r
  set s1 := ∑ z : S.erase r.1, star (h z.1 n) *
    ∑ x : S, (gramConj h S + (reg : ℂ) • 1)⁻¹ ⟨z.1, Finset.mem_of_mem_erase z.2⟩ x *
      (star (u x) * phi x.1)
  set s2 := ∑ z : S.erase r.1, star (h z.1 n) *
    (gramConj h S + (reg : ℂ) • 1)⁻¹ ⟨z.1, Finset.mem_of_mem_erase z.2⟩ r
  have hdiag_cancel :
      (ar / ((Real.sqrt P : ℂ) * drr)) * (star (h r.1 n) * drr) =
        (1 / (Real.sqrt P : ℂ)) * (star (h r.1 n) * ar) := by
    calc
      (ar / ((Real.sqrt P : ℂ) * drr)) * (star (h r.1 n) * drr)
        = (1 / (Real.sqrt P : ℂ)) * star (h r.1 n) * ar * (drr / drr) := by ring
      _ = (1 / (Real.sqrt P : ℂ)) * star (h r.1 n) * ar * 1 := by
          rw [div_self hdiag]
      _ = (1 / (Real.sqrt P : ℂ)) * (star (h r.1 n) * ar) := by ring
  linear_combination hdiag_cancel

/-- Rank-1 receiver vector downdate specialized to fixed-phase ZF (`reg = 0`, Section IV-C) when
the active channel vectors on `S` are linearly independent. -/
theorem zfSubsetReceiver_erase_downdate
    (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ) (P : ℝ)
    (S : Finset (Fin L)) (r : S)
    (hli : LinearIndependent ℂ (fun x : S ↦ h x.1)) :
    let M := gramConj h S
    let a : S → ℂ := M⁻¹ *ᵥ fun ℓ : S ↦ phi ℓ.1
    zfSubsetReceiver h phi P (S.erase r.1) =
      zfSubsetReceiver h phi P S -
        (a r / ((Real.sqrt P : ℂ) * M⁻¹ r r)) •
          WithLp.toLp 2 (((subChannelMatrix h S).map star) *ᵥ (fun j : S ↦ M⁻¹ j r)) := by
  dsimp only
  have hpos : (gramConj h S).PosDef := (posDef_gramConj_iff h S).mpr hli
  have hpos0 : (gramConj h S + ((0 : ℝ) : ℂ) • (1 : Matrix S S ℂ)).PosDef := by simpa using hpos
  have hraw := subsetReceiver_erase_downdate h phi P 0 S r (fun _ ↦ 1) hpos0.isUnit
    (inv_diag_ne_zero_of_posDef hpos0 r)
  dsimp only at hraw
  simpa [zfSubsetReceiver_def] using hraw

/-- Rank-1 receiver vector downdate specialized to fixed-phase MMSE (`reg = σSq / P`,
Section VI-B) when `0 < P` and `0 < σSq`. -/
theorem mmseSubsetReceiver_erase_downdate
    (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ) {P σSq : ℝ}
    (hP : 0 < P) (hσ : 0 < σSq) (S : Finset (Fin L)) (r : S) :
    let M := gramConj h S + ((σSq / P : ℝ) : ℂ) • (1 : Matrix S S ℂ)
    let a : S → ℂ := M⁻¹ *ᵥ fun ℓ : S ↦ phi ℓ.1
    mmseSubsetReceiver h phi P σSq (S.erase r.1) =
      mmseSubsetReceiver h phi P σSq S -
        (a r / ((Real.sqrt P : ℂ) * M⁻¹ r r)) •
          WithLp.toLp 2 (((subChannelMatrix h S).map star) *ᵥ (fun j : S ↦ M⁻¹ j r)) := by
  dsimp only
  have hpos : (gramConj h S + ((σSq / P : ℝ) : ℂ) • (1 : Matrix S S ℂ)).PosDef :=
    posDef_gramConj_add_smul h S (div_pos hσ hP)
  have hraw := subsetReceiver_erase_downdate h phi P (σSq / P) S r (fun _ ↦ 1) hpos.isUnit
    (inv_diag_ne_zero_of_posDef hpos r)
  dsimp only at hraw
  simpa [mmseSubsetReceiver_def] using hraw

end SubsetReceiverDowndate

end HagerRankOneDowndate

section FeasibleSubsetTree

variable {L : ℕ}

/-- A feasible subset `S` is a minimal feasible leaf if it is feasible and has no feasible
strict subset. -/
def IsMinimalFeasible (isFeas : Finset (Fin L) → Prop) (S : Finset (Fin L)) : Prop :=
  isFeas S ∧ ∀ S' : Finset (Fin L), S' ⊂ S → ¬ isFeas S'

lemma isMinimalFeasible_def (isFeas : Finset (Fin L) → Prop) (S : Finset (Fin L)) :
    IsMinimalFeasible isFeas S = (isFeas S ∧ ∀ S' : Finset (Fin L), S' ⊂ S → ¬ isFeas S') := by
  rfl

@[simp]
lemma isMinimalFeasible_iff {isFeas : Finset (Fin L) → Prop} {S : Finset (Fin L)} :
    IsMinimalFeasible isFeas S ↔ isFeas S ∧ ∀ S' : Finset (Fin L), S' ⊂ S → ¬ isFeas S' := by
  rfl

/-- Leaves under the strict feasible subset order (`¬ ∃ S' ⊂ S, isFeas S'`) coincide with
`IsMinimalFeasible`. -/
theorem isMinimalFeasible_iff_not_exists_ssubset
    {isFeas : Finset (Fin L) → Prop} {S : Finset (Fin L)} :
    IsMinimalFeasible isFeas S ↔ isFeas S ∧ ¬ ∃ S' : Finset (Fin L), isFeas S' ∧ S' ⊂ S := by
  rw [isMinimalFeasible_iff]
  push Not
  exact ⟨fun ⟨hS, h⟩ ↦ ⟨hS, fun S' hS' hsub ↦ h S' hsub hS'⟩,
    fun ⟨hS, h⟩ ↦ ⟨hS, fun S' hsub hS' ↦ h S' hS' hsub⟩⟩

/-- Every feasible subset contains at least one minimal feasible leaf (`IsMinimalFeasible`). -/
theorem exists_minimalFeasible_le {isFeas : Finset (Fin L) → Prop} {S : Finset (Fin L)}
    (hS : isFeas S) :
    ∃ S_min : Finset (Fin L), S_min ⊆ S ∧ IsMinimalFeasible isFeas S_min := by
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    by_cases hmin : ∀ S' : Finset (Fin L), S' ⊂ S → ¬ isFeas S'
    · exact ⟨S, Finset.Subset.refl S, isMinimalFeasible_iff.mpr ⟨hS, hmin⟩⟩
    · push Not at hmin
      rcases hmin with ⟨S', hS'_sub, hS'_feas⟩
      have hlt : S'.card < k := hcard ▸ Finset.card_lt_card hS'_sub
      rcases ih S'.card hlt hS'_feas rfl with ⟨S_min, hsub_min, hleaf⟩
      exact ⟨S_min, hsub_min.trans (Finset.ssubset_iff_subset_ne.mp hS'_sub).1, hleaf⟩

/-- Under subset monotonicity of `cost`, every feasible subset is dominated in cost by some
minimal feasible leaf. -/
theorem exists_minimalFeasible_cost_le
    {isFeas : Finset (Fin L) → Prop} {cost : Finset (Fin L) → ℝ}
    (hmono : ∀ S₁ S₂ : Finset (Fin L), isFeas S₁ → isFeas S₂ → S₁ ⊆ S₂ → cost S₁ ≤ cost S₂)
    {S : Finset (Fin L)} (hS : isFeas S) :
    ∃ S_min : Finset (Fin L), IsMinimalFeasible isFeas S_min ∧ cost S_min ≤ cost S := by
  rcases exists_minimalFeasible_le hS with ⟨S_min, hsub, hleaf⟩
  exact ⟨S_min, hleaf, hmono S_min S (isMinimalFeasible_iff.mp hleaf).1 hS hsub⟩

/-- Leaf optimality in the feasible subset tree (Sections IV-B and VI-B): when the feasible
collection is nonempty and `cost` is monotone under subset inclusion, the global minimum of `cost`
over all feasible subsets is attained at a minimal feasible leaf (`IsMinimalFeasible`). -/
theorem exists_minimalFeasible_opt
    {isFeas : Finset (Fin L) → Prop} {cost : Finset (Fin L) → ℝ}
    (hmono : ∀ S₁ S₂ : Finset (Fin L), isFeas S₁ → isFeas S₂ → S₁ ⊆ S₂ → cost S₁ ≤ cost S₂)
    (hex : ∃ S₀ : Finset (Fin L), isFeas S₀) :
    ∃ S_star : Finset (Fin L),
      IsMinimalFeasible isFeas S_star ∧
        ∀ S : Finset (Fin L), isFeas S → cost S_star ≤ cost S := by
  classical
  let F : Finset (Finset (Fin L)) := Finset.univ.filter isFeas
  have hF_ne : F.Nonempty := by
    rcases hex with ⟨S₀, hS₀⟩
    exact ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, hS₀⟩⟩
  obtain ⟨S₁, hS₁_mem, hS₁_min⟩ := Finset.exists_min_image F cost hF_ne
  have hS₁_feas : isFeas S₁ := (Finset.mem_filter.mp hS₁_mem).2
  rcases exists_minimalFeasible_cost_le hmono hS₁_feas with ⟨S_star, hleaf, hle_S₁⟩
  refine ⟨S_star, hleaf, fun S hS ↦ ?_⟩
  have hS_mem : S ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩
  exact le_trans hle_S₁ (hS₁_min S hS_mem)

/-- Tree parent map on feasible subsets (Section IV-B): for `S`, selects a maximum-cardinality
strict feasible superset `T ⊃ S` if one exists, and `S` otherwise. -/
noncomputable def treeParent (isFeas : Finset (Fin L) → Prop) (S : Finset (Fin L)) :
    Finset (Fin L) := by
  classical
  let supersets : Finset (Finset (Fin L)) := Finset.univ.filter fun T ↦ S ⊂ T ∧ isFeas T
  by_cases h : supersets.Nonempty
  · exact (Finset.exists_max_image supersets Finset.card h).choose
  · exact S

/-- When `Finset.univ` is feasible and `S ≠ Finset.univ`, `treeParent isFeas S` is a feasible
strict superset of `S` of maximum cardinality among all feasible strict supersets. -/
theorem treeParent_spec
    {isFeas : Finset (Fin L) → Prop} (hroot : isFeas Finset.univ)
    {S : Finset (Fin L)} (hne : S ≠ Finset.univ) :
    S ⊂ treeParent isFeas S ∧ isFeas (treeParent isFeas S) ∧
      ∀ T : Finset (Fin L), S ⊂ T → isFeas T → T.card ≤ (treeParent isFeas S).card := by
  classical
  let supersets : Finset (Finset (Fin L)) := Finset.univ.filter fun T ↦ S ⊂ T ∧ isFeas T
  have hne_sup : supersets.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.ssubset_univ_iff.mpr hne, hroot⟩⟩
  have hspec := (Finset.exists_max_image supersets Finset.card hne_sup).choose_spec
  have heq : treeParent isFeas S =
      (Finset.exists_max_image supersets Finset.card hne_sup).choose := by
    dsimp [treeParent]
    split_ifs with h
    · rfl
    · exact False.elim (h hne_sup)
  rw [heq]
  obtain ⟨hmem, hmax⟩ := hspec
  obtain ⟨_, hsub, hfeas⟩ := Finset.mem_filter.mp hmem
  exact ⟨hsub, hfeas, fun T hT_sub hT_feas ↦
    hmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT_sub, hT_feas⟩)⟩

/-- Strict cardinality ascent along `treeParent` for every proper subset `S ≠ Finset.univ`. -/
theorem card_lt_treeParent
    {isFeas : Finset (Fin L) → Prop} (hroot : isFeas Finset.univ)
    {S : Finset (Fin L)} (hne : S ≠ Finset.univ) :
    S.card < (treeParent isFeas S).card :=
  Finset.card_lt_card (treeParent_spec hroot hne).1

/-- `Finset.univ` is a fixed point (root) of `treeParent`. -/
theorem treeParent_root (isFeas : Finset (Fin L) → Prop) :
    treeParent isFeas Finset.univ = Finset.univ := by
  classical
  dsimp [treeParent]
  split_ifs with h
  · rcases h with ⟨T, hT⟩
    obtain ⟨_, hsub, _⟩ := Finset.mem_filter.mp hT
    exact False.elim (not_ssubset_of_subset (Finset.subset_univ T) hsub)
  · rfl

/-- Iterating `treeParent` at most `L - S.card` times reaches the root `Finset.univ`. -/
theorem iterate_treeParent_eq_univ
    {isFeas : Finset (Fin L) → Prop} (hroot : isFeas Finset.univ) (S : Finset (Fin L)) :
    (treeParent isFeas)^[L - S.card] S = Finset.univ := by
  induction hk : (L - S.card) using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    by_cases hS : S = Finset.univ
    · subst hS
      simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self] at hk
      rw [← hk]
      rfl
    · have hlt : S.card < (treeParent isFeas S).card := card_lt_treeParent hroot hS
      have hle : (treeParent isFeas S).card ≤ L := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ (treeParent isFeas S)
      let m : ℕ := L - (treeParent isFeas S).card
      have hm_lt : m < k := by
        dsimp [m]
        omega
      have hiter : (treeParent isFeas)^[m] (treeParent isFeas S) = Finset.univ :=
        ih m hm_lt (treeParent isFeas S) rfl
      have hstep :
          (treeParent isFeas)^[k] S =
            (treeParent isFeas)^[k - 1 - m] ((treeParent isFeas)^[m] (treeParent isFeas S)) := by
        conv_lhs => rw [show k = (k - 1 - m + m) + 1 by omega]
        rw [Function.iterate_succ_apply, Function.iterate_add_apply]
      rw [hstep, hiter]
      clear ih hk hm_lt hiter hstep hlt hle
      generalize k - 1 - m = d
      induction d with
      | zero => rfl
      | succ d ihd => rw [Function.iterate_succ_apply', ihd, treeParent_root]

end FeasibleSubsetTree

section GreedyTreeAlgorithms

variable {N L : ℕ}

/-- Auxiliary bounded-depth greedy single-element deletion tree search returning
`(finalSet, checks)`. At each step, evaluates all single-element deletions `S.erase ℓ` (`ℓ ∈ S`)
for feasibility and moves to a feasible child minimizing `cost`, stopping when no feasible
single-element deletion exists. -/
noncomputable def greedyTreeSearchAux (isFeas : Finset (Fin L) → Prop)
    (cost : Finset (Fin L) → ℝ) : ℕ → Finset (Fin L) → Finset (Fin L) × ℕ
  | 0, S => (S, 0)
  | n + 1, S => by
    classical
    let cand : Finset (Fin L) := S.filter fun ℓ ↦ isFeas (S.erase ℓ)
    by_cases hcand : cand.Nonempty
    · let ℓStar : Fin L := (Finset.exists_min_image cand (fun ℓ ↦ cost (S.erase ℓ)) hcand).choose
      let recRes := greedyTreeSearchAux isFeas cost n (S.erase ℓStar)
      exact (recRes.1, S.card + recRes.2)
    · exact (S, S.card)

/-- Greedy top-down tree search (AZF / AMMSE in Sections IV-C and VI-B) initialized at
`Finset.univ`, returning the selected subset together with the number of child feasibility checks
performed. -/
noncomputable def greedyTreeSearch (isFeas : Finset (Fin L) → Prop)
    (cost : Finset (Fin L) → ℝ) : Finset (Fin L) × ℕ :=
  greedyTreeSearchAux isFeas cost L Finset.univ

private lemma greedyTreeSearch_step_spec {isFeas : Finset (Fin L) → Prop}
    {cost : Finset (Fin L) → ℝ} {S : Finset (Fin L)} {n : ℕ} (hk : S.card = n + 1)
    (hcand : (@Finset.filter (Fin L) (fun ℓ ↦ isFeas (S.erase ℓ))
      (Classical.decPred _) S).Nonempty) :
    let ℓStar := (Finset.exists_min_image
      (@Finset.filter (Fin L) (fun ℓ ↦ isFeas (S.erase ℓ)) (Classical.decPred _) S)
      (fun ℓ ↦ cost (S.erase ℓ)) hcand).choose
    ℓStar ∈ S ∧ isFeas (S.erase ℓStar) ∧ (S.erase ℓStar).card = n := by
  classical
  have hmem := (Finset.exists_min_image
    (@Finset.filter (Fin L) (fun ℓ ↦ isFeas (S.erase ℓ)) (Classical.decPred _) S)
    (fun ℓ ↦ cost (S.erase ℓ)) hcand).choose_spec.1
  obtain ⟨hℓS, hℓ_feas⟩ := Finset.mem_filter.mp hmem
  refine ⟨hℓS, hℓ_feas, ?_⟩
  rw [Finset.card_erase_of_mem hℓS, hk]
  omega

/-- Worst-case complexity bound: `greedyTreeSearchAux` from a set `S` performs at most
`|S| (|S| + 1) / 2` child subset evaluations. -/
theorem greedyTreeSearchAux_checks_le (isFeas : Finset (Fin L) → Prop)
    (cost : Finset (Fin L) → ℝ) (S : Finset (Fin L)) :
    (greedyTreeSearchAux isFeas cost S.card S).2 ≤ S.card * (S.card + 1) / 2 := by
  classical
  have htri : (n : ℕ) → (n + 1) + n * (n + 1) / 2 = (n + 1) * (n + 1 + 1) / 2 := by
    intro n
    rw [show (n + 1) * (n + 1 + 1) = 2 * (n + 1) + n * (n + 1) by ring,
      Nat.mul_add_div (by norm_num)]
  induction hk : S.card generalizing S with
  | zero =>
    simp [greedyTreeSearchAux]
  | succ n ih =>
    dsimp [greedyTreeSearchAux]
    split_ifs with hcand
    · obtain ⟨_, _, hcard_erase⟩ := greedyTreeSearch_step_spec hk hcand
      have hih := ih _ hcard_erase
      have hstep := htri n
      omega
    · have hstep := htri n
      omega

/-- Worst-case complexity bound (Sections IV-C and VI-B): `greedyTreeSearch` evaluates at most
`L (L + 1) / 2` child subsets. -/
theorem greedyTreeSearch_checks_le (isFeas : Finset (Fin L) → Prop)
    (cost : Finset (Fin L) → ℝ) :
    (greedyTreeSearch isFeas cost).2 ≤ L * (L + 1) / 2 := by
  simpa [greedyTreeSearch] using
    greedyTreeSearchAux_checks_le isFeas cost (Finset.univ : Finset (Fin L))

/-- `greedyTreeSearchAux` preserves feasibility whenever the starting subset `S` is feasible. -/
theorem greedyTreeSearchAux_feasible {isFeas : Finset (Fin L) → Prop}
    (cost : Finset (Fin L) → ℝ) {S : Finset (Fin L)} (hS : isFeas S) :
    isFeas (greedyTreeSearchAux isFeas cost S.card S).1 := by
  classical
  induction hk : S.card generalizing S with
  | zero =>
    simpa [greedyTreeSearchAux] using hS
  | succ n ih =>
    dsimp [greedyTreeSearchAux]
    split_ifs with hcand
    · obtain ⟨_, hℓ_feas, hcard_erase⟩ := greedyTreeSearch_step_spec hk hcand
      exact ih hℓ_feas hcard_erase
    · exact hS

/-- If the root `Finset.univ` is feasible, `greedyTreeSearch` returns a feasible subset. -/
theorem greedyTreeSearch_feasible {isFeas : Finset (Fin L) → Prop}
    (cost : Finset (Fin L) → ℝ) (hroot : isFeas Finset.univ) :
    isFeas (greedyTreeSearch isFeas cost).1 := by
  simpa [greedyTreeSearch] using greedyTreeSearchAux_feasible cost hroot

/-- Under subset monotonicity of `cost`, `greedyTreeSearchAux` produces a subset with cost at most
`cost S`. -/
theorem greedyTreeSearchAux_cost_le
    {isFeas : Finset (Fin L) → Prop} {cost : Finset (Fin L) → ℝ}
    (hmono : ∀ S₁ S₂ : Finset (Fin L), isFeas S₁ → isFeas S₂ → S₁ ⊆ S₂ → cost S₁ ≤ cost S₂)
    {S : Finset (Fin L)} (hS : isFeas S) :
    cost (greedyTreeSearchAux isFeas cost S.card S).1 ≤ cost S := by
  classical
  induction hk : S.card generalizing S with
  | zero =>
    simp [greedyTreeSearchAux]
  | succ n ih =>
    dsimp [greedyTreeSearchAux]
    split_ifs with hcand
    · obtain ⟨_, hℓ_feas, hcard_erase⟩ := greedyTreeSearch_step_spec hk hcand
      exact le_trans (ih hℓ_feas hcard_erase)
        (hmono _ S hℓ_feas hS (Finset.erase_subset _ S))
    · exact le_rfl

/-- Under subset monotonicity of `cost`, `greedyTreeSearch` improves on the root subset
`Finset.univ`. -/
theorem greedyTreeSearch_cost_le
    {isFeas : Finset (Fin L) → Prop} {cost : Finset (Fin L) → ℝ}
    (hmono : ∀ S₁ S₂ : Finset (Fin L), isFeas S₁ → isFeas S₂ → S₁ ⊆ S₂ → cost S₁ ≤ cost S₂)
    (hroot : isFeas Finset.univ) :
    cost (greedyTreeSearch isFeas cost).1 ≤ cost Finset.univ := by
  simpa [greedyTreeSearch] using greedyTreeSearchAux_cost_le hmono hroot

/-- Stopping condition of `greedyTreeSearchAux`: the returned subset admits no feasible
single-element deletion. -/
theorem greedyTreeSearchAux_no_feasible_erase (isFeas : Finset (Fin L) → Prop)
    (cost : Finset (Fin L) → ℝ) (S : Finset (Fin L)) :
    ∀ ℓ ∈ (greedyTreeSearchAux isFeas cost S.card S).1,
      ¬ isFeas ((greedyTreeSearchAux isFeas cost S.card S).1.erase ℓ) := by
  classical
  induction hk : S.card generalizing S with
  | zero =>
    intro ℓ hℓ
    have hS0 : S = ∅ := Finset.card_eq_zero.mp hk
    simp [greedyTreeSearchAux, hS0] at hℓ
  | succ n ih =>
    dsimp [greedyTreeSearchAux]
    split_ifs with hcand
    · obtain ⟨_, _, hcard_erase⟩ := greedyTreeSearch_step_spec hk hcand
      exact ih _ hcard_erase
    · intro ℓ hℓ hfeas
      exact hcand ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ, hfeas⟩⟩

/-- Stopping condition of `greedyTreeSearch`: no single-element deletion of the returned subset is
feasible. -/
theorem greedyTreeSearch_no_feasible_erase (isFeas : Finset (Fin L) → Prop)
    (cost : Finset (Fin L) → ℝ) :
    ∀ ℓ ∈ (greedyTreeSearch isFeas cost).1,
      ¬ isFeas ((greedyTreeSearch isFeas cost).1.erase ℓ) := by
  simpa [greedyTreeSearch] using
    greedyTreeSearchAux_no_feasible_erase isFeas cost (Finset.univ : Finset (Fin L))

/-- Fixed-phase ZF subset feasibility predicate used by Approximate ZF (AZF, Section IV-C). -/
def azfFeasible (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P : ℝ) (S : Finset (Fin L)) : Prop :=
  IsZFFeasible h phi P (zfSubsetReceiver h phi P S) (zfSubsetScaling h phi P S (fun _ ↦ 1))

lemma azfFeasible_def (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P : ℝ) (S : Finset (Fin L)) :
    azfFeasible h phi P S =
      IsZFFeasible h phi P (zfSubsetReceiver h phi P S)
        (zfSubsetScaling h phi P S (fun _ ↦ 1)) := by
  rfl

/-- Receiver norm-squared objective minimized greedily at each step of AZF (Section IV-C). -/
noncomputable def azfCost (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P : ℝ) (S : Finset (Fin L)) : ℝ :=
  ‖zfSubsetReceiver h phi P S‖ ^ 2

lemma azfCost_def (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P : ℝ) (S : Finset (Fin L)) :
    azfCost h phi P S = ‖zfSubsetReceiver h phi P S‖ ^ 2 := by
  rfl

/-- Approximate ZF (AZF) greedy tree search algorithm (Section IV-C). -/
noncomputable def azfSearch (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P : ℝ) : Finset (Fin L) × ℕ :=
  greedyTreeSearch (azfFeasible h phi P) (azfCost h phi P)

theorem azfFeasible_univ {h : Fin L → EuclideanSpace ℂ (Fin N)} (phi : Fin L → ℂ) {P : ℝ}
    (hli : LinearIndependent ℂ h) (hP : 0 < P) :
    azfFeasible h phi P Finset.univ := by
  rw [azfFeasible_def]
  have hscale : zfSubsetScaling h phi P Finset.univ (fun _ ↦ 1) = fun _ ↦ (Real.sqrt P : ℂ) := by
    ext ℓ
    simp
  rw [hscale]
  exact zf_univ_isZFFeasible phi hli hP

theorem azfCost_mono {h : Fin L → EuclideanSpace ℂ (Fin N)} (phi : Fin L → ℂ) {P : ℝ}
    (hli : LinearIndependent ℂ h) (hP : 0 < P)
    {S₁ S₂ : Finset (Fin L)} (hsub : S₁ ⊆ S₂) :
    azfCost h phi P S₁ ≤ azfCost h phi P S₂ := by
  rw [azfCost_def, azfCost_def, zfSubsetReceiver_def, zfSubsetReceiver_def]
  have hli₂ : LinearIndependent ℂ (fun x : S₂ ↦ h x.1) :=
    hli.comp (fun x : S₂ ↦ x.1) Subtype.val_injective
  have hmono := norm_sq_subsetReceiver_zero_mono (u₂ := fun _ : S₂ ↦ (1 : ℂ)) phi hsub hli₂
    (fun _ ↦ norm_one) hP
  exact hmono

/-- Correctness, descent, and `L (L + 1) / 2` complexity bound for the AZF algorithm
(Section IV-C). -/
theorem azfSearch_spec {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P σSq : ℝ}
    (hli : LinearIndependent ℂ h) (hP : 0 < P) (hσ : 0 ≤ σSq) :
    let res := azfSearch h phi P
    azfFeasible h phi P res.1 ∧
      ‖zfSubsetReceiver h phi P res.1‖ ^ 2 ≤ ‖zfSubsetReceiver h phi P Finset.univ‖ ^ 2 ∧
      aggrError h phi σSq (zfSubsetReceiver h phi P res.1)
          (zfSubsetScaling h phi P res.1 (fun _ ↦ 1)) ≤
        aggrError h phi σSq (zfSubsetReceiver h phi P Finset.univ)
          (fun _ ↦ (Real.sqrt P : ℂ)) ∧
      res.2 ≤ L * (L + 1) / 2 ∧
      ∀ ℓ ∈ res.1, ¬ azfFeasible h phi P (res.1.erase ℓ) := by
  dsimp only
  have hroot := azfFeasible_univ phi hli hP
  have hfeas := greedyTreeSearch_feasible (azfCost h phi P) hroot
  have hcost := greedyTreeSearch_cost_le
    (fun _ _ _ _ hsub ↦ azfCost_mono phi hli hP hsub) hroot
  have hli_univ : LinearIndependent ℂ (fun x : (Finset.univ : Finset (Fin L)) ↦ h x.1) :=
    hli.comp (fun x : (Finset.univ : Finset (Fin L)) ↦ x.1) Subtype.val_injective
  have haggr := lemma_two_set_zf_fixedPhase (Finset.subset_univ (azfSearch h phi P).1)
    hli_univ hP hσ hfeas (zf_univ_isZFFeasible phi hli hP)
  exact ⟨hfeas, hcost, haggr, greedyTreeSearch_checks_le _ _,
    greedyTreeSearch_no_feasible_erase _ _⟩

/-- Fixed-phase MMSE subset feasibility predicate used by Approximate MMSE
(AMMSE, Section VI-B). -/
def ammseFeasible (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P σSq : ℝ) (S : Finset (Fin L)) : Prop :=
  IsMMSEFeasibleSetting h phi P σSq S (mmseSubsetScaling h phi P σSq S (fun _ ↦ 1))

lemma ammseFeasible_def (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P σSq : ℝ) (S : Finset (Fin L)) :
    ammseFeasible h phi P σSq S =
      IsMMSEFeasibleSetting h phi P σSq S (mmseSubsetScaling h phi P σSq S (fun _ ↦ 1)) := by
  rfl

/-- Characterization of `ammseFeasible` via out-of-subset power bounds (`|φ_ℓ|² < P |mᵀ h_ℓ|²` or
`φ_ℓ = 0`). -/
theorem ammseFeasible_iff {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ}
    {P σSq : ℝ} (hP : 0 < P) (S : Finset (Fin L)) :
    ammseFeasible h phi P σSq S ↔
      ∀ ℓ ∉ S,
        ‖phi ℓ‖ ^ 2 < P * ‖bilinearPair (mmseSubsetReceiver h phi P σSq S) (h ℓ)‖ ^ 2 ∨
          phi ℓ = 0 := by
  rw [ammseFeasible_def, mmseSubsetReceiver_def]
  constructor
  · intro hfeas ℓ hℓ
    exact (mmseSubsetScaling_isMMSEPhaseFeasibleSetting_iff (fun _ ↦ norm_one) hP).mp
      (isMMSEPhaseFeasibleSetting_of_isMMSEFeasibleSetting hfeas) ℓ hℓ
  · intro hout
    have hp := (mmseSubsetScaling_isMMSEPhaseFeasibleSetting_iff (fun _ ↦ norm_one) hP).mpr hout
    rw [isMMSEPhaseFeasibleSetting_iff] at hp
    rw [isMMSEFeasibleSetting_iff, mmseSubsetReceiver_def]
    exact ⟨fun ℓ hℓ ↦ by simpa using (hp.1 ⟨ℓ, hℓ⟩).2, hp.2⟩

/-- Aggregation MSE objective minimized greedily at each step of AMMSE (Section VI-B). -/
noncomputable def ammseCost (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P σSq : ℝ) (S : Finset (Fin L)) : ℝ :=
  aggrError h phi σSq (mmseSubsetReceiver h phi P σSq S)
    (mmseSubsetScaling h phi P σSq S (fun _ ↦ 1))

lemma ammseCost_def (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P σSq : ℝ) (S : Finset (Fin L)) :
    ammseCost h phi P σSq S =
      aggrError h phi σSq (mmseSubsetReceiver h phi P σSq S)
        (mmseSubsetScaling h phi P σSq S (fun _ ↦ 1)) := by
  rfl

/-- Approximate MMSE (AMMSE) greedy tree search algorithm (Section VI-B). -/
noncomputable def ammseSearch (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P σSq : ℝ) : Finset (Fin L) × ℕ :=
  greedyTreeSearch (ammseFeasible h phi P σSq) (ammseCost h phi P σSq)

theorem ammseFeasible_univ (h : Fin L → EuclideanSpace ℂ (Fin N)) (phi : Fin L → ℂ)
    (P σSq : ℝ) :
    ammseFeasible h phi P σSq Finset.univ := by
  rw [ammseFeasible_def]
  have hscale :
      mmseSubsetScaling h phi P σSq Finset.univ (fun _ ↦ 1) = fun _ ↦ (Real.sqrt P : ℂ) := by
    ext ℓ
    simp
  rw [hscale]
  exact mmse_univ_isMMSEFeasibleSetting h phi P σSq

theorem ammseCost_mono {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ}
    {P σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq)
    {S₁ S₂ : Finset (Fin L)} (hfeas₁ : ammseFeasible h phi P σSq S₁)
    (hfeas₂ : ammseFeasible h phi P σSq S₂) (hsub : S₁ ⊆ S₂) :
    ammseCost h phi P σSq S₁ ≤ ammseCost h phi P σSq S₂ :=
  lemma_two_set_MMSE hsub hP hσ hfeas₁ hfeas₂

/-- Correctness, aggregation-error descent, and `L (L + 1) / 2` complexity bound for the AMMSE
algorithm (Section VI-B). -/
theorem ammseSearch_spec {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ}
    {P σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq) :
    let res := ammseSearch h phi P σSq
    ammseFeasible h phi P σSq res.1 ∧
      aggrError h phi σSq (mmseSubsetReceiver h phi P σSq res.1)
          (mmseSubsetScaling h phi P σSq res.1 (fun _ ↦ 1)) ≤
        aggrError h phi σSq (mmseSubsetReceiver h phi P σSq Finset.univ)
          (fun _ ↦ (Real.sqrt P : ℂ)) ∧
      res.2 ≤ L * (L + 1) / 2 ∧
      ∀ ℓ ∈ res.1, ¬ ammseFeasible h phi P σSq (res.1.erase ℓ) := by
  dsimp only
  have hroot := ammseFeasible_univ h phi P σSq
  have hfeas := greedyTreeSearch_feasible (ammseCost h phi P σSq) hroot
  have hcost := greedyTreeSearch_cost_le
    (fun _ _ hf₁ hf₂ hsub ↦ ammseCost_mono hP hσ hf₁ hf₂ hsub) hroot
  have hscale :
      mmseSubsetScaling h phi P σSq Finset.univ (fun _ ↦ 1) = fun _ ↦ (Real.sqrt P : ℂ) := by
    ext ℓ
    simp
  rw [ammseCost_def, ammseCost_def, hscale] at hcost
  exact ⟨hfeas, hcost, greedyTreeSearch_checks_le _ _,
    greedyTreeSearch_no_feasible_erase _ _⟩

end GreedyTreeAlgorithms

end Papers.arxiv_2211_03449
