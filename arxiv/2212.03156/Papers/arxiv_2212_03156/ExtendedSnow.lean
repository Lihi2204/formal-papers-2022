module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Stekolshchik, "Extending Snow's
   algorithm for computations in the finite Weyl groups", arXiv:2212.03156 (v1),
   https://arxiv.org/abs/2212.03156, DOI: https://doi.org/10.1186/s13663-023-00755-w. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2212_03156.SnowAlgorithm

/-!
# Extended Snow's Algorithm: Double Identification and Single-Pass Inverse Pairing

Formalizes Sections 1.2 and 3 and Appendices B.2–B.3 of Rafael Stekolshchik's
*"Extending Snow's algorithm for computations in the finite Weyl groups"* (`arXiv:2212.03156v1`,
DOI `10.1186/s13663-023-00755-w`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Word-reversal inverse law (§1.2)**: `reindexedWordProd_inv_eq_reverse`,
  `reindexedWordProd_eq_one_of_even_of_reverse_eq`,
  `snowCanonicalWord_reverse_ne_of_inv_eq_self_of_even`, and `snowCanonicalWord_reverse_ne_B2`
  (showing `ω.reverse` need not remain the lexicographically canonical reduced word of `w⁻¹`).
- **Faithful simple-root matrix representation (§3.1, Appendix B.1)**: `simpleReflMatrix`,
  `baseCartan`, `weylToMatrixHom`, `weylToMatrixHom_injective`, and
  `weylToMatrixHom_ofIdx_eq_simpleReflMatrix`.
- **Matrix-inversion-free double identification (§3.2–§3.3, Appendix B.2)**: `SnowDoubleElem`,
  `snowDoubleLevels`, `weylSnowDoubleLevels`, `mem_weylSnowDoubleLevels_invariant`,
  `nodup_and_mem_map_weight_weylSnowDoubleLevels`,
  and `nodup_matr_and_mem_weylSnowDoubleLevels_iff`.
- **Single-pass inverse pairing & Remark 3.1 (§3.4, Appendix B.3)**: `SnowPairingState`,
  `snowPairingStep`, `snowSinglePassPairing`, `snowSinglePassPairing_weylSnowDoubleLevels_spec`,
  `remarkable_level_partition_counts` (`2 * δ = ν - ω₂` and `2 * δ ≤ ν`), and the concrete `A₂`
  level-`2` counterexample `remarkable_strict_ineq_fails_A2_level_two` (`2 * δ = ν = 2`).

## Source correspondence

- §1.2: `reindexedWordProd_inv_eq_reverse`,
  `mem_orbitLevel_inv_iff_of_mem_openDominantChamber`, `snowCanonicalWord_reverse_ne_B2`.
- §3.1–§3.3 & App. B.2–B.3:
  `simpleReflMatrix`, `weylToMatrixHom_injective`, `weylSnowDoubleLevels`,
  `snowSinglePassPairing_weylSnowDoubleLevels_spec`, `remarkable_level_partition_counts`.

## Formalization Notes
- §3.3 Remark 3.1 (`Intro.tex`, lines 457–458): $2\delta = \nu - \omega_2 \le \nu$ holds generally,
  while $2\delta < \nu$ fails when $\omega_2 = 0$ (`remarkable_strict_ineq_fails_A2_level_two`).
-/

public section

namespace Papers.arxiv_2212_03156

open Function Set

/-! ### §1.2 Word-Reversal Inverse Law and Canonical Reduced-Word Non-Preservation -/

section WordReversal

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (b : P.Base)

section CoxeterWords

variable [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- Concatenation of generator words maps to group multiplication under `reindexedWordProd`. -/
@[simp]
theorem reindexedWordProd_append {κ : Type*} (e : κ ≃ b.support) (ω₁ ω₂ : List κ) :
    reindexedWordProd P b e (ω₁ ++ ω₂) =
      reindexedWordProd P b e ω₁ * reindexedWordProd P b e ω₂ := by
  induction ω₁ with
  | nil => simp
  | cons p ω ih => simp [ih, mul_assoc]

/-- A singleton generator word `[p]` evaluates to the simple reflection `s_{e p}`. -/
theorem reindexedWordProd_singleton {κ : Type*} (e : κ ≃ b.support) (p : κ) :
    reindexedWordProd P b e [p] = RootPairing.weylGroup.ofIdx P (e p) := by
  rw [reindexedWordProd_cons, reindexedWordProd_nil, mul_one]

/-- **Word-reversal inverse identity**: for any generator word `ω : List κ`, the inverse in
`P.weylGroup` of `reindexedWordProd P b e ω` is `reindexedWordProd P b e ω.reverse`. -/
theorem reindexedWordProd_inv_eq_reverse {κ : Type*} (e : κ ≃ b.support) (ω : List κ) :
    (reindexedWordProd P b e ω)⁻¹ = reindexedWordProd P b e ω.reverse := by
  induction ω with
  | nil => simp
  | cons p ω ih =>
    have hinv : (RootPairing.weylGroup.ofIdx P (e p))⁻¹ =
        RootPairing.weylGroup.ofIdx P (e p) :=
      inv_eq_of_mul_eq_one_right (RootPairing.weylGroup.ofIdx_mul_self P (e p))
    rw [reindexedWordProd_cons, mul_inv_rev, ih, hinv, List.reverse_cons,
      reindexedWordProd_append, reindexedWordProd_singleton]

/-- Every palindromic generator word (`ω.reverse = ω`) of even length evaluates to `1` in
`P.weylGroup`, because outer simple reflections cancel pairwise from the outside in. -/
theorem reindexedWordProd_eq_one_of_even_of_reverse_eq {κ : Type*} (e : κ ≃ b.support) :
    ∀ ω : List κ, Even ω.length → ω.reverse = ω → reindexedWordProd P b e ω = 1 := by
  suffices h : ∀ n : ℕ, ∀ ω : List κ, ω.length = n → Even n → ω.reverse = ω →
      reindexedWordProd P b e ω = 1 from
    fun ω heven hrev ↦ h ω.length ω rfl heven hrev
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ω hlen heven hrev
    rcases ω with _ | ⟨a, rest⟩
    · simp
    · rcases rest with _ | ⟨c, tail⟩
      · subst hlen
        have hnot : ¬ Even (1 : ℕ) := by decide
        exact absurd heven hnot
      · set t := c :: tail
        have ht_ne : t ≠ [] := List.cons_ne_nil c tail
        set mid := t.dropLast
        set d := t.getLast ht_ne
        have ht_eq : mid ++ [d] = t := List.dropLast_append_getLast ht_ne
        have hω_eq : a :: t = a :: (mid ++ [d]) := congrArg (a :: ·) ht_eq.symm
        rw [hω_eq] at hrev hlen ⊢
        have hrev' : d :: (mid.reverse ++ [a]) = a :: (mid ++ [d]) := by
          simpa [List.reverse_cons, List.reverse_append] using hrev
        obtain ⟨hda, hmid_app⟩ := List.cons.inj hrev'
        subst hda
        have hmid_rev : mid.reverse = mid := List.append_cancel_right hmid_app
        have hmid_len : mid.length + 2 = n := by
          simpa [List.length_append] using hlen
        have hmid_even : Even mid.length := by
          have h2 : Even (mid.length + 2) := hmid_len ▸ heven
          exact (Nat.even_add.mp h2).mpr even_two
        have hmid_one : reindexedWordProd P b e mid = 1 :=
          ih mid.length (by omega) mid rfl hmid_even hmid_rev
        rw [reindexedWordProd_cons, reindexedWordProd_append, hmid_one, one_mul,
          reindexedWordProd_singleton, RootPairing.weylGroup.ofIdx_mul_self]

private lemma longestElement_inv_eq_self [P.IsRootSystem] :
    (TauCeti.longestElement P b)⁻¹ = TauCeti.longestElement P b :=
  TauCeti.longestElement_inv P b

end CoxeterWords

section OrderedWordReversal

variable [LinearOrder R] [IsStrictOrderedRing R] [Finite ι] [P.IsCrystallographic] [P.IsReduced]
  [P.flip.IsReduced]

/-- On a regular dominant weight `μ ∈ RootPairing.openDominantChamber P b`, an element
`w : P.weylGroup` places `w • μ` in `orbitLevel P b μ k` if and only if `w⁻¹ • μ` lies in
`orbitLevel P b μ k` (`w` and `w⁻¹` always belong to the same level). -/
theorem mem_orbitLevel_inv_iff_of_mem_openDominantChamber [Finite P.weylGroup]
    {μ : M} (hμ : μ ∈ RootPairing.openDominantChamber P b) (w : P.weylGroup) (k : ℕ) :
    w⁻¹ • μ ∈ orbitLevel P b μ k ↔ w • μ ∈ orbitLevel P b μ k := by
  simp only [mem_orbitLevel, MulAction.mem_orbit, true_and,
    weightLevel_smul_of_mem_openDominantChamber P b hμ, weylLength_inv]

/-- **General obstruction to canonical reduced-word preservation under reversal**: whenever
`w : P.weylGroup` is self-inverse (`w⁻¹ = w`) and has positive even Coxeter length, reversing
`snowCanonicalWord P b e hnodup_ord hfull hμ w` never agrees with
`snowCanonicalWord P b e hnodup_ord hfull hμ w⁻¹`. -/
theorem snowCanonicalWord_reverse_ne_of_inv_eq_self_of_even [P.IsRootSystem]
    {κ : Type*} [LinearOrder κ] (e : κ ≃ b.support)
    {order : List κ} (hnodup_ord : order.Nodup) (hfull : ∀ q : κ, q ∈ order)
    {μ : M} (hμ : μ ∈ RootPairing.openDominantChamber P b)
    {w : P.weylGroup} (hinv : w⁻¹ = w) (heven : Even (weylLength P b w))
    (hpos : 0 < weylLength P b w) :
    (snowCanonicalWord P b e hnodup_ord hfull hμ w).reverse ≠
      snowCanonicalWord P b e hnodup_ord hfull hμ w⁻¹ := by
  rw [hinv]
  intro hrev
  obtain ⟨hprod, hlen⟩ := snowCanonicalWord_spec P b e hnodup_ord hfull hμ w
  have hone : reindexedWordProd P b e (snowCanonicalWord P b e hnodup_ord hfull hμ w) = 1 :=
    reindexedWordProd_eq_one_of_even_of_reverse_eq P b e _ (hlen.symm ▸ heven) hrev
  rw [hprod] at hone
  rw [hone, weylLength_one] at hpos
  exact lt_irrefl 0 hpos

end OrderedWordReversal

end WordReversal

section RationalPinnedHelpers

open TauCeti.DynkinType

/-- On the rational root system of any valid Dynkin type `t`, evaluating the `i`-th Bourbaki
simple coroot on `v : Fin t.rank → ℚ` extracts the `i`-th coordinate `v i`. -/
theorem coroot'_rationalRootSystem_simpleSupportEquiv (t : TauCeti.DynkinType) (ht : t.Valid)
    (i : Fin t.rank) (v : Fin t.rank → ℚ) :
    (t.rationalRootSystem ht).coroot' (t.simpleSupportEquiv ht i) v = v i := by
  rw [LinearMap.flip_apply, t.toLinearMap_rationalRootSystem ht, t.coe_simpleSupportEquiv ht]
  have hcor : (t.rationalRootSystem ht).coroot (t.simpleIndex ht i) = Pi.single i 1 := by
    ext k
    rw [t.coroot_rationalRootSystem ht, t.coroot_simpleIndex ht]
    simp [Pi.single_apply]
  rw [hcor, dotProduct_single, mul_one]

/-- On the rational root system of any valid Dynkin type `t`, the all-ones vector
`fun _ ↦ (1 : ℚ)` (the Weyl vector `∑ ϖ_i`) lies in `RootPairing.openDominantChamber`. -/
theorem ones_mem_openDominantChamber_rationalRootSystem (t : TauCeti.DynkinType) (ht : t.Valid) :
    (fun _ : Fin t.rank ↦ (1 : ℚ)) ∈
      RootPairing.openDominantChamber (t.rationalRootSystem ht) (t.rationalBase ht) := by
  rw [RootPairing.mem_openDominantChamber]
  intro j hj
  obtain ⟨i, hi⟩ := t.exists_simpleIndex_eq_of_mem_support hj
  have h := coroot'_rationalRootSystem_simpleSupportEquiv t ht i (fun _ ↦ 1)
  have hj_eq : (j : Fin t.numRoots) = (t.simpleSupportEquiv ht i : Fin t.numRoots) := by
    rw [t.coe_simpleSupportEquiv ht]
    exact hi.symm
  rw [hj_eq, h]
  norm_num

/-- **Concrete rank-two `B₂` witness that word reversal breaks Snow's canonical reduced words**:
on the rational root system of type `B₂` with regular dominant weight `μ = (1, 1)` and standard
index order `[0, 1]`, the longest element `w₀` (at level `4`) satisfies
`(snowCanonicalWord ... w₀).reverse ≠ snowCanonicalWord ... w₀⁻¹`. -/
theorem snowCanonicalWord_reverse_ne_B2 :
    let t := TauCeti.DynkinType.B 2
    let ht : t.Valid := TauCeti.DynkinType.valid_B.mpr (by decide)
    let P := t.rationalRootSystem ht
    let b := t.rationalBase ht
    let _ : P.flip.IsReduced := P.flip_isReduced
    let e := t.simpleSupportEquiv ht
    let order : List (Fin 2) := List.finRange 2
    let hnodup : order.Nodup := List.nodup_finRange 2
    let hfull : ∀ q : Fin 2, q ∈ order := List.mem_finRange
    let hμ := ones_mem_openDominantChamber_rationalRootSystem t ht
    let w₀ := TauCeti.longestElement P b
    (snowCanonicalWord P b e hnodup hfull hμ w₀).reverse ≠
      snowCanonicalWord P b e hnodup hfull hμ w₀⁻¹ := by
  intro t ht P b _ e order hnodup hfull hμ w₀
  have hcard : (TauCeti.posRoots P b).ncard = 4 := by
    rw [TauCeti.ncard_posRoots_eq_natCard_div_two]
    have hnum : t.numRoots = 8 := by decide
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, hnum]
  have hlen : weylLength P b w₀ = 4 := by
    change weylLength P b (TauCeti.longestElement P b) = 4
    rw [weylLength_longestElement, hcard]
  have hev : Even (weylLength P b w₀) := by rw [hlen]; decide
  have hpos : 0 < weylLength P b w₀ := by rw [hlen]; omega
  exact snowCanonicalWord_reverse_ne_of_inv_eq_self_of_even P b e
    hnodup hfull hμ (longestElement_inv_eq_self P b) hev hpos

end RationalPinnedHelpers

/-! ### §3.1 Faithful Matrix Representation and Matrix-Inversion-Free Double Identification -/

section SimpleReflMatrix

/-- Simple-reflection matrix `s_p` associated with a Cartan matrix `C : Matrix κ κ ℤ` in the
simple-root basis: `(simpleReflMatrix C p)_{q, r} = δ_{q, r} - δ_{q, p} C_{r, p}`. -/
def simpleReflMatrix {κ R : Type*} [DecidableEq κ] [Ring R] (C : Matrix κ κ ℤ) (p : κ) :
    Matrix κ κ R :=
  Matrix.of fun q r ↦ (if q = r then 1 else 0) - if q = p then (C r p : R) else 0

/-- Definitional unfolding of `simpleReflMatrix`. -/
lemma simpleReflMatrix_def {κ R : Type*} [DecidableEq κ] [Ring R] (C : Matrix κ κ ℤ) (p : κ) :
    simpleReflMatrix C p =
      Matrix.of fun q r ↦ (if q = r then 1 else 0) - if q = p then (C r p : R) else 0 := (rfl)

/-- Entrywise evaluation of `simpleReflMatrix`. -/
@[simp, grind =]
theorem simpleReflMatrix_apply {κ R : Type*} [DecidableEq κ] [Ring R] (C : Matrix κ κ ℤ)
    (p q r : κ) :
    simpleReflMatrix (R := R) C p q r =
      (if q = r then 1 else 0) - if q = p then (C r p : R) else 0 := (rfl)

/-- Whenever the diagonal Cartan entry `C p p` equals `2`, `simpleReflMatrix C p` is involutory:
`simpleReflMatrix C p * simpleReflMatrix C p = 1`. -/
theorem simpleReflMatrix_mul_self {κ R : Type*} [Fintype κ] [DecidableEq κ] [Ring R]
    (C : Matrix κ κ ℤ) {p : κ} (hdiag : C p p = 2) :
    simpleReflMatrix (R := R) C p * simpleReflMatrix (R := R) C p = 1 := by
  ext q r
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hqp : q = p
  · subst hqp
    have hdiag_cast : (C q q : R) = 2 := by rw [hdiag, Int.cast_ofNat]
    by_cases hqr : q = r
    · subst hqr
      rw [Finset.sum_eq_single q]
      · simp [hdiag_cast]; norm_num
      · intro k _ hkq
        have hqk : q ≠ k := fun h ↦ hkq h.symm
        simp [hkq, hqk]
      · intro h; exact absurd (Finset.mem_univ q) h
    · rw [Finset.sum_eq_add q r hqr]
      · have hrq : r ≠ q := fun h ↦ hqr h.symm
        simp only [simpleReflMatrix_apply, ↓reduceIte, hqr, hrq, hdiag_cast, sub_zero, zero_sub,
          mul_neg, mul_one]
        norm_num
      · intro k _ ⟨hkq, hkr⟩
        have hqk : q ≠ k := fun h ↦ hkq h.symm
        simp [hkq, hqk, hkr]
      · intro h; exact absurd (Finset.mem_univ q) h
      · intro h; exact absurd (Finset.mem_univ r) h
  · simp only [simpleReflMatrix_apply, hqp, ↓reduceIte, sub_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ]

end SimpleReflMatrix

section FaithfulRepresentation

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)

/-- For any root pairing `P`, the Weyl group `P.weylGroup` acts faithfully on the weight space `M`.
-/
scoped instance faithfulSMul_weylGroup : FaithfulSMul P.weylGroup M where
  eq_of_smul_eq_smul {g₁ g₂} h := by
    suffices hu : g₁⁻¹ * g₂ = 1 from eq_of_inv_mul_eq_one hu
    set u : P.weylGroup := g₁⁻¹ * g₂
    have hu_smul : ∀ m : M, u • m = m := fun m ↦ by
      change (g₁⁻¹ * g₂) • m = m
      rw [mul_smul, ← h m, inv_smul_smul]
    apply Subtype.ext
    refine RootPairing.Equiv.ext ?_ ?_ ?_
    · exact LinearMap.ext fun m ↦ hu_smul m
    · refine LinearMap.ext fun n ↦ P.flip.toPerfPair.injective (LinearMap.ext fun m ↦ ?_)
      change P.toLinearMap m (u.1.coweightEquiv n) = P.toLinearMap m n
      rw [← u.1.toLinearMap_weightEquiv m n]
      exact congrArg (fun x ↦ P.toLinearMap x n) (hu_smul m)
    · refine _root_.Equiv.ext fun j ↦ P.root.injective ?_
      have hroot := hu_smul (P.root j)
      change (u : P.Aut) • P.root j = P.root j at hroot
      simpa [RootPairing.Equiv.root_indexEquiv_eq_smul] using hroot

/-- Reindexed Cartan matrix of `b` with transparent entrywise access along `e : κ ≃ b.support`. -/
noncomputable def baseCartan [P.IsCrystallographic] (b : P.Base) {κ : Type*} (e : κ ≃ b.support) :
    Matrix κ κ ℤ :=
  Matrix.of fun p q ↦ b.cartanMatrix (e p) (e q)

/-- Entrywise evaluation of `baseCartan`. -/
@[simp, grind =]
theorem baseCartan_apply [P.IsCrystallographic] (b : P.Base) {κ : Type*} (e : κ ≃ b.support)
    (p q : κ) :
    baseCartan P b e p q = b.cartanMatrix (e p) (e q) := (rfl)

/-- **Faithful matrix representation of `P.weylGroup`** in the `e`-indexed simple-root basis
`b.toWeightBasis.reindex e.symm`, sending `w : P.weylGroup` to the matrix of `x ↦ w • x`. -/
noncomputable def weylToMatrixHom [P.IsRootSystem] (b : P.Base)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ≃ b.support) :
    P.weylGroup →* Matrix κ κ R where
  toFun w :=
    LinearMap.toMatrix (b.toWeightBasis.reindex e.symm) (b.toWeightBasis.reindex e.symm)
      (RootPairing.Equiv.weightHom P (w : P.Aut)).toLinearMap
  map_one' := by
    have hlin : (RootPairing.Equiv.weightHom P ((1 : P.weylGroup) : P.Aut)).toLinearMap =
        LinearMap.id := by
      ext x; simp
    rw [hlin, LinearMap.toMatrix_id]
  map_mul' w₁ w₂ := by
    have hlin : (RootPairing.Equiv.weightHom P ((w₁ * w₂ : P.weylGroup) : P.Aut)).toLinearMap =
        (RootPairing.Equiv.weightHom P (w₁ : P.Aut)).toLinearMap.comp
          (RootPairing.Equiv.weightHom P (w₂ : P.Aut)).toLinearMap := by
      ext x; simp
    rw [hlin, LinearMap.toMatrix_comp (b.toWeightBasis.reindex e.symm)
      (b.toWeightBasis.reindex e.symm) (b.toWeightBasis.reindex e.symm)]

/-- Definitional unfolding of `weylToMatrixHom` at an element `w : P.weylGroup`. -/
lemma weylToMatrixHom_apply [P.IsRootSystem] (b : P.Base)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ≃ b.support) (w : P.weylGroup) :
    weylToMatrixHom P b e w =
      LinearMap.toMatrix (b.toWeightBasis.reindex e.symm) (b.toWeightBasis.reindex e.symm)
        (RootPairing.Equiv.weightHom P (w : P.Aut)).toLinearMap := (rfl)

/-- **Faithfulness of `weylToMatrixHom`**: two Weyl-group elements have the same matrix in the
simple-root basis if and only if they are equal in `P.weylGroup`. -/
theorem weylToMatrixHom_injective [P.IsRootSystem] (b : P.Base)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ≃ b.support) :
    Injective (weylToMatrixHom P b e) := by
  classical
  intro w₁ w₂ hmat
  have hlin : (RootPairing.Equiv.weightHom P (w₁ : P.Aut)).toLinearMap =
      (RootPairing.Equiv.weightHom P (w₂ : P.Aut)).toLinearMap :=
    (LinearMap.toMatrix (b.toWeightBasis.reindex e.symm)
      (b.toWeightBasis.reindex e.symm)).injective hmat
  exact eq_of_smul_eq_smul fun m : M ↦ LinearMap.congr_fun hlin m

/-- On any crystallographic root system, `weylToMatrixHom P b e` sends the simple reflection
`s_{e p}` to `simpleReflMatrix (baseCartan P b e) p`. -/
theorem weylToMatrixHom_ofIdx_eq_simpleReflMatrix [P.IsRootSystem]
    [P.IsCrystallographic] (b : P.Base) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : κ ≃ b.support) (p : κ) :
    weylToMatrixHom P b e (RootPairing.weylGroup.ofIdx P (e p)) =
      simpleReflMatrix (baseCartan P b e) p := by
  ext q r
  set B := b.toWeightBasis.reindex e.symm
  have hBr : ∀ k : κ, B k = P.root (e k) := fun k ↦ by simp [B]
  rw [weylToMatrixHom_apply, LinearMap.toMatrix_apply]
  change B.repr (RootPairing.weylGroup.ofIdx P (e p) • B r) q = _
  rw [hBr r, ofIdx_smul_eq_sub_coroot'_smul_root, P.root_coroot'_eq_pairing,
    ← b.algebraMap_cartanMatrixIn_apply ℤ (e r) (e p), ← hBr r, ← hBr p,
    map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
    B.repr_self, B.repr_self, Finsupp.single_apply, Finsupp.single_apply,
    simpleReflMatrix_apply, baseCartan_apply]
  have hcart : (RootPairing.Base.cartanMatrixIn ℤ b (e r) (e p) : R) =
      (b.cartanMatrix (e r) (e p) : R) := rfl
  rw [hcart]
  by_cases hqr : q = r
  · subst hqr
    by_cases hqp : q = p
    · subst hqp; simp
    · have hpq : p ≠ q := fun h ↦ hqp h.symm
      simp [hqp, hpq]
  · have hrq : r ≠ q := fun h ↦ hqr h.symm
    by_cases hqp : q = p
    · subst hqp; simp [hqr, hrq]
    · have hpq : p ≠ q := fun h ↦ hqp h.symm
      simp [hqr, hrq, hqp, hpq]

end FaithfulRepresentation

section DoubleIdentification

/-- **Double-identified Weyl element record** carrying the fundamental-weight coordinate vector
`weight`, the canonical reduced word `word`, the reversed word `wordInv`, the representation
matrix `matr`, and the inverse matrix `matrInv` maintained without matrix inversion. -/
@[ext]
structure SnowDoubleElem (κ R Mat : Type*) where
  /-- Fundamental-weight coordinate vector of `w • μ`. -/
  weight : κ → R
  /-- Reduced generator word `s_{i_1} ⋯ s_{i_k}` produced by Snow's traversal. -/
  word : List κ
  /-- Reversed generator word `s_{i_k} ⋯ s_{i_1}` spelling `w⁻¹`. -/
  wordInv : List κ
  /-- Representation matrix of `w`. -/
  matr : Mat
  /-- Representation matrix of `w⁻¹`, updated incrementally on the right. -/
  matrInv : Mat

/-- Level-`0` root record `(y₀, [], [], 1, 1)` of Extended Snow's algorithm. -/
@[expose]
def snowInitialElem {κ R Mat : Type*} [One Mat] (y₀ : κ → R) : SnowDoubleElem κ R Mat where
  weight := y₀
  word := []
  wordInv := []
  matr := 1
  matrInv := 1

/-- Incremental step (`newElem`) extending a double-identified record by reflection `p`:
prepends `p` to `word`, appends `p` to `wordInv`, left-multiplies `matr` by `reflMat p`, and
right-multiplies `matrInv` by `reflMat p` with zero matrix inversions. -/
@[expose]
def snowExtendElem {κ R Mat : Type*} [Ring R] [Mul Mat] (C : Matrix κ κ ℤ) (reflMat : κ → Mat)
    (p : κ) (elem : SnowDoubleElem κ R Mat) : SnowDoubleElem κ R Mat where
  weight := snowCoordReflect C p elem.weight
  word := p :: elem.word
  wordInv := elem.wordInv ++ [p]
  matr := reflMat p * elem.matr
  matrInv := elem.matrInv * reflMat p

/-- Applying `snowExtendElem` to `snowInitialElem` sets both `word` and `wordInv` to `[p]` and
both `matr` and `matrInv` to `reflMat p`. -/
@[simp]
theorem snowExtendElem_initial {κ R Mat : Type*} [Ring R] [Monoid Mat] (C : Matrix κ κ ℤ)
    (reflMat : κ → Mat) (p : κ) (y₀ : κ → R) :
    snowExtendElem C reflMat p (snowInitialElem y₀) =
      { weight := snowCoordReflect C p y₀
        word := [p]
        wordInv := [p]
        matr := reflMat p
        matrInv := reflMat p } := by
  simp [snowExtendElem, snowInitialElem]

/-- Single level-transition step of `snowDoubleLevels` without matrix inversion. -/
@[expose]
def snowDoubleNextLevel {κ R Mat : Type*} [LT κ] [DecidableLT κ] [Ring R] [LinearOrder R]
    [Mul Mat] (C : Matrix κ κ ℤ) (reflMat : κ → Mat) (order : List κ)
    (L : List (SnowDoubleElem κ R Mat)) : List (SnowDoubleElem κ R Mat) :=
  L.flatMap fun elem ↦
    (order.filter fun p ↦ snowAcceptsCoord C order elem.weight p).map fun p ↦
      snowExtendElem C reflMat p elem

/-- Iterated level-by-level double-identified Snow enumerator starting from `snowInitialElem y₀`. -/
@[expose]
def snowDoubleLevels {κ R Mat : Type*} [LT κ] [DecidableLT κ] [Ring R] [LinearOrder R]
    [One Mat] [Mul Mat] (C : Matrix κ κ ℤ) (reflMat : κ → Mat) (order : List κ)
    (y₀ : κ → R) : ℕ → List (SnowDoubleElem κ R Mat)
  | 0 => [snowInitialElem y₀]
  | k + 1 => snowDoubleNextLevel C reflMat order (snowDoubleLevels C reflMat order y₀ k)

/-- In any monoid, if `m * mInv = 1` and `mInv * m = 1`, then `m` squares to `1` (`m * m = 1`)
if and only if `m = mInv`. -/
theorem mul_self_eq_one_iff_eq_inv_of_mul_eq_one {Mat : Type*} [Monoid Mat] {m mInv : Mat}
    (hm₁ : m * mInv = 1) (hm₂ : mInv * m = 1) :
    m * m = 1 ↔ m = mInv := by
  constructor
  · intro hsq
    calc m = 1 * m := (one_mul m).symm
      _ = (mInv * m) * m := by rw [hm₂]
      _ = mInv * (m * m) := mul_assoc mInv m m
      _ = mInv * 1 := by rw [hsq]
      _ = mInv := mul_one mInv
  · rintro rfl
    exact hm₁

/-- **Matrix-inversion-free inductive invariants of `snowDoubleLevels`**: at every level `k`, each
generated record `elem` satisfies `elem.word.length = k`, `elem.wordInv = elem.word.reverse`,
`elem.matr = (elem.word.map reflMat).prod`, `elem.matrInv = (elem.wordInv.map reflMat).prod`, and
(whenever each `reflMat p` is involutory) `elem.matr * elem.matrInv = 1` and
`elem.matrInv * elem.matr = 1`. -/
theorem mem_snowDoubleLevels_alg_invariant {κ R Mat : Type*} [LT κ] [DecidableLT κ] [Ring R]
    [LinearOrder R] [Monoid Mat] (C : Matrix κ κ ℤ) (reflMat : κ → Mat) (order : List κ)
    (y₀ : κ → R) (hrefl : ∀ p : κ, reflMat p * reflMat p = 1) (k : ℕ) :
    ∀ elem ∈ snowDoubleLevels C reflMat order y₀ k,
      elem.word.length = k ∧
        elem.wordInv = elem.word.reverse ∧
        elem.matr = (elem.word.map reflMat).prod ∧
        elem.matrInv = (elem.wordInv.map reflMat).prod ∧
        elem.matr * elem.matrInv = 1 ∧
        elem.matrInv * elem.matr = 1 := by
  induction k with
  | zero =>
    intro elem hmem
    simp only [snowDoubleLevels, List.mem_singleton] at hmem
    subst hmem
    simp [snowInitialElem]
  | succ k ih =>
    intro elem hmem
    simp only [snowDoubleLevels, snowDoubleNextLevel, List.mem_flatMap, List.mem_map,
      List.mem_filter] at hmem
    obtain ⟨prev, hprev, p, -, rfl⟩ := hmem
    obtain ⟨hlen, hrev, hmatr, hmatrInv, hmul₁, hmul₂⟩ := ih prev hprev
    refine ⟨by simp [snowExtendElem, hlen], by simp [snowExtendElem, hrev],
      by simp [snowExtendElem, hmatr], by simp [snowExtendElem, hmatrInv], ?_, ?_⟩
    · dsimp only [snowExtendElem]
      calc (reflMat p * prev.matr) * (prev.matrInv * reflMat p)
          = reflMat p * (prev.matr * prev.matrInv) * reflMat p := by simp [mul_assoc]
        _ = reflMat p * reflMat p := by rw [hmul₁, mul_one]
        _ = 1 := hrefl p
    · dsimp only [snowExtendElem]
      calc (prev.matrInv * reflMat p) * (reflMat p * prev.matr)
          = prev.matrInv * (reflMat p * reflMat p) * prev.matr := by simp [mul_assoc]
        _ = prev.matrInv * prev.matr := by rw [hrefl p, mul_one]
        _ = 1 := hmul₂

section BaseCoords

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) (b : P.Base)

/-- Exposed fundamental-weight coordinate map matching `reindexedCoords P b e x`. -/
@[expose]
def baseCoords {κ : Type*} (e : κ ≃ b.support) (x : M) : κ → R :=
  fun p ↦ weightCoords P b x (e p)

@[simp, grind =]
theorem baseCoords_apply {κ : Type*} (e : κ ≃ b.support) (x : M) (p : κ) :
    baseCoords P b e x p = weightCoords P b x (e p) := (rfl)

theorem baseCoords_injective [P.IsRootSystem] {κ : Type*} (e : κ ≃ b.support) :
    Injective (baseCoords P b e) := by
  intro x y hxy
  rw [eq_sum_weightCoords_smul_fundamentalWeightBasis P b x,
    eq_sum_weightCoords_smul_fundamentalWeightBasis P b y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := congrFun hxy (e.symm i)
  simp only [baseCoords_apply, e.apply_symm_apply] at h
  rw [h]

theorem baseCoords_ofIdx_smul [P.IsCrystallographic] {κ : Type*} (e : κ ≃ b.support) (p : κ)
    (x : M) :
    baseCoords P b e (RootPairing.weylGroup.ofIdx P (e p) • x) =
      snowCoordReflect (baseCartan P b e) p (baseCoords P b e x) := by
  ext q
  simp only [baseCoords_apply, snowCoordReflect_apply, baseCartan_apply]
  exact weightCoords_ofIdx_smul P b (e p) (e q) x

end BaseCoords

section WeylDoubleLevels

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced]
  [P.flip.IsReduced] [P.IsRootSystem] (b : P.Base)

/-- Canonical root-system instantiation of `snowDoubleLevels` using `baseCartan P b e`,
`simpleReflMatrix (baseCartan P b e)`, and `baseCoords P b e μ`. -/
@[expose]
noncomputable def weylSnowDoubleLevels {κ : Type*} [LinearOrder κ] [Fintype κ]
    (e : κ ≃ b.support) (order : List κ) (μ : M) (k : ℕ) :
    List (SnowDoubleElem κ R (Matrix κ κ R)) :=
  snowDoubleLevels (baseCartan P b e) (simpleReflMatrix (baseCartan P b e)) order
    (baseCoords P b e μ) k

/-- Full root-system soundness of `weylSnowDoubleLevels` at level `k` for any dominant weight
`μ ∈ RootPairing.dominantChamber P b`. -/
theorem mem_weylSnowDoubleLevels_invariant {κ : Type*} [LinearOrder κ] [Fintype κ]
    (e : κ ≃ b.support) {order : List κ} (hfull : ∀ q : κ, q ∈ order)
    {μ : M} (hμ : μ ∈ RootPairing.dominantChamber P b) (k : ℕ)
    {elem : SnowDoubleElem κ R (Matrix κ κ R)}
    (hmem : elem ∈ weylSnowDoubleLevels P b e order μ k) :
    let _ : Finite P.weylGroup := RootPairing.finite_weylGroup P
    elem.word.length = k ∧
      elem.wordInv = elem.word.reverse ∧
      weylLength P b (reindexedWordProd P b e elem.word) = k ∧
      weightLevel P b (reindexedWordProd P b e elem.word • μ) = k ∧
      baseCoords P b e (reindexedWordProd P b e elem.word • μ) = elem.weight ∧
      elem.matr = weylToMatrixHom P b e (reindexedWordProd P b e elem.word) ∧
      elem.matrInv = weylToMatrixHom P b e (reindexedWordProd P b e elem.word)⁻¹ ∧
      elem.matr * elem.matrInv = 1 ∧
      elem.matrInv * elem.matr = 1 := by
  let _ : Finite P.weylGroup := RootPairing.finite_weylGroup P
  have hrefl : ∀ p : κ,
      simpleReflMatrix (R := R) (baseCartan P b e) p *
        simpleReflMatrix (R := R) (baseCartan P b e) p = 1 := fun p ↦
    simpleReflMatrix_mul_self _ (by simp [baseCartan_apply])
  have hprod_mat : ∀ ω : List κ,
      (ω.map (simpleReflMatrix (R := R) (baseCartan P b e))).prod =
        weylToMatrixHom P b e (reindexedWordProd P b e ω) := fun ω ↦ by
    induction ω with
    | nil => simp
    | cons p ω ih =>
      rw [List.map_cons, List.prod_cons, reindexedWordProd_cons, map_mul,
        weylToMatrixHom_ofIdx_eq_simpleReflMatrix, ih]
  induction k generalizing elem with
  | zero =>
    simp only [weylSnowDoubleLevels, snowDoubleLevels, List.mem_singleton] at hmem
    subst hmem
    simp [snowInitialElem, weightLevel_eq_zero_of_mem_dominantChamber P b hμ]
  | succ k ih =>
    have halg := mem_snowDoubleLevels_alg_invariant (baseCartan P b e)
      (simpleReflMatrix (baseCartan P b e)) order (baseCoords P b e μ) hrefl (k + 1) elem hmem
    simp only [weylSnowDoubleLevels, snowDoubleLevels, snowDoubleNextLevel, List.mem_flatMap,
      List.mem_map, List.mem_filter] at hmem
    obtain ⟨prev, hprev, p, ⟨_, hacc⟩, rfl⟩ := hmem
    obtain ⟨hlen₀, hrev₀, hweyl₀, hlvl₀, hcoord₀, hmat₀, hmatInv₀, -, -⟩ := ih hprev
    rw [snowAcceptsCoord_eq_true_iff _ hfull] at hacc
    have hpos : 0 < weightCoords P b (reindexedWordProd P b e prev.word • μ) (e p) := by
      have h := hacc.1
      rwa [← hcoord₀, baseCoords_apply] at h
    have hup := inv_mem_posRoots_and_weylLength_of_weightCoords_pos P b hμ hpos
    refine ⟨halg.1, halg.2.1, ?_, ?_, ?_, ?_, ?_, halg.2.2.2.2.1, halg.2.2.2.2.2⟩
    · dsimp only [snowExtendElem]
      rw [reindexedWordProd_cons, hup.2, hweyl₀]
    · dsimp only [snowExtendElem]
      rw [reindexedWordProd_cons, mul_smul, weightLevel_ofIdx_smul_of_pos P b _ hpos, hlvl₀]
    · dsimp only [snowExtendElem]
      rw [reindexedWordProd_cons, mul_smul, baseCoords_ofIdx_smul, hcoord₀]
    · rw [halg.2.2.1, hprod_mat]
    · rw [halg.2.2.2.1, halg.2.1, hprod_mat, ← reindexedWordProd_inv_eq_reverse]

/-- Weight-coordinate projection of `weylSnowDoubleLevels` is duplicate-free and matches
`orbitLevel P b μ k` for any dominant weight `μ ∈ RootPairing.dominantChamber P b`. -/
theorem nodup_and_mem_map_weight_weylSnowDoubleLevels {κ : Type*} [LinearOrder κ] [Fintype κ]
    (e : κ ≃ b.support) {order : List κ} (hnodup_ord : order.Nodup) (hfull : ∀ q : κ, q ∈ order)
    {μ : M} (hμ : μ ∈ RootPairing.dominantChamber P b) (k : ℕ) :
    let _ : Finite P.weylGroup := RootPairing.finite_weylGroup P
    ((weylSnowDoubleLevels (R := R) P b e order μ k).map SnowDoubleElem.weight).Nodup ∧
      ∀ y : κ → R,
        y ∈ (weylSnowDoubleLevels (R := R) P b e order μ k).map SnowDoubleElem.weight ↔
          ∃ ξ ∈ orbitLevel P b μ k, baseCoords P b e ξ = y := by
  let _ : Finite P.weylGroup := RootPairing.finite_weylGroup P
  induction k with
  | zero =>
    refine ⟨by simp [weylSnowDoubleLevels, snowDoubleLevels], fun y ↦ ?_⟩
    simp only [weylSnowDoubleLevels, snowDoubleLevels, snowInitialElem, List.map_cons,
      List.map_nil, List.mem_singleton]
    rw [orbitLevel_zero_of_mem_dominantChamber P b hμ]
    simp only [Set.mem_singleton_iff, exists_eq_left]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  | succ k ih =>
    obtain ⟨hnodup_k, hmem_k⟩ := ih
    have hnodup_elem_k : (weylSnowDoubleLevels (R := R) P b e order μ k).Nodup :=
      List.Nodup.of_map SnowDoubleElem.weight hnodup_k
    have hmem_succ : ∀ y : κ → R,
        y ∈ (weylSnowDoubleLevels (R := R) P b e order μ (k + 1)).map SnowDoubleElem.weight ↔
          ∃ ξ ∈ orbitLevel P b μ (k + 1), baseCoords P b e ξ = y := by
      intro y
      simp only [weylSnowDoubleLevels, snowDoubleLevels, snowDoubleNextLevel, List.mem_map,
        List.mem_flatMap, List.mem_filter]
      constructor
      · rintro ⟨_, ⟨prev, hprev, p, ⟨_, hacc⟩, rfl⟩, rfl⟩
        have hy : prev.weight ∈
            (weylSnowDoubleLevels (R := R) P b e order μ k).map SnowDoubleElem.weight :=
          List.mem_map.mpr ⟨prev, hprev, rfl⟩
        obtain ⟨ν, hν, hν_eq⟩ := (hmem_k prev.weight).mp hy
        rw [snowAcceptsCoord_eq_true_iff _ hfull] at hacc
        refine ⟨RootPairing.weylGroup.ofIdx P (e p) • ν, ?_, ?_⟩
        · rw [orbitLevel_succ_eq P b hμ k]
          refine ⟨e p, ν, hν, ?_, rfl⟩
          have hp := hacc.1
          rwa [← hν_eq, baseCoords_apply] at hp
        · dsimp only [snowExtendElem]
          rw [baseCoords_ofIdx_smul, hν_eq]
      · rintro ⟨ξ, hξ, rfl⟩
        obtain ⟨⟨ν, p⟩, ⟨hν, hs, hafter⟩, -⟩ := snowExistsUniqueParent P b e hμ hξ
        dsimp only at hν hs hafter
        have hξ_lvl : weightLevel P b ξ = k + 1 := ((mem_orbitLevel P b).mp hξ).2
        have hν_lvl : weightLevel P b ν = k := ((mem_orbitLevel P b).mp hν).2
        have hpos : 0 < weightCoords P b ν (e p) := by
          by_contra hle
          rcases eq_or_lt_of_le (le_of_not_gt hle) with h0 | hlt
          · have := weightLevel_ofIdx_smul_of_eq_zero P b ν h0
            rw [hs, hξ_lvl, hν_lvl] at this; omega
          · have := (weightLevel_ofIdx_smul_of_neg P b ν hlt).2
            rw [hs, hξ_lvl, hν_lvl] at this; omega
        obtain ⟨prev, hprev, hprev_wt⟩ := List.mem_map.mp
          ((hmem_k (baseCoords P b e ν)).mpr ⟨ν, hν, rfl⟩)
        refine ⟨snowExtendElem (baseCartan P b e) (simpleReflMatrix (baseCartan P b e)) p
            prev, ⟨prev, hprev, p, ⟨hfull p, ?_⟩, rfl⟩, ?_⟩
        · rw [snowAcceptsCoord_eq_true_iff _ hfull, hprev_wt]
          refine ⟨by simpa [baseCoords_apply] using hpos, fun q hlt ↦ ?_⟩
          rw [← baseCoords_ofIdx_smul, hs, baseCoords_apply]
          exact hafter q hlt
        · dsimp only [snowExtendElem]
          rw [hprev_wt, ← baseCoords_ofIdx_smul, hs]
    refine ⟨?_, hmem_succ⟩
    simp only [weylSnowDoubleLevels, snowDoubleLevels, snowDoubleNextLevel, List.map_flatMap,
      List.map_map]
    rw [List.nodup_flatMap]
    refine ⟨fun prev hprev ↦ ?_,
      hnodup_elem_k.pairwise_of_forall_ne fun d₁ hd₁ d₂ hd₂ hne ↦ ?_⟩
    · have hy : prev.weight ∈
          (weylSnowDoubleLevels (R := R) P b e order μ k).map SnowDoubleElem.weight :=
        List.mem_map.mpr ⟨prev, hprev, rfl⟩
      obtain ⟨ν, hν, hν_eq⟩ := (hmem_k prev.weight).mp hy
      rw [List.nodup_map_iff_inj_on (hnodup_ord.filter _)]
      intro p₁ hp₁ p₂ hp₂ hp_eq
      dsimp only [Function.comp_def, snowExtendElem] at hp_eq
      rw [List.mem_filter, snowAcceptsCoord_eq_true_iff _ hfull, ← hν_eq] at hp₁ hp₂
      have hpos₁ : 0 < weightCoords P b ν (e p₁) := hp₁.2.1
      have hsmul_eq : RootPairing.weylGroup.ofIdx P (e p₁) • ν =
          RootPairing.weylGroup.ofIdx P (e p₂) • ν :=
        baseCoords_injective P b e
          (by rwa [baseCoords_ofIdx_smul, baseCoords_ofIdx_smul, hν_eq])
      set ξ := RootPairing.weylGroup.ofIdx P (e p₁) • ν
      have hξ : ξ ∈ orbitLevel P b μ (k + 1) := by
        rw [orbitLevel_succ_eq P b hμ k]
        exact ⟨e p₁, ν, hν, hpos₁, rfl⟩
      obtain ⟨_, -, huniq⟩ := snowExistsUniqueParent P b e hμ hξ
      have h₁ := huniq (ν, p₁) ⟨hν, rfl, fun q hlt ↦ by
        have hq := hp₁.2.2 q hlt; rwa [← baseCoords_ofIdx_smul, baseCoords_apply] at hq⟩
      have h₂ := huniq (ν, p₂) ⟨hν, hsmul_eq.symm, fun q hlt ↦ by
        have hq := hp₂.2.2 q hlt
        rwa [← baseCoords_ofIdx_smul, ← hsmul_eq, baseCoords_apply] at hq⟩
      exact congrArg Prod.snd (h₁.trans h₂.symm)
    · dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro y hy₁ hy₂
      obtain ⟨ν₁, hν₁, hν₁_eq⟩ := (hmem_k d₁.weight).mp (List.mem_map.mpr ⟨d₁, hd₁, rfl⟩)
      obtain ⟨ν₂, hν₂, hν₂_eq⟩ := (hmem_k d₂.weight).mp (List.mem_map.mpr ⟨d₂, hd₂, rfl⟩)
      rw [List.mem_map] at hy₁ hy₂
      obtain ⟨p₁, hp₁, rfl⟩ := hy₁
      obtain ⟨p₂, hp₂, heq⟩ := hy₂
      dsimp only [Function.comp_def, snowExtendElem] at heq ⊢
      rw [List.mem_filter, snowAcceptsCoord_eq_true_iff _ hfull] at hp₁ hp₂
      have hpos₁ : 0 < weightCoords P b ν₁ (e p₁) := by
        have h := hp₁.2.1; rwa [← hν₁_eq, baseCoords_apply] at h
      have hsmul_eq : RootPairing.weylGroup.ofIdx P (e p₁) • ν₁ =
          RootPairing.weylGroup.ofIdx P (e p₂) • ν₂ :=
        baseCoords_injective P b e
          (by rw [baseCoords_ofIdx_smul, baseCoords_ofIdx_smul, hν₁_eq, hν₂_eq, heq])
      set ξ := RootPairing.weylGroup.ofIdx P (e p₁) • ν₁
      have hξ : ξ ∈ orbitLevel P b μ (k + 1) := by
        rw [orbitLevel_succ_eq P b hμ k]
        exact ⟨e p₁, ν₁, hν₁, hpos₁, rfl⟩
      obtain ⟨_, -, huniq⟩ := snowExistsUniqueParent P b e hμ hξ
      have h₁ := huniq (ν₁, p₁) ⟨hν₁, rfl, fun q hlt ↦ by
        have hq := hp₁.2.2 q hlt
        rwa [← hν₁_eq, ← baseCoords_ofIdx_smul, baseCoords_apply] at hq⟩
      have h₂ := huniq (ν₂, p₂) ⟨hν₂, hsmul_eq.symm, fun q hlt ↦ by
        have hq := hp₂.2.2 q hlt
        rwa [← hν₂_eq, ← baseCoords_ofIdx_smul, ← hsmul_eq, baseCoords_apply] at hq⟩
      have hν_eq : ν₁ = ν₂ := congrArg Prod.fst (h₁.trans h₂.symm)
      have hwt_eq : d₁.weight = d₂.weight := by rw [← hν₁_eq, ← hν₂_eq, hν_eq]
      rw [List.nodup_map_iff_inj_on hnodup_elem_k] at hnodup_k
      exact hne (hnodup_k d₁ hd₁ d₂ hd₂ hwt_eq)

/-- On any regular dominant weight `μ ∈ RootPairing.openDominantChamber P b`,
`weylSnowDoubleLevels` produces duplicate-free representation matrices and enumerates every
`w : P.weylGroup` of Coxeter length `k` exactly once. -/
theorem nodup_matr_and_mem_weylSnowDoubleLevels_iff {κ : Type*} [LinearOrder κ] [Fintype κ]
    (e : κ ≃ b.support) {order : List κ} (hnodup_ord : order.Nodup) (hfull : ∀ q : κ, q ∈ order)
    {μ : M} (hμ : μ ∈ RootPairing.openDominantChamber P b) (k : ℕ) :
    ((weylSnowDoubleLevels (R := R) P b e order μ k).map SnowDoubleElem.matr).Nodup ∧
      ((weylSnowDoubleLevels (R := R) P b e order μ k).map
        (fun d ↦ reindexedWordProd P b e d.word)).Nodup ∧
      ∀ w : P.weylGroup,
        (w ∈ (weylSnowDoubleLevels (R := R) P b e order μ k).map
          (fun d ↦ reindexedWordProd P b e d.word) ↔ weylLength P b w = k) := by
  let _ : Finite P.weylGroup := RootPairing.finite_weylGroup P
  have hμ_dom : μ ∈ RootPairing.dominantChamber P b :=
    RootPairing.openDominantChamber_subset_dominantChamber P b hμ
  obtain ⟨hnodup_wt, hmem_wt⟩ :=
    nodup_and_mem_map_weight_weylSnowDoubleLevels P b e hnodup_ord hfull hμ_dom k
  have hnodup_elem : (weylSnowDoubleLevels (R := R) P b e order μ k).Nodup :=
    List.Nodup.of_map SnowDoubleElem.weight hnodup_wt
  have hnodup_w :
      ((weylSnowDoubleLevels (R := R) P b e order μ k).map
        (fun d ↦ reindexedWordProd P b e d.word)).Nodup := by
    rw [List.nodup_map_iff_inj_on hnodup_elem]
    intro d₁ hd₁ d₂ hd₂ hw_eq
    have h₁ := mem_weylSnowDoubleLevels_invariant P b e hfull hμ_dom k hd₁
    have h₂ := mem_weylSnowDoubleLevels_invariant P b e hfull hμ_dom k hd₂
    have hwt : d₁.weight = d₂.weight := by rw [← h₁.2.2.2.2.1, ← h₂.2.2.2.2.1, hw_eq]
    rw [List.nodup_map_iff_inj_on hnodup_elem] at hnodup_wt
    exact hnodup_wt d₁ hd₁ d₂ hd₂ hwt
  have hnodup_mat :
      ((weylSnowDoubleLevels (R := R) P b e order μ k).map SnowDoubleElem.matr).Nodup := by
    rw [List.nodup_map_iff_inj_on hnodup_elem]
    intro d₁ hd₁ d₂ hd₂ hmat_eq
    have h₁ := mem_weylSnowDoubleLevels_invariant P b e hfull hμ_dom k hd₁
    have h₂ := mem_weylSnowDoubleLevels_invariant P b e hfull hμ_dom k hd₂
    have hw_eq : reindexedWordProd P b e d₁.word = reindexedWordProd P b e d₂.word :=
      weylToMatrixHom_injective P b e (h₁.2.2.2.2.2.1.symm.trans (hmat_eq.trans h₂.2.2.2.2.2.1))
    rw [List.nodup_map_iff_inj_on hnodup_elem] at hnodup_w
    exact hnodup_w d₁ hd₁ d₂ hd₂ hw_eq
  refine ⟨hnodup_mat, hnodup_w, fun w ↦ ⟨?_, ?_⟩⟩
  · rw [List.mem_map]
    rintro ⟨d, hd, rfl⟩
    exact (mem_weylSnowDoubleLevels_invariant P b e hfull hμ_dom k hd).2.2.1
  · intro hlen
    have horb : w • μ ∈ orbitLevel P b μ k :=
      (mem_orbitLevel P b).mpr ⟨MulAction.mem_orbit μ w,
        (weightLevel_smul_of_mem_openDominantChamber P b hμ w).trans hlen⟩
    obtain ⟨d, hd, hd_wt⟩ := List.mem_map.mp
      ((hmem_wt (baseCoords P b e (w • μ))).mpr ⟨w • μ, horb, rfl⟩)
    have hinv := mem_weylSnowDoubleLevels_invariant P b e hfull hμ_dom k hd
    have hw_eq : reindexedWordProd P b e d.word = w :=
      smul_right_injective_of_mem_openDominantChamber P b hμ
        (baseCoords_injective P b e (hinv.2.2.2.2.1.trans hd_wt))
    exact List.mem_map.mpr ⟨d, hd, hw_eq⟩

/-- Every level `k` of `weylSnowDoubleLevels` on `μ ∈ RootPairing.openDominantChamber P b` is
closed under matrix inversion: for each `elem` in the level, `elem.matrInv` appears as `d.matr`
for some `d` in the same level. -/
theorem matrInv_mem_map_matr_weylSnowDoubleLevels {κ : Type*} [LinearOrder κ] [Fintype κ]
    (e : κ ≃ b.support) {order : List κ} (hnodup_ord : order.Nodup) (hfull : ∀ q : κ, q ∈ order)
    {μ : M} (hμ : μ ∈ RootPairing.openDominantChamber P b) (k : ℕ)
    {elem : SnowDoubleElem κ R (Matrix κ κ R)}
    (helem : elem ∈ weylSnowDoubleLevels P b e order μ k) :
    elem.matrInv ∈ (weylSnowDoubleLevels P b e order μ k).map SnowDoubleElem.matr := by
  have hμ_dom : μ ∈ RootPairing.dominantChamber P b :=
    RootPairing.openDominantChamber_subset_dominantChamber P b hμ
  have hinv := mem_weylSnowDoubleLevels_invariant P b e hfull hμ_dom k helem
  set w := reindexedWordProd P b e elem.word
  have hlen_inv : weylLength P b w⁻¹ = k := (weylLength_inv P b w).trans hinv.2.2.1
  have hmem_inv := ((nodup_matr_and_mem_weylSnowDoubleLevels_iff P b e hnodup_ord hfull hμ k).2.2
    w⁻¹).mpr hlen_inv
  obtain ⟨d, hd, hd_w⟩ := List.mem_map.mp hmem_inv
  have hd_inv := mem_weylSnowDoubleLevels_invariant P b e hfull hμ_dom k hd
  refine List.mem_map.mpr ⟨d, hd, ?_⟩
  rw [hd_inv.2.2.2.2.2.1, hd_w, hinv.2.2.2.2.2.2.1]

/-- Any two double-identified Snow elements in the same level `weylSnowDoubleLevels` that carry
the same representation matrix (`d₁.matr = d₂.matr`) or the same coordinate vector
(`d₁.weight = d₂.weight`) are equal. -/
theorem eq_of_matr_eq_of_mem_weylSnowDoubleLevels {κ : Type*} [LinearOrder κ] [Fintype κ]
    (e : κ ≃ b.support) {order : List κ} (hnodup_ord : order.Nodup) (hfull : ∀ q : κ, q ∈ order)
    {μ : M} (hμ : μ ∈ RootPairing.openDominantChamber P b) (k : ℕ)
    {d₁ d₂ : SnowDoubleElem κ R (Matrix κ κ R)}
    (hd₁ : d₁ ∈ weylSnowDoubleLevels P b e order μ k)
    (hd₂ : d₂ ∈ weylSnowDoubleLevels P b e order μ k) (hmat : d₁.matr = d₂.matr) :
    d₁ = d₂ := by
  have hμ_dom : μ ∈ RootPairing.dominantChamber P b :=
    RootPairing.openDominantChamber_subset_dominantChamber P b hμ
  have hwt := (nodup_and_mem_map_weight_weylSnowDoubleLevels P b e hnodup_ord hfull hμ_dom k).1
  have hnodup_elem : (weylSnowDoubleLevels (R := R) P b e order μ k).Nodup :=
    List.Nodup.of_map SnowDoubleElem.weight hwt
  have hnodup_mat := (nodup_matr_and_mem_weylSnowDoubleLevels_iff P b e hnodup_ord hfull hμ k).1
  rw [List.nodup_map_iff_inj_on hnodup_elem] at hnodup_mat
  exact hnodup_mat d₁ hd₁ d₂ hd₂ hmat

end WeylDoubleLevels

end DoubleIdentification

/-! ### §3.2 Single-Pass Dictionary Inverse Pairing and §3.3 Remark 3.1 (`2 * δ = ν - ω₂`) -/

section SinglePassPairing

/-- State carried across the single linear pass over a sorted level list `L : List α` (`Map`
dictionary `D` of waiting elements not yet matched with an inverse). -/
@[ext]
structure SnowPairingState (α : Type*) where
  /-- Unpaired non-involution elements currently stored in the dictionary `D`. -/
  dict : List α
  /-- Non-involution inverse pairs `{elem, elem⁻¹}` emitted when the second member arrives. -/
  pairs : List (α × α)
  /-- Self-inverse elements (`elem.matr = elem.matrInv`, i.e., `w² = 1`) emitted immediately. -/
  involutions : List α

/-- Initial empty state `(D = ∅, pairs = [], involutions = [])` before scanning a level. -/
@[expose]
def SnowPairingState.empty {α : Type*} : SnowPairingState α where
  dict := []
  pairs := []
  involutions := []

/-- **Single-pass inverse-pairing step (`processStep`)** implementing the three dictionary cases
of Extended Snow's algorithm:
- **Case 1** (`elem.matr = elem.matrInv`): `w² = 1`, emit `elem` as an involution without
  inserting into `dict`.
- **Case 2** (`elem.matrInv ∈ dict.map matr`): the inverse `partner` is already waiting in `dict`;
  emit `(partner, elem)` and erase `partner` from `dict`.
- **Case 3** (otherwise): neither `elem² = 1` nor `elem⁻¹ ∈ dict`; insert `elem` into `dict`. -/
@[expose]
def snowPairingStep {κ R Mat : Type*} [DecidableEq Mat]
    (st : SnowPairingState (SnowDoubleElem κ R Mat)) (elem : SnowDoubleElem κ R Mat) :
    SnowPairingState (SnowDoubleElem κ R Mat) :=
  if elem.matr = elem.matrInv then
    { st with involutions := st.involutions ++ [elem] }
  else
    match st.dict.find? (fun d ↦ d.matr == elem.matrInv) with
    | some partner =>
      { dict := st.dict.filter (fun d ↦ !(d.matr == elem.matrInv))
        pairs := st.pairs ++ [(partner, elem)]
        involutions := st.involutions }
    | none =>
      { st with dict := st.dict ++ [elem] }

/-- Execute the single linear pass of Extended Snow's algorithm across a level list `L`. -/
@[expose]
def snowSinglePassPairing {κ R Mat : Type*} [DecidableEq Mat]
    (L : List (SnowDoubleElem κ R Mat)) : SnowPairingState (SnowDoubleElem κ R Mat) :=
  L.foldl snowPairingStep SnowPairingState.empty

/-- Case 1 simplification of `snowPairingStep`: when `elem.matr = elem.matrInv`, `elem` is appended
to `st.involutions`, leaving `st.dict` and `st.pairs` untouched. -/
@[simp]
theorem snowPairingStep_of_eq {κ R Mat : Type*} [DecidableEq Mat]
    (st : SnowPairingState (SnowDoubleElem κ R Mat)) (elem : SnowDoubleElem κ R Mat)
    (heq : elem.matr = elem.matrInv) :
    snowPairingStep st elem = { st with involutions := st.involutions ++ [elem] } := by
  simp [snowPairingStep, heq]

/-- Partition predicate characterizing how a prefix `pref : List (SnowDoubleElem κ R Mat)` splits
under `snowSinglePassPairing` relative to a full ambient list `L`: every element in `pref`
either (1) has `elem.matr = elem.matrInv` (`∈ involutions`), (2) has both `elem` and its inverse
in `pref` (`(partner, elem)` in `pairs`), or (3) is waiting in `dict`. -/
private def PairingInvariant {κ R Mat : Type*}
    (invOk : SnowDoubleElem κ R Mat → Prop)
    (pref : List (SnowDoubleElem κ R Mat))
    (st : SnowPairingState (SnowDoubleElem κ R Mat)) : Prop :=
  (st.dict.map SnowDoubleElem.matr).Nodup ∧
  (∀ x ∈ st.dict, invOk x ∧ x ∈ pref ∧ x.matr ≠ x.matrInv ∧
    ∀ y ∈ st.dict, y.matr ≠ x.matrInv) ∧
  (∀ x ∈ st.involutions, invOk x ∧ x ∈ pref ∧ x.matr = x.matrInv) ∧
  (∀ p ∈ st.pairs, invOk p.1 ∧ invOk p.2 ∧ p.1 ∈ pref ∧ p.2 ∈ pref ∧
    p.1.matr ≠ p.1.matrInv ∧ p.2.matr = p.1.matrInv ∧ p.1.matr = p.2.matrInv) ∧
  (∀ x ∈ pref,
    (x.matr = x.matrInv ∧ x ∈ st.involutions) ∨
    (x.matr ≠ x.matrInv ∧ x ∈ st.dict) ∨
    (x.matr ≠ x.matrInv ∧ ∃ p ∈ st.pairs, x = p.1 ∨ x = p.2)) ∧
  st.dict.length + st.involutions.length + 2 * st.pairs.length = pref.length ∧
  st.involutions.Nodup ∧
  (∀ p ∈ st.pairs, p.1 ≠ p.2) ∧
  (∀ x ∈ st.dict, ∀ p ∈ st.pairs, x ≠ p.1 ∧ x ≠ p.2)

/-- Helper: `snowPairingStep` preserves `PairingInvariant` whenever the incoming `elem` has a
fresh `matr` not in `pref` and satisfies `invOk L elem`. -/
private lemma pairingInvariant_step {κ R Mat : Type*} [DecidableEq Mat]
    (L pref : List (SnowDoubleElem κ R Mat))
    (st : SnowPairingState (SnowDoubleElem κ R Mat))
    (elem : SnowDoubleElem κ R Mat)
    (hinv : PairingInvariant
      (fun d : SnowDoubleElem κ R Mat ↦
        d ∈ L ∧ ∀ d' ∈ L, d'.matr = d.matrInv → d'.matrInv = d.matr)
      pref st)
    (hfresh : elem.matr ∉ pref.map SnowDoubleElem.matr)
    (helem_ok : elem ∈ L ∧ ∀ d' ∈ L, d'.matr = elem.matrInv → d'.matrInv = elem.matr) :
    PairingInvariant
      (fun d : SnowDoubleElem κ R Mat ↦
        d ∈ L ∧ ∀ d' ∈ L, d'.matr = d.matrInv → d'.matrInv = d.matr)
      (pref ++ [elem]) (snowPairingStep st elem) := by
  obtain ⟨hdict_nodup, hdict, hinvol, hpairs, hcover, hlen, hinvol_nodup, hpairs_ne,
    hdisj⟩ := hinv
  have helem_not_pref : elem ∉ pref := fun h ↦
    hfresh (List.mem_map.mpr ⟨elem, h, rfl⟩)
  have helem_not_dict : ∀ x ∈ st.dict, x.matr ≠ elem.matr := by
    intro x hx hmat
    exact hfresh (List.mem_map.mpr ⟨x, (hdict x hx).2.1, hmat⟩)
  by_cases heq : elem.matr = elem.matrInv
  · rw [snowPairingStep_of_eq st elem heq]
    refine ⟨hdict_nodup, ?_, ?_, ?_, ?_, ?_, ?_, hpairs_ne, ?_⟩
    · intro x hx
      obtain ⟨hx1, hx2, hx3, hx4⟩ := hdict x hx
      exact ⟨hx1, List.mem_append.mpr (Or.inl hx2), hx3, hx4⟩
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · obtain ⟨hx1, hx2, hx3⟩ := hinvol x hx
        exact ⟨hx1, List.mem_append.mpr (Or.inl hx2), hx3⟩
      · exact ⟨helem_ok, List.mem_append.mpr (Or.inr List.mem_cons_self), heq⟩
    · intro p hp
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hpairs p hp
      exact ⟨h1, h2, List.mem_append.mpr (Or.inl h3), List.mem_append.mpr (Or.inl h4), h5, h6, h7⟩
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · rcases hcover x hx with ⟨h, hi⟩ | ⟨h, hd⟩ | ⟨h, p, hp, hor⟩
        · exact Or.inl ⟨h, List.mem_append.mpr (Or.inl hi)⟩
        · exact Or.inr (Or.inl ⟨h, hd⟩)
        · exact Or.inr (Or.inr ⟨h, p, hp, hor⟩)
      · exact Or.inl ⟨heq, List.mem_append.mpr (Or.inr List.mem_cons_self)⟩
    · simp only [List.length_append, List.length_singleton]
      omega
    · refine List.nodup_append.mpr ⟨hinvol_nodup, List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
      simp only [List.mem_singleton] at hy
      subst hy hxy
      exact helem_not_pref (hinvol x hx).2.1
    · exact hdisj
  · simp only [snowPairingStep, heq, ↓reduceIte]
    cases hfind : st.dict.find? (fun d ↦ d.matr == elem.matrInv) with
    | none =>
      have hnone : ∀ d ∈ st.dict, d.matr ≠ elem.matrInv := by
        intro d hd hmat
        have hf := List.find?_eq_none.mp hfind d hd
        simp [hmat] at hf
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hinvol_nodup, hpairs_ne, ?_⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨hdict_nodup, List.nodup_singleton _, fun m hm n hn hmn ↦ ?_⟩
        simp only [List.mem_map, List.mem_singleton] at hm hn
        obtain ⟨x, hx, rfl⟩ := hm
        obtain ⟨y, hy_eq, rfl⟩ := hn
        subst hy_eq
        exact helem_not_dict x hx hmn
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · obtain ⟨hx1, hx2, hx3, hx4⟩ := hdict x hx
          refine ⟨hx1, List.mem_append.mpr (Or.inl hx2), hx3, fun y hy ↦ ?_⟩
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hx4 y hy
          · intro hmat
            exact hnone x hx (hx1.2 y helem_ok.1 hmat).symm
        · refine ⟨helem_ok, List.mem_append.mpr (Or.inr List.mem_cons_self), heq, fun y hy ↦ ?_⟩
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hnone y hy
          · exact heq
      · intro x hx
        obtain ⟨hx1, hx2, hx3⟩ := hinvol x hx
        exact ⟨hx1, List.mem_append.mpr (Or.inl hx2), hx3⟩
      · intro p hp
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hpairs p hp
        exact ⟨h1, h2, List.mem_append.mpr (Or.inl h3), List.mem_append.mpr (Or.inl h4), h5, h6, h7⟩
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · rcases hcover x hx with ⟨h, hi⟩ | ⟨h, hd⟩ | ⟨h, p, hp, hor⟩
          · exact Or.inl ⟨h, hi⟩
          · exact Or.inr (Or.inl ⟨h, List.mem_append.mpr (Or.inl hd)⟩)
          · exact Or.inr (Or.inr ⟨h, p, hp, hor⟩)
        · exact Or.inr (Or.inl ⟨heq, List.mem_append.mpr (Or.inr List.mem_cons_self)⟩)
      · simp only [List.length_append, List.length_singleton]
        omega
      · intro x hx p hp
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hdisj x hx p hp
        · obtain ⟨-, -, h3, h4, -, -, -⟩ := hpairs p hp
          exact ⟨fun h ↦ helem_not_pref (h ▸ h3), fun h ↦ helem_not_pref (h ▸ h4)⟩
    | some partner =>
      have hpartner_mem : partner ∈ st.dict := List.mem_of_find?_eq_some hfind
      have hpartner_mat : partner.matr = elem.matrInv := by
        simpa using List.find?_some hfind
      have hpartner_inv := hdict partner hpartner_mem
      have helem_inv_eq_partner : elem.matr = partner.matrInv :=
        (helem_ok.2 partner hpartner_inv.1.1 hpartner_mat).symm
      have hdict_inj : ∀ d₁ ∈ st.dict, ∀ d₂ ∈ st.dict, d₁.matr = d₂.matr → d₁ = d₂ := by
        have hnd := hdict_nodup
        rw [List.nodup_map_iff_inj_on (List.Nodup.of_map _ hnd)] at hnd
        exact hnd
      have hlen_filt : (st.dict.filter (fun d ↦ !(d.matr == elem.matrInv))).length + 1 =
          st.dict.length := by
        have haux : ∀ (ds : List (SnowDoubleElem κ R Mat)),
            partner ∈ ds → (ds.map SnowDoubleElem.matr).Nodup →
            (ds.filter (fun d ↦ !(d.matr == elem.matrInv))).length + 1 = ds.length := by
          intro ds hmem hnd
          induction ds with
          | nil => simp at hmem
          | cons a l ih =>
            rw [List.map_cons, List.nodup_cons] at hnd
            rw [List.filter_cons]
            by_cases hap : a = partner
            · subst hap
              have hpa : (!(a.matr == elem.matrInv)) = false := by simp [hpartner_mat]
              rw [hpa]
              have hfilt_self : l.filter (fun d ↦ !(d.matr == elem.matrInv)) = l := by
                rw [List.filter_eq_self]
                intro d hd
                simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
                intro hmat
                exact hnd.1 (List.mem_map.mpr ⟨d, hd, hmat.trans hpartner_mat.symm⟩)
              simp [hfilt_self]
            · have hane : a.matr ≠ elem.matrInv := fun hmat ↦
                hnd.1 (List.mem_map.mpr ⟨partner, List.mem_of_ne_of_mem (Ne.symm hap) hmem,
                  hpartner_mat.trans hmat.symm⟩)
              have hpa : (!(a.matr == elem.matrInv)) = true := by simp [hane]
              simp only [hpa, ↓reduceIte, List.length_cons]
              have := ih (List.mem_of_ne_of_mem (Ne.symm hap) hmem) hnd.2
              omega
        exact haux st.dict hpartner_mem hdict_nodup
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hinvol_nodup, ?_, ?_⟩
      · exact hdict_nodup.sublist (List.Sublist.map _ (List.filter_sublist))
      · intro x hx
        rw [List.mem_filter] at hx
        obtain ⟨hx1, hx2, hx3, hx4⟩ := hdict x hx.1
        refine ⟨hx1, List.mem_append.mpr (Or.inl hx2), hx3, fun y hy ↦ ?_⟩
        rw [List.mem_filter] at hy
        exact hx4 y hy.1
      · intro x hx
        obtain ⟨hx1, hx2, hx3⟩ := hinvol x hx
        exact ⟨hx1, List.mem_append.mpr (Or.inl hx2), hx3⟩
      · intro p hp
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hpairs p hp
          exact ⟨h1, h2, List.mem_append.mpr (Or.inl h3), List.mem_append.mpr (Or.inl h4),
            h5, h6, h7⟩
        · exact ⟨hpartner_inv.1, helem_ok, List.mem_append.mpr (Or.inl hpartner_inv.2.1),
            List.mem_append.mpr (Or.inr List.mem_cons_self), hpartner_inv.2.2.1,
            helem_inv_eq_partner, hpartner_mat⟩
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · rcases hcover x hx with ⟨h, hi⟩ | ⟨h, hd⟩ | ⟨h, p, hp, hor⟩
          · exact Or.inl ⟨h, hi⟩
          · by_cases hxp : x.matr == elem.matrInv
            · have hxp_eq : x.matr = elem.matrInv := by simpa using hxp
              have hxp_mem : x = partner :=
                hdict_inj x hd partner hpartner_mem (hxp_eq.trans hpartner_mat.symm)
              subst hxp_mem
              exact Or.inr (Or.inr ⟨h, (x, elem),
                List.mem_append.mpr (Or.inr List.mem_cons_self), Or.inl rfl⟩)
            · have hxfilt : x ∈ st.dict.filter (fun d ↦ !(d.matr == elem.matrInv)) :=
                List.mem_filter.mpr ⟨hd, by simp [hxp]⟩
              exact Or.inr (Or.inl ⟨h, hxfilt⟩)
          · exact Or.inr (Or.inr ⟨h, p, List.mem_append.mpr (Or.inl hp), hor⟩)
        · exact Or.inr (Or.inr ⟨heq, (partner, x),
            List.mem_append.mpr (Or.inr List.mem_cons_self), Or.inr rfl⟩)
      · simp only [List.length_append, List.length_singleton]
        omega
      · intro p hp
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hpairs_ne p hp
        · intro hpe
          have hp_mem : partner ∈ pref := hpartner_inv.2.1
          change partner = elem at hpe
          rw [hpe] at hp_mem
          exact helem_not_pref hp_mem
      · intro x hx p hp
        rw [List.mem_filter] at hx
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hdisj x hx.1 p hp
        · have hxne : x.matr ≠ elem.matrInv := by simpa using hx.2
          exact ⟨fun h ↦ hxne (h ▸ hpartner_mat),
            fun h ↦ helem_not_dict x hx.1 (congrArg SnowDoubleElem.matr h)⟩

/-- Prefix-splitting foldl invariant lemma for `snowSinglePassPairing`. -/
private lemma pairingInvariant_foldl_suffix {κ R Mat : Type*} [DecidableEq Mat]
    (L pref suff : List (SnowDoubleElem κ R Mat))
    (hsplit : L = pref ++ suff)
    (hnodup_mat : (L.map SnowDoubleElem.matr).Nodup)
    (hok : ∀ d ∈ L, ∀ d' ∈ L, d'.matr = d.matrInv → d'.matrInv = d.matr)
    (st : SnowPairingState (SnowDoubleElem κ R Mat))
    (hinv : PairingInvariant
      (fun d : SnowDoubleElem κ R Mat ↦
        d ∈ L ∧ ∀ d' ∈ L, d'.matr = d.matrInv → d'.matrInv = d.matr)
      pref st) :
    PairingInvariant
      (fun d : SnowDoubleElem κ R Mat ↦
        d ∈ L ∧ ∀ d' ∈ L, d'.matr = d.matrInv → d'.matrInv = d.matr)
      L (suff.foldl snowPairingStep st) := by
  induction suff generalizing pref st with
  | nil => rw [List.append_nil] at hsplit; subst hsplit; exact hinv
  | cons a rest ih =>
    have hsplit' : L = (pref ++ [a]) ++ rest := by simpa [List.append_assoc] using hsplit
    have ha_mem : a ∈ L := hsplit ▸ List.mem_append.mpr (Or.inr List.mem_cons_self)
    have hfresh : a.matr ∉ pref.map SnowDoubleElem.matr := by
      have hnd := hnodup_mat
      rw [hsplit, List.map_append, List.map_cons, List.nodup_append] at hnd
      intro hm; exact hnd.2.2 a.matr hm a.matr List.mem_cons_self rfl
    exact ih (pref ++ [a]) hsplit' (snowPairingStep st a)
      (pairingInvariant_step L pref st a hinv hfresh ⟨ha_mem, hok a ha_mem⟩)

/-- **Correctness of single-pass inverse pairing on `weylSnowDoubleLevels`**:
for any regular dominant weight `μ ∈ RootPairing.openDominantChamber P b` and any level `k`,
executing `snowSinglePassPairing (weylSnowDoubleLevels P b e order μ k)` terminates with:
1. empty waiting dictionary (`st.dict = []`),
2. exact pairing of all non-involutions into inverse pairs `(d₁, d₂)` with `d₂.matr = d₁.matrInv`
   and `d₁.matr = d₂.matrInv`,
3. exact involution collection (`d.matr = d.matrInv`, i.e., `w² = 1`), and
4. exact partition count `st.involutions.length + 2 * st.pairs.length = L.length`. -/
theorem snowSinglePassPairing_weylSnowDoubleLevels_spec {ι R M N : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) [Finite ι]
    [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced] [P.IsRootSystem] (b : P.Base)
    {κ : Type*} [LinearOrder κ] [Fintype κ] (e : κ ≃ b.support)
    {order : List κ} (hnodup_ord : order.Nodup) (hfull : ∀ q : κ, q ∈ order)
    {μ : M} (hμ : μ ∈ RootPairing.openDominantChamber P b) (k : ℕ) :
    let L := weylSnowDoubleLevels (R := R) P b e order μ k
    let st := snowSinglePassPairing L
    st.dict = [] ∧
      (∀ d ∈ st.involutions, d ∈ L ∧ d.matr = d.matrInv ∧
        (reindexedWordProd P b e d.word) ^ 2 = 1) ∧
      (∀ p ∈ st.pairs, p.1 ∈ L ∧ p.2 ∈ L ∧ p.1 ≠ p.2 ∧
        p.1.matr ≠ p.1.matrInv ∧ p.2.matr = p.1.matrInv ∧ p.1.matr = p.2.matrInv ∧
        (reindexedWordProd P b e p.1.word)⁻¹ = reindexedWordProd P b e p.2.word) ∧
      (∀ d ∈ L, (d.matr = d.matrInv ∧ d ∈ st.involutions) ∨
        (d.matr ≠ d.matrInv ∧ ∃ p ∈ st.pairs, d = p.1 ∨ d = p.2)) ∧
      st.involutions.length + 2 * st.pairs.length = L.length ∧
      st.involutions.Nodup := by
  classical
  intro L st
  have hμ_dom : μ ∈ RootPairing.dominantChamber P b :=
    RootPairing.openDominantChamber_subset_dominantChamber P b hμ
  have hnodup_mat : (L.map SnowDoubleElem.matr).Nodup :=
    (nodup_matr_and_mem_weylSnowDoubleLevels_iff P b e hnodup_ord hfull hμ k).1
  have hok : ∀ d ∈ L, ∀ d' ∈ L, d'.matr = d.matrInv → d'.matrInv = d.matr := by
    intro d hd d' hd' hmat
    have hd_inv := mem_weylSnowDoubleLevels_invariant P b e hfull hμ_dom k hd
    have hd'_inv := mem_weylSnowDoubleLevels_invariant P b e hfull hμ_dom k hd'
    have hw : reindexedWordProd P b e d'.word = (reindexedWordProd P b e d.word)⁻¹ := by
      apply weylToMatrixHom_injective P b e
      rw [← hd'_inv.2.2.2.2.2.1, ← hd_inv.2.2.2.2.2.2.1, hmat]
    rw [hd'_inv.2.2.2.2.2.2.1, hw, inv_inv, hd_inv.2.2.2.2.2.1]
  have hinit : PairingInvariant
      (fun d : SnowDoubleElem κ R (Matrix κ κ R) ↦
        d ∈ L ∧ ∀ d' ∈ L, d'.matr = d.matrInv → d'.matrInv = d.matr)
      [] SnowPairingState.empty := by
    refine ⟨by simp [SnowPairingState.empty], by simp [SnowPairingState.empty],
      by simp [SnowPairingState.empty], by simp [SnowPairingState.empty],
      by simp, by simp [SnowPairingState.empty], by simp [SnowPairingState.empty],
      by simp [SnowPairingState.empty], by simp [SnowPairingState.empty]⟩
  have hfin := pairingInvariant_foldl_suffix L [] L rfl hnodup_mat hok SnowPairingState.empty hinit
  obtain ⟨-, hdict, hinvol, hpairs, hcover, hlen, hinvol_nodup, hpairs_ne, hdisj⟩ := hfin
  have hdict_empty : st.dict = [] := by
    by_contra hne
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil st.dict hne
    have hx_inv := hdict x hx
    have hmem_inv : x.matrInv ∈ L.map SnowDoubleElem.matr :=
      matrInv_mem_map_matr_weylSnowDoubleLevels P b e hnodup_ord hfull hμ k hx_inv.1.1
    obtain ⟨y, hyL, hymat⟩ := List.mem_map.mp hmem_inv
    rcases hcover y hyL with ⟨hy_eq, -⟩ | ⟨-, hy_dict⟩ | ⟨-, p, hp_mem, rfl | rfl⟩
    · have hxy : y.matrInv = x.matr := hx_inv.1.2 y hyL hymat
      exact hx_inv.2.2.1 (hxy.symm.trans (hy_eq.symm.trans hymat))
    · exact hx_inv.2.2.2 y hy_dict hymat
    · obtain ⟨hp1, hp2, -, -, -, hp6, -⟩ := hpairs p hp_mem
      have hx_eq_p2 : x = p.2 := by
        apply eq_of_matr_eq_of_mem_weylSnowDoubleLevels P b e hnodup_ord hfull hμ k hx_inv.1.1 hp2.1
        rw [hp6]
        exact (hx_inv.1.2 p.1 hp1.1 hymat).symm
      exact (hdisj x hx p hp_mem).2 hx_eq_p2
    · obtain ⟨hp1, hp2, -, -, -, -, hp7⟩ := hpairs p hp_mem
      have hx_eq_p1 : x = p.1 := by
        apply eq_of_matr_eq_of_mem_weylSnowDoubleLevels P b e hnodup_ord hfull hμ k hx_inv.1.1 hp1.1
        rw [hp7]
        exact (hx_inv.1.2 p.2 hp2.1 hymat).symm
      exact (hdisj x hx p hp_mem).1 hx_eq_p1
  refine ⟨hdict_empty, ?_, ?_, ?_, ?_, hinvol_nodup⟩
  · intro d hd
    obtain ⟨hd1, -, hdeq⟩ := hinvol d hd
    have hinv := mem_weylSnowDoubleLevels_invariant P b e hfull hμ_dom k hd1.1
    have hw : (reindexedWordProd P b e d.word) ^ 2 = 1 := by
      rw [sq]; apply weylToMatrixHom_injective P b e; rw [map_mul, map_one, ← hinv.2.2.2.2.2.1]
      exact (mul_self_eq_one_iff_eq_inv_of_mul_eq_one hinv.2.2.2.2.2.2.2.1
        hinv.2.2.2.2.2.2.2.2).mpr hdeq
    exact ⟨hd1.1, hdeq, hw⟩
  · intro p hp
    obtain ⟨hp1, hp2, -, -, hp5, hp6, hp7⟩ := hpairs p hp
    obtain ⟨-, -, -, -, -, -, hp1_inv, -, -⟩ :=
      mem_weylSnowDoubleLevels_invariant P b e hfull hμ_dom k hp1.1
    obtain ⟨-, -, -, -, -, hp2_mat, -, -, -⟩ :=
      mem_weylSnowDoubleLevels_invariant P b e hfull hμ_dom k hp2.1
    have hw_inv : (reindexedWordProd P b e p.1.word)⁻¹ = reindexedWordProd P b e p.2.word := by
      apply weylToMatrixHom_injective P b e; rw [← hp1_inv, ← hp2_mat]; exact hp6.symm
    exact ⟨hp1.1, hp2.1, hpairs_ne p hp, hp5, hp6, hp7, hw_inv⟩
  · intro d hd
    rcases hcover d hd with h | ⟨-, hd_dict⟩ | h
    · exact Or.inl h
    · have : d ∈ st.dict := hd_dict; rw [hdict_empty] at this; exact absurd this List.not_mem_nil
    · exact Or.inr h
  · have hdict0 : (List.foldl snowPairingStep SnowPairingState.empty L).dict.length = 0 := by
      change st.dict.length = 0; rw [hdict_empty, List.length_nil]
    change (List.foldl snowPairingStep SnowPairingState.empty L).involutions.length +
        2 * (List.foldl snowPairingStep SnowPairingState.empty L).pairs.length = L.length
    omega

/-- **Single-pass dictionary count identity (`2 * δ = ν - ω₂` and `2 * δ ≤ ν`)**:
on any level `k` of `weylSnowDoubleLevels`, if `ν` is the total number of elements at level `k`,
`ω₂` is the number of involutions (`w² = 1`) at level `k`, and `δ` is the number of non-involution
inverse pairs `{w, w⁻¹}`, then `2 * δ = ν - ω₂`, `2 * δ ≤ ν`, and `2 * δ < ν ↔ 0 < ω₂`. -/
theorem remarkable_level_partition_counts {ι R M N : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (P : RootPairing ι R M N) [Finite ι] [P.IsCrystallographic] [P.IsReduced]
    [P.flip.IsReduced] [P.IsRootSystem] (b : P.Base)
    {κ : Type*} [LinearOrder κ] [Fintype κ] (e : κ ≃ b.support)
    {order : List κ} (hnodup_ord : order.Nodup) (hfull : ∀ q : κ, q ∈ order)
    {μ : M} (hμ : μ ∈ RootPairing.openDominantChamber P b) (k : ℕ) :
    let L := weylSnowDoubleLevels (R := R) P b e order μ k
    let st := snowSinglePassPairing L
    let ν := L.length
    let ω₂ := st.involutions.length
    let δ := st.pairs.length
    2 * δ = ν - ω₂ ∧ 2 * δ ≤ ν ∧ (2 * δ < ν ↔ 0 < ω₂) := by
  have hspec := snowSinglePassPairing_weylSnowDoubleLevels_spec P b e hnodup_ord hfull hμ k
  dsimp only
  have hpart := hspec.2.2.2.2.1
  omega

/-- Helper: in type `A₂` over `ℚ`, the simple-reflection product `s₀ * s₁` satisfies
`(s₀ * s₁) ^ 2 ≠ 1` (its matrix on `Fin 2 → ℚ` has `(0, 0)`-entry `-1 ≠ 1`). -/
private lemma a2_coxeter_sq_ne_one :
    let t := TauCeti.DynkinType.A 2
    let ht : t.Valid := TauCeti.DynkinType.valid_A.mpr (by decide)
    let P := t.rationalRootSystem ht
    let e := t.simpleSupportEquiv ht
    let i₀ : Fin t.rank := ⟨0, by simp [t]⟩
    let i₁ : Fin t.rank := ⟨1, by simp [t]⟩
    let s₀ := RootPairing.weylGroup.ofIdx P (e i₀)
    let s₁ := RootPairing.weylGroup.ofIdx P (e i₁)
    (s₀ * s₁) ^ 2 ≠ 1 := by
  intro t ht P e i₀ i₁ s₀ s₁ hsq
  let b := t.rationalBase ht
  have hmat_sq : weylToMatrixHom (R := ℚ) P b e ((s₀ * s₁) ^ 2) = 1 := by
    rw [hsq, map_one]
  have hC01 : baseCartan P b e i₀ i₁ = -1 := by
    rw [baseCartan_apply, t.cartanMatrix_rationalBase ht i₀ i₁]
    simp only [t, TauCeti.DynkinType.cartanMatrix_A, CartanMatrix.A]
    decide
  have hC10 : baseCartan P b e i₁ i₀ = -1 := by
    rw [baseCartan_apply, t.cartanMatrix_rationalBase ht i₁ i₀]
    simp only [t, TauCeti.DynkinType.cartanMatrix_A, CartanMatrix.A]
    decide
  have hC00 : baseCartan P b e i₀ i₀ = 2 := by simp [baseCartan_apply]
  have hC11 : baseCartan P b e i₁ i₁ = 2 := by simp [baseCartan_apply]
  have hs0 : weylToMatrixHom (R := ℚ) P b e s₀ =
      simpleReflMatrix (baseCartan P b e) i₀ :=
    weylToMatrixHom_ofIdx_eq_simpleReflMatrix P b e i₀
  have hs1 : weylToMatrixHom (R := ℚ) P b e s₁ =
      simpleReflMatrix (baseCartan P b e) i₁ :=
    weylToMatrixHom_ofIdx_eq_simpleReflMatrix P b e i₁
  rw [sq, map_mul, map_mul, hs0, hs1] at hmat_sq
  have h00 := congrFun (congrFun hmat_sq i₀) i₀
  have hi01 : i₀ ≠ i₁ := by decide
  have hi10 : i₁ ≠ i₀ := by decide
  have hsum2 : ∀ f : Fin t.rank → ℚ, (∑ k : Fin t.rank, f k) = f i₀ + f i₁ := fun f ↦ by
    rw [Finset.sum_eq_add i₀ i₁ hi01]
    · intro k _ ⟨hk0, hk1⟩
      exfalso
      have hlt : k.val < 2 := k.isLt
      have h0 : k.val ≠ 0 := fun hv ↦ hk0 (Fin.ext hv)
      have h1 : k.val ≠ 1 := fun hv ↦ hk1 (Fin.ext hv)
      omega
    · intro h; exact absurd (Finset.mem_univ i₀) h
    · intro h; exact absurd (Finset.mem_univ i₁) h
  simp only [Matrix.mul_apply, hsum2, simpleReflMatrix_apply, hC00, hC01, hC10, hC11,
    Matrix.one_apply_eq, hi01, hi10, ↓reduceIte] at h00
  norm_num at h00

/-- **Concrete `A₂` level-`2` counterexample showing `2 * δ < ν` is not universal**:
for the rational root system of type `A₂`, at Coxeter length `k = 2` (elements `s₁ s₂` and
`s₂ s₁`, both of order `3` with zero involutions), we have `ω₂ = 0`, `ν = 2`, and `δ = 1`, so
`2 * δ = ν = 2`! -/
theorem remarkable_strict_ineq_fails_A2_level_two :
    let t := TauCeti.DynkinType.A 2
    let ht : t.Valid := TauCeti.DynkinType.valid_A.mpr (by decide)
    let P := t.rationalRootSystem ht
    let _ : P.flip.IsReduced := P.flip_isReduced
    let e := t.simpleSupportEquiv ht
    let order : List (Fin 2) := List.finRange 2
    let L := weylSnowDoubleLevels (R := ℚ) P (t.rationalBase ht) e order (fun _ ↦ 1) 2
    let st := snowSinglePassPairing L
    st.involutions.length = 0 ∧ st.pairs.length = 1 ∧ L.length = 2 ∧
      2 * st.pairs.length = L.length := by
  intro t ht P _ e order L st
  let b := t.rationalBase ht
  let _hnodup : order.Nodup := List.nodup_finRange 2
  let _hfull : ∀ q : Fin 2, q ∈ order := List.mem_finRange
  let _hμ := ones_mem_openDominantChamber_rationalRootSystem t ht
  have hspec := snowSinglePassPairing_weylSnowDoubleLevels_spec (R := ℚ) P b e _hnodup _hfull _hμ 2
  have hnodup_L : (L.map (fun d ↦ reindexedWordProd P b e d.word)).Nodup :=
    (nodup_matr_and_mem_weylSnowDoubleLevels_iff (R := ℚ) P b e _hnodup _hfull _hμ 2).2.1
  have hmem_L : ∀ w : P.weylGroup,
      (w ∈ L.map (fun d ↦ reindexedWordProd P b e d.word) ↔ weylLength P b w = 2) :=
    (nodup_matr_and_mem_weylSnowDoubleLevels_iff (R := ℚ) P b e _hnodup _hfull _hμ 2).2.2
  let i₀ : Fin t.rank := ⟨0, by simp [t]⟩
  let i₁ : Fin t.rank := ⟨1, by simp [t]⟩
  let s₀ := RootPairing.weylGroup.ofIdx P (e i₀)
  let s₁ := RootPairing.weylGroup.ofIdx P (e i₁)
  have hne_s01 : s₀ * s₁ ≠ s₁ * s₀ := by
    intro hcomm
    have hsq : (s₀ * s₁) ^ 2 = 1 := by
      calc (s₀ * s₁) ^ 2 = (s₀ * s₁) * (s₀ * s₁) := sq _
        _ = (s₀ * s₁) * (s₁ * s₀) := by rw [hcomm]
        _ = s₀ * (s₁ * s₁) * s₀ := by simp [mul_assoc]
        _ = s₀ * s₀ := by rw [RootPairing.weylGroup.ofIdx_mul_self P (e i₁), mul_one]
        _ = 1 := RootPairing.weylGroup.ofIdx_mul_self P (e i₀)
    exact a2_coxeter_sq_ne_one hsq
  have hne_len : ∀ w : P.weylGroup, weylLength P b w = 2 → w = s₀ * s₁ ∨ w = s₁ * s₀ := by
    intro w hw
    have hω_prod := (snowCanonicalWord_spec P b e _hnodup _hfull _hμ w).1
    have hω_len : (snowCanonicalWord P b e _hnodup _hfull _hμ w).length = 2 :=
      (snowCanonicalWord_spec P b e _hnodup _hfull _hμ w).2.trans hw
    rcases hω : snowCanonicalWord P b e _hnodup _hfull _hμ w with _ | ⟨a, _ | ⟨c, _ | rest⟩⟩
    · simp [hω] at hω_len
    · simp [hω] at hω_len
    · rw [hω] at hω_prod
      have h2 : ∀ x : Fin t.rank, x = i₀ ∨ x = i₁ := fun x ↦ by
        have hx : x.val < 2 := by simpa [t] using x.isLt
        by_cases h0 : x.val = 0
        · exact Or.inl (Fin.ext h0)
        · have h1 : x.val = 1 := by omega
          exact Or.inr (Fin.ext h1)
      rcases h2 a with rfl | rfl <;> rcases h2 c with rfl | rfl
      · exfalso
        have h1 : w = 1 := by
          rw [← hω_prod, reindexedWordProd_cons, reindexedWordProd_singleton]
          exact RootPairing.weylGroup.ofIdx_mul_self P (e i₀)
        rw [h1, weylLength_one] at hw; omega
      · left; rw [← hω_prod, reindexedWordProd_cons, reindexedWordProd_singleton]
      · right; rw [← hω_prod, reindexedWordProd_cons, reindexedWordProd_singleton]
      · exfalso
        have h1 : w = 1 := by
          rw [← hω_prod, reindexedWordProd_cons, reindexedWordProd_singleton]
          exact RootPairing.weylGroup.ofIdx_mul_self P (e i₁)
        rw [h1, weylLength_one] at hw; omega
    · simp [hω] at hω_len
  have hlen_s01 : weylLength P b (s₀ * s₁) = 2 := by
    have hle : weylLength P b (s₀ * s₁) ≤ 2 := by
      have h0 : weylLength P b s₀ = 1 := weylLength_ofIdx P b (e i₀).2
      have h1 : weylLength P b s₁ = 1 := weylLength_ofIdx P b (e i₁).2
      rw [weylLength_def]
      calc (TauCeti.weylCoxeterSystem P b).length (s₀ * s₁)
          ≤ (TauCeti.weylCoxeterSystem P b).length s₀ +
              (TauCeti.weylCoxeterSystem P b).length s₁ :=
            (TauCeti.weylCoxeterSystem P b).length_mul_le s₀ s₁
        _ = 2 := by rw [← weylLength_def, ← weylLength_def, h0, h1]
    have hne0 : weylLength P b (s₀ * s₁) ≠ 0 := by
      intro h0; rw [weylLength_def] at h0
      have hone : s₀ * s₁ = 1 := (TauCeti.weylCoxeterSystem P b).length_eq_zero_iff.mp h0
      apply hne_s01
      have heq : s₀ = s₁ := by
        calc s₀ = s₀ * (s₁ * s₁) := by rw [RootPairing.weylGroup.ofIdx_mul_self P (e i₁), mul_one]
          _ = (s₀ * s₁) * s₁ := (mul_assoc _ _ _).symm
          _ = s₁ := by rw [hone, one_mul]
      rw [heq]
    have hne1 : weylLength P b (s₀ * s₁) ≠ 1 := by
      intro h1
      have hspec1 := snowCanonicalWord_spec P b e _hnodup _hfull _hμ (s₀ * s₁)
      have hlen1 := hspec1.2.trans h1
      rcases hω : snowCanonicalWord P b e _hnodup _hfull _hμ (s₀ * s₁) with _ | ⟨a, _ | rest⟩
      · simp [hω] at hlen1
      · rw [hω] at hspec1
        have hsj : s₀ * s₁ = RootPairing.weylGroup.ofIdx P (e a) := by simpa using hspec1.1.symm
        exact a2_coxeter_sq_ne_one (by rw [hsj, sq]; exact RootPairing.weylGroup.ofIdx_mul_self P _)
      · simp [hω] at hlen1
    omega
  have hinv01 : (s₀ * s₁)⁻¹ = s₁ * s₀ := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (RootPairing.weylGroup.ofIdx_mul_self P (e i₀)),
      inv_eq_of_mul_eq_one_right (RootPairing.weylGroup.ofIdx_mul_self P (e i₁))]
  have hlen_s10 : weylLength P b (s₁ * s₀) = 2 := by rw [← hinv01, weylLength_inv, hlen_s01]
  have hno_inv : st.involutions.length = 0 := by
    rw [List.length_eq_zero_iff]; by_contra hne
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil st.involutions hne
    obtain ⟨hdL, -, hd_sq⟩ := hspec.2.1 d hd
    have hw_len : weylLength P b (reindexedWordProd P b e d.word) = 2 :=
      (hmem_L _).mp (List.mem_map.mpr ⟨d, hdL, rfl⟩)
    rcases hne_len _ hw_len with h | h
    · rw [h] at hd_sq; exact a2_coxeter_sq_ne_one hd_sq
    · exact a2_coxeter_sq_ne_one (by
        have hsq : (s₀ * s₁) ^ 2 = 1 := by
          rw [← inv_inv (s₀ * s₁), hinv01, inv_pow, ← h, hd_sq, inv_one]
        exact hsq)
  have hlen_L : L.length = 2 := by
    have hperm : (L.map (fun d ↦ reindexedWordProd P b e d.word)).Perm [s₀ * s₁, s₁ * s₀] := by
      refine (List.perm_ext_iff_of_nodup hnodup_L ?_).mpr fun w ↦ ?_
      · simp [hne_s01]
      · rw [hmem_L]; simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨hne_len w, by rintro (rfl | rfl) <;> assumption⟩
    rw [← List.length_map (f := fun d ↦ reindexedWordProd P b e d.word), hperm.length_eq]; simp
  have hpairs_len : st.pairs.length = 1 := by
    have hpart := hspec.2.2.2.2.1
    change st.involutions.length + 2 * st.pairs.length = L.length at hpart; omega
  exact ⟨hno_inv, hpairs_len, hlen_L, by omega⟩
end SinglePassPairing
end Papers.arxiv_2212_03156
