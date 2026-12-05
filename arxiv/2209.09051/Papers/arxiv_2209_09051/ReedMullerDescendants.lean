module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Zhang, Qin Huang, "Derivative
   Descendants and Ascendants of Binary Cyclic Codes, and Derivative Decoding", arXiv:2209.09051
   (v1), https://arxiv.org/abs/2209.09051. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09051.Defs
public import Papers.arxiv_2209_09051.CyclicDescendants
public import Papers.arxiv_2209_09051.MinimalDescendants
public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import PaperLib.InformationTheory.Coding.ReedMuller.MinimumWeight

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Reed–Muller Derivative Descendants, Ascendants, and Half-Space Projection

Formalization of Reed–Muller cyclic/minimal derivative descendants and ascendants, tightness of
general dimension and minimum-distance bounds, and half-space projection onto `RM(r - 1, m - 1)`
from `arXiv:2209.09051v1` (*"Derivative Descendants of Cyclic Codes and Derivative Decoding"*,
Bin Zhang and Qin Huang), strictly inside `namespace Papers.«arxiv-2209.09051»`.
-/

public section

open Finset MvPolynomial Polynomial

namespace Papers.arxiv_2209_09051

open InformationTheory.Coding

/-! ### 1. Reed–Muller exponent set and Boolean-cube basis -/

section ExponentSetAndBasis

private lemma one_le_of_neZero_two_pow_sub_one (m : ℕ) [h : NeZero (2 ^ m - 1)] : 1 ≤ m := by
  have hne := h.out; cases m with | zero => simp at hne | succ _ => omega

private lemma sum_two_pow_range (m : ℕ) : ∑ t ∈ Finset.range m, 2 ^ t = 2 ^ m - 1 := by
  induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; omega

private lemma sum_two_pow_lt_two_pow_sub_one {m : ℕ} {V : Finset ℕ} (hV : V ⊆ Finset.range m)
    (hc : #V < m) : ∑ j ∈ V, 2 ^ j < 2 ^ m - 1 := by
  obtain ⟨t, ht, htn⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
    ⟨hV, fun h ↦ by rw [h, Finset.card_range] at hc; exact Nat.lt_irrefl _ hc⟩)
  have hle : ∑ j ∈ insert t V, 2 ^ j ≤ ∑ j ∈ Finset.range m, 2 ^ j :=
    Finset.sum_le_sum_of_subset (Finset.insert_subset_iff.mpr ⟨ht, hV⟩)
  rw [Finset.sum_insert htn, sum_two_pow_range] at hle
  have hpow : 0 < 2 ^ t := Nat.two_pow_pos t; omega

/-- Exponent set `{s ∈ ZMod (2 ^ m - 1) | wt(s̄) ≤ r}` of the binary Reed–Muller code
`RM(r, m)`. -/
def rmExponentSet (m r : ℕ) [NeZero (2 ^ m - 1)] : Finset (ZMod (2 ^ m - 1)) :=
  Finset.univ.filter fun s ↦ s.val.bitSupport.card ≤ r

theorem rmExponentSet_def (m r : ℕ) [NeZero (2 ^ m - 1)] :
    rmExponentSet m r = Finset.univ.filter fun s ↦ s.val.bitSupport.card ≤ r := (rfl)

@[simp] theorem mem_rmExponentSet_iff {m r : ℕ} [NeZero (2 ^ m - 1)] {s : ZMod (2 ^ m - 1)} :
    s ∈ rmExponentSet m r ↔ s.val.bitSupport.card ≤ r := by simp [rmExponentSet_def]

theorem rmExponentSet_mono {m r₁ r₂ : ℕ} [NeZero (2 ^ m - 1)] (hr : r₁ ≤ r₂) :
    rmExponentSet m r₁ ⊆ rmExponentSet m r₂ := fun _ hs ↦
  mem_rmExponentSet_iff.mpr ((mem_rmExponentSet_iff.mp hs).trans hr)

theorem rmExponentSet_closed {m : ℕ} [NeZero (2 ^ m - 1)] (r : ℕ) :
    ∀ s ∈ rmExponentSet m r, (2 : ZMod (2 ^ m - 1)) * s ∈ rmExponentSet m r := fun s hs ↦ by
  rw [mem_rmExponentSet_iff, card_bitSupport_two_mul_mod (one_le_of_neZero_two_pow_sub_one m)]
  exact mem_rmExponentSet_iff.mp hs

/-- For `r < m`, `#(rmExponentSet m r) = ∑ i ≤ r, choose m i`. -/
theorem card_rmExponentSet_eq_sum_choose {m r : ℕ} [NeZero (2 ^ m - 1)] (hr : r < m) :
    #(rmExponentSet m r) = ∑ i ∈ Finset.range (r + 1), Nat.choose m i := by
  classical
  have hbij : #(rmExponentSet m r) =
      #((Finset.range (r + 1)).biUnion fun i ↦ (Finset.range m).powersetCard i) := by
    refine Finset.card_bij (fun s _ ↦ s.val.bitSupport) ?_
      (fun _ _ _ _ h ↦ ZMod.val_injective _ (Nat.bitSupport_inj.mp h)) ?_
    · intro s hs; rw [mem_rmExponentSet_iff] at hs
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le hs),
        Finset.mem_powersetCard.mpr ⟨Nat.lt_two_pow_iff_bitSupport_subset_range.mp
          (lt_of_lt_of_le s.val_lt (Nat.sub_le _ _)), rfl⟩⟩
    · intro V hV; rcases Finset.mem_biUnion.mp hV with ⟨i, hi, hVi⟩
      rw [Finset.mem_range] at hi; rw [Finset.mem_powersetCard] at hVi
      have hlt := sum_two_pow_lt_two_pow_sub_one hVi.1 (by omega)
      refine ⟨((∑ j ∈ V, 2 ^ j : ℕ) : ZMod (2 ^ m - 1)), ?_,
        by rw [ZMod.val_natCast_of_lt hlt, Nat.bitSupport_sum_two_pow]⟩
      rw [mem_rmExponentSet_iff, ZMod.val_natCast_of_lt hlt, Nat.bitSupport_sum_two_pow, hVi.2]
      omega
  rw [hbij, Finset.card_biUnion fun _ _ _ _ h ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
    h (((Finset.mem_powersetCard.mp h1).2).symm.trans (Finset.mem_powersetCard.mp h2).2)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.card_powersetCard, Finset.card_range]

/-- For `r < m`, the exponent degree of `rmExponentSet m r` equals `r`. -/
theorem exponentDeg_rmExponentSet {m r : ℕ} [NeZero (2 ^ m - 1)] (hr : r < m) :
    exponentDeg m (rmExponentSet m r) = r := by
  rw [exponentDeg_def]
  refine le_antisymm (Finset.sup_le fun s hs ↦ mem_rmExponentSet_iff.mp hs) ?_
  have hlt := sum_two_pow_lt_two_pow_sub_one (Finset.range_mono hr.le) (by simpa using hr)
  let s₀ : ZMod (2 ^ m - 1) := ((∑ j ∈ Finset.range r, 2 ^ j : ℕ) : ZMod (2 ^ m - 1))
  have hs₀ : s₀.val.bitSupport = Finset.range r := by
    rw [ZMod.val_natCast_of_lt hlt, Nat.bitSupport_sum_two_pow]
  calc r = s₀.val.bitSupport.card := by rw [hs₀, Finset.card_range]
    _ ≤ _ := Finset.le_sup (f := fun s : ZMod (2 ^ m - 1) ↦ s.val.bitSupport.card)
      (mem_rmExponentSet_iff.mpr (by rw [hs₀, Finset.card_range]))

private lemma bitSupport_neg_eq_sdiff {m : ℕ} [NeZero (2 ^ m - 1)]
    {j : ZMod (2 ^ m - 1)} (hj : j ≠ 0) :
    (-j).val.bitSupport = Finset.range m \ j.val.bitSupport := by
  have hj_pos := ZMod.val_pos.mpr hj; have hneg_pos := ZMod.val_pos.mpr (neg_ne_zero.mpr hj)
  obtain ⟨q, hq⟩ : (2 ^ m - 1) ∣ j.val + (-j).val := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; simp
  have hq1 : q = 1 := by nlinarith [j.val_lt, (-j).val_lt]
  have hsdiff := Finset.sum_sdiff (Nat.lt_two_pow_iff_bitSupport_subset_range.mp
    (lt_of_lt_of_le j.val_lt (Nat.sub_le _ _))) (f := fun t ↦ 2 ^ t)
  rw [Nat.sum_two_pow_bitSupport, sum_two_pow_range] at hsdiff
  rw [show (-j).val = ∑ t ∈ Finset.range m \ j.val.bitSupport, 2 ^ t by
    rw [hq1, mul_one] at hq; omega, Nat.bitSupport_sum_two_pow]

/-- Zero-set characterization for `rmExponentSet m r`: `j ∉ rmExponentSet m r` iff
`0 < wt((-j)̄) < m - r`. -/
theorem notMem_rmExponentSet_iff_neg_bitSupport {m r : ℕ} [NeZero (2 ^ m - 1)]
    {j : ZMod (2 ^ m - 1)} :
    j ∉ rmExponentSet m r ↔
      0 < (-j).val.bitSupport.card ∧ (-j).val.bitSupport.card < m - r := by
  by_cases hj : j = 0
  · subst hj; simp [mem_rmExponentSet_iff]
  · have hsub : j.val.bitSupport ⊆ Finset.range m :=
      Nat.lt_two_pow_iff_bitSupport_subset_range.mp (lt_of_lt_of_le j.val_lt (Nat.sub_le _ _))
    have hcard_le : j.val.bitSupport.card ≤ m :=
      (Finset.card_le_card hsub).trans (Finset.card_range m).le
    have hcard_neg : (-j).val.bitSupport.card = m - j.val.bitSupport.card := by
      rw [bitSupport_neg_eq_sdiff hj, Finset.card_sdiff_of_subset hsub, Finset.card_range]
    have hneg_pos : 0 < (-j).val.bitSupport.card := Finset.card_pos.mpr
      (Nat.bitSupport_nonempty_iff.mpr (ZMod.val_pos.mpr (neg_ne_zero.mpr hj)).ne')
    rw [mem_rmExponentSet_iff, not_le, hcard_neg]; omega

/-- Generator polynomial zero-set characterization: if `g : (ZMod 2)[X]` has exponent set
`rmExponentSet m r`, then `g(α ^ k.val) = 0` iff `0 < wt(k̄) < m - r`. -/
theorem aeval_pow_eq_zero_iff_bitSupport {m r : ℕ} [NeZero (2 ^ m - 1)] {K : Type*} [Field K]
    [Algebra (ZMod 2) K] {α : K} (hα : IsPrimitiveRoot α (2 ^ m - 1)) {g : (ZMod 2)[X]}
    (hg : exponentSet (2 ^ m - 1) α g = rmExponentSet m r) (k : ZMod (2 ^ m - 1)) :
    Polynomial.aeval (α ^ k.val) g = 0 ↔
      0 < k.val.bitSupport.card ∧ k.val.bitSupport.card < m - r := by
  obtain ⟨q, hq⟩ : (2 ^ m - 1) ∣ (-k).val + k.val := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; simp
  have hinv : (α ^ (-k).val)⁻¹ = α ^ k.val := inv_eq_of_mul_eq_one_right
    (by rw [← pow_add, hq, pow_mul, hα.pow_eq_one, one_pow])
  rw [show Polynomial.aeval (α ^ k.val) g = 0 ↔ -k ∉ exponentSet (2 ^ m - 1) α g by
      rw [mem_exponentSet_iff, hinv, not_not],
    hg, notMem_rmExponentSet_iff_neg_bitSupport, neg_neg]

private lemma one_le_of_card_eq {m : ℕ} {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = (2 ^ m - 1) + 1) : 1 ≤ m := by
  by_contra hm0; have hm_eq : m = 0 := by omega
  rw [hm_eq] at hcard; norm_num at hcard; have := Fintype.one_lt_card (α := K); omega

private lemma finrank_eq_of_card_eq {m : ℕ} {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (hcard : Fintype.card K = (2 ^ m - 1) + 1) : Module.finrank (ZMod 2) K = m := by
  have := one_le_of_card_eq hcard
  have hpow : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
  exact Nat.pow_right_injective (by norm_num : 1 < 2)
    (hpow.symm.trans (hcard.trans (Nat.sub_add_cancel (Nat.one_le_two_pow (n := m)))))

private noncomputable def powerBasisField {m : ℕ} {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] (hcard : Fintype.card K = (2 ^ m - 1) + 1) {α : K}
    (hα : IsPrimitiveRoot α (2 ^ m - 1)) : Module.Basis (Fin m) (ZMod 2) K := by
  have hm := one_le_of_card_eq hcard
  have : NeZero (2 ^ m - 1) := ⟨(Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))).ne'⟩
  have hfinrank := finrank_eq_of_card_eq hcard
  let E : IntermediateField (ZMod 2) K := IntermediateField.adjoin (ZMod 2) {α}
  have hE_top : E = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    rcases (coordEquiv hcard hα).surjective y with ⟨_ | i, rfl⟩
    · rw [coordEquiv_none]; exact E.zero_mem
    · rw [coordEquiv_some]
      exact pow_mem (IntermediateField.subset_adjoin (ZMod 2) {α} (Set.mem_singleton α)) (i : ℕ)
  have hmin_deg : (minpoly (ZMod 2) α).natDegree = m := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α)]
    change Module.finrank (ZMod 2) E = m
    rw [hE_top, IntermediateField.finrank_top', hfinrank]
  have hli : LinearIndependent (ZMod 2) (fun i : Fin m ↦ α ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    let p : (ZMod 2)[X] := ∑ i : Fin m, Polynomial.C (g i) * Polynomial.X ^ (i : ℕ)
    have hp0 : p = 0 := by
      by_contra hne
      have hdeg : p.degree < (m : WithBot ℕ) :=
        (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr
          fun i _ ↦ (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.2))
      have hnat := (Polynomial.natDegree_lt_iff_degree_lt hne).mpr hdeg
      have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd (ZMod 2) α (by
        rw [map_sum]; simpa only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
          ← Algebra.smul_def] using hg)) hne
      omega
    intro i; have hcoeff : p.coeff (i : ℕ) = g i := by
      change (Polynomial.lcoeff (ZMod 2) (i : ℕ)) _ = g i; rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i (fun j _ hne ↦ by simp [(Fin.val_ne_of_ne hne).symm])
        (fun hm' ↦ absurd (Finset.mem_univ i) hm')]; simp
    rw [← hcoeff, hp0, Polynomial.coeff_zero]
  exact basisOfLinearIndependentOfCardEqFinrank' (fun i : Fin m ↦ α ^ (i : ℕ)) hli
    (by rw [Fintype.card_fin, hfinrank])

section
variable {m : ℕ} {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
variable (hcard : Fintype.card K = (2 ^ m - 1) + 1) {α : K} (hα : IsPrimitiveRoot α (2 ^ m - 1))

/-- `ZMod 2`-linear equivalence `K ≃ₗ[ZMod 2] (Fin m → ZMod 2)` via `{1, α, ..., α^(m-1)}`. -/
noncomputable def fieldVecEquiv : K ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
  (powerBasisField hcard hα).repr.trans
    (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Fin m))

theorem fieldVecEquiv_symm_apply (z : Fin m → ZMod 2) :
    (fieldVecEquiv hcard hα).symm z =
      ∑ i : Fin m, algebraMap (ZMod 2) K (z i) * α ^ (i : ℕ) := by
  rw [fieldVecEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [powerBasisField]; rw [coe_basisOfLinearIndependentOfCardEqFinrank', Algebra.smul_def]

@[simp] theorem fieldVecEquiv_pow (i : Fin m) :
    fieldVecEquiv hcard hα (α ^ (i : ℕ)) = Pi.single i 1 := by
  classical
  apply (fieldVecEquiv hcard hα).symm.injective
  rw [LinearEquiv.symm_apply_apply, fieldVecEquiv_symm_apply, Fintype.sum_eq_single i]
  · simp
  · intro j hne; simp [Pi.single_eq_of_ne hne]

/-- Coordinate bijection `Option (Fin (2 ^ m - 1)) ≃ (Fin m → ZMod 2)`. -/
noncomputable def rmCoordEquiv [NeZero (2 ^ m - 1)] :
    Option (Fin (2 ^ m - 1)) ≃ (Fin m → ZMod 2) :=
  (coordEquiv hcard hα).trans (fieldVecEquiv hcard hα).toEquiv

theorem rmCoordEquiv_def [NeZero (2 ^ m - 1)] :
    rmCoordEquiv hcard hα = (coordEquiv hcard hα).trans (fieldVecEquiv hcard hα).toEquiv := (rfl)

@[simp] theorem rmCoordEquiv_apply [NeZero (2 ^ m - 1)] (x : Option (Fin (2 ^ m - 1))) :
    rmCoordEquiv hcard hα x = fieldVecEquiv hcard hα (coordEquiv hcard hα x) := (rfl)

@[simp] theorem rmCoordEquiv_symm_apply [NeZero (2 ^ m - 1)] (z : Fin m → ZMod 2) :
    (rmCoordEquiv hcard hα).symm z =
      (coordEquiv hcard hα).symm ((fieldVecEquiv hcard hα).symm z) := (rfl)

theorem coordEquiv_rmCoordEquiv_symm [NeZero (2 ^ m - 1)] (z : Fin m → ZMod 2) :
    coordEquiv hcard hα ((rmCoordEquiv hcard hα).symm z) =
      ∑ i : Fin m, algebraMap (ZMod 2) K (z i) * α ^ (i : ℕ) := by
  rw [rmCoordEquiv_symm_apply, Equiv.apply_symm_apply, fieldVecEquiv_symm_apply]

end
end ExponentSetAndBasis

/-! ### 2. Boolean reduction and Reed–Muller equivalence -/

section BooleanEquivalence

/-- Collapse every variable exponent `d j` to `min (d j) 1` to obtain a multilinear polynomial. -/
noncomputable def reduceBool {m : ℕ} {K : Type*} [CommSemiring K]
    (p : MvPolynomial (Fin m) K) : MvPolynomial (Fin m) K :=
  ∑ d ∈ p.support, MvPolynomial.monomial (d.mapRange (fun e ↦ min e 1) rfl) (p.coeff d)

theorem reduceBool_def {m : ℕ} {K : Type*} [CommSemiring K] (p : MvPolynomial (Fin m) K) :
    reduceBool p =
      ∑ d ∈ p.support, MvPolynomial.monomial (d.mapRange (fun e ↦ min e 1) rfl) (p.coeff d) :=
  (rfl)

theorem mem_support_reduceBool_le_one {m : ℕ} {K : Type*} [CommSemiring K]
    (p : MvPolynomial (Fin m) K) {d : Fin m →₀ ℕ} (hd : d ∈ (reduceBool p).support)
    (j : Fin m) : d j ≤ 1 := by
  rw [reduceBool_def] at hd
  obtain ⟨d₀, _, hd₀⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
  obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd₀)
  simp

theorem totalDegree_reduceBool_le {m : ℕ} {K : Type*} [CommSemiring K]
    (p : MvPolynomial (Fin m) K) : (reduceBool p).totalDegree ≤ p.totalDegree := by
  rw [reduceBool_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd ↦
    (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have hsum : ((d.mapRange (fun e ↦ min e 1) rfl).sum fun _ e ↦ e) ≤ d.sum fun _ e ↦ e := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact Finset.sum_le_sum fun j _ ↦ by simp
  exact hsum.trans (MvPolynomial.le_totalDegree hd)

private lemma zmod_two_pow_min_one (u : ZMod 2) (e : ℕ) : u ^ min e 1 = u ^ e := by
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) u with rfl | rfl
  · cases e with | zero => rfl | succ e => simp [zero_pow (Nat.add_one_ne_zero e)]
  · simp

theorem reduceBool_eval_zmod_two {m : ℕ} {K : Type*} [CommSemiring K] [Algebra (ZMod 2) K]
    (p : MvPolynomial (Fin m) K) (z : Fin m → ZMod 2) :
    MvPolynomial.eval (fun j ↦ algebraMap (ZMod 2) K (z j)) (reduceBool p) =
      MvPolynomial.eval (fun j ↦ algebraMap (ZMod 2) K (z j)) p := by
  rw [reduceBool_def, map_sum]; conv_rhs => rw [p.as_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [MvPolynomial.eval_monomial]; congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  exact Finset.prod_congr rfl fun j _ ↦ by
    simp only [Finsupp.mapRange_apply, ← map_pow, zmod_two_pow_min_one]

private noncomputable def boolExp {m : ℕ} (V : Finset (Fin m)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j ↦ if j ∈ V then 1 else 0

private lemma boolExp_apply {m : ℕ} (V : Finset (Fin m)) (j : Fin m) :
    boolExp V j = if j ∈ V then 1 else 0 := rfl

private lemma eq_boolExp_support {m : ℕ} {K : Type*} [CommSemiring K]
    {p : MvPolynomial (Fin m) K} (hp : ∀ d ∈ p.support, ∀ j : Fin m, d j ≤ 1)
    {d : Fin m →₀ ℕ} (hd : d ∈ p.support) : d = boolExp d.support := by
  ext j; have hj := hp d hd j
  by_cases hmem : j ∈ d.support
  · have : d j ≠ 0 := Finsupp.mem_support_iff.mp hmem; simp [boolExp_apply, hmem]; omega
  · simp [boolExp_apply, hmem, Finsupp.notMem_support_iff.mp hmem]

private lemma eval_bool_eq_sum_powerset {m : ℕ} {K : Type*} [CommSemiring K] [Algebra (ZMod 2) K]
    {p : MvPolynomial (Fin m) K} (hp : ∀ d ∈ p.support, ∀ j : Fin m, d j ≤ 1)
    (V : Finset (Fin m)) :
    MvPolynomial.eval (fun j ↦ algebraMap (ZMod 2) K (if j ∈ V then (1 : ZMod 2) else 0)) p =
      ∑ V' ∈ V.powerset, p.coeff (boolExp V') := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  have hterm : ∀ d ∈ p.support, MvPolynomial.eval
      (fun j ↦ algebraMap (ZMod 2) K (if j ∈ V then (1 : ZMod 2) else 0))
      (MvPolynomial.monomial d (p.coeff d)) = if d.support ⊆ V then p.coeff d else 0 := by
    intro d hd; rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    split_ifs with hsub
    · rw [Finset.prod_eq_one (fun j _ ↦ by
        by_cases hj : j ∈ d.support
        · simp [hsub hj]
        · rw [Finsupp.notMem_support_iff.mp hj, pow_zero]), mul_one]
    · obtain ⟨j₀, hj₀, hnot⟩ := Finset.not_subset.mp hsub
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by
        simp [hnot, zero_pow (Finsupp.mem_support_iff.mp hj₀)]), mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hbij : Finset.sum (p.support.filter fun d ↦ d.support ⊆ V) (fun d ↦ p.coeff d) =
      ∑ V' ∈ V.powerset.filter (fun V' ↦ boolExp V' ∈ p.support), p.coeff (boolExp V') := by
    refine Finset.sum_bij' (fun d _ ↦ d.support) (fun V' _ ↦ boolExp V') ?_ ?_ ?_ ?_ ?_
    · intro d hd; rw [Finset.mem_filter] at hd
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hd.2, (eq_boolExp_support hp hd.1) ▸ hd.1⟩
    · intro V' hV'; rw [Finset.mem_filter, Finset.mem_powerset] at hV'
      refine Finset.mem_filter.mpr ⟨hV'.2, fun j hj ↦ ?_⟩
      rw [Finsupp.mem_support_iff, boolExp_apply] at hj
      by_cases hmem : j ∈ V' <;> [exact hV'.1 hmem; simp [hmem] at hj]
    · intro d hd; exact (eq_boolExp_support hp (Finset.mem_filter.mp hd).1).symm
    · intro V' _; ext j; rw [Finsupp.mem_support_iff, boolExp_apply]
      by_cases h : j ∈ V' <;> simp [h]
    · intro d hd; exact congrArg p.coeff (eq_boolExp_support hp (Finset.mem_filter.mp hd).1)
  rw [hbij, Finset.sum_filter]
  exact Finset.sum_congr rfl fun V' _ ↦ by
    split_ifs with h
    · rfl
    · exact (MvPolynomial.notMem_support_iff.mp h).symm

private lemma coeff_mem_addSubgroup_of_eval_mem {m : ℕ} {K : Type*} [CommRing K]
    [Algebra (ZMod 2) K] {p : MvPolynomial (Fin m) K}
    (hp : ∀ d ∈ p.support, ∀ j : Fin m, d j ≤ 1) (S : AddSubgroup K)
    (heval : ∀ z : Fin m → ZMod 2,
      MvPolynomial.eval (fun j ↦ algebraMap (ZMod 2) K (z j)) p ∈ S)
    (d : Fin m →₀ ℕ) : p.coeff d ∈ S := by
  classical
  have haux : ∀ (k : ℕ) (V : Finset (Fin m)), #V = k → p.coeff (boolExp V) ∈ S := fun k ↦ by
    induction k using Nat.strong_induction_on with | ind k ih =>
    intro V hk
    have hev := eval_bool_eq_sum_powerset hp V
    rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr Subset.rfl)] at hev
    have hsum : ∑ V' ∈ V.powerset.erase V, p.coeff (boolExp V') ∈ S := S.sum_mem fun V' hV' ↦
      ih (#V') (hk ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.mem_powerset.mp (Finset.mem_erase.mp hV').2, (Finset.mem_erase.mp hV').1⟩)) V' rfl
    have hev_mem := heval (fun j ↦ if j ∈ V then (1 : ZMod 2) else 0)
    rw [hev] at hev_mem; simpa using S.sub_mem hev_mem hsum
  by_cases hd : d ∈ p.support
  · rw [eq_boolExp_support hp hd]; exact haux d.support.card d.support rfl
  · rw [MvPolynomial.notMem_support_iff.mp hd]; exact S.zero_mem

/-- Two multilinear polynomials over `K` that agree on `(Fin m → ZMod 2)` are equal. -/
theorem eq_of_eval_eq_on_bool {m : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    {p q : MvPolynomial (Fin m) K} (hp : ∀ d ∈ p.support, ∀ j : Fin m, d j ≤ 1)
    (hq : ∀ d ∈ q.support, ∀ j : Fin m, d j ≤ 1)
    (heval : ∀ z : Fin m → ZMod 2,
      MvPolynomial.eval (fun j ↦ algebraMap (ZMod 2) K (z j)) p =
        MvPolynomial.eval (fun j ↦ algebraMap (ZMod 2) K (z j)) q) : p = q := by
  classical
  refine sub_eq_zero.mp (MvPolynomial.ext _ _ fun d ↦ ?_)
  rw [AddMonoidAlgebra.coeff_zero]
  have hsupp : ∀ d ∈ (p - q).support, ∀ j : Fin m, d j ≤ 1 := fun d hd j ↦ by
    by_contra! hgt
    have hp0 := MvPolynomial.notMem_support_iff.mp fun h ↦ absurd (hp d h j) (not_le_of_gt hgt)
    have hq0 := MvPolynomial.notMem_support_iff.mp fun h ↦ absurd (hq d h j) (not_le_of_gt hgt)
    exact MvPolynomial.mem_support_iff.mp hd (by simp [hp0, hq0])
  exact AddSubgroup.mem_bot.mp (coeff_mem_addSubgroup_of_eval_mem (p := p - q) hsupp ⊥
    (fun z ↦ AddSubgroup.mem_bot.mpr (by rw [map_sub, heval, sub_self])) d)

private lemma add_pow_two_pow_zmod_two {K : Type*} [Field K] [Algebra (ZMod 2) K] (x y : K)
    (j : ℕ) : (x + y) ^ (2 ^ j) = x ^ (2 ^ j) + y ^ (2 ^ j) := by
  have h2 : (2 : K) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (algebraMap (ZMod 2) K) (by decide : (2 : ZMod 2) = 0)
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, ih, add_sq, h2]; simp [← pow_mul]

private lemma sum_pow_two_pow_zmod_two {ι K : Type*} [Field K] [Algebra (ZMod 2) K]
    (s : Finset ι) (f : ι → K) (j : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ j) = ∑ i ∈ s, (f i) ^ (2 ^ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [ha, add_pow_two_pow_zmod_two, ih]

private lemma zmod_two_pow_two_pow (u : ZMod 2) (j : ℕ) : u ^ (2 ^ j) = u := by
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) u with rfl | rfl
  · exact zero_pow (Nat.two_pow_pos j).ne'
  · exact one_pow _

/-- Exact `ZMod 2`-dimension of `reedMullerCode (ZMod 2) (r : ℤ) m`. -/
theorem finrank_reedMullerCode_zmod_two (r m : ℕ) :
    Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m) =
      ∑ i ∈ Finset.range (r + 1), Nat.choose m i := by
  classical
  rw [TauCeti.finrank_reedMullerCode, ZMod.card]
  have hbij : ((TauCeti.reducedExponents 2 m).filter fun i ↦ (∑ j, i j : ℤ) ≤ r).card =
      ((Finset.range (r + 1)).biUnion
        fun k ↦ (Finset.univ : Finset (Fin m)).powersetCard k).card := by
    refine Finset.card_bij (fun i _ ↦ Finset.univ.filter fun j ↦ i j = 1) ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_filter, TauCeti.mem_reducedExponents_iff] at hi
      have hc : #(Finset.univ.filter fun j ↦ i j = 1) = ∑ j : Fin m, i j := by
        rw [Finset.card_filter]; exact Finset.sum_congr rfl fun j _ ↦ by
          have := hi.1 j; split_ifs <;> omega
      have hs : ∑ j : Fin m, i j ≤ r := by
        exact_mod_cast (by simpa [Nat.cast_sum] using hi.2 : ((∑ j, i j : ℕ) : ℤ) ≤ r)
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr (by rw [hc]; omega),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_filter, TauCeti.mem_reducedExponents_iff] at hi₁ hi₂
      ext j; have h1 := hi₁.1 j; have h2 := hi₂.1 j
      have hm := Finset.ext_iff.mp heq j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm; omega
    · intro S hS; rcases Finset.mem_biUnion.mp hS with ⟨k, hk, hSk⟩
      rw [Finset.mem_range] at hk; rw [Finset.mem_powersetCard] at hSk
      let i : Fin m → ℕ := fun j ↦ if j ∈ S then 1 else 0
      refine ⟨i, Finset.mem_filter.mpr ⟨TauCeti.mem_reducedExponents_iff.mpr fun j ↦ by
          by_cases hj : j ∈ S <;> simp [i, hj], ?_⟩,
        by ext j; by_cases hj : j ∈ S <;> simp [i, hj]⟩
      have hsum : ∑ j : Fin m, i j = #S := by simp [i]
      rw [← Nat.cast_sum, hsum]; omega
  rw [hbij, Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
    hne (((Finset.mem_powersetCard.mp h1).2).symm.trans (Finset.mem_powersetCard.mp h2).2)]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [Finset.card_powersetCard]

/-- Equivalence between `extendedCode α (rmExponentSet m r)` (`r < m`) and
`TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m` via `rmCoordEquiv hcard hα`. -/
theorem extendedCode_rmExponentSet_eq_reedMullerCode {m r : ℕ} [NeZero (2 ^ m - 1)]
    (hr : r < m) {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (hcard : Fintype.card K = (2 ^ m - 1) + 1) {α : K} (hα : IsPrimitiveRoot α (2 ^ m - 1)) :
    (extendedCode α (rmExponentSet m r)).map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (rmCoordEquiv hcard hα).symm).toLinearMap =
      TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m := by
  classical
  let φ := (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (rmCoordEquiv hcard hα).symm).toLinearMap
  have hle : (extendedCode α (rmExponentSet m r)).map φ ≤
      TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m := by
    rintro w hw; rcases Submodule.mem_map.mp hw with ⟨a, ha, rfl⟩
    have ha_spc :=
      (isExtendedCyclicCode_extendedCode hα (rmExponentSet m r)).le_singleParityCheckCode ha
    have ha_exp : a ∘ some ∈ cyclicCodeOfExponentSet (ZMod 2) α (rmExponentSet m r) := by
      rw [extendedCode_def, TauCeti.mem_parityExtension] at ha; exact ha.1
    set A : K[X] := mattsonSolomonPoly (F := ZMod 2) α (a ∘ some)
    let S_nat := (Finset.range (2 ^ m - 1)).filter fun s ↦ s.bitSupport.card ≤ r
    have hA_eq : A = ∑ s ∈ S_nat, Polynomial.C (A.coeff s) * Polynomial.X ^ s := by
      ext k; change A.coeff k = (Polynomial.lcoeff K k) _; rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      by_cases hk : k ∈ S_nat
      · rw [Finset.sum_eq_single k (fun s _ hne ↦ by simp [hne.symm]) (fun h ↦ absurd hk h)]; simp
      · have hk0 : A.coeff k = 0 := by
          by_cases hlt : k < 2 ^ m - 1
          · rw [← ZMod.val_natCast_of_lt hlt]
            exact (mem_cyclicCodeOfExponentSet_iff.mp ha_exp) _ fun hm ↦ hk
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,
                by rwa [mem_rmExponentSet_iff, ZMod.val_natCast_of_lt hlt] at hm⟩)
          · exact coeff_mattsonSolomonPoly_of_ge α (a ∘ some) (Nat.not_lt.mp hlt)
        rw [hk0, Finset.sum_eq_zero]; intro s hs
        simp [show k ≠ s from fun heq ↦ hk (heq ▸ hs)]
    let linPow : ℕ → MvPolynomial (Fin m) K := fun j ↦
      ∑ i : Fin m, MvPolynomial.C (α ^ (i.1 * 2 ^ j)) * MvPolynomial.X i
    let P_exp : ℕ → MvPolynomial (Fin m) K := fun s ↦ ∏ j ∈ s.bitSupport, linPow j
    have hPexp_deg : ∀ s : ℕ, (P_exp s).totalDegree ≤ s.bitSupport.card := fun s ↦
      (MvPolynomial.totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun j _ ↦
        MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ (MvPolynomial.totalDegree_mul _ _).trans
          (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add])).trans
        (by simp))
    have hPexp_eval : ∀ (s : ℕ) (z : Fin m → ZMod 2),
        MvPolynomial.eval (fun i ↦ algebraMap (ZMod 2) K (z i)) (P_exp s) =
          ((fieldVecEquiv hcard hα).symm z) ^ s := fun s z ↦ by
      dsimp [P_exp]; rw [MvPolynomial.eval_prod]
      have hfac : ∀ j : ℕ, MvPolynomial.eval (fun i ↦ algebraMap (ZMod 2) K (z i)) (linPow j) =
          ((fieldVecEquiv hcard hα).symm z) ^ (2 ^ j) := fun j ↦ by
        simp only [linPow, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        rw [fieldVecEquiv_symm_apply, sum_pow_two_pow_zmod_two]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_pow, ← map_pow, zmod_two_pow_two_pow, ← pow_mul, mul_comm]
      rw [Finset.prod_congr rfl fun j _ ↦ hfac j, Finset.prod_pow_eq_pow_sum,
        Nat.sum_two_pow_bitSupport]
    let P_raw : MvPolynomial (Fin m) K := ∑ s ∈ S_nat, MvPolynomial.C (A.coeff s) * P_exp s
    let P : MvPolynomial (Fin m) K := reduceBool P_raw
    have hP_deg : P.totalDegree ≤ r := (totalDegree_reduceBool_le P_raw).trans
      (MvPolynomial.totalDegree_finsetSum_le fun s hs ↦
        (MvPolynomial.totalDegree_mul _ _).trans (by
          simp [(hPexp_deg s).trans (Finset.mem_filter.mp hs).2]))
    have hP_eval : ∀ z : Fin m → ZMod 2,
        MvPolynomial.eval (fun i ↦ algebraMap (ZMod 2) K (z i)) P =
          algebraMap (ZMod 2) K (φ a z) := fun z ↦ by
      rw [reduceBool_eval_zmod_two]
      have hev :=
        eval_mattsonSolomonPoly_coordEquiv hcard hα ha_spc ((rmCoordEquiv hcard hα).symm z)
      rw [coordEquiv_rmCoordEquiv_symm, ← fieldVecEquiv_symm_apply hcard hα z] at hev
      change Polynomial.eval ((fieldVecEquiv hcard hα).symm z) A = _ at hev
      change _ = algebraMap (ZMod 2) K (a ((rmCoordEquiv hcard hα).symm z))
      rw [← hev]; simp only [P_raw, map_sum, map_mul, MvPolynomial.eval_C]
      conv_rhs => rw [hA_eq, ← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [hPexp_eval, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X]
    have hcoeff_mem : ∀ d : Fin m →₀ ℕ, P.coeff d ∈ Set.range (algebraMap (ZMod 2) K) :=
      coeff_mem_addSubgroup_of_eval_mem (fun _ hd ↦ mem_support_reduceBool_le_one P_raw hd)
        (algebraMap (ZMod 2) K).range.toAddSubgroup fun z ↦ ⟨φ a z, (hP_eval z).symm⟩
    let P₀ : MvPolynomial (Fin m) (ZMod 2) :=
      ∑ d ∈ P.support, MvPolynomial.monomial d (hcoeff_mem d).choose
    have hφa_eq : φ a = TauCeti.evalFuncLinearMap (ZMod 2) m P₀ := by
      ext z; apply (algebraMap (ZMod 2) K).injective
      rw [← hP_eval z, TauCeti.evalFuncLinearMap_apply]
      conv_lhs => rw [P.as_sum, map_sum]
      rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, map_mul,
        (hcoeff_mem d).choose_spec, map_finsuppProd]
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun j _ ↦ by dsimp only; rw [map_pow])
    rw [hφa_eq]; exact TauCeti.eval_mem_reedMullerCode_of_totalDegree_le (ZMod 2)
      ((MvPolynomial.totalDegree_finsetSum_le fun d hd ↦
        (MvPolynomial.totalDegree_monomial_le _ _).trans (MvPolynomial.le_totalDegree hd)).trans
        hP_deg)
  have hdim : Module.finrank (ZMod 2) ((extendedCode α (rmExponentSet m r)).map φ) =
      ∑ i ∈ Finset.range (r + 1), Nat.choose m i := by
    rw [← (Submodule.equivMapOfInjective φ
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (rmCoordEquiv hcard hα).symm).injective
        _).finrank_eq,
      finrank_extendedCode hα (rmExponentSet_closed r), card_rmExponentSet_eq_sum_choose hr]
  exact Submodule.eq_of_le_of_finrank_le hle (by rw [hdim, finrank_reedMullerCode_zmod_two])

theorem isPermutationEquivalent_extendedCode_rmExponentSet_reedMullerCode {m r : ℕ}
    [NeZero (2 ^ m - 1)] (hr : r < m) {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (hcard : Fintype.card K = (2 ^ m - 1) + 1) {α : K} (hα : IsPrimitiveRoot α (2 ^ m - 1)) :
    TauCeti.IsPermutationEquivalent (extendedCode α (rmExponentSet m r))
      (TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m) :=
  TauCeti.isPermutationEquivalent_iff.mpr
    ⟨rmCoordEquiv hcard hα, extendedCode_rmExponentSet_eq_reedMullerCode hr hcard hα⟩

theorem hammingMinDist_extendedCode_rmExponentSet {m r : ℕ} [NeZero (2 ^ m - 1)] (hr : r < m)
    {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (hcard : Fintype.card K = (2 ^ m - 1) + 1) {α : K} (hα : IsPrimitiveRoot α (2 ^ m - 1)) :
    Set.hammingMinDist
        (extendedCode α (rmExponentSet m r) : Set (Option (Fin (2 ^ m - 1)) → ZMod 2)) =
      2 ^ (m - r) := by
  have heq := isPermutationEquivalent_extendedCode_rmExponentSet_reedMullerCode hr hcard hα
  rw [heq.hammingMinDist_eq, TauCeti.hammingMinDist_reedMullerCode_zmod_two hr.le]

end BooleanEquivalence

/-! ### 3. Cyclic derivative descendants and ascendants of Reed–Muller codes -/

section DescendantsAndAscendants

private lemma card_bitSupport_mul_natCast_two_pow' {m : ℕ} (hm : 1 ≤ m)
    (p : ZMod (2 ^ m - 1)) (j : ℕ) :
    (p * ((2 : ℕ) : ZMod (2 ^ m - 1)) ^ j).val.bitSupport.card = p.val.bitSupport.card := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← mul_assoc, mul_comm p _, ih]
    simpa only [Nat.cast_ofNat] using card_bitSupport_two_mul_mod hm p

section
variable {m : ℕ} [NeZero (2 ^ m - 1)] {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
variable (hcard : Fintype.card K = (2 ^ m - 1) + 1) {α : K} (hα : IsPrimitiveRoot α (2 ^ m - 1))

/-- For `1 ≤ r < m` and `β ≠ 0`, the cyclic DD of `RM(r, m)` is `RM(r - 1, m)`. -/
theorem cyclicDerivativeDescendant_rmExponentSet {r : ℕ} (hr1 : 1 ≤ r) (hr : r < m) {β : K}
    (hβ : β ≠ 0) :
    cyclicDerivativeDescendant hcard hα (extendedCode α (rmExponentSet m r)) β =
      extendedCode α (rmExponentSet m (r - 1)) := by
  have hm := one_le_of_neZero_two_pow_sub_one m
  have hC := isExtendedCyclicCode_extendedCode hα (rmExponentSet m r)
  rw [cyclicDerivativeDescendant_eq_extendedCode hcard hα hC hβ,
    extendedCodeExponentSet_extendedCode hα (rmExponentSet_closed r)]
  congr 1; refine Finset.Subset.antisymm ?_ ?_
  · intro k hk
    rcases mem_cyclicDescendantExponentSet_iff.mp hk with ⟨s, hs, hks⟩
    rcases mem_cosetClosure_iff.mp hks with ⟨p, hp, hkp⟩
    obtain ⟨j, rfl⟩ := ZMod.mem_cyclotomicCoset.mp hkp
    have := card_bitSupport_lt_of_mem_properCoveredSet s.val_lt.le hp
    have := mem_rmExponentSet_iff.mp (cosetReps_subset_of_closed (rmExponentSet_closed r) hs)
    rw [mem_rmExponentSet_iff, card_bitSupport_mul_natCast_two_pow' hm]; omega
  · intro k hk
    have hk_le := mem_rmExponentSet_iff.mp hk
    have hk_sub : k.val.bitSupport ⊆ Finset.range m :=
      Nat.lt_two_pow_iff_bitSupport_subset_range.mp (lt_of_lt_of_le k.val_lt (Nat.sub_le _ _))
    obtain ⟨t, ht_in, ht_not⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨hk_sub, fun heq ↦ by rw [heq, Finset.card_range] at hk_le; omega⟩)
    let V : Finset ℕ := insert t k.val.bitSupport
    have hV : #V ≤ r := by rw [Finset.card_insert_of_notMem ht_not]; omega
    have hlt := sum_two_pow_lt_two_pow_sub_one (Finset.insert_subset_iff.mpr ⟨ht_in, hk_sub⟩)
      (hV.trans_lt hr)
    let s₀ : ZMod (2 ^ m - 1) := ((∑ j ∈ V, 2 ^ j : ℕ) : ZMod (2 ^ m - 1))
    have hs₀ : s₀.val.bitSupport = V := by
      rw [ZMod.val_natCast_of_lt hlt, Nat.bitSupport_sum_two_pow]
    have hdesc := cyclicDerivativeDescendant_mono hcard hα
      ((extendedMinimalCode_le_extendedCode_iff hα (rmExponentSet_closed r) s₀).mpr
        (mem_rmExponentSet_iff.mpr (hs₀ ▸ hV))) β
    rw [cyclicDerivativeDescendant_extendedMinimalCode hcard hα s₀ hβ,
      cyclicDerivativeDescendant_eq_extendedCode hcard hα hC hβ,
      extendedCodeExponentSet_extendedCode hα (rmExponentSet_closed r),
      extendedCode_le_iff hα (fun _ ↦ natCast_mul_mem_cosetClosure 2)
        (fun _ ↦ natCast_two_mul_mem_cyclicDescendantExponentSet)] at hdesc
    exact hdesc (subset_cosetClosure _ 2 _ (mem_properCoveredSet_iff.mpr
      ⟨k.val.bitSupport, hs₀ ▸ Finset.ssubset_insert ht_not, by simp⟩))

/-- Exact equality in the descendant dimension bound for Reed–Muller codes (`1 ≤ r < m`). -/
theorem finrank_cyclicDerivativeDescendant_rmExponentSet_eq {r : ℕ} (hr1 : 1 ≤ r) (hr : r < m)
    {β : K} (hβ : β ≠ 0) :
    Module.finrank (ZMod 2)
        (cyclicDerivativeDescendant hcard hα (extendedCode α (rmExponentSet m r)) β) =
      ∑ i ∈ Finset.range (exponentDeg m (extendedCodeExponentSet hα
        (isExtendedCyclicCode_extendedCode hα (rmExponentSet m r)))), Nat.choose m i := by
  rw [cyclicDerivativeDescendant_rmExponentSet hcard hα hr1 hr hβ,
    finrank_extendedCode hα (rmExponentSet_closed (r - 1)),
    card_rmExponentSet_eq_sum_choose (by omega : r - 1 < m),
    extendedCodeExponentSet_extendedCode hα (rmExponentSet_closed r),
    exponentDeg_rmExponentSet hr, Nat.sub_add_cancel hr1]

/-- Exact equality in the descendant minimum-distance bound `d_D = 2 * d` for Reed–Muller
codes. -/
theorem hammingMinDist_cyclicDerivativeDescendant_rmExponentSet_eq {r : ℕ} (hr1 : 1 ≤ r)
    (hr : r < m) {β : K} (hβ : β ≠ 0) :
    Set.hammingMinDist (cyclicDerivativeDescendant hcard hα
        (extendedCode α (rmExponentSet m r)) β : Set (Option (Fin (2 ^ m - 1)) → ZMod 2)) =
      2 * Set.hammingMinDist
        (extendedCode α (rmExponentSet m r) : Set (Option (Fin (2 ^ m - 1)) → ZMod 2)) := by
  rw [cyclicDerivativeDescendant_rmExponentSet hcard hα hr1 hr hβ,
    hammingMinDist_extendedCode_rmExponentSet (by omega : r - 1 < m) hcard hα,
    hammingMinDist_extendedCode_rmExponentSet hr hcard hα,
    show m - (r - 1) = (m - r) + 1 by omega, pow_succ']

/-- The cyclic derivative ascendant of `RM(r, m)` has exponent set `rmExponentSet m (r + 1)`. -/
theorem cyclicDerivativeAscendant_rmExponentSet (r : ℕ) :
    cyclicDerivativeAscendant hcard hα (extendedCode α (rmExponentSet m r)) =
      extendedCode α (rmExponentSet m (r + 1)) := by
  have hm := one_le_of_neZero_two_pow_sub_one m
  have hC := isExtendedCyclicCode_extendedCode hα (rmExponentSet m r)
  have hA := isExtendedCyclicCode_cyclicDerivativeAscendant hcard hα
    (extendedCode α (rmExponentSet m r))
  rw [← extendedCode_extendedCodeExponentSet hα hA]; congr 1; ext s
  rw [mem_extendedCodeExponentSet_cyclicDerivativeAscendant_iff hcard hα hC s,
    extendedCodeExponentSet_extendedCode hα (rmExponentSet_closed r), mem_rmExponentSet_iff]
  constructor
  · intro hsub; by_cases hs0 : s = 0
    · simp [hs0]
    · obtain ⟨t, ht⟩ := Nat.bitSupport_nonempty_iff.mpr (ZMod.val_pos.mpr hs0).ne'
      have hk := hsub (subset_cosetClosure _ 2 _
        (mem_properCoveredSet_iff.mpr ⟨_, Finset.erase_ssubset ht, rfl⟩))
      have hlt := lt_trans (sum_two_pow_lt_of_ssubset (Finset.erase_ssubset ht)) s.val_lt
      rw [mem_rmExponentSet_iff, ZMod.val_natCast_of_lt hlt, Nat.bitSupport_sum_two_pow,
        Finset.card_erase_of_mem ht] at hk; omega
  · intro hs k hk
    rcases mem_cosetClosure_iff.mp hk with ⟨p, hp, hkp⟩
    obtain ⟨j, rfl⟩ := ZMod.mem_cyclotomicCoset.mp hkp
    have := card_bitSupport_lt_of_mem_properCoveredSet s.val_lt.le hp
    rw [mem_rmExponentSet_iff, card_bitSupport_mul_natCast_two_pow' hm]; omega

/-- Exact equality in the ascendant dimension bound for Reed–Muller codes (`r + 1 < m`). -/
theorem finrank_cyclicDerivativeAscendant_rmExponentSet_eq {r : ℕ} (hr : r + 1 < m) :
    Module.finrank (ZMod 2)
        (cyclicDerivativeAscendant hcard hα (extendedCode α (rmExponentSet m r))) =
      ∑ i ∈ Finset.range (exponentDeg m (extendedCodeExponentSet hα
        (isExtendedCyclicCode_extendedCode hα (rmExponentSet m r))) + 2), Nat.choose m i := by
  rw [cyclicDerivativeAscendant_rmExponentSet hcard hα r,
    finrank_extendedCode hα (rmExponentSet_closed (r + 1)), card_rmExponentSet_eq_sum_choose hr,
    extendedCodeExponentSet_extendedCode hα (rmExponentSet_closed r),
    exponentDeg_rmExponentSet (by omega : r < m)]

/-- Exact equality in the ascendant minimum-distance bound `d(C) = 2 * d(A(C))` (`r + 1 < m`). -/
theorem hammingMinDist_cyclicDerivativeAscendant_rmExponentSet_eq {r : ℕ} (hr : r + 1 < m) :
    Set.hammingMinDist
        (extendedCode α (rmExponentSet m r) : Set (Option (Fin (2 ^ m - 1)) → ZMod 2)) =
      2 * Set.hammingMinDist (cyclicDerivativeAscendant hcard hα
        (extendedCode α (rmExponentSet m r)) : Set (Option (Fin (2 ^ m - 1)) → ZMod 2)) := by
  rw [cyclicDerivativeAscendant_rmExponentSet hcard hα r,
    hammingMinDist_extendedCode_rmExponentSet (by omega : r < m) hcard hα,
    hammingMinDist_extendedCode_rmExponentSet hr hcard hα,
    show m - r = (m - (r + 1)) + 1 by omega, pow_succ']

end
end DescendantsAndAscendants

/-! ### 4. Half-space projection to `RM(r - 1, m - 1)` (Section 4.4 and Appendix C) -/

section HalfSpaceProjectionRM

private lemma zmod_two_sub_eq_add (u v : ZMod 2) : u - v = v + u := by
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) u with rfl | rfl <;>
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) v with rfl | rfl <;> decide

private lemma extCyclicShift_symm_pow_pow' {F : Type*} [Semiring F] (n b : ℕ)
    (v : Option (Fin n) → F) :
    ((extCyclicShift F n).symm ^ b) (((extCyclicShift F n) ^ b) v) = v := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      LinearEquiv.symm_apply_apply, ih]

section
variable {m' : ℕ} {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
variable (hcard : Fintype.card K = (2 ^ (m' + 1) - 1) + 1) {α : K}
variable (hα : IsPrimitiveRoot α (2 ^ (m' + 1) - 1))

private lemma fieldVecEquiv_one : fieldVecEquiv hcard hα 1 = Pi.single 0 1 := by
  simpa using fieldVecEquiv_pow hcard hα (0 : Fin (m' + 1))

/-- Canonical half-space `T₁ = {∑_{j=1}^{m'} z_j α^j}` (`z_0 = 0`) in `K` of order `2^(m'+1)`. -/
noncomputable def rmHalfSpaceOne : Set K := { z : K | fieldVecEquiv hcard hα z 0 = 0 }

theorem rmHalfSpaceOne_def :
    rmHalfSpaceOne hcard hα = { z : K | fieldVecEquiv hcard hα z 0 = 0 } := (rfl)

@[simp] theorem mem_rmHalfSpaceOne_iff {z : K} :
    z ∈ rmHalfSpaceOne hcard hα ↔ fieldVecEquiv hcard hα z 0 = 0 := Iff.rfl

theorem rmHalfSpaceOne_cover (z : K) :
    z ∈ rmHalfSpaceOne hcard hα ∨ z + 1 ∈ rmHalfSpaceOne hcard hα := by
  simp only [mem_rmHalfSpaceOne_iff, map_add, fieldVecEquiv_one hcard hα, Pi.add_apply,
    Pi.single_eq_same]
  exact (by decide : ∀ x : ZMod 2, x = 0 ∨ x + 1 = 0) _

theorem rmHalfSpaceOne_disjoint {z : K} (hz : z ∈ rmHalfSpaceOne hcard hα) :
    z + 1 ∉ rmHalfSpaceOne hcard hα := by
  simp only [mem_rmHalfSpaceOne_iff, map_add, fieldVecEquiv_one hcard hα, Pi.add_apply,
    Pi.single_eq_same] at hz ⊢
  rw [hz, zero_add]; exact one_ne_zero

/-- Bijection between `rmHalfSpaceOne hcard hα` and `Fin m' → ZMod 2`. -/
noncomputable def rmHalfSpaceOneEquiv : rmHalfSpaceOne hcard hα ≃ (Fin m' → ZMod 2) where
  toFun t := Fin.tail (fieldVecEquiv hcard hα t.1)
  invFun x := ⟨(fieldVecEquiv hcard hα).symm (Fin.cons 0 x), by simp⟩
  left_inv t := Subtype.ext ((fieldVecEquiv hcard hα).injective (by
    have ht0 : fieldVecEquiv hcard hα t.1 0 = 0 := t.2
    rw [LinearEquiv.apply_symm_apply, ← ht0, Fin.cons_self_tail]))
  right_inv x := by simp [Fin.tail_cons]

@[simp] theorem rmHalfSpaceOneEquiv_symm_val (x : Fin m' → ZMod 2) :
    ((rmHalfSpaceOneEquiv hcard hα).symm x).1 = (fieldVecEquiv hcard hα).symm (Fin.cons 0 x) :=
  (rfl)

/-- Translated half-space `T β = {β * z | z ∈ T₁}` satisfying `T β ⊔ (β + T β) = K`. -/
noncomputable def rmHalfSpace (β : K) : Set K := (β * ·) '' rmHalfSpaceOne hcard hα

theorem rmHalfSpace_def (β : K) :
    rmHalfSpace hcard hα β = (β * ·) '' rmHalfSpaceOne hcard hα := (rfl)

@[simp] theorem mem_rmHalfSpace_iff {β : K} (hβ : β ≠ 0) {z : K} :
    z ∈ rmHalfSpace hcard hα β ↔ β⁻¹ * z ∈ rmHalfSpaceOne hcard hα :=
  ⟨fun ⟨_, hy, hyz⟩ ↦ by rwa [← hyz, inv_mul_cancel_left₀ hβ],
    fun hz ↦ ⟨β⁻¹ * z, hz, mul_inv_cancel_left₀ hβ z⟩⟩

theorem rmHalfSpace_cover {β : K} (hβ : β ≠ 0) (z : K) :
    z ∈ rmHalfSpace hcard hα β ∨ z + β ∈ rmHalfSpace hcard hα β := by
  rw [mem_rmHalfSpace_iff hcard hα hβ, mem_rmHalfSpace_iff hcard hα hβ, mul_add,
    inv_mul_cancel₀ hβ]
  exact rmHalfSpaceOne_cover hcard hα (β⁻¹ * z)

theorem rmHalfSpace_disjoint {β : K} (hβ : β ≠ 0) {z : K} (hz : z ∈ rmHalfSpace hcard hα β) :
    z + β ∉ rmHalfSpace hcard hα β := by
  rw [mem_rmHalfSpace_iff hcard hα hβ] at hz ⊢
  rw [mul_add, inv_mul_cancel₀ hβ]; exact rmHalfSpaceOne_disjoint hcard hα hz

/-- Bijection between `rmHalfSpace hcard hα β` and `Fin m' → ZMod 2` for `β ≠ 0`. -/
noncomputable def rmHalfSpaceEquiv {β : K} (hβ : β ≠ 0) :
    rmHalfSpace hcard hα β ≃ (Fin m' → ZMod 2) where
  toFun t := rmHalfSpaceOneEquiv hcard hα ⟨β⁻¹ * t.1, (mem_rmHalfSpace_iff hcard hα hβ).mp t.2⟩
  invFun x := ⟨β * ((rmHalfSpaceOneEquiv hcard hα).symm x).1,
    ⟨_, ((rmHalfSpaceOneEquiv hcard hα).symm x).2, rfl⟩⟩
  left_inv t := Subtype.ext (by simp [mul_inv_cancel_left₀ hβ])
  right_inv x := (congrArg (rmHalfSpaceOneEquiv hcard hα)
    (Subtype.ext (inv_mul_cancel_left₀ hβ _))).trans
    ((rmHalfSpaceOneEquiv hcard hα).apply_symm_apply x)

@[simp] theorem rmHalfSpaceEquiv_symm_val {β : K} (hβ : β ≠ 0) (x : Fin m' → ZMod 2) :
    ((rmHalfSpaceEquiv hcard hα hβ).symm x).1 = β * ((rmHalfSpaceOneEquiv hcard hα).symm x).1 :=
  (rfl)

theorem halfSpaceRestrict_directionalDeriv_one_comp [NeZero (2 ^ (m' + 1) - 1)]
    (a : Option (Fin (2 ^ (m' + 1) - 1)) → ZMod 2) :
    halfSpaceRestrict hcard hα (rmHalfSpaceOne hcard hα)
        (directionalDeriv hcard hα 1 a) ∘ (rmHalfSpaceOneEquiv hcard hα).symm =
      TauCeti.rmSplit₀ (a ∘ (rmCoordEquiv hcard hα).symm) +
        TauCeti.rmSplit₁ (a ∘ (rmCoordEquiv hcard hα).symm) := by
  ext x
  have h1 : (fieldVecEquiv hcard hα).symm (Fin.cons 0 x) + 1 =
      (fieldVecEquiv hcard hα).symm (Fin.cons 1 x) := by
    apply (fieldVecEquiv hcard hα).injective
    rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      fieldVecEquiv_one hcard hα]
    ext j; refine Fin.cases (by simp) (fun _ ↦ by simp) j
  simp only [Function.comp_apply, halfSpaceRestrict_apply, directionalDeriv_apply,
    rmHalfSpaceOneEquiv_symm_val, Equiv.apply_symm_apply, Pi.add_apply, TauCeti.rmSplit₀_apply,
    TauCeti.rmSplit₁_apply]
  rw [h1, ← rmCoordEquiv_symm_apply, ← rmCoordEquiv_symm_apply]; exact zmod_two_sub_eq_add _ _

theorem halfSpaceRestrict_directionalDeriv_one_mem_reedMullerCode [NeZero (2 ^ (m' + 1) - 1)]
    {r : ℕ} (hr : r < m' + 1) {a : Option (Fin (2 ^ (m' + 1) - 1)) → ZMod 2}
    (ha : a ∈ extendedCode α (rmExponentSet (m' + 1) r)) :
    halfSpaceRestrict hcard hα (rmHalfSpaceOne hcard hα)
        (directionalDeriv hcard hα 1 a) ∘ (rmHalfSpaceOneEquiv hcard hα).symm ∈
      TauCeti.reedMullerCode (ZMod 2) ((r : ℤ) - 1) m' := by
  have ha_rm : a ∘ (rmCoordEquiv hcard hα).symm ∈
      TauCeti.reedMullerCode (ZMod 2) (r : ℤ) (m' + 1) := by
    rw [← extendedCode_rmExponentSet_eq_reedMullerCode hr hcard hα]
    exact Submodule.mem_map.mpr ⟨a, ha, rfl⟩
  rw [halfSpaceRestrict_directionalDeriv_one_comp]
  exact ((TauCeti.mem_reedMullerCode_succ_iff (r : ℤ) _).mp ha_rm).2

theorem halfSpaceRestrict_directionalDeriv_pow_comp [NeZero (2 ^ (m' + 1) - 1)] {b : ℕ} {β : K}
    (hβ : β ≠ 0) (hb : α ^ b = β) (a : Option (Fin (2 ^ (m' + 1) - 1)) → ZMod 2) :
    halfSpaceRestrict hcard hα (rmHalfSpace hcard hα β)
        (directionalDeriv hcard hα β a) ∘ (rmHalfSpaceEquiv hcard hα hβ).symm =
      halfSpaceRestrict hcard hα (rmHalfSpaceOne hcard hα)
        (directionalDeriv hcard hα 1
          (((extCyclicShift (ZMod 2) (2 ^ (m' + 1) - 1)).symm ^ b) a)) ∘
        (rmHalfSpaceOneEquiv hcard hα).symm := by
  subst hb; ext x
  simp only [Function.comp_apply, halfSpaceRestrict_apply, rmHalfSpaceEquiv_symm_val]
  have hperm : (coordEquiv hcard hα).symm (α ^ b * ((rmHalfSpaceOneEquiv hcard hα).symm x).1) =
      (extCyclicShiftPerm (2 ^ (m' + 1) - 1) ^ b)
        ((coordEquiv hcard hα).symm ((rmHalfSpaceOneEquiv hcard hα).symm x).1) :=
    (coordEquiv hcard hα).injective (by
      rw [Equiv.apply_symm_apply, coordEquiv_extCyclicShiftPerm_pow hcard hα,
        Equiv.apply_symm_apply])
  rw [hperm, ← extCyclicShift_symm_pow_apply (F := ZMod 2) (2 ^ (m' + 1) - 1) b
      (directionalDeriv hcard hα (α ^ b) a),
    extCyclicShift_symm_pow_directionalDeriv_one hcard hα b a]

theorem halfSpaceRestrict_directionalDeriv_mem_reedMullerCode [NeZero (2 ^ (m' + 1) - 1)]
    {r : ℕ} (hr : r < m' + 1) {β : K} (hβ : β ≠ 0)
    {a : Option (Fin (2 ^ (m' + 1) - 1)) → ZMod 2}
    (ha : a ∈ extendedCode α (rmExponentSet (m' + 1) r)) :
    halfSpaceRestrict hcard hα (rmHalfSpace hcard hα β)
        (directionalDeriv hcard hα β a) ∘ (rmHalfSpaceEquiv hcard hα hβ).symm ∈
      TauCeti.reedMullerCode (ZMod 2) ((r : ℤ) - 1) m' := by
  obtain ⟨b, _, hb⟩ := exists_pow_eq_of_ne_zero hcard hα hβ
  rw [halfSpaceRestrict_directionalDeriv_pow_comp hcard hα hβ hb a]
  exact halfSpaceRestrict_directionalDeriv_one_mem_reedMullerCode hcard hα hr
    ((isExtendedCyclicCode_extendedCode hα (rmExponentSet (m' + 1) r)).extCyclicShift_symm_pow_mem
      b ha)

/-- For `r < m' + 1` and `β ≠ 0`, half-space projection maps `D_β(RM(r, m' + 1))` onto
`RM(r - 1, m')` (Section 4.4 and Appendix C). -/
theorem map_halfSpaceRestrict_minimalDerivativeDescendant_rmExponentSet
    [NeZero (2 ^ (m' + 1) - 1)] {r : ℕ} (hr : r < m' + 1) {β : K} (hβ : β ≠ 0) :
    ((minimalDerivativeDescendant hcard hα (extendedCode α (rmExponentSet (m' + 1) r)) β).map
      (halfSpaceRestrict hcard hα (rmHalfSpace hcard hα β))).map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
          (rmHalfSpaceEquiv hcard hα hβ).symm).toLinearMap =
      TauCeti.reedMullerCode (ZMod 2) ((r : ℤ) - 1) m' := by
  refine le_antisymm ?_ ?_
  · rintro g hg
    rcases Submodule.mem_map.mp hg with ⟨_, hu, rfl⟩
    rcases Submodule.mem_map.mp hu with ⟨_, hw, rfl⟩
    rcases (mem_minimalDerivativeDescendant_iff hcard hα).mp hw with ⟨a, ha, rfl⟩
    exact halfSpaceRestrict_directionalDeriv_mem_reedMullerCode hcard hα hr hβ ha
  · intro g hg
    let f : (Fin (m' + 1) → ZMod 2) → ZMod 2 := fun x ↦ if x 0 = 0 then 0 else g (Fin.tail x)
    have hsplit₀ : TauCeti.rmSplit₀ f = 0 := by ext x; simp [f]
    have hsplit₁ : TauCeti.rmSplit₁ f = g := by ext x; simp [f, Fin.tail_cons]
    have hf_mem : f ∈ TauCeti.reedMullerCode (ZMod 2) (r : ℤ) (m' + 1) :=
      (TauCeti.mem_reedMullerCode_succ_iff (r : ℤ) f).mpr
        ⟨hsplit₀ ▸ Submodule.zero_mem _, by simpa [hsplit₀, hsplit₁] using hg⟩
    rw [← extendedCode_rmExponentSet_eq_reedMullerCode hr hcard hα, Submodule.mem_map] at hf_mem
    rcases hf_mem with ⟨a₀, ha₀, ha₀_eq⟩
    obtain ⟨b, _, hb⟩ := exists_pow_eq_of_ne_zero hcard hα hβ
    let a := ((extCyclicShift (ZMod 2) (2 ^ (m' + 1) - 1)) ^ b) a₀
    have ha_mem := (isExtendedCyclicCode_extendedCode hα
      (rmExponentSet (m' + 1) r)).extCyclicShift_pow_mem b ha₀
    refine Submodule.mem_map.mpr ⟨_, Submodule.mem_map_of_mem
      ((mem_minimalDerivativeDescendant_iff hcard hα).mpr ⟨a, ha_mem, rfl⟩), ?_⟩
    change halfSpaceRestrict hcard hα (rmHalfSpace hcard hα β) (directionalDeriv hcard hα β a) ∘
        (rmHalfSpaceEquiv hcard hα hβ).symm = g
    rw [halfSpaceRestrict_directionalDeriv_pow_comp hcard hα hβ hb a,
      extCyclicShift_symm_pow_pow', halfSpaceRestrict_directionalDeriv_one_comp,
      show a₀ ∘ (rmCoordEquiv hcard hα).symm = f from ha₀_eq, hsplit₀, hsplit₁, zero_add]

theorem isPermutationEquivalent_halfSpaceRestrict_minimalDerivativeDescendant
    [NeZero (2 ^ (m' + 1) - 1)] {r : ℕ} (hr : r < m' + 1) {β : K} (hβ : β ≠ 0) :
    TauCeti.IsPermutationEquivalent
      ((minimalDerivativeDescendant hcard hα (extendedCode α (rmExponentSet (m' + 1) r)) β).map
        (halfSpaceRestrict hcard hα (rmHalfSpace hcard hα β)))
      (TauCeti.reedMullerCode (ZMod 2) ((r : ℤ) - 1) m') :=
  TauCeti.isPermutationEquivalent_iff.mpr ⟨rmHalfSpaceEquiv hcard hα hβ,
    map_halfSpaceRestrict_minimalDerivativeDescendant_rmExponentSet hcard hα hr hβ⟩

/-- Exact dimension `∑_{i < r} choose m' i` of any nonzero minimal derivative descendant of
`RM(r, m' + 1)` (`1 ≤ r < m' + 1`). -/
theorem finrank_minimalDerivativeDescendant_rmExponentSet [NeZero (2 ^ (m' + 1) - 1)] {r : ℕ}
    (hr1 : 1 ≤ r) (hr : r < m' + 1) {β : K} (hβ : β ≠ 0) :
    Module.finrank (ZMod 2)
        (minimalDerivativeDescendant hcard hα (extendedCode α (rmExponentSet (m' + 1) r)) β) =
      ∑ i ∈ Finset.range r, Nat.choose m' i := by
  have heq := isPermutationEquivalent_halfSpaceRestrict_minimalDerivativeDescendant
    hcard hα hr hβ
  rw [← finrank_map_halfSpaceRestrict_minimalDerivativeDescendant hcard hα _
      (rmHalfSpace_cover hcard hα hβ), heq.finrank_eq,
    show (r : ℤ) - 1 = ((r - 1 : ℕ) : ℤ) by omega,
    finrank_reedMullerCode_zmod_two, Nat.sub_add_cancel hr1]

/-- Exact minimum Hamming distance `2 ^ (m' + 1 - r + 1)` of any nonzero minimal derivative
descendant of `RM(r, m' + 1)` (`1 ≤ r < m' + 1`). -/
theorem hammingMinDist_minimalDerivativeDescendant_rmExponentSet [NeZero (2 ^ (m' + 1) - 1)]
    {r : ℕ} (hr1 : 1 ≤ r) (hr : r < m' + 1) {β : K} (hβ : β ≠ 0) :
    Set.hammingMinDist
        (minimalDerivativeDescendant hcard hα (extendedCode α (rmExponentSet (m' + 1) r)) β :
          Set (Option (Fin (2 ^ (m' + 1) - 1)) → ZMod 2)) =
      2 ^ ((m' + 1) - r + 1) := by
  classical
  have : Fintype (rmHalfSpace hcard hα β) := Fintype.ofFinite _
  have heq := isPermutationEquivalent_halfSpaceRestrict_minimalDerivativeDescendant
    hcard hα hr hβ
  rw [hammingMinDist_minimalDerivativeDescendant_eq_two_mul_halfSpaceRestrict hcard hα _
      (rmHalfSpace_cover hcard hα hβ) (fun _ ↦ rmHalfSpace_disjoint hcard hα hβ),
    heq.hammingMinDist_eq, show (r : ℤ) - 1 = ((r - 1 : ℕ) : ℤ) by omega,
    TauCeti.hammingMinDist_reedMullerCode_zmod_two (by omega : r - 1 ≤ m'),
    show (m' + 1) - r + 1 = (m' - (r - 1)) + 1 by omega, pow_succ']

end
end HalfSpaceProjectionRM

end Papers.arxiv_2209_09051
