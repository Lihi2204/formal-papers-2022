module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar H. Ibarra, Ian McQuillan,
   "Semilinearity of Families of Languages", arXiv:2212.01301, https://arxiv.org/abs/2212.01301,
   DOI: https://doi.org/10.1142/S0129054120420095. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01301.EffectiveSemilinear
public import Mathlib.Computability.Halting

import Mathlib.Computability.Primrec.List
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Computability.Enumeration.Code
import TauCeti.Computability.Primrec.List

/-!
# Ito's Disjoint Proper Decomposition Theorem and Recursive Languages

This module proves Ito's (1969) theorem that every semilinear set in `Fin d → ℕ` is a finite
pairwise-disjoint union of proper (simple) linear sets (cited in Section 3, `main.tex:529-540`),
and establishes that recursive languages are not closed under arbitrary language homomorphism
(used in Corollary `main.tex:495` to show `F̂_NCM(LL)` is properly contained in the recursive
languages).

## Main definitions

- `SemilinearRep.filterNotAllHalfspaces`: computable intersection of a `SemilinearRep d` with the
  complement of a finite intersection of integer half-spaces, preserving properness and pairwise
  disjointness.
- `LinearRep.splitMod`: splits a `LinearRep d` into pairwise-disjoint residue classes modulo `D`.
- `IsRecursive`: decidability (`ComputablePred`) of a language over a `Primcodable` alphabet.

## Main results

- `isSemilinearSet_exists_disjoint_proper`: Ito's theorem — every semilinear set in `Fin d → ℕ`
  admits a `SemilinearRep d` whose components are all proper and pairwise disjoint.
- `exists_recursive_hom_not_recursive`: there exists a recursive language `L : Language Bool` and
  a homomorphism `h : Language.Hom Bool Bool` whose image `L.image h` is not recursive.
-/

public section

namespace Papers.arxiv_2212_01301

/-! ### Complement of a Finite Intersection of Half-Spaces -/

/-- Intersect `rs` with the complement of the intersection of the half-spaces in `hs`, where each
pair `(c, a)` denotes `{ x | 0 ≤ c + ∑ j, a j * x j }`. Preserves properness and pairwise
disjointness. -/
def SemilinearRep.filterNotAllHalfspaces {d : ℕ} :
    SemilinearRep d → List (ℤ × (Fin d → ℤ)) → SemilinearRep d
  | _, [] => []
  | rs, (c, a) :: rest =>
      SemilinearRep.filterHalfspace rs (-c - 1) (-a) ++
        SemilinearRep.filterNotAllHalfspaces (SemilinearRep.filterHalfspace rs c a) rest

theorem SemilinearRep.eval_filterNotAllHalfspaces {d : ℕ} (rs : SemilinearRep d)
    (hs : List (ℤ × (Fin d → ℤ))) :
    SemilinearRep.eval (SemilinearRep.filterNotAllHalfspaces rs hs) =
      SemilinearRep.eval rs ∩
        { x : Fin d → ℕ | ∃ h ∈ hs, ¬ (0 ≤ h.1 + ∑ j : Fin d, h.2 j * (x j : ℤ)) } := by
  induction hs generalizing rs with
  | nil =>
    ext x
    simp [SemilinearRep.filterNotAllHalfspaces, SemilinearRep.eval_nil]
  | cons h rest ih =>
    rcases h with ⟨c, a⟩
    rw [SemilinearRep.filterNotAllHalfspaces, SemilinearRep.eval_append,
      SemilinearRep.eval_filterHalfspace, ih, SemilinearRep.eval_filterHalfspace]
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib, List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (⟨hx, hlt⟩ | ⟨⟨hx, _⟩, hex⟩)
      · exact ⟨hx, Or.inl (by linarith)⟩
      · exact ⟨hx, Or.inr hex⟩
    · rintro ⟨hx, hlt | hex⟩
      · left; exact ⟨hx, by linarith⟩
      · by_cases hge : 0 ≤ c + ∑ j : Fin d, a j * (x j : ℤ)
        · exact Or.inr ⟨⟨hx, hge⟩, hex⟩
        · exact Or.inl ⟨hx, by linarith⟩

theorem SemilinearRep.filterNotAllHalfspaces_proper {d : ℕ} {rs : SemilinearRep d}
    (hprop : ∀ r ∈ rs, r.IsProper) (hs : List (ℤ × (Fin d → ℤ))) :
    ∀ r' ∈ SemilinearRep.filterNotAllHalfspaces rs hs, r'.IsProper := by
  induction hs generalizing rs with
  | nil => intro r' hr'; simp [SemilinearRep.filterNotAllHalfspaces] at hr'
  | cons h rest ih =>
    rcases h with ⟨c, a⟩
    intro r' hr'
    rw [SemilinearRep.filterNotAllHalfspaces] at hr'
    rcases List.mem_append.mp hr' with h1 | h2
    · exact SemilinearRep.filterHalfspace_proper hprop (-c - 1) (-a) r' h1
    · exact ih (SemilinearRep.filterHalfspace_proper hprop c a) r' h2

theorem SemilinearRep.filterNotAllHalfspaces_disjoint {d : ℕ} {rs : SemilinearRep d}
    (hprop : ∀ r ∈ rs, r.IsProper) (hdisj : SemilinearRep.IsPairwiseDisjoint rs)
    (hs : List (ℤ × (Fin d → ℤ))) :
    SemilinearRep.IsPairwiseDisjoint (SemilinearRep.filterNotAllHalfspaces rs hs) := by
  induction hs generalizing rs with
  | nil => exact SemilinearRep.isPairwiseDisjoint_nil
  | cons h rest ih =>
    rcases h with ⟨c, a⟩
    rw [SemilinearRep.filterNotAllHalfspaces, SemilinearRep.isPairwiseDisjoint_iff,
      List.pairwise_append]
    refine ⟨SemilinearRep.isPairwiseDisjoint_iff.mp
        (SemilinearRep.filterHalfspace_disjoint hprop hdisj (-c - 1) (-a)),
      SemilinearRep.isPairwiseDisjoint_iff.mp (ih (SemilinearRep.filterHalfspace_proper hprop c a)
        (SemilinearRep.filterHalfspace_disjoint hprop hdisj c a)), ?_⟩
    intro r₁ hr₁ r₂ hr₂
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hm₁ : x ∈ SemilinearRep.eval (SemilinearRep.filterHalfspace rs (-c - 1) (-a)) :=
      SemilinearRep.mem_eval.mpr ⟨r₁, hr₁, hx₁⟩
    have hm₂ : x ∈ SemilinearRep.eval
        (SemilinearRep.filterNotAllHalfspaces (SemilinearRep.filterHalfspace rs c a) rest) :=
      SemilinearRep.mem_eval.mpr ⟨r₂, hr₂, hx₂⟩
    rw [SemilinearRep.eval_filterHalfspace] at hm₁
    rw [SemilinearRep.eval_filterNotAllHalfspaces, SemilinearRep.eval_filterHalfspace] at hm₂
    have hneg : 0 ≤ -c - 1 + ∑ j : Fin d, (-a j) * (x j : ℤ) := by
      simpa [Pi.neg_apply] using hm₁.2
    have hpos : 0 ≤ c + ∑ j : Fin d, a j * (x j : ℤ) := hm₂.1.2
    simp only [neg_mul, Finset.sum_neg_distrib] at hneg
    linarith

/-! ### Integer Basis Matrix Characterization of a Proper Linear Set -/

private theorem linearIndependent_rat_of_isProper {d : ℕ} {r : LinearRep d} (hr : r.IsProper) :
    LinearIndependent ℚ (fun i : Fin r.periods.length => fun j : Fin d => (r.periods[i] j : ℚ))
      := by
  rw [Fintype.linearIndependent_iff]
  intro f hf
  -- Clear denominators via `D = ∏ i, (f i).den > 0`.
  let D : ℕ := ∏ i : Fin r.periods.length, (f i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (f i).pos
  have hdvd : ∀ i : Fin r.periods.length, (f i).den ∣ D :=
    fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  let z : Fin r.periods.length → ℤ := fun i => ((D / (f i).den : ℕ) : ℤ) * (f i).num
  have hz_rat : ∀ i : Fin r.periods.length, (z i : ℚ) = (D : ℚ) * f i := by
    intro i
    have hden_ne : ((f i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (f i).pos)
    have hmul : ((D / (f i).den : ℕ) : ℚ) * ((f i).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hdvd i)
    have hnum : (f i).num / ((f i).den : ℚ) = f i := Rat.num_div_den (f i)
    calc (z i : ℚ) = ((D / (f i).den : ℕ) : ℚ) * ((f i).num : ℚ) := by
          simp only [z, Int.cast_mul, Int.cast_natCast]
      _ = ((D / (f i).den : ℕ) : ℚ) * ((f i).den : ℚ) * ((f i).num / ((f i).den : ℚ)) := by
            rw [mul_assoc, mul_comm ((f i).den : ℚ), div_mul_cancel₀ _ hden_ne]
      _ = (D : ℚ) * f i := by rw [hmul, hnum]
  have hsum_int : ∀ j : Fin d, ∑ i : Fin r.periods.length, z i * (r.periods[i] j : ℤ) = 0 := by
    intro j
    have hj : (∑ i : Fin r.periods.length, (z i : ℚ) * (r.periods[i] j : ℚ)) = 0 := by
      have hfj := congrFun hf j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hfj
      calc ∑ i : Fin r.periods.length, (z i : ℚ) * (r.periods[i] j : ℚ)
          = ∑ i : Fin r.periods.length, ((D : ℚ) * f i) * (r.periods[i] j : ℚ) := by
              refine Finset.sum_congr rfl fun i _ => by rw [hz_rat i]
        _ = (D : ℚ) * ∑ i : Fin r.periods.length, f i * (r.periods[i] j : ℚ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hfj, mul_zero]
    exact_mod_cast hj
  -- Split `z = a - b` into nonnegative coordinates `a, b : Fin m → ℕ`.
  let a : Fin r.periods.length → ℕ := fun i => (z i).toNat
  let b : Fin r.periods.length → ℕ := fun i => (-z i).toNat
  have hzab : ∀ i, z i = (a i : ℤ) - (b i : ℤ) := by
    intro i; simp only [a, b]; omega
  have hab_sum : ∑ i : Fin r.periods.length, a i • r.periods[i] =
      ∑ i : Fin r.periods.length, b i • r.periods[i] := by
    ext j
    have h0 := hsum_int j
    have hsub : ∑ i : Fin r.periods.length, ((a i : ℤ) - (b i : ℤ)) * (r.periods[i] j : ℤ) = 0 := by
      simpa [← hzab] using h0
    simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at hsub
    have hnat : ((∑ i : Fin r.periods.length, a i * r.periods[i] j : ℕ) : ℤ) =
        ((∑ i : Fin r.periods.length, b i * r.periods[i] j : ℕ) : ℤ) := by
      simpa [Nat.cast_sum, Nat.cast_mul] using hsub
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using Int.ofNat.inj hnat
  have hab : a = b := by
    apply LinearRep.periodLin_injective hr
    rw [LinearRep.periodLin_apply, LinearRep.periodLin_apply]
    exact hab_sum
  intro i
  have hzi : z i = 0 := by rw [hzab i, hab, sub_self]
  have hDf : (D : ℚ) * f i = 0 := by rw [← hz_rat i, hzi, Int.cast_zero]
  exact (mul_eq_zero.mp hDf).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos))

/-- Any proper `LinearRep d` has at most `d` periods and admits complementary integer matrices
`M, A` and positive integer `D` with first `r.periods.length` columns of `M` equal to the period
vectors and `A * M = M * A = D • I`. -/
theorem exists_int_basis_matrix_pair {d : ℕ} {r : LinearRep d} (hr : r.IsProper) :
    r.periods.length ≤ d ∧
    ∃ (M A : Fin d → Fin d → ℤ) (D : ℕ), 0 < D ∧
      (∀ (row col : Fin d) (h : col.1 < r.periods.length),
        M row col = ((r.periods[col.1]'h) row : ℤ)) ∧
      (∀ i k : Fin d, ∑ j : Fin d, A i j * M j k = if i = k then (D : ℤ) else 0) ∧
      (∀ i k : Fin d, ∑ j : Fin d, M i j * A j k = if i = k then (D : ℤ) else 0) := by
  classical
  let m := r.periods.length
  let pQ : Fin m → (Fin d → ℚ) := fun i j => (r.periods[i] j : ℚ)
  have hpQ : LinearIndependent ℚ pQ := linearIndependent_rat_of_isProper hr
  have hm_le : m ≤ d := by
    have hcard := hpQ.fintype_card_le_finrank
    simpa [Module.finrank_fin_fun] using hcard
  -- Complete `Set.range pQ` inside `Set.range pQ ∪ Set.range stdBasis` to a `ℚ`-basis of `ℚ^d`.
  let stdQ : Fin d → (Fin d → ℚ) := fun j => Pi.single j 1
  let S : Set (Fin d → ℚ) := Set.range pQ
  let T : Set (Fin d → ℚ) := S ∪ Set.range stdQ
  have hS_indep : LinearIndepOn ℚ id S :=
    (linearIndepOn_id_range_iff hpQ.injective).mpr hpQ
  let B : Set (Fin d → ℚ) := hS_indep.extend (Set.subset_union_left : S ⊆ T)
  have hSB : S ⊆ B := hS_indep.subset_extend _
  have hBT : B ⊆ T := hS_indep.extend_subset _
  have hB_indep : LinearIndepOn ℚ id B := hS_indep.linearIndepOn_extend _
  have hB_span : Submodule.span ℚ B = ⊤ := by
    rw [hS_indep.span_extend_eq_span, eq_top_iff]
    intro v _
    have hv : v = ∑ j : Fin d, v j • stdQ j := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdQ]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hv]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
  have hT_fin : T.Finite := (Set.finite_range pQ).union (Set.finite_range stdQ)
  have hB_fin : B.Finite := hT_fin.subset hBT
  have hS_fin : S.Finite := Set.finite_range pQ
  have hBS_fin : (B \ S).Finite := hB_fin.sdiff
  let _ : Fintype B := hB_fin.fintype
  let _ : Fintype S := hS_fin.fintype
  let _ : Fintype (B \ S : Set (Fin d → ℚ)) := hBS_fin.fintype
  let bB : Module.Basis B ℚ (Fin d → ℚ) :=
    Module.Basis.mk hB_indep (by simpa using le_of_eq hB_span.symm)
  have hB_card : Fintype.card B = d := by
    have hfr := Module.finrank_eq_card_basis bB
    simpa [Module.finrank_fin_fun] using hfr.symm
  have hS_card : Fintype.card S = m := by
    have eS : Fin m ≃ S := Equiv.ofBijective (fun i => ⟨pQ i, i, rfl⟩)
      ⟨fun i₁ i₂ h => hpQ.injective (congrArg Subtype.val h),
        fun ⟨_, i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩
    exact (Fintype.card_congr eS).symm.trans (Fintype.card_fin m)
  have hBS_card : Fintype.card (B \ S : Set (Fin d → ℚ)) = d - m := by
    have h1 : (B \ S : Set (Fin d → ℚ)).toFinset.card + S.toFinset.card = B.toFinset.card := by
      have hdisj : Disjoint (B \ S : Set (Fin d → ℚ)).toFinset S.toFinset := by
        rw [Finset.disjoint_left]; intro x hx; simp only [Set.mem_toFinset, Set.mem_sdiff] at hx ⊢
        exact hx.2
      have hunion : (B \ S : Set (Fin d → ℚ)).toFinset ∪ S.toFinset = B.toFinset := by
        ext x; simp only [Finset.mem_union, Set.mem_toFinset, Set.mem_sdiff]
        exact ⟨fun h => h.elim And.left (fun hs => hSB hs),
          fun hb => by by_cases hs : x ∈ S <;> [exact Or.inr hs; exact Or.inl ⟨hb, hs⟩]⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hBc : B.toFinset.card = d := by simpa [Set.toFinset_card] using hB_card
    have hSc : S.toFinset.card = m := by simpa [Set.toFinset_card] using hS_card
    have hBSc : (B \ S : Set (Fin d → ℚ)).toFinset.card =
        Fintype.card (B \ S : Set (Fin d → ℚ)) := Set.toFinset_card _
    omega
  let eBS : Fin (d - m) ≃ (B \ S : Set (Fin d → ℚ)) :=
    (Fintype.equivFinOfCardEq hBS_card).symm
  have hBS_std : ∀ k : Fin (d - m), ∃ j : Fin d, (eBS k).1 = stdQ j := by
    intro k
    have hmem : (eBS k).1 ∈ T := hBT (eBS k).2.1
    exact hmem.elim (fun hs => absurd hs (eBS k).2.2) (fun ⟨j, hj⟩ => ⟨j, hj.symm⟩)
  choose idx hidx using hBS_std
  -- Define integer matrix `M` whose columns are `r.periods[0..m-1]` followed by `e_{idx k}`.
  let M : Matrix (Fin d) (Fin d) ℤ := fun row col =>
    if h : col.1 < m then ((r.periods[col.1]'h) row : ℤ)
    else if row = idx ⟨col.1 - m, by omega⟩ then 1 else 0
  -- Its columns over `ℚ` inject into `B`, hence are `ℚ`-linearly independent, so `M.det ≠ 0`.
  let colMap : Fin d → B := fun col =>
    if h : col.1 < m then ⟨pQ ⟨col.1, h⟩, hSB ⟨⟨col.1, h⟩, rfl⟩⟩
    else ⟨(eBS ⟨col.1 - m, by omega⟩).1, (eBS ⟨col.1 - m, by omega⟩).2.1⟩
  have hcolMap_inj : Function.Injective colMap := by
    intro c₁ c₂ heq
    simp only [colMap] at heq
    split_ifs at heq with h1 h2 h2
    · have := hpQ.injective (congrArg Subtype.val heq)
      exact Fin.ext (by simpa [Fin.ext_iff] using this)
    · exfalso
      have hmem : (eBS ⟨c₂.1 - m, by omega⟩).1 ∈ S := by
        rw [← congrArg Subtype.val heq]; exact ⟨⟨c₁.1, h1⟩, rfl⟩
      exact (eBS ⟨c₂.1 - m, by omega⟩).2.2 hmem
    · exfalso
      have hmem : (eBS ⟨c₁.1 - m, by omega⟩).1 ∈ S := by
        rw [congrArg Subtype.val heq]; exact ⟨⟨c₂.1, h2⟩, rfl⟩
      exact (eBS ⟨c₁.1 - m, by omega⟩).2.2 hmem
    · have hsub : eBS ⟨c₁.1 - m, by omega⟩ = eBS ⟨c₂.1 - m, by omega⟩ :=
        Subtype.ext (by simpa using congrArg Subtype.val heq)
      have hfin := eBS.injective hsub
      have hval : c₁.1 - m = c₂.1 - m := by simpa [Fin.ext_iff] using hfin
      exact Fin.ext (by omega)
  have hMQ_col : ∀ col : Fin d, (fun row => (M row col : ℚ)) = (colMap col).1 := by
    intro col
    ext row
    simp only [M, colMap]
    split_ifs with h hri
    · rfl
    · rw [hidx ⟨col.1 - m, by omega⟩, hri]; simp [stdQ]
    · rw [hidx ⟨col.1 - m, by omega⟩]; simp [stdQ, hri]
  have hM_det_ne : M.det ≠ 0 := by
    intro hdet0
    have hMQ_det0 : (M.map (Int.cast : ℤ → ℚ)).det = 0 := by
      change ((Int.castRingHom ℚ).mapMatrix M).det = 0
      rw [← RingHom.map_det (Int.castRingHom ℚ) M, hdet0, map_zero]
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMQ_det0
    have hcol_indep : LinearIndependent ℚ (fun col : Fin d => fun row : Fin d => (M row col : ℚ))
      := by
      have : (fun col : Fin d => fun row : Fin d => (M row col : ℚ)) =
          (fun b : B => b.1) ∘ colMap := funext hMQ_col
      rw [this]
      exact hB_indep.comp colMap hcolMap_inj
    have hlin0 : ∑ col : Fin d, v col • (fun row : Fin d => (M row col : ℚ)) = 0 := by
      ext row
      have hr0 := congrFun hv_zero row
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hr0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hr0]
      exact Finset.sum_congr rfl fun col _ => mul_comm _ _
    have hv0 : v = 0 := funext (Fintype.linearIndependent_iff.mp hcol_indep v hlin0)
    exact hv_ne hv0
  -- Choose `A = ± adjugate M` and `D = |M.det| > 0` so `A * M = D • 1` and `M * A = D • 1`.
  let D : ℕ := M.det.natAbs
  have hD_pos : 0 < D := Int.natAbs_pos.mpr hM_det_ne
  let A : Matrix (Fin d) (Fin d) ℤ := if 0 < M.det then M.adjugate else -M.adjugate
  have hAM : A * M = (D : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ) := by
    simp only [A, D]
    split_ifs with hpos
    · rw [Matrix.adjugate_mul, Int.natCast_natAbs, abs_of_pos hpos]
    · rw [neg_mul, Matrix.adjugate_mul, Int.natCast_natAbs,
        abs_of_neg (lt_of_le_of_ne (le_of_not_gt hpos) hM_det_ne), neg_smul]
  have hMA : M * A = (D : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ) := by
    simp only [A, D]
    split_ifs with hpos
    · rw [Matrix.mul_adjugate, Int.natCast_natAbs, abs_of_pos hpos]
    · rw [mul_neg, Matrix.mul_adjugate, Int.natCast_natAbs,
        abs_of_neg (lt_of_le_of_ne (le_of_not_gt hpos) hM_det_ne), neg_smul]
  refine ⟨hm_le, M, A, D, hD_pos, fun row col h => ?_, fun i k => ?_, fun i k => ?_⟩
  · have h' : col.1 < m := h
    simp [M, h']
  · have h := congrFun (congrFun hAM i) k
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  · have h := congrFun (congrFun hMA i) k
    simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- An integer matrix left-inverse certificate `(M, A, D)` certifies `r.IsProper`. -/
theorem isProper_of_int_basis_matrix {d : ℕ} {r : LinearRep d}
    (hm_le : r.periods.length ≤ d) {M A : Fin d → Fin d → ℤ} {D : ℕ} (hD : 0 < D)
    (hMcol : ∀ (row col : Fin d) (h : col.1 < r.periods.length),
      M row col = ((r.periods[col.1]'h) row : ℤ))
    (hAM : ∀ i k : Fin d, ∑ j : Fin d, A i j * M j k = if i = k then (D : ℤ) else 0) :
    r.IsProper := by
  rw [LinearRep.isProper_iff]
  intro f₁ f₂ hlin
  let c₁ : Fin r.periods.length → ℕ := fun i => f₁ i
  let c₂ : Fin r.periods.length → ℕ := fun i => f₂ i
  have hsum_eq : ∑ i : Fin r.periods.length, c₁ i • r.periods[i] =
      ∑ i : Fin r.periods.length, c₂ i • r.periods[i] := by
    simpa [c₁, c₂, Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hlin
  have hc_eq : ∀ k : Fin r.periods.length, c₁ k = c₂ k := by
    intro k
    let k' : Fin d := ⟨k.1, lt_of_lt_of_le k.2 hm_le⟩
    have hDmul : ∀ c : Fin r.periods.length → ℕ,
        ∑ j : Fin d, A k' j * (∑ i : Fin r.periods.length, (c i : ℤ) * (r.periods[i] j : ℤ)) =
          (D : ℤ) * (c k : ℤ) := by
      intro c
      calc ∑ j : Fin d, A k' j * (∑ i : Fin r.periods.length, (c i : ℤ) * (r.periods[i] j : ℤ))
          = ∑ j : Fin d, ∑ i : Fin r.periods.length,
              A k' j * ((c i : ℤ) * M j ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hMcol j ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩ i.2]
              rfl
        _ = ∑ i : Fin r.periods.length, (c i : ℤ) *
              (∑ j : Fin d, A k' j * M j ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin r.periods.length, (c i : ℤ) * (if k' = ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩
              then (D : ℤ) else 0) := by
              refine Finset.sum_congr rfl fun i _ => by rw [hAM]
        _ = (D : ℤ) * (c k : ℤ) := by
              rw [Finset.sum_eq_single k]
              · simp [k', mul_comm]
              · intro i _ hik
                have hne : k' ≠ ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩ :=
                  fun h => hik (Fin.ext (congrArg Fin.val h).symm)
                simp [hne]
              · intro h; exact absurd (Finset.mem_univ k) h
    have hZ : (D : ℤ) * (c₁ k : ℤ) = (D : ℤ) * (c₂ k : ℤ) := by
      rw [← hDmul c₁, ← hDmul c₂]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have hj := congrFun hsum_eq j
      have hjZ : ((∑ i : Fin r.periods.length, c₁ i * r.periods[i] j : ℕ) : ℤ) =
          ((∑ i : Fin r.periods.length, c₂ i * r.periods[i] j : ℕ) : ℤ) := by
        exact_mod_cast (by simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj :
          ∑ i : Fin r.periods.length, c₁ i * r.periods[i] j =
            ∑ i : Fin r.periods.length, c₂ i * r.periods[i] j)
      simpa [Nat.cast_sum, Nat.cast_mul] using hjZ
    exact Int.ofNat.inj (mul_left_cancel₀ (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hD)) hZ)
  ext k
  exact hc_eq k

/-- Exact membership characterization of a linear set from an integer basis-matrix certificate
`(M, A, D)`. -/
theorem mem_eval_iff_of_int_basis_matrix {d : ℕ} {r : LinearRep d}
    (hm_le : r.periods.length ≤ d) {M A : Fin d → Fin d → ℤ} {D : ℕ} (hD : 0 < D)
    (hMcol : ∀ (row col : Fin d) (h : col.1 < r.periods.length),
      M row col = ((r.periods[col.1]'h) row : ℤ))
    (hAM : ∀ i k : Fin d, ∑ j : Fin d, A i j * M j k = if i = k then (D : ℤ) else 0)
    (hMA : ∀ i k : Fin d, ∑ j : Fin d, M i j * A j k = if i = k then (D : ℤ) else 0)
    (x : Fin d → ℕ) :
    let y : Fin d → ℤ := fun i => ∑ j : Fin d, A i j * ((x j : ℤ) - (r.base j : ℤ))
    x ∈ r.eval ↔
      (∀ i : Fin d, i.1 < r.periods.length → 0 ≤ y i ∧ (D : ℤ) ∣ y i) ∧
      (∀ i : Fin d, r.periods.length ≤ i.1 → y i = 0) := by
  let m := r.periods.length
  let Mm : Matrix (Fin d) (Fin d) ℤ := Matrix.of M
  let Am : Matrix (Fin d) (Fin d) ℤ := Matrix.of A
  have hAMm : Am * Mm = (D : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ) := by
    ext i k
    simpa [Am, Mm, Matrix.mul_apply, Matrix.one_apply] using hAM i k
  have hMAm : Mm * Am = (D : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ) := by
    ext i k
    simpa [Am, Mm, Matrix.mul_apply, Matrix.one_apply] using hMA i k
  dsimp only
  let diff : Fin d → ℤ := fun j => (x j : ℤ) - (r.base j : ℤ)
  have hAm_eq : ∀ i, (∑ j : Fin d, A i j * ((x j : ℤ) - (r.base j : ℤ))) = Am.mulVec diff i := by
    intro i; rfl
  simp_rw [hAm_eq]
  have hM_pad : ∀ c : Fin m → ℕ,
      let pad : Fin d → ℤ := fun i => if h : i.1 < m then (c ⟨i.1, h⟩ : ℤ) else 0
      Mm.mulVec pad = fun j => ∑ i : Fin m, (c i : ℤ) * (r.periods[i] j : ℤ) := by
    intro c pad
    ext j
    simp only [Matrix.mulVec, dotProduct, Mm, Matrix.of_apply, pad]
    let f : Fin d → ℤ := fun col =>
      M j col * (if h : col.1 < m then (c ⟨col.1, h⟩ : ℤ) else 0)
    change ∑ col : Fin d, f col = _
    have hf_split : ∑ col : Fin d, f col =
        ∑ col ∈ Finset.univ.filter (fun col : Fin d => col.1 < m), f col := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun col _ hnot => ?_
      have hge : ¬ col.1 < m := by simpa using hnot
      simp [f, hge]
    rw [hf_split]
    refine Finset.sum_bij (fun col hcol => ⟨col.1, (Finset.mem_filter.mp hcol).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (congrArg (Fin.val (n := m)) h))
      (fun i _ => ⟨⟨i.1, lt_of_lt_of_le i.2 hm_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩,
        by ext; rfl⟩)
      (fun col hcol => ?_)
    have hlt : col.1 < m := (Finset.mem_filter.mp hcol).2
    simp only [f, hlt, ↓reduceDIte]
    rw [hMcol j col hlt, mul_comm]
    rfl
  rw [LinearRep.mem_eval]
  constructor
  · rintro ⟨c, rfl⟩
    let pad : Fin d → ℤ := fun i => if h : i.1 < m then (c ⟨i.1, h⟩ : ℤ) else 0
    have hdiff : diff = Mm.mulVec pad := by
      rw [hM_pad c]
      ext j
      simp only [diff, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Nat.cast_add, Nat.cast_sum, Nat.cast_mul, add_sub_cancel_left]
      rfl
    have hy : Am.mulVec diff = (D : ℤ) • pad := by
      rw [hdiff, Matrix.mulVec_mulVec, hAMm]
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    rw [hy]
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hi' : i.1 < m := hi
      simp only [Pi.smul_apply, smul_eq_mul, pad, hi', ↓reduceDIte]
      exact ⟨mul_nonneg (by omega) (by omega), dvd_mul_right _ _⟩
    · have hnot : ¬ i.1 < m := not_lt.mpr hi
      simp [pad, hnot]
  · rintro ⟨hlow, hhigh⟩
    let c : Fin m → ℕ := fun i =>
      (Am.mulVec diff ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩ / (D : ℤ)).toNat
    let pad : Fin d → ℤ := fun i => if h : i.1 < m then (c ⟨i.1, h⟩ : ℤ) else 0
    have hAy : Am.mulVec diff = (D : ℤ) • pad := by
      ext i
      by_cases hi : i.1 < m
      · obtain ⟨hnonneg, hdvd_i⟩ := hlow i hi
        have hq_nonneg : 0 ≤ Am.mulVec diff i / (D : ℤ) :=
          Int.ediv_nonneg hnonneg (by omega)
        simp only [Pi.smul_apply, smul_eq_mul, pad, hi, ↓reduceDIte, c]
        rw [Int.toNat_of_nonneg hq_nonneg]
        exact (Int.mul_ediv_cancel' hdvd_i).symm
      · have hge : m ≤ i.1 := not_lt.mp hi
        simp only [Pi.smul_apply, smul_eq_mul, pad, hi, ↓reduceDIte, mul_zero]
        exact hhigh i hge
    have hDdiff : (D : ℤ) • diff = (D : ℤ) • Mm.mulVec pad := by
      calc (D : ℤ) • diff = ((D : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ)).mulVec diff := by
              ext i; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
        _ = (Mm * Am).mulVec diff := by rw [← hMAm]
        _ = Mm.mulVec (Am.mulVec diff) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = Mm.mulVec ((D : ℤ) • pad) := by rw [hAy]
        _ = (D : ℤ) • Mm.mulVec pad := Matrix.mulVec_smul _ _ _
    have hdiff : diff = Mm.mulVec pad := by
      ext j
      have hj := congrFun hDdiff j
      simp only [Pi.smul_apply, smul_eq_mul] at hj
      exact mul_left_cancel₀ (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hD)) hj
    refine ⟨c, ?_⟩
    rw [hM_pad c] at hdiff
    ext j
    have hj := congrFun hdiff j
    simp only [diff] at hj
    have hxj : (x j : ℤ) = (r.base j : ℤ) + ∑ i : Fin m, (c i : ℤ) * (r.periods[i] j : ℤ) := by
      linarith
    have hnat : ((x j : ℕ) : ℤ) =
        (((r.base + ∑ i : Fin m, c i • r.periods[i]) j : ℕ) : ℤ) := by
      simpa [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Nat.cast_add, Nat.cast_sum, Nat.cast_mul] using hxj
    exact Int.ofNat.inj hnat

private theorem exists_int_basis_matrix {d : ℕ} {r : LinearRep d} (hr : r.IsProper) :
    r.periods.length ≤ d ∧
    ∃ (A : Matrix (Fin d) (Fin d) ℤ) (D : ℕ), 0 < D ∧
      ∀ x : Fin d → ℕ,
        let y := A.mulVec (fun j => (x j : ℤ) - (r.base j : ℤ))
        x ∈ r.eval ↔
          (∀ i : Fin d, i.1 < r.periods.length → 0 ≤ y i ∧ (D : ℤ) ∣ y i) ∧
          (∀ i : Fin d, r.periods.length ≤ i.1 → y i = 0) := by
  obtain ⟨hm_le, M, A, D, hD, hMcol, hAM, hMA⟩ := exists_int_basis_matrix_pair hr
  exact ⟨hm_le, Matrix.of A, D, hD, fun x =>
    mem_eval_iff_of_int_basis_matrix hm_le hD hMcol hAM hMA x⟩

/-! ### Splitting a Proper Linear Set Modulo `D` -/

/-- All tuples `rem : Fin k → ℕ` with `rem i < D` for every `i`. -/
def residueVectors (D : ℕ) : (k : ℕ) → List (Fin k → ℕ)
  | 0 => [Fin.elim0]
  | k + 1 => (List.range D).flatMap fun r => (residueVectors D k).map (Fin.cons r)

private theorem mem_residueVectors_iff (D : ℕ) :
    ∀ {k : ℕ} (rem : Fin k → ℕ), rem ∈ residueVectors D k ↔ ∀ i : Fin k, rem i < D
  | 0, rem => by
    simp only [residueVectors, List.mem_singleton]
    exact ⟨fun _ i => Fin.elim0 i, fun _ => funext fun i => Fin.elim0 i⟩
  | k + 1, rem => by
    simp only [residueVectors, List.mem_flatMap, List.mem_range, List.mem_map,
      mem_residueVectors_iff D]
    constructor
    · rintro ⟨r, hr, f, hf, rfl⟩
      exact Fin.cases hr hf
    · intro h
      refine ⟨rem 0, h 0, fun i => rem i.succ, fun i => h i.succ, ?_⟩
      ext i
      refine Fin.cases rfl (fun _ => rfl) i

private theorem nodup_residueVectors (D : ℕ) : ∀ k : ℕ, (residueVectors D k).Nodup
  | 0 => by simp [residueVectors]
  | k + 1 => by
    rw [residueVectors, List.nodup_flatMap]
    refine ⟨fun r _ => (nodup_residueVectors D k).map ?_, ?_⟩
    · intro f₁ f₂ h
      ext i
      have hi := congrFun h i.succ
      simpa using hi
    · refine List.Pairwise.imp (fun {r₁ r₂} hne => ?_) List.nodup_range
      intro x hx₁ hx₂
      rcases List.mem_map.mp hx₁ with ⟨f₁, _, rfl⟩
      rcases List.mem_map.mp hx₂ with ⟨f₂, _, heq⟩
      have h0 := congrFun heq 0
      simp only [Fin.cons_zero] at h0
      exact hne h0.symm

/-- Multiplication by `D : ℕ` as an `AddMonoidHom` on `Fin d → ℕ`. -/
private def scaleHom (d D : ℕ) : (Fin d → ℕ) →+ (Fin d → ℕ) where
  toFun v := D • v
  map_zero' := smul_zero D
  map_add' x y := smul_add D x y

private theorem scaleHom_injective {d D : ℕ} (hD : 0 < D) : Function.Injective (scaleHom d D) := by
  intro x y hxy
  ext j
  have hj := congrFun hxy j
  simp only [scaleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul] at hj
  exact Nat.eq_of_mul_eq_mul_left hD hj

/-- Split a `LinearRep d` into pairwise-disjoint residue classes modulo `D`, each having period
vectors `D • p`. -/
def LinearRep.splitMod {d : ℕ} (D : ℕ) (r : LinearRep d) : SemilinearRep d :=
  (residueVectors D r.periods.length).map fun rem =>
    { base := r.base + r.periodLin rem, periods := r.periods.map (scaleHom d D) }

theorem LinearRep.eval_splitMod {d : ℕ} {D : ℕ} (hD : 0 < D) (r : LinearRep d) :
    SemilinearRep.eval (r.splitMod D) = r.eval := by
  ext x
  simp only [LinearRep.splitMod, SemilinearRep.mem_eval, List.mem_map, LinearRep.mem_eval]
  constructor
  · rintro ⟨_, ⟨rem, _, rfl⟩, q, rfl⟩
    refine ⟨fun i => rem i + D * q ⟨i.1, by simp⟩, ?_⟩
    rw [add_assoc]
    congr 1
    rw [LinearRep.periodLin_apply]
    simp only [add_smul, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_bij (fun i _ => (⟨i.1, by simpa using i.2⟩ : Fin r.periods.length))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
      (fun j _ => ⟨⟨j.1, by simp⟩, Finset.mem_univ _, by ext; rfl⟩)
      (fun i _ => ?_)
    have hi : i.1 < r.periods.length := by simpa using i.2
    have hqi : q ⟨i.1, by simp [hi]⟩ = q i := congrArg q (Fin.ext rfl)
    change q i • (r.periods.map (scaleHom d D))[i.1]'i.2 =
      (D * q ⟨i.1, by simp [hi]⟩) • r.periods[i.1]'hi
    rw [List.getElem_map, hqi]
    ext j
    simp only [scaleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul]
    ring
  · rintro ⟨c, rfl⟩
    let rem : Fin r.periods.length → ℕ := fun i => c i % D
    let q : Fin (r.periods.map (scaleHom d D)).length → ℕ :=
      fun i => c ⟨i.1, by simpa using i.2⟩ / D
    refine ⟨{ base := r.base + r.periodLin rem, periods := r.periods.map (scaleHom d D) },
      ⟨rem, (mem_residueVectors_iff D rem).mpr fun i => Nat.mod_lt _ hD, rfl⟩, q, ?_⟩
    rw [add_assoc]
    congr 1
    rw [LinearRep.periodLin_apply]
    have hq_sum : ∑ i : Fin (r.periods.map (scaleHom d D)).length,
        q i • (r.periods.map (scaleHom d D))[i] =
        ∑ i : Fin r.periods.length, (D * (c i / D)) • r.periods[i] := by
      refine Finset.sum_bij (fun i _ => (⟨i.1, by simpa using i.2⟩ : Fin r.periods.length))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
        (fun j _ => ⟨⟨j.1, by simp⟩, Finset.mem_univ _, by ext; rfl⟩)
        (fun i _ => ?_)
      have hi : i.1 < r.periods.length := by simpa using i.2
      change q i • (r.periods.map (scaleHom d D))[i.1]'i.2 =
        (D * (c ⟨i.1, hi⟩ / D)) • r.periods[i.1]'hi
      rw [List.getElem_map]
      ext j
      simp only [q, scaleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul, Nat.mod_add_div (c i) D]

theorem LinearRep.splitMod_proper {d : ℕ} {D : ℕ} (hD : 0 < D) {r : LinearRep d}
    (hr : r.IsProper) : ∀ r' ∈ r.splitMod D, r'.IsProper := by
  intro r' hr'
  rcases List.mem_map.mp hr' with ⟨rem, _, rfl⟩
  exact LinearRep.isProper_of_periods_eq (LinearRep.mapAffine_periods 0 (scaleHom d D) r)
    (hr.mapAffine (shift := 0) (scaleHom_injective hD))

theorem LinearRep.splitMod_disjoint {d : ℕ} {D : ℕ} {r : LinearRep d}
    (hr : r.IsProper) : SemilinearRep.IsPairwiseDisjoint (r.splitMod D) := by
  rw [SemilinearRep.isPairwiseDisjoint_iff, LinearRep.splitMod, List.pairwise_map]
  have hmem := mem_residueVectors_iff D (k := r.periods.length)
  refine (nodup_residueVectors D r.periods.length).imp_of_mem ?_
  intro rem₁ rem₂ h₁ h₂ hne
  rw [hmem] at h₁ h₂
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases LinearRep.mem_eval.mp hx₁ with ⟨q₁, hx₁⟩
  rcases LinearRep.mem_eval.mp hx₂ with ⟨q₂, hx₂⟩
  have hsum : ∀ (rem : Fin r.periods.length → ℕ)
      (q : Fin (r.periods.map (scaleHom d D)).length → ℕ),
      r.base + r.periodLin rem + ∑ i, q i • (r.periods.map (scaleHom d D))[i] =
        r.base + r.periodLin (fun i => rem i + D * q ⟨i.1, by simp⟩) := by
    intro rem q
    rw [add_assoc]
    congr 1
    rw [LinearRep.periodLin_apply, LinearRep.periodLin_apply]
    simp only [add_smul, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_bij (fun i _ => (⟨i.1, by simpa using i.2⟩ : Fin r.periods.length))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
      (fun j _ => ⟨⟨j.1, by simp⟩, Finset.mem_univ _, by ext; rfl⟩)
      (fun i _ => ?_)
    have hi : i.1 < r.periods.length := by simpa using i.2
    have hqi : q ⟨i.1, by simp [hi]⟩ = q i := congrArg q (Fin.ext rfl)
    change q i • (r.periods.map (scaleHom d D))[i.1]'i.2 =
      (D * q ⟨i.1, by simp [hi]⟩) • r.periods[i.1]'hi
    rw [List.getElem_map, hqi]
    ext j
    simp only [scaleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsum] at hx₁ hx₂
  have hlin_eq : r.periodLin (fun i => rem₁ i + D * q₁ ⟨i.1, by simp⟩) =
      r.periodLin (fun i => rem₂ i + D * q₂ ⟨i.1, by simp⟩) :=
    add_left_cancel (hx₁.symm.trans hx₂)
  have hcoeff := LinearRep.periodLin_injective hr hlin_eq
  apply hne
  ext i
  have hi := congrFun hcoeff i
  have hmod := congrArg (· % D) hi
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (h₁ i), Nat.mod_eq_of_lt (h₂ i)] at hmod
  exact hmod

private theorem splitMod_dvd_shift {d : ℕ} {D : ℕ} {r r' : LinearRep d}
    (hr' : r' ∈ r.splitMod D) {x : Fin d → ℕ} (hx : x ∈ r'.eval) :
    ∃ v : Fin d → ℕ, x = r'.base + D • v := by
  rcases List.mem_map.mp hr' with ⟨rem, _, rfl⟩
  rcases LinearRep.mem_eval.mp hx with ⟨q, rfl⟩
  refine ⟨∑ i : Fin (r.periods.map (scaleHom d D)).length,
      q i • r.periods[i.1]'(by simpa using i.2), ?_⟩
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : i.1 < r.periods.length := by simpa using i.2
  change q i • (r.periods.map (scaleHom d D))[i.1]'i.2 = D • (q i • r.periods[i.1]'hi)
  rw [List.getElem_map]
  ext j
  simp only [scaleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Difference of Two Proper Linear Sets and Ito's Disjoint Proper Decomposition -/

/-- Difference of two proper linear sets `r₁.eval \ r₂.eval` represented as a pairwise-disjoint
list of proper linear sets. -/
theorem proper_sdiff_proper {d : ℕ} {r₁ r₂ : LinearRep d}
    (hr₁ : r₁.IsProper) (hr₂ : r₂.IsProper) :
    ∃ rs : SemilinearRep d,
      SemilinearRep.eval rs = r₁.eval \ r₂.eval ∧
      (∀ r ∈ rs, r.IsProper) ∧
      SemilinearRep.IsPairwiseDisjoint rs := by
  classical
  obtain ⟨hm_le, A, D, hD, hchar⟩ := exists_int_basis_matrix hr₂
  -- Half-spaces encoding `(∀ i < m, 0 ≤ y i) ∧ (∀ i ≥ m, y i = 0)` where `y = A *ᵥ (x - r₂.base)`.
  let cOf : Fin d → ℤ := fun i => -(∑ j : Fin d, A i j * (r₂.base j : ℤ))
  let aOf : Fin d → (Fin d → ℤ) := fun i j => A i j
  have hlin_val : ∀ (i : Fin d) (x : Fin d → ℕ),
      cOf i + ∑ j : Fin d, aOf i j * (x j : ℤ) =
        (A.mulVec (fun j => (x j : ℤ) - (r₂.base j : ℤ))) i := by
    intro i x
    simp only [cOf, aOf, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    ring
  let hs : List (ℤ × (Fin d → ℤ)) :=
    (List.finRange d).flatMap fun i =>
      if i.1 < r₂.periods.length then [(cOf i, aOf i)]
      else [(cOf i, aOf i), (-cOf i, -aOf i)]
  have hhs_iff : ∀ x : Fin d → ℕ,
      (∀ h ∈ hs, 0 ≤ h.1 + ∑ j : Fin d, h.2 j * (x j : ℤ)) ↔
        (∀ i : Fin d, i.1 < r₂.periods.length →
          0 ≤ (A.mulVec (fun j => (x j : ℤ) - (r₂.base j : ℤ))) i) ∧
        (∀ i : Fin d, r₂.periods.length ≤ i.1 →
          (A.mulVec (fun j => (x j : ℤ) - (r₂.base j : ℤ))) i = 0) := by
    intro x
    simp only [hs, List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · intro hall
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have h1 := hall (cOf i, aOf i) ⟨i, by simp [hi]⟩
        simpa [hlin_val i x] using h1
      · have hnot : ¬ i.1 < r₂.periods.length := not_lt.mpr hi
        have h1 := hall (cOf i, aOf i) ⟨i, by simp [hnot]⟩
        have h2 := hall (-cOf i, -aOf i) ⟨i, by simp [hnot]⟩
        rw [hlin_val i x] at h1
        have h2' : 0 ≤ -(A.mulVec (fun j => (x j : ℤ) - (r₂.base j : ℤ))) i := by
          have := hlin_val i x
          simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at h2
          linarith
        linarith
    · rintro ⟨hlow, hhigh⟩ h ⟨i, hi_mem⟩
      by_cases hi : i.1 < r₂.periods.length
      · simp only [hi, ↓reduceIte, List.mem_singleton] at hi_mem
        subst hi_mem
        rw [hlin_val i x]
        exact hlow i hi
      · simp only [hi, ↓reduceIte, List.mem_cons] at hi_mem
        have h0 := hhigh i (not_lt.mp hi)
        rcases hi_mem with rfl | hi_mem
        · rw [hlin_val i x, h0]
        · simp only [List.not_mem_nil, or_false] at hi_mem
          subst hi_mem
          have := hlin_val i x
          simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
          linarith
  -- Process each piece `r'` of `r₁.splitMod D`.
  let pieceProc : LinearRep d → SemilinearRep d := fun r' =>
    if ∀ i : Fin d, i.1 < r₂.periods.length →
        (D : ℤ) ∣ (A.mulVec (fun j => (r'.base j : ℤ) - (r₂.base j : ℤ))) i
    then SemilinearRep.filterNotAllHalfspaces [r'] hs
    else [r']
  let rs : SemilinearRep d := (r₁.splitMod D).flatMap pieceProc
  have hpiece_eval : ∀ r' ∈ r₁.splitMod D,
      SemilinearRep.eval (pieceProc r') = r'.eval \ r₂.eval := by
    intro r' hr'
    have hdvd_const : ∀ x ∈ r'.eval, ∀ i : Fin d,
        (D : ℤ) ∣ (A.mulVec (fun j => (x j : ℤ) - (r₂.base j : ℤ))) i ↔
        (D : ℤ) ∣ (A.mulVec (fun j => (r'.base j : ℤ) - (r₂.base j : ℤ))) i := by
      intro x hx i
      obtain ⟨v, rfl⟩ := splitMod_dvd_shift hr' hx
      have hvec : (fun j => ((r'.base + D • v) j : ℤ) - (r₂.base j : ℤ)) =
          (fun j => (r'.base j : ℤ) - (r₂.base j : ℤ)) + (D : ℤ) • (fun j => (v j : ℤ)) := by
        ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul]
        ring
      rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact dvd_add_left (dvd_mul_right _ _)
    simp only [pieceProc]
    split_ifs with hall_dvd
    · rw [SemilinearRep.eval_filterNotAllHalfspaces, SemilinearRep.eval_cons,
        SemilinearRep.eval_nil, Set.union_empty]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · rintro ⟨hx, h, hh, hnot⟩
        refine ⟨hx, fun hxr₂ => ?_⟩
        obtain ⟨hlow, hhigh⟩ := (hchar x).mp hxr₂
        have hall := (hhs_iff x).mpr ⟨fun i hi => (hlow i hi).1, hhigh⟩
        exact hnot (hall h hh)
      · rintro ⟨hx, hnotr₂⟩
        refine ⟨hx, ?_⟩
        by_contra hno
        push Not at hno
        obtain ⟨hlow, hhigh⟩ := (hhs_iff x).mp hno
        exact hnotr₂ ((hchar x).mpr ⟨fun i hi => ⟨hlow i hi,
          (hdvd_const x hx i).mpr (hall_dvd i hi)⟩, hhigh⟩)
    · rw [SemilinearRep.eval_cons, SemilinearRep.eval_nil, Set.union_empty]
      ext x
      simp only [Set.mem_sdiff]
      refine ⟨fun hx => ⟨hx, fun hxr₂ => ?_⟩, And.left⟩
      obtain ⟨hlow, _⟩ := (hchar x).mp hxr₂
      apply hall_dvd
      intro i hi
      exact (hdvd_const x hx i).mp (hlow i hi).2
  refine ⟨rs, ?_, ?_, ?_⟩
  · rw [SemilinearRep.eval_flatMap]
    ext x
    simp only [Set.mem_iUnion, Set.mem_sdiff]
    constructor
    · rintro ⟨r', hr', hx⟩
      rw [hpiece_eval r' hr'] at hx
      exact ⟨(r₁.eval_splitMod hD) ▸ SemilinearRep.mem_eval.mpr ⟨r', hr', hx.1⟩, hx.2⟩
    · rintro ⟨hx₁, hx₂⟩
      rw [← r₁.eval_splitMod hD, SemilinearRep.mem_eval] at hx₁
      rcases hx₁ with ⟨r', hr', hxr'⟩
      exact ⟨r', hr', (hpiece_eval r' hr').symm ▸ ⟨hxr', hx₂⟩⟩
  · intro r hr
    rcases List.mem_flatMap.mp hr with ⟨r', hr', hmem⟩
    have hr'_prop : r'.IsProper := r₁.splitMod_proper hD hr₁ r' hr'
    simp only [pieceProc] at hmem
    split_ifs at hmem
    · exact SemilinearRep.filterNotAllHalfspaces_proper
        (fun u hu => by simp only [List.mem_singleton] at hu; exact hu ▸ hr'_prop) hs r hmem
    · simp only [List.mem_singleton] at hmem; exact hmem ▸ hr'_prop
  · refine isPairwiseDisjoint_flatMap (dom := fun r' => r'.eval) ?_ ?_
      (SemilinearRep.isPairwiseDisjoint_iff.mp (r₁.splitMod_disjoint hr₁))
    · intro r' hr' x hx
      rw [hpiece_eval r' hr'] at hx
      exact hx.1
    · intro r' hr'
      have hr'_prop : r'.IsProper := r₁.splitMod_proper hD hr₁ r' hr'
      simp only [pieceProc]
      split_ifs
      · exact SemilinearRep.filterNotAllHalfspaces_disjoint
          (fun u hu => by simp only [List.mem_singleton] at hu; exact hu ▸ hr'_prop)
          (SemilinearRep.isPairwiseDisjoint_singleton r') hs
      · exact SemilinearRep.isPairwiseDisjoint_singleton r'

private theorem proper_sdiff_list {d : ℕ} (r : LinearRep d) (hr : r.IsProper)
    (us : SemilinearRep d) (hus : ∀ u ∈ us, u.IsProper) :
    ∃ rs : SemilinearRep d,
      SemilinearRep.eval rs = r.eval \ SemilinearRep.eval us ∧
      (∀ s ∈ rs, s.IsProper) ∧
      SemilinearRep.IsPairwiseDisjoint rs := by
  induction us with
  | nil =>
    exact ⟨[r], by simp [SemilinearRep.eval_cons, SemilinearRep.eval_nil],
      fun s hs => by simp only [List.mem_singleton] at hs; exact hs ▸ hr,
      SemilinearRep.isPairwiseDisjoint_singleton r⟩
  | cons u us ih =>
    obtain ⟨rs₁, heval₁, hprop₁, hdisj₁⟩ :=
      ih fun v hv => hus v (List.mem_cons_of_mem _ hv)
    have hu_prop : u.IsProper := hus u List.mem_cons_self
    have hstep : ∀ s ∈ rs₁, ∃ pieces : SemilinearRep d,
        SemilinearRep.eval pieces = s.eval \ u.eval ∧
        (∀ p ∈ pieces, p.IsProper) ∧
        SemilinearRep.IsPairwiseDisjoint pieces :=
      fun s hs => proper_sdiff_proper (hprop₁ s hs) hu_prop
    classical
    choose f hf using fun s : { s // s ∈ rs₁ } => hstep s.1 s.2
    let rs₂ : SemilinearRep d := (rs₁.attach).flatMap f
    refine ⟨rs₂, ?_, ?_, ?_⟩
    · rw [SemilinearRep.eval_flatMap, SemilinearRep.eval_cons]
      ext x
      simp only [Set.mem_iUnion, List.mem_attach, Set.mem_sdiff, Set.mem_union, not_or]
      constructor
      · rintro ⟨⟨s, hs⟩, _, hx⟩
        rw [(hf ⟨s, hs⟩).1] at hx
        have hxs : x ∈ SemilinearRep.eval rs₁ := SemilinearRep.mem_eval.mpr ⟨s, hs, hx.1⟩
        rw [heval₁] at hxs
        exact ⟨hxs.1, hx.2, hxs.2⟩
      · rintro ⟨hxr, hxu, hxus⟩
        have hxs : x ∈ SemilinearRep.eval rs₁ := heval₁.symm ▸ ⟨hxr, hxus⟩
        rcases SemilinearRep.mem_eval.mp hxs with ⟨s, hs, hx⟩
        exact ⟨⟨s, hs⟩, trivial, (hf ⟨s, hs⟩).1.symm ▸ ⟨hx, hxu⟩⟩
    · intro p hp
      rcases List.mem_flatMap.mp hp with ⟨s, _, hp'⟩
      exact (hf s).2.1 p hp'
    · have hattach_pw : (rs₁.attach).Pairwise (fun a b => Disjoint a.1.eval b.1.eval) := by
        have h1 : (rs₁.attach.map Subtype.val).Pairwise (fun a b => Disjoint a.eval b.eval) := by
          rw [List.attach_map_subtype_val]
          exact SemilinearRep.isPairwiseDisjoint_iff.mp hdisj₁
        exact (List.pairwise_map (R := fun a b : LinearRep d => Disjoint a.eval b.eval)).mp h1
      refine isPairwiseDisjoint_flatMap (dom := fun s : { s // s ∈ rs₁ } => s.1.eval) ?_ ?_
        hattach_pw
      · intro s _ x hx
        rw [(hf s).1] at hx; exact hx.1
      · intro s _; exact (hf s).2.2

/-- **Ito's Theorem (1969)** (cited in Section 3, `main.tex:529-540`): every semilinear set
`S ⊆ (Fin d → ℕ)` admits a finite representation `rs : SemilinearRep d` whose linear components
are all proper (linearly independent period vectors) and pairwise disjoint. -/
theorem isSemilinearSet_exists_disjoint_proper {d : ℕ} {S : Set (Fin d → ℕ)}
    (hS : IsSemilinearSet S) :
    ∃ rs : SemilinearRep d,
      SemilinearRep.eval rs = S ∧
      (∀ r ∈ rs, r.IsProper) ∧
      SemilinearRep.IsPairwiseDisjoint rs := by
  classical
  have hprop : IsProperSemilinearSet S := hS.isProperSemilinearSet
  rcases isProperSemilinearSet_iff.mp hprop with ⟨T, hT, rfl⟩
  -- Convert each `t ∈ T` (`IsProperLinearSet t`) into a proper `LinearRep d`.
  have hlin : ∀ t ∈ T, ∃ r : LinearRep d, r.eval = t ∧ r.IsProper := by
    intro t ht
    rcases isProperLinearSet_iff.mp (hT t ht) with ⟨a, p, hp_indep, rfl⟩
    refine ⟨⟨a, p.toList⟩, ?_, ?_⟩
    · rw [LinearRep.eval_eq_vadd_closure, Finset.toList_toFinset]
    · rw [LinearRep.isProper_iff]
      have hnodup : p.toList.Nodup := Finset.nodup_toList p
      have hinj : Function.Injective (fun i : Fin p.toList.length => p.toList[i]) := by
        intro i₁ i₂ h
        have := (List.nodup_iff_injective_getElem.mp hnodup) h
        exact Fin.ext (congrArg Fin.val this)
      have hrange : Set.range (fun i : Fin p.toList.length => p.toList[i]) =
          (p : Set (Fin d → ℕ)) := by
        ext x
        simp only [Set.mem_range, Finset.mem_coe]
        exact ⟨fun ⟨i, hx⟩ => Finset.mem_toList.mp (List.mem_iff_getElem.mpr ⟨i.1, i.2, hx⟩),
          fun hx => by
            rcases List.mem_iff_getElem.mp (Finset.mem_toList.mpr hx) with ⟨i, hi, hix⟩
            exact ⟨⟨i, hi⟩, hix⟩⟩
      exact (linearIndepOn_id_range_iff hinj).mp (hrange ▸ hp_indep)
  choose f hf using hlin
  let raw : SemilinearRep d :=
    T.toList.pmap (fun t ht => f t ht) (fun t ht => Finset.mem_toList.mp ht)
  have hraw_eval : SemilinearRep.eval raw = ⋃₀ (T : Set (Set (Fin d → ℕ))) := by
    ext v
    simp only [raw, SemilinearRep.mem_eval, List.mem_pmap, Set.mem_sUnion, Finset.mem_coe]
    constructor
    · rintro ⟨r, ⟨t, ht, rfl⟩, hv⟩
      have ht' := Finset.mem_toList.mp ht
      exact ⟨t, ht', (hf t ht').1 ▸ hv⟩
    · rintro ⟨t, ht, hv⟩
      exact ⟨f t ht, ⟨t, Finset.mem_toList.mpr ht, rfl⟩, (hf t ht).1.symm ▸ hv⟩
  have hraw_prop : ∀ r ∈ raw, r.IsProper := by
    intro r hr
    rcases List.mem_pmap.mp hr with ⟨t, ht, rfl⟩
    exact (hf t (Finset.mem_toList.mp ht)).2
  rw [← hraw_eval]
  -- Disjointify `raw` by induction.
  suffices ∀ (L : SemilinearRep d), (∀ r ∈ L, r.IsProper) →
      ∃ rs : SemilinearRep d,
        SemilinearRep.eval rs = SemilinearRep.eval L ∧
        (∀ r ∈ rs, r.IsProper) ∧
        SemilinearRep.IsPairwiseDisjoint rs from this raw hraw_prop
  intro L
  induction L with
  | nil =>
    intro _
    exact ⟨[], rfl, by simp, SemilinearRep.isPairwiseDisjoint_nil⟩
  | cons r rs ih =>
    intro hL_prop
    obtain ⟨rs', heval', hprop', hdisj'⟩ :=
      ih fun u hu => hL_prop u (List.mem_cons_of_mem _ hu)
    obtain ⟨diff, hdiff_eval, hdiff_prop, hdiff_disj⟩ :=
      proper_sdiff_list r (hL_prop r List.mem_cons_self) rs' hprop'
    refine ⟨diff ++ rs', ?_, ?_, ?_⟩
    · rw [SemilinearRep.eval_append, hdiff_eval, heval', SemilinearRep.eval_cons]
      exact Set.sdiff_union_self
    · intro u hu
      rcases List.mem_append.mp hu with h1 | h2
      · exact hdiff_prop u h1
      · exact hprop' u h2
    · rw [SemilinearRep.isPairwiseDisjoint_iff, List.pairwise_append]
      refine ⟨SemilinearRep.isPairwiseDisjoint_iff.mp hdiff_disj,
        SemilinearRep.isPairwiseDisjoint_iff.mp hdisj', fun u₁ hu₁ u₂ hu₂ => ?_⟩
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hm₁ : x ∈ SemilinearRep.eval diff := SemilinearRep.mem_eval.mpr ⟨u₁, hu₁, hx₁⟩
      rw [hdiff_eval] at hm₁
      exact hm₁.2 (SemilinearRep.mem_eval.mpr ⟨u₂, hu₂, hx₂⟩)

/-! ### Recursive Languages and Non-Closure Under Homomorphism -/

/-- A language `L` over a `Primcodable` alphabet is recursive if membership in `L` is a computable
predicate (`ComputablePred`). -/
def IsRecursive {α : Type*} [Primcodable α] (L : Language α) : Prop :=
  ComputablePred (fun w : List α => w ∈ L)

theorem isRecursive_iff {α : Type*} [Primcodable α] {L : Language α} :
    IsRecursive L ↔ ComputablePred (fun w : List α => w ∈ L) := Iff.rfl

/-- Helper: counting occurrences of `a` in a list is primitive recursive. -/
private theorem primrec_list_count_bool (a : Bool) :
    Primrec (fun w : List Bool => w.count a) := by
  have heq : (fun w : List Bool => w.count a) =
      fun w => w.foldl (fun acc b => if b = a then acc + 1 else acc) 0 := by
    funext w
    suffices ∀ init : ℕ,
        w.foldl (fun acc b => if b = a then acc + 1 else acc) init = init + w.count a by
      simpa using (this 0).symm
    induction w with
    | nil => intro init; simp
    | cons b w ih =>
      intro init
      rw [List.foldl_cons, ih, List.count_cons]
      by_cases hba : b = a
      · subst hba; simp; omega
      · have hne : (b == a) = false := beq_false_of_ne hba
        simp [hba, hne]
  rw [heq]
  have hcond : PrimrecPred (fun p : List Bool × ℕ × Bool => p.2.2 = a) :=
    PrimrecRel.comp Primrec.eq (Primrec.snd.comp Primrec.snd) (Primrec.const a)
  have hstep : Primrec₂ (fun (_ : List Bool) (p : ℕ × Bool) =>
      if p.2 = a then p.1 + 1 else p.1) :=
    Primrec.ite hcond
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)
  simpa using Primrec.list_foldl (Primrec.id : Primrec (id : List Bool → List Bool))
    (Primrec.const 0) hstep

/-- There exists a recursive language `L : Language Bool` and a homomorphism
`h : Language.Hom Bool Bool` such that `L.image h` is not recursive
(used in Corollary `main.tex:495`). -/
theorem exists_recursive_hom_not_recursive :
    ∃ (L : Language Bool) (h : Language.Hom Bool Bool),
      IsRecursive L ∧ ¬ IsRecursive (L.image h) := by
  let L : Language Bool :=
    { w | 0 < w.count true ∧
          w = List.replicate (w.count false) false ++ List.replicate (w.count true) true ∧
          (Nat.Partrec.Code.evaln (w.count true - 1)
            (Denumerable.ofNat Nat.Partrec.Code (w.count false)) 0).isSome = true }
  let h : Language.Hom Bool Bool := Language.Hom.lift fun
    | false => [false]
    | true => []
  have hL_rec : IsRecursive L := by
    rw [IsRecursive]
    have hcF : Primrec (fun w : List Bool => w.count false) := primrec_list_count_bool false
    have hcT : Primrec (fun w : List Bool => w.count true) := primrec_list_count_bool true
    have hp1 : PrimrecPred (fun w : List Bool => 0 < w.count true) :=
      PrimrecRel.comp Primrec.nat_lt (Primrec.const 0) hcT
    have hrepF : Primrec (fun w : List Bool => List.replicate (w.count false) false) :=
      Primrec.list_replicate.comp hcF (Primrec.const false)
    have hrepT : Primrec (fun w : List Bool => List.replicate (w.count true) true) :=
      Primrec.list_replicate.comp hcT (Primrec.const true)
    have hp2 : PrimrecPred (fun w : List Bool =>
        w = List.replicate (w.count false) false ++ List.replicate (w.count true) true) :=
      PrimrecRel.comp Primrec.eq Primrec.id (Primrec.list_append.comp hrepF hrepT)
    have hofNat : Primrec (fun w : List Bool =>
        Denumerable.ofNat Nat.Partrec.Code (w.count false)) :=
      Primrec.encode_iff.mp (by simpa [Denumerable.encode_ofNat] using hcF)
    have hk : Primrec (fun w : List Bool => w.count true - 1) :=
      Primrec.nat_sub.comp hcT (Primrec.const 1)
    have hp3 : PrimrecPred (fun w : List Bool =>
        (Nat.Partrec.Code.evaln (w.count true - 1)
          (Denumerable.ofNat Nat.Partrec.Code (w.count false)) 0).isSome = true) := by
      have hbool : Primrec (fun w : List Bool =>
          (Nat.Partrec.Code.evaln (w.count true - 1)
            (Denumerable.ofNat Nat.Partrec.Code (w.count false)) 0).isSome) :=
        Nat.Partrec.Code.primrec₂_evaln_isSome.comp (hofNat.pair hk) (Primrec.const 0)
      exact PrimrecRel.comp Primrec.eq hbool (Primrec.const true)
    exact (hp1.and (hp2.and hp3)).computablePred
  have hL_not_rec : ¬ IsRecursive (L.image h) := by
    intro himg
    have hhalt : ComputablePred (fun c : Nat.Partrec.Code => (c.eval 0).Dom) := by
      have hrep_c : Computable (fun c : Nat.Partrec.Code =>
          List.replicate (Encodable.encode c) false) :=
        (Primrec.list_replicate.comp Primrec.encode (Primrec.const false)).to_comp
      have hcomp : ComputablePred (fun c : Nat.Partrec.Code =>
          List.replicate (Encodable.encode c) false ∈ L.image h) := by
        rcases himg with ⟨dec, hdec⟩
        exact ⟨fun c => dec (List.replicate (Encodable.encode c) false), hdec.comp hrep_c⟩
      have heq : (fun c : Nat.Partrec.Code => (c.eval 0).Dom) =
          (fun c : Nat.Partrec.Code => List.replicate (Encodable.encode c) false ∈ L.image h) := by
        funext c
        apply propext
        have hhom_rep : ∀ (n m : ℕ),
            h (List.replicate n false ++ List.replicate m true) = List.replicate n false := by
          intro n m
          rw [Language.Hom.map_append]
          have h1 : h (List.replicate n false) = List.replicate n false := by
            induction n with
            | zero => simp
            | succ n ihn =>
              rw [List.replicate_succ, Language.Hom.map_cons, ihn]
              simp [h, Language.Hom.lift_eq_flatMap]
          have h2 : h (List.replicate m true) = [] := by
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [List.replicate_succ, Language.Hom.map_cons, ihm]
              simp [h, Language.Hom.lift_eq_flatMap]
          rw [h1, h2, List.append_nil]
        constructor
        · intro hdom
          obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
          obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
          refine ⟨List.replicate (Encodable.encode c) false ++ List.replicate (k + 1) true, ?_,
            hhom_rep _ _⟩
          have hcntF : (List.replicate (Encodable.encode c) false ++
              List.replicate (k + 1) true).count false = Encodable.encode c := by
            simp [List.count_replicate]
          have hcntT : (List.replicate (Encodable.encode c) false ++
              List.replicate (k + 1) true).count true = k + 1 := by
            simp [List.count_replicate]
          refine ⟨by omega, by rw [hcntF, hcntT], ?_⟩
          rw [hcntF, hcntT, Nat.add_sub_cancel, Denumerable.ofNat_encode]
          exact Option.isSome_iff_exists.mpr ⟨y, hk⟩
        · rintro ⟨w, ⟨hT, hw_eq, heval⟩, hhw⟩
          rw [hw_eq, hhom_rep] at hhw
          have hlen := congrArg List.length hhw
          simp only [List.length_replicate] at hlen
          rw [hlen, Denumerable.ofNat_encode] at heval
          obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp heval
          exact Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_complete.mpr ⟨_, hy⟩⟩
      rwa [heq]
    exact ComputablePred.halting_problem 0 hhalt
  exact ⟨L, h, hL_rec, hL_not_rec⟩

end Papers.arxiv_2212_01301
