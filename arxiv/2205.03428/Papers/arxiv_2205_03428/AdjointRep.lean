module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alessandro Podo and Filippo Revello, "Integer solutions to the anomaly equations for a class of
chiral gauge theories", arXiv:2205.03428 (v1), https://arxiv.org/abs/2205.03428. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_03428.AnomalySystem
public import TauCeti.Algebra.Lie.GeneralLinear.Killing
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card

/-!
# Adjoint Unitary Representation `adj(N)` of `𝔰𝔲(N)`

Constructs the adjoint unitary representation `adj(N)` of `𝔰𝔲(N)` on the `(N² - 1)`-dimensional
traceless subspace of `M_N(ℂ)` via an explicit orthonormal basis of off-diagonal elementary
matrices `E_{ij}` (`i ≠ j`) and normalized diagonal Cartan matrices `H_k` (`1 ≤ k < N`), and
proves `dim(adj(N)) = N² - 1` and normalized Dynkin index `T(adj(N)) = 2N` (`6` for `SU(3)` and
`10` for `SU(5)`), as used in Table 3 and Appendix A of
`arXiv:2205.03428v1`.

## Main declarations

- `Papers.arxiv_2205_03428.AdjointIdx`: index type `{p : Fin N × Fin N // 0 < p.1.1 + p.1.2}` of
  cardinality `N² - 1`.
- `Papers.arxiv_2205_03428.suAdjointRep`: adjoint unitary representation `adj(N)` of `𝔰𝔲(N)`.
- `Papers.arxiv_2205_03428.repDim_suAdjointRep`: `repDim (suAdjointRep N) = N ^ 2 - 1`.
- `Papers.arxiv_2205_03428.hasDynkinIndex_suAdjointRep`:
  `HasDynkinIndex (suAdjointRep N) (suFundTraceForm N) (2 * N)` for `[NeZero N]`.

## Source correspondence

- `integers.tex`, Section 2 (`\label{eq:dimT}`, line 115),
  Table 3 (`\label{tab:nf3}`, lines 663–680), and Appendix A (`\label{app:A}`, lines 769–808).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_03428

open Matrix LieAlgebra.Unitary
open scoped Matrix BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Index type `{p : Fin N × Fin N // 0 < (p.1 : ℕ) + (p.2 : ℕ)}` of cardinality `N² - 1` for the
adjoint representation `adj(N)` of `𝔰𝔲(N)`. -/
abbrev AdjointIdx (N : ℕ) : Type := {p : Fin N × Fin N // 0 < (p.1 : ℕ) + (p.2 : ℕ)}

private noncomputable def adjointBasisMat (N : ℕ) (a : AdjointIdx N) :
    Matrix (Fin N) (Fin N) ℂ :=
  if a.1.1 ≠ a.1.2 then
    Matrix.single a.1.1 a.1.2 (1 : ℂ)
  else
    let k : ℕ := a.1.1.1
    let c : ℂ := ((1 / Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) : ℝ) : ℂ)
    Matrix.of fun i j ↦
      if i = j then
        if (i : ℕ) < k then c else if (i : ℕ) = k then -(k : ℂ) * c else 0
      else 0

private lemma card_filter_lt (N k : ℕ) (hk : k ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < k).card = k := by
  conv_rhs => rw [← Fintype.card_fin k]
  refine Finset.card_bij
    (fun (i : Fin N) (hi : i ∈ Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < k) ↦
      (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)

private lemma trace_adjointBasisMat (N : ℕ) (a : AdjointIdx N) :
    Matrix.trace (adjointBasisMat N a) = 0 := by
  simp only [adjointBasisMat]
  split_ifs with h
  · exact Matrix.trace_single_eq_of_ne _ _ _ h
  · rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.of_apply, ↓reduceIte]
    have hcard_lt : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < a.1.1.1).card = a.1.1.1 :=
      card_filter_lt N a.1.1.1 a.1.1.2.le
    have hlt_sum : (∑ i : Fin N, if (i : ℕ) < a.1.1.1 then
        ((1 / Real.sqrt ((a.1.1.1 : ℝ) * ((a.1.1.1 : ℝ) + 1)) : ℝ) : ℂ) else 0) =
        (a.1.1.1 : ℂ) * ((1 / Real.sqrt ((a.1.1.1 : ℝ) * ((a.1.1.1 : ℝ) + 1)) : ℝ) : ℂ) := by
      rw [← Finset.sum_filter, Finset.sum_const, hcard_lt, nsmul_eq_mul]
    have heq_sum : (∑ i : Fin N, if (i : ℕ) = a.1.1.1 then
        -(a.1.1.1 : ℂ) * ((1 / Real.sqrt ((a.1.1.1 : ℝ) * ((a.1.1.1 : ℝ) + 1)) : ℝ) : ℂ)
        else 0) =
        -(a.1.1.1 : ℂ) * ((1 / Real.sqrt ((a.1.1.1 : ℝ) * ((a.1.1.1 : ℝ) + 1)) : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single a.1.1
        (fun i _ hi ↦ by
          simp only [ite_eq_right_iff]
          intro h
          exact absurd h (Fin.val_ne_of_ne hi))
        (fun ha ↦ absurd (Finset.mem_univ _) ha)]
      simp
    have hcomb : (∑ i : Fin N, if (i : ℕ) < a.1.1.1 then
        ((1 / Real.sqrt ((a.1.1.1 : ℝ) * ((a.1.1.1 : ℝ) + 1)) : ℝ) : ℂ)
        else if (i : ℕ) = a.1.1.1 then
          -(a.1.1.1 : ℂ) * ((1 / Real.sqrt ((a.1.1.1 : ℝ) * ((a.1.1.1 : ℝ) + 1)) : ℝ) : ℂ)
        else 0) =
        (∑ i : Fin N, if (i : ℕ) < a.1.1.1 then
          ((1 / Real.sqrt ((a.1.1.1 : ℝ) * ((a.1.1.1 : ℝ) + 1)) : ℝ) : ℂ) else 0) +
        (∑ i : Fin N, if (i : ℕ) = a.1.1.1 then
          -(a.1.1.1 : ℂ) * ((1 / Real.sqrt ((a.1.1.1 : ℝ) * ((a.1.1.1 : ℝ) + 1)) : ℝ) : ℂ)
          else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h1 h2
      · omega
      · simp
      · simp
      · simp
    rw [hcomb, hlt_sum, heq_sum]
    ring

private lemma adjointBasisMat_orthonormal (N : ℕ) (a b : AdjointIdx N) :
    Matrix.trace ((adjointBasisMat N a)ᴴ * adjointBasisMat N b) = if a = b then 1 else 0 := by
  classical
  rcases eq_or_ne a b with rfl | hab
  · simp only [adjointBasisMat, ↓reduceIte]
    split_ifs with h
    · rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.single_apply]
      rw [Finset.sum_eq_single a.1.2]
      · rw [Finset.sum_eq_single a.1.1]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · intro y _ hy
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        split_ifs with h1
        · exact absurd h1.2.symm hy
        · simp
      · intro ha; exact absurd (Finset.mem_univ _) ha
    · have ha_eq : a.1.1 = a.1.2 := not_ne_iff.mp h
      have hk_pos : 0 < a.1.1.1 := by
        have hpos := a.2
        rw [ha_eq] at hpos
        omega
      set k : ℕ := a.1.1.1
      set c : ℂ := ((1 / Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) : ℝ) : ℂ)
      have hc2 : c * c = (1 / ((k : ℂ) * ((k : ℂ) + 1))) := by
        simp only [c, ← Complex.ofReal_mul]
        have hpos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by positivity
        rw [one_div_mul_one_div, Real.mul_self_sqrt hpos.le]
        push_cast
        ring
      have hc_star : star c = c := by simp [c]
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      have hdiag : ∀ i : Fin N, (∑ x : Fin N,
          star (if x = i then if (x : ℕ) < k then c else if (x : ℕ) = k then -(k : ℂ) * c else 0
            else 0) *
          (if x = i then if (x : ℕ) < k then c else if (x : ℕ) = k then -(k : ℂ) * c else 0
            else 0)) =
          if (i : ℕ) < k then c * c else if (i : ℕ) = k then (k : ℂ) ^ 2 * (c * c) else 0 := by
        intro i
        rw [Finset.sum_eq_single i (fun x _ hx ↦ by simp [hx])
          (fun hi ↦ absurd (Finset.mem_univ _) hi)]
        simp only [↓reduceIte]
        split_ifs
        · rw [hc_star]
        · simp only [star_mul, star_neg, star_natCast, hc_star]
          ring
        · simp
      simp_rw [hdiag]
      have hcard_lt : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < k).card = k :=
        card_filter_lt N k a.1.1.2.le
      have hsplit : (∑ i : Fin N, if (i : ℕ) < k then c * c else
          if (i : ℕ) = k then (k : ℂ) ^ 2 * (c * c) else 0) =
          (∑ i : Fin N, if (i : ℕ) < k then c * c else 0) +
          (∑ i : Fin N, if (i : ℕ) = k then (k : ℂ) ^ 2 * (c * c) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with h1 h2
        · omega
        · simp
        · simp
        · simp
      rw [hsplit, ← Finset.sum_filter, Finset.sum_const, hcard_lt, nsmul_eq_mul,
        Finset.sum_eq_single a.1.1
          (fun i _ hi ↦ by
            simp only [ite_eq_right_iff]
            intro h
            exact absurd h (Fin.val_ne_of_ne hi))
          (fun ha ↦ absurd (Finset.mem_univ _) ha)]
      have hkk : (a.1.1 : ℕ) = k := rfl
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hkk h]
      change (k : ℂ) * (c * c) + (k : ℂ) ^ 2 * (c * c) = 1
      rw [← add_mul, hc2]
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
      have hk1_ne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      field_simp
      ring
  · simp only [adjointBasisMat, hab, ↓reduceIte]
    by_cases ha_eq : a.1.1 = a.1.2 <;> by_cases hb_eq : b.1.1 = b.1.2
    · simp only [ha_eq, hb_eq, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [← ha_eq, ← hb_eq]
      have hne_k : a.1.1.1 ≠ b.1.1.1 := by
        intro heq
        apply hab
        ext
        · exact heq
        · rw [Fin.ext_iff] at ha_eq hb_eq; omega
      rcases lt_or_gt_of_ne hne_k with hlt | hgt
      · set ka := a.1.1.1
        set kb := b.1.1.1
        set ca : ℂ := ((1 / Real.sqrt ((ka : ℝ) * ((ka : ℝ) + 1)) : ℝ) : ℂ)
        set cb : ℂ := ((1 / Real.sqrt ((kb : ℝ) * ((kb : ℝ) + 1)) : ℝ) : ℂ)
        rw [Matrix.trace]
        have hdiag : ∀ i : Fin N, (Matrix.of (fun i j : Fin N ↦
            if i = j then if (i : ℕ) < ka then ca else if (i : ℕ) = ka then -(ka : ℂ) * ca else 0
            else 0)ᴴ *
            Matrix.of (fun i j : Fin N ↦
            if i = j then if (i : ℕ) < kb then cb else if (i : ℕ) = kb then -(kb : ℂ) * cb else 0
            else 0)) i i =
            if (i : ℕ) < ka then ca * cb else if (i : ℕ) = ka then -(ka : ℂ) * ca * cb else 0 := by
          intro i
          rw [Matrix.mul_apply, Finset.sum_eq_single i
            (fun x _ hx ↦ by simp [hx])
            (fun hi ↦ absurd (Finset.mem_univ _) hi)]
          change (star (if i = i then if (i : ℕ) < ka then ca else
            if (i : ℕ) = ka then -(ka : ℂ) * ca else 0 else 0)) *
            (if i = i then if (i : ℕ) < kb then cb else
              if (i : ℕ) = kb then -(kb : ℂ) * cb else 0 else 0) = _
          have hca_star : star ca = ca := by simp [ca]
          simp only [↓reduceIte]
          by_cases hik_lt : (i : ℕ) < ka
          · have hik_kb : (i : ℕ) < kb := lt_trans hik_lt hlt
            simp only [hik_lt, hik_kb, ↓reduceIte, hca_star]
          · by_cases hik_eq : (i : ℕ) = ka
            · have hik_kb : (i : ℕ) < kb := hik_eq ▸ hlt
              simp only [hik_lt, hik_kb, ↓reduceIte]
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hik_eq h,
                ite_eq_left_iff.mpr fun h ↦ absurd hik_eq h]
              simp only [star_mul, star_neg, star_natCast, hca_star]
              ring
            · simp only [hik_lt, hik_eq, ↓reduceIte, star_zero, zero_mul]
        have hsum_diag : (∑ i : Fin N, (Matrix.of (fun i j : Fin N ↦
            if i = j then if (i : ℕ) < ka then ca else if (i : ℕ) = ka then -(ka : ℂ) * ca else 0
            else 0)ᴴ *
            Matrix.of (fun i j : Fin N ↦
            if i = j then if (i : ℕ) < kb then cb else if (i : ℕ) = kb then -(kb : ℂ) * cb else 0
            else 0)).diag i) =
            ∑ i : Fin N, if (i : ℕ) < ka then ca * cb else
              if (i : ℕ) = ka then -(ka : ℂ) * ca * cb else 0 :=
          Finset.sum_congr rfl fun i _ ↦ hdiag i
        refine hsum_diag.trans ?_
        have hcard_lt : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < ka).card = ka :=
          card_filter_lt N ka a.1.1.2.le
        have hsplit : (∑ i : Fin N, if (i : ℕ) < ka then ca * cb else
            if (i : ℕ) = ka then -(ka : ℂ) * ca * cb else 0) =
            (∑ i : Fin N, if (i : ℕ) < ka then ca * cb else 0) +
            (∑ i : Fin N, if (i : ℕ) = ka then -(ka : ℂ) * ca * cb else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs with h1 h2 <;> simp_all
        rw [hsplit, ← Finset.sum_filter, Finset.sum_const, hcard_lt, nsmul_eq_mul,
          Finset.sum_eq_single a.1.1
            (fun i _ hi ↦ by
              simp only [ite_eq_right_iff]
              intro h
              exact absurd h (Fin.val_ne_of_ne hi))
            (fun ha' ↦ absurd (Finset.mem_univ _) ha')]
        have hka : (a.1.1 : ℕ) = ka := rfl
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hka h]
        change (ka : ℂ) * (ca * cb) + -(ka : ℂ) * ca * cb = 0
        ring
      · set ka := a.1.1.1
        set kb := b.1.1.1
        set ca : ℂ := ((1 / Real.sqrt ((ka : ℝ) * ((ka : ℝ) + 1)) : ℝ) : ℂ)
        set cb : ℂ := ((1 / Real.sqrt ((kb : ℝ) * ((kb : ℝ) + 1)) : ℝ) : ℂ)
        rw [Matrix.trace]
        have hdiag : ∀ i : Fin N, (Matrix.of (fun i j : Fin N ↦
            if i = j then if (i : ℕ) < ka then ca else if (i : ℕ) = ka then -(ka : ℂ) * ca else 0
            else 0)ᴴ *
            Matrix.of (fun i j : Fin N ↦
            if i = j then if (i : ℕ) < kb then cb else if (i : ℕ) = kb then -(kb : ℂ) * cb else 0
            else 0)) i i =
            if (i : ℕ) < kb then ca * cb else if (i : ℕ) = kb then -(kb : ℂ) * ca * cb else 0 := by
          intro i
          rw [Matrix.mul_apply, Finset.sum_eq_single i
            (fun x _ hx ↦ by simp [hx])
            (fun hi ↦ absurd (Finset.mem_univ _) hi)]
          change (star (if i = i then if (i : ℕ) < ka then ca else
            if (i : ℕ) = ka then -(ka : ℂ) * ca else 0 else 0)) *
            (if i = i then if (i : ℕ) < kb then cb else
              if (i : ℕ) = kb then -(kb : ℂ) * cb else 0 else 0) = _
          have hca_star : star ca = ca := by simp [ca]
          simp only [↓reduceIte]
          by_cases hik_lt : (i : ℕ) < kb
          · have hik_ka : (i : ℕ) < ka := lt_trans hik_lt hgt
            simp only [hik_lt, hik_ka, ↓reduceIte, hca_star]
          · by_cases hik_eq : (i : ℕ) = kb
            · have hik_ka : (i : ℕ) < ka := hik_eq ▸ hgt
              simp only [hik_ka, hik_lt, ↓reduceIte]
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hik_eq h,
                ite_eq_left_iff.mpr fun h ↦ absurd hik_eq h]
              simp only [hca_star]
              ring
            · simp only [hik_lt, hik_eq, ↓reduceIte, mul_zero]
        have hsum_diag : (∑ i : Fin N, (Matrix.of (fun i j : Fin N ↦
            if i = j then if (i : ℕ) < ka then ca else if (i : ℕ) = ka then -(ka : ℂ) * ca else 0
            else 0)ᴴ *
            Matrix.of (fun i j : Fin N ↦
            if i = j then if (i : ℕ) < kb then cb else if (i : ℕ) = kb then -(kb : ℂ) * cb else 0
            else 0)).diag i) =
            ∑ i : Fin N, if (i : ℕ) < kb then ca * cb else
              if (i : ℕ) = kb then -(kb : ℂ) * ca * cb else 0 :=
          Finset.sum_congr rfl fun i _ ↦ hdiag i
        refine hsum_diag.trans ?_
        have hcard_lt : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < kb).card = kb :=
          card_filter_lt N kb b.1.1.2.le
        have hsplit : (∑ i : Fin N, if (i : ℕ) < kb then ca * cb else
            if (i : ℕ) = kb then -(kb : ℂ) * ca * cb else 0) =
            (∑ i : Fin N, if (i : ℕ) < kb then ca * cb else 0) +
            (∑ i : Fin N, if (i : ℕ) = kb then -(kb : ℂ) * ca * cb else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs with h1 h2 <;> simp_all
        rw [hsplit, ← Finset.sum_filter, Finset.sum_const, hcard_lt, nsmul_eq_mul,
          Finset.sum_eq_single b.1.1
            (fun i _ hi ↦ by
              simp only [ite_eq_right_iff]
              intro h
              exact absurd h (Fin.val_ne_of_ne hi))
            (fun hb' ↦ absurd (Finset.mem_univ _) hb')]
        have hkb : (b.1.1 : ℕ) = kb := rfl
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hkb h]
        change (kb : ℂ) * (ca * cb) + -(kb : ℂ) * ca * cb = 0
        ring
    · simp only [ha_eq, hb_eq, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        Matrix.trace]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.single_apply, Matrix.of_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      split_ifs <;> simp_all
    · simp only [ha_eq, hb_eq, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        Matrix.trace]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.single_apply, Matrix.of_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      split_ifs <;> simp_all
    · simp only [ha_eq, hb_eq, ne_eq, not_false_eq_true, ↓reduceIte, Matrix.trace]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.single_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      split_ifs with h1 h2
      · exact absurd (Subtype.ext (Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm))) hab
      · simp
      · simp
      · simp

private lemma adjointBasisMat_completeness (N : ℕ) [NeZero N]
    (A B : Matrix (Fin N) (Fin N) ℂ) (hA : A.trace = 0) :
    (∑ a : AdjointIdx N, Matrix.trace (A * adjointBasisMat N a) *
      Matrix.trace ((adjointBasisMat N a)ᴴ * B)) = Matrix.trace (A * B) := by
  by_cases hN1 : N ≤ 1
  · have hN_eq : N = 1 := by have := NeZero.pos N; omega
    subst hN_eq
    have hemp : IsEmpty (AdjointIdx 1) := by
      refine ⟨fun a ↦ ?_⟩
      have h1 := a.1.1.2; have h2 := a.1.2.2; have h3 := a.2; omega
    have hA0 : A = 0 := by
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simpa [Matrix.trace, Matrix.diag_apply] using hA
    simp [hA0]
  · have hNgt : 1 < N := by omega
    let defIdx : AdjointIdx N := ⟨(⟨0, by omega⟩, ⟨1, hNgt⟩), by simp⟩
    let e0 : Matrix (Fin N) (Fin N) ℂ :=
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
    have he0_norm : Matrix.trace (e0ᴴ * e0) = 1 := by
      simp only [e0, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
        Fintype.card_fin]
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
      have hs : star ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
          ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) = (1 / (N : ℂ)) := by
        simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
        rw [one_div_mul_one_div, Real.mul_self_sqrt hNpos.le]
        push_cast; rfl
      rw [← mul_assoc, mul_comm _ (star _), hs]
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      field_simp
    have he0_orth : ∀ a : AdjointIdx N, Matrix.trace (e0ᴴ * adjointBasisMat N a) = 0 := by
      intro a
      simp only [e0, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
        Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, trace_adjointBasisMat, mul_zero]
    let z0 : Fin N × Fin N := (⟨0, NeZero.pos N⟩, ⟨0, NeZero.pos N⟩)
    have hz_iff : ∀ p : Fin N × Fin N, 0 < (p.1 : ℕ) + (p.2 : ℕ) ↔ p ≠ z0 := by
      intro p
      simp only [z0, ne_eq, Prod.ext_iff, Fin.ext_iff]
      omega
    let f : Fin N × Fin N → Matrix (Fin N) (Fin N) ℂ := fun p ↦
      if h : 0 < (p.1 : ℕ) + (p.2 : ℕ) then adjointBasisMat N ⟨p, h⟩ else e0
    have hf_orth : ∀ p q : Fin N × Fin N,
        Matrix.trace ((f p)ᴴ * f q) = if p = q then 1 else 0 := by
      intro p q
      by_cases hp : 0 < (p.1 : ℕ) + (p.2 : ℕ) <;> by_cases hq : 0 < (q.1 : ℕ) + (q.2 : ℕ)
      · simp only [f, hp, hq, ↓reduceDIte]
        rw [adjointBasisMat_orthonormal]
        simp only [Subtype.mk.injEq]
      · have hq0 : q = z0 := not_not.mp ((hz_iff q).not.mp hq)
        have hp0 : p ≠ q := hq0 ▸ (hz_iff p).mp hp
        simp only [f, hp, hq, hp0, ↓reduceDIte, ↓reduceIte]
        have hconj : Matrix.trace ((adjointBasisMat N ⟨p, hp⟩)ᴴ * e0) =
            star (Matrix.trace (e0ᴴ * adjointBasisMat N ⟨p, hp⟩)) := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose]
        rw [hconj, he0_orth, star_zero]
      · have hp0 : p = z0 := not_not.mp ((hz_iff p).not.mp hp)
        have hpq : p ≠ q := hp0 ▸ ((hz_iff q).mp hq).symm
        simp only [f, hp, hq, hpq, ↓reduceDIte, ↓reduceIte, he0_orth]
      · have hp0 : p = z0 := not_not.mp ((hz_iff p).not.mp hp)
        have hq0 : q = z0 := not_not.mp ((hz_iff q).not.mp hq)
        subst hp0; subst hq0
        simp only [f, z0, Nat.add_zero, lt_irrefl, ↓reduceDIte, ↓reduceIte, he0_norm]
    have hlin : LinearIndependent ℂ f := by
      rw [linearIndependent_iff']
      intro s g hsum i hi
      have htr := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ Matrix.trace ((f i)ᴴ * M)) hsum
      simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
        Matrix.mul_zero, Matrix.trace_zero, smul_eq_mul] at htr
      rw [Finset.sum_eq_single i] at htr
      · simpa [hf_orth i i] using htr
      · intro j _ hj; simp [hf_orth i j, Ne.symm hj]
      · intro hi'; exact absurd hi hi'
    have hcard_f : Fintype.card (Fin N × Fin N) =
        Module.finrank ℂ (Matrix (Fin N) (Fin N) ℂ) := by
      rw [Module.finrank_matrix, Fintype.card_prod, Fintype.card_fin]
      simp
    let b : Module.Basis (Fin N × Fin N) ℂ (Matrix (Fin N) (Fin N) ℂ) :=
      basisOfLinearIndependentOfCardEqFinrank hlin hcard_f
    have hrepr : ∀ M : Matrix (Fin N) (Fin N) ℂ,
        M = ∑ p : Fin N × Fin N, Matrix.trace ((f p)ᴴ * M) • f p := by
      intro M
      have h1 : M = ∑ p : Fin N × Fin N, b.repr M p • b p := (b.sum_repr M).symm
      have hcoeff : ∀ p : Fin N × Fin N, b.repr M p = Matrix.trace ((f p)ᴴ * M) := by
        intro p
        have htr := congrArg (fun X : Matrix (Fin N) (Fin N) ℂ ↦ Matrix.trace ((f p)ᴴ * X)) h1
        simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
          smul_eq_mul] at htr
        rw [Finset.sum_eq_single p] at htr
        · simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank, hf_orth p p, ↓reduceIte,
            mul_one] at htr
          exact htr.symm
        · intro q _ hqp
          simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank, hf_orth p q, hqp.symm,
            ↓reduceIte, mul_zero]
        · intro hp; exact absurd (Finset.mem_univ p) hp
      conv_lhs => rw [h1]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hcoeff p]
      simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hB_exp : B = ∑ p : Fin N × Fin N, Matrix.trace ((f p)ᴴ * B) • f p := hrepr B
    have hAB : Matrix.trace (A * B) =
        ∑ p : Fin N × Fin N, Matrix.trace (A * f p) * Matrix.trace ((f p)ᴴ * B) := by
      conv_lhs => rw [hB_exp]
      simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    rw [hAB, ← Finset.sum_erase_add _ _ (Finset.mem_univ z0)]
    have h00 : Matrix.trace (A * f z0) * Matrix.trace ((f z0)ᴴ * B) = 0 := by
      have hfz0 : f z0 = e0 := by simp only [f, z0, Nat.add_zero, lt_irrefl, ↓reduceDIte]
      rw [hfz0]
      simp only [e0, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
        smul_eq_mul, hA, mul_zero, zero_mul]
    rw [h00, add_zero]
    refine (Finset.sum_nbij'
      (s := Finset.univ.erase z0)
      (t := Finset.univ)
      (f := fun p : Fin N × Fin N ↦ Matrix.trace (A * f p) * Matrix.trace ((f p)ᴴ * B))
      (g := fun a : AdjointIdx N ↦ Matrix.trace (A * adjointBasisMat N a) *
        Matrix.trace ((adjointBasisMat N a)ᴴ * B))
      (fun p : Fin N × Fin N ↦ if hp : 0 < (p.1 : ℕ) + (p.2 : ℕ) then ⟨p, hp⟩ else defIdx)
      (fun a : AdjointIdx N ↦ a.1)
      (fun p hp ↦ by
        have hpos : 0 < (p.1 : ℕ) + (p.2 : ℕ) := (hz_iff p).mpr (Finset.mem_erase.mp hp).1
        simp only [hpos, ↓reduceDIte, Finset.mem_univ])
      (fun a _ ↦ Finset.mem_erase.mpr ⟨(hz_iff a.1).mp a.2, Finset.mem_univ _⟩)
      (fun p hp ↦ by
        have hpos : 0 < (p.1 : ℕ) + (p.2 : ℕ) := (hz_iff p).mpr (Finset.mem_erase.mp hp).1
        simp only [hpos, ↓reduceDIte])
      (fun a _ ↦ by simp only [a.2, ↓reduceDIte])
      (fun p hp ↦ by
        have hpos : 0 < (p.1 : ℕ) + (p.2 : ℕ) := (hz_iff p).mpr (Finset.mem_erase.mp hp).1
        dsimp only [f]
        simp only [hpos, ↓reduceDIte])).symm

private lemma trace_commutator_zero {N : ℕ} (X M : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace (X * M - M * X) = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm M X, sub_self]

private noncomputable def adjointMatrix {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (AdjointIdx N) (AdjointIdx N) ℂ :=
  Matrix.of fun a b ↦
    Matrix.trace ((adjointBasisMat N a)ᴴ * (X * adjointBasisMat N b - adjointBasisMat N b * X))

private lemma adjointMatrix_mem_u {N : ℕ} {X : Matrix (Fin N) (Fin N) ℂ}
    (hX : X ∈ u (Fin N)) : adjointMatrix X ∈ u (AdjointIdx N) := by
  rw [mem_u_iff_entry]
  intro a b
  simp only [adjointMatrix, Matrix.of_apply]
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    conjTranspose_eq_neg_of_mem_u hX]
  have heq : ((adjointBasisMat N a)ᴴ * (-X) - (-X) * (adjointBasisMat N a)ᴴ) *
      adjointBasisMat N b =
      -((adjointBasisMat N a)ᴴ * (X * adjointBasisMat N b - adjointBasisMat N b * X)) +
      (X * ((adjointBasisMat N a)ᴴ * adjointBasisMat N b) -
        ((adjointBasisMat N a)ᴴ * adjointBasisMat N b) * X) := by
    noncomm_ring
  rw [heq, Matrix.trace_add, Matrix.trace_neg, trace_commutator_zero, add_zero]

private lemma adjointMatrix_add {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    adjointMatrix (X + Y) = adjointMatrix X + adjointMatrix Y := by
  ext a b
  simp only [adjointMatrix, Matrix.of_apply, Matrix.add_apply, ← Matrix.trace_add]
  congr 1
  noncomm_ring

private lemma adjointMatrix_smul {N : ℕ} (c : ℂ) (X : Matrix (Fin N) (Fin N) ℂ) :
    adjointMatrix (c • X) = c • adjointMatrix X := by
  ext a b
  simp only [adjointMatrix, Matrix.of_apply, Matrix.smul_apply]
  rw [← Matrix.trace_smul]
  congr 1
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]

private lemma adjointMatrix_mul {N : ℕ} [NeZero N] (X Y : Matrix (Fin N) (Fin N) ℂ) :
    adjointMatrix X * adjointMatrix Y = Matrix.of fun a b ↦
      Matrix.trace ((adjointBasisMat N a)ᴴ *
        (X * (Y * adjointBasisMat N b - adjointBasisMat N b * Y) -
          (Y * adjointBasisMat N b - adjointBasisMat N b * Y) * X)) := by
  ext a b
  simp only [Matrix.mul_apply, adjointMatrix, Matrix.of_apply]
  let A : Matrix (Fin N) (Fin N) ℂ :=
    (adjointBasisMat N a)ᴴ * X - X * (adjointBasisMat N a)ᴴ
  let B : Matrix (Fin N) (Fin N) ℂ :=
    Y * adjointBasisMat N b - adjointBasisMat N b * Y
  have htrA : A.trace = 0 := trace_commutator_zero _ _
  have hterm : ∀ c : AdjointIdx N,
      Matrix.trace ((adjointBasisMat N a)ᴴ *
        (X * adjointBasisMat N c - adjointBasisMat N c * X)) *
      Matrix.trace ((adjointBasisMat N c)ᴴ *
        (Y * adjointBasisMat N b - adjointBasisMat N b * Y)) =
      Matrix.trace (A * adjointBasisMat N c) * Matrix.trace ((adjointBasisMat N c)ᴴ * B) := by
    intro c
    congr 1
    have hid : (adjointBasisMat N a)ᴴ * (X * adjointBasisMat N c - adjointBasisMat N c * X) =
        A * adjointBasisMat N c +
        (X * ((adjointBasisMat N a)ᴴ * adjointBasisMat N c) -
          ((adjointBasisMat N a)ᴴ * adjointBasisMat N c) * X) := by
      simp only [A]
      noncomm_ring
    rw [hid, Matrix.trace_add, trace_commutator_zero, add_zero]
  simp_rw [hterm]
  rw [adjointBasisMat_completeness N A B htrA]
  have hid2 : A * B = (adjointBasisMat N a)ᴴ * (X * B - B * X) +
      (((adjointBasisMat N a)ᴴ * B) * X - X * ((adjointBasisMat N a)ᴴ * B)) := by
    simp only [A]
    noncomm_ring
  rw [hid2, Matrix.trace_add, trace_commutator_zero, add_zero]

private lemma adjointMatrix_commutator {N : ℕ} [NeZero N] (X Y : Matrix (Fin N) (Fin N) ℂ) :
    adjointMatrix (X * Y - Y * X) =
      adjointMatrix X * adjointMatrix Y - adjointMatrix Y * adjointMatrix X := by
  rw [adjointMatrix_mul, adjointMatrix_mul]
  ext a b
  simp only [adjointMatrix, Matrix.sub_apply, Matrix.of_apply, ← Matrix.trace_sub]
  congr 1
  noncomm_ring

/-- True adjoint representation `adj(N)` of `𝔰𝔲(N)` on `ℂ^(N^2 - 1)`, with `dim = N^2 - 1`
and normalized Dynkin index `T = 2 N` (`4` for `SU(2)`, `6` for `SU(3)`, `10` for `SU(5)`). -/
noncomputable def suAdjointRep (N : ℕ) [NeZero N] : UnitaryRep (su (Fin N)) (AdjointIdx N) where
  toFun X := ⟨adjointMatrix (X : Matrix (Fin N) (Fin N) ℂ),
    adjointMatrix_mem_u (su_le_u (Fin N) X.2)⟩
  map_add' X Y := Subtype.ext <| by
    simpa [AddMemClass.coe_add] using
      adjointMatrix_add (X : Matrix (Fin N) (Fin N) ℂ) (Y : Matrix (Fin N) (Fin N) ℂ)
  map_smul' r X := Subtype.ext <| by
    simpa [SetLike.val_smul, Complex.real_smul] using
      adjointMatrix_smul (r : ℂ) (X : Matrix (Fin N) (Fin N) ℂ)
  map_lie' {X Y} := Subtype.ext <| by
    simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket]
    exact adjointMatrix_commutator (X : Matrix (Fin N) (Fin N) ℂ) (Y : Matrix (Fin N) (Fin N) ℂ)

@[simp]
theorem repDim_suAdjointRep (N : ℕ) [NeZero N] :
    repDim (suAdjointRep N) = N ^ 2 - 1 := by
  rw [repDim_eq]
  let z0 : Fin N × Fin N := (⟨0, NeZero.pos N⟩, ⟨0, NeZero.pos N⟩)
  have hcard : Fintype.card (AdjointIdx N) =
      (Finset.univ.erase z0).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, z0, ne_eq,
      Prod.ext_iff, Fin.ext_iff, and_true]
    constructor
    · intro h ⟨h1, h2⟩; simp [h1, h2] at h
    · intro h; by_contra h0; apply h; exact ⟨by omega, by omega⟩
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, sq]

private lemma trace_double_commutator_adjointBasisMat (N : ℕ) [NeZero N]
    (A B : Matrix (Fin N) (Fin N) ℂ) (hA : A.trace = 0) (hB : B.trace = 0) :
    (∑ a : AdjointIdx N, Matrix.trace ((adjointBasisMat N a)ᴴ *
      (A * (B * adjointBasisMat N a - adjointBasisMat N a * B) -
        (B * adjointBasisMat N a - adjointBasisMat N a * B) * A))) =
      2 * (N : ℂ) * Matrix.trace (A * B) := by
  by_cases hN1 : N ≤ 1
  · have hN_eq : N = 1 := by have := NeZero.pos N; omega
    subst hN_eq
    have hemp : IsEmpty (AdjointIdx 1) := by
      refine ⟨fun a ↦ ?_⟩
      have h1 := a.1.1.2; have h2 := a.1.2.2; have h3 := a.2; omega
    have hA0 : A = 0 := by
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simpa [Matrix.trace, Matrix.diag_apply] using hA
    simp [hA0]
  · have hNgt : 1 < N := by omega
    let defIdx : AdjointIdx N := ⟨(⟨0, by omega⟩, ⟨1, hNgt⟩), by simp⟩
    let e0 : Matrix (Fin N) (Fin N) ℂ :=
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
    have he0_norm : Matrix.trace (e0ᴴ * e0) = 1 := by
      simp only [e0, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
        Fintype.card_fin]
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
      have hs : star ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
          ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) = (1 / (N : ℂ)) := by
        simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
        rw [one_div_mul_one_div, Real.mul_self_sqrt hNpos.le]
        push_cast; rfl
      rw [← mul_assoc, mul_comm _ (star _), hs]
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      field_simp
    have he0_orth : ∀ a : AdjointIdx N, Matrix.trace (e0ᴴ * adjointBasisMat N a) = 0 := by
      intro a
      simp only [e0, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
        Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, trace_adjointBasisMat, mul_zero]
    let z0 : Fin N × Fin N := (⟨0, NeZero.pos N⟩, ⟨0, NeZero.pos N⟩)
    have hz_iff : ∀ p : Fin N × Fin N, 0 < (p.1 : ℕ) + (p.2 : ℕ) ↔ p ≠ z0 := by
      intro p
      simp only [z0, ne_eq, Prod.ext_iff, Fin.ext_iff]
      omega
    let f : Fin N × Fin N → Matrix (Fin N) (Fin N) ℂ := fun p ↦
      if h : 0 < (p.1 : ℕ) + (p.2 : ℕ) then adjointBasisMat N ⟨p, h⟩ else e0
    have hf_orth : ∀ p q : Fin N × Fin N,
        Matrix.trace ((f p)ᴴ * f q) = if p = q then 1 else 0 := by
      intro p q
      by_cases hp : 0 < (p.1 : ℕ) + (p.2 : ℕ) <;> by_cases hq : 0 < (q.1 : ℕ) + (q.2 : ℕ)
      · simp only [f, hp, hq, ↓reduceDIte]
        rw [adjointBasisMat_orthonormal]
        simp only [Subtype.mk.injEq]
      · have hq0 : q = z0 := not_not.mp ((hz_iff q).not.mp hq)
        have hp0 : p ≠ q := hq0 ▸ (hz_iff p).mp hp
        simp only [f, hp, hq, hp0, ↓reduceDIte, ↓reduceIte]
        have hconj : Matrix.trace ((adjointBasisMat N ⟨p, hp⟩)ᴴ * e0) =
            star (Matrix.trace (e0ᴴ * adjointBasisMat N ⟨p, hp⟩)) := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose]
        rw [hconj, he0_orth, star_zero]
      · have hp0 : p = z0 := not_not.mp ((hz_iff p).not.mp hp)
        have hpq : p ≠ q := hp0 ▸ ((hz_iff q).mp hq).symm
        simp only [f, hp, hq, hpq, ↓reduceDIte, ↓reduceIte, he0_orth]
      · have hp0 : p = z0 := not_not.mp ((hz_iff p).not.mp hp)
        have hq0 : q = z0 := not_not.mp ((hz_iff q).not.mp hq)
        subst hp0; subst hq0
        simp only [f, z0, Nat.add_zero, lt_irrefl, ↓reduceDIte, ↓reduceIte, he0_norm]
    have hlin : LinearIndependent ℂ f := by
      rw [linearIndependent_iff']
      intro s g hsum i hi
      have htr := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ Matrix.trace ((f i)ᴴ * M)) hsum
      simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
        Matrix.mul_zero, Matrix.trace_zero, smul_eq_mul] at htr
      rw [Finset.sum_eq_single i] at htr
      · simpa [hf_orth i i] using htr
      · intro j _ hj; simp [hf_orth i j, Ne.symm hj]
      · intro hi'; exact absurd hi hi'
    have hcard_f : Fintype.card (Fin N × Fin N) =
        Module.finrank ℂ (Matrix (Fin N) (Fin N) ℂ) := by
      rw [Module.finrank_matrix, Fintype.card_prod, Fintype.card_fin]
      simp
    let b : Module.Basis (Fin N × Fin N) ℂ (Matrix (Fin N) (Fin N) ℂ) :=
      basisOfLinearIndependentOfCardEqFinrank hlin hcard_f
    let T : Module.End ℂ (Matrix (Fin N) (Fin N) ℂ) :=
      LieAlgebra.ad ℂ (Matrix (Fin N) (Fin N) ℂ) A ∘ₗ
        LieAlgebra.ad ℂ (Matrix (Fin N) (Fin N) ℂ) B
    have hcoeff : ∀ (p : Fin N × Fin N) (M : Matrix (Fin N) (Fin N) ℂ),
        b.repr M p = Matrix.trace ((f p)ᴴ * M) := by
      intro p M
      have h1 : M = ∑ q : Fin N × Fin N, b.repr M q • b q := (b.sum_repr M).symm
      have htr := congrArg (fun X : Matrix (Fin N) (Fin N) ℂ ↦ Matrix.trace ((f p)ᴴ * X)) h1
      simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
        smul_eq_mul] at htr
      rw [Finset.sum_eq_single p] at htr
      · simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank, hf_orth p p, ↓reduceIte,
          mul_one] at htr
        exact htr.symm
      · intro q _ hqp
        simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank, hf_orth p q, hqp.symm,
          ↓reduceIte, mul_zero]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    have htr_b : LinearMap.trace ℂ (Matrix (Fin N) (Fin N) ℂ) T =
        ∑ a : AdjointIdx N, Matrix.trace ((adjointBasisMat N a)ᴴ * T (adjointBasisMat N a)) := by
      rw [LinearMap.trace_eq_matrix_trace ℂ b T]
      simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, hcoeff,
        b, coe_basisOfLinearIndependentOfCardEqFinrank]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ z0)]
      have h00 : (∑ i : Fin N, ((f z0)ᴴ * T (f z0)) i i) = 0 := by
        have hfz0 : f z0 = e0 := by simp only [f, z0, Nat.add_zero, lt_irrefl, ↓reduceDIte]
        rw [hfz0]
        have hT0 : T e0 = 0 := by
          simp only [T, LinearMap.comp_apply, LieAlgebra.ad_apply,
            LieRing.of_associative_ring_bracket, e0,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, sub_self,
            mul_zero, zero_mul]
        rw [hT0, Matrix.mul_zero]
        simp
      rw [h00, add_zero]
      refine Finset.sum_nbij'
        (s := Finset.univ.erase z0)
        (t := Finset.univ)
        (fun p : Fin N × Fin N ↦ if hp : 0 < (p.1 : ℕ) + (p.2 : ℕ) then ⟨p, hp⟩ else defIdx)
        (fun a : AdjointIdx N ↦ a.1)
        (fun p hp ↦ by
          have hpos : 0 < (p.1 : ℕ) + (p.2 : ℕ) := (hz_iff p).mpr (Finset.mem_erase.mp hp).1
          simp only [hpos, ↓reduceDIte, Finset.mem_univ])
        (fun a _ ↦ Finset.mem_erase.mpr ⟨(hz_iff a.1).mp a.2, Finset.mem_univ _⟩)
        (fun p hp ↦ by
          have hpos : 0 < (p.1 : ℕ) + (p.2 : ℕ) := (hz_iff p).mpr (Finset.mem_erase.mp hp).1
          simp only [hpos, ↓reduceDIte])
        (fun a _ ↦ by simp only [a.2, ↓reduceDIte])
        (fun p hp ↦ by
          have hpos : 0 < (p.1 : ℕ) + (p.2 : ℕ) := (hz_iff p).mpr (Finset.mem_erase.mp hp).1
          dsimp only [f]
          simp only [hpos, ↓reduceDIte])
    have htr_killing : LinearMap.trace ℂ (Matrix (Fin N) (Fin N) ℂ) T =
        2 * (N : ℂ) * Matrix.trace (A * B) := by
      have hkill := Matrix.killingForm_apply A B
      change LinearMap.trace ℂ (Matrix (Fin N) (Fin N) ℂ) T = _ at hkill
      rw [hkill, hA, hB, Fintype.card_fin]
      ring
    exact htr_b.symm.trans htr_killing

theorem hasDynkinIndex_suAdjointRep (N : ℕ) [NeZero N] :
    HasDynkinIndex (suAdjointRep N) (suFundTraceForm N) (2 * (N : ℤ)) := by
  rw [hasDynkinIndex_iff]
  intro X Y
  rw [quadTrace_apply, suFundTraceForm_apply]
  set A : Matrix (Fin N) (Fin N) ℂ := X.1
  set B : Matrix (Fin N) (Fin N) ℂ := Y.1
  have htr : Matrix.trace ((suAdjointRep N X : Matrix (AdjointIdx N) (AdjointIdx N) ℂ) *
      (suAdjointRep N Y : Matrix (AdjointIdx N) (AdjointIdx N) ℂ)) =
      2 * (N : ℂ) * Matrix.trace (A * B) := by
    change Matrix.trace (adjointMatrix A * adjointMatrix B) = _
    rw [adjointMatrix_mul, Matrix.trace]
    exact trace_double_commutator_adjointBasisMat N A B
      (mem_su.mp X.2).2 (mem_su.mp Y.2).2
  rw [htr]
  have hre : (2 * (N : ℂ) * Matrix.trace (A * B)).re =
      2 * (N : ℝ) * (Matrix.trace (A * B)).re := by
    have hcast : (2 * (N : ℂ)) = ((2 * (N : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.re_ofReal_mul]
  rw [hre]
  push_cast
  ring

end Papers.arxiv_2205_03428
