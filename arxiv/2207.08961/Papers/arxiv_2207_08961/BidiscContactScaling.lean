module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Sola, "A note on polydegree $(n,1)$
   rational inner functions, slice matrices, and singularities", arXiv:2207.08961,
   https://arxiv.org/abs/2207.08961, DOI: https://doi.org/10.1007/s00013-022-01812-3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08961.ContactOrder
public import Papers.arxiv_2207_08961.IteratedScaling

import Mathlib.Analysis.Complex.AbsMax

/-!
# Bidisc Contact Order Scaling under Iterated Slice Composition

This module formalizes Corollary `\ref{thm:2main}` (`main.tex:246-250`) for irreducible,
polydisc-stable, atoral bidegree $(n_1, 1)$ rational inner functions on `unitPolydisc 2` whose
$N$-fold iterated slice composition has full polydegree, covering both nonempty ($s \ge 1$) and
empty ($s = 0$) boundary singularity sets without assuming irreducibility of `iteratedDenom`.
All declarations live in `namespace Papers.arxiv_2207_08961`.

## Main declarations

* **Univariate slice determinant power and algebraic contact order**:
  `sliceDetUnivar_iteratedDenom_eq_pow`, `contactOrder_iteratedDenom_eq_mul`.
* **Singularity preservation without pre-assuming nonempty singularities**:
  `isStableOnPolydisc_iteratedDenom_of_irreducible`, `iteratedSliceFun_eq_ratInner_of_irreducible`,
  `polydiscSingularitySet_iteratedSliceFun_eq_bidisc_of_irreducible`,
  `polydiscSingularitySet_iteratedSliceFun_empty_of_empty`.
* **Analytic contact order scaling and Corollary `\ref{thm:2main}`**:
  `hasContactOrderAt_iteratedDenom`,
  `localDerivIntegrabilityIndex_iteratedSliceFun_of_contactOrder`, `cor_thm_2main_bidisc`,
  `exists_singularity_enumeration_cor_thm_2main_bidisc`.

## Source correspondence

In `main.tex` (`arXiv:2207.08961`):

* Corollary `\label{thm:2main}` (`main.tex:246-250`):
  `sliceDetUnivar_iteratedDenom_eq_pow`, `contactOrder_iteratedDenom_eq_mul`,
  `polydiscSingularitySet_iteratedSliceFun_eq_bidisc_of_irreducible`,
  `polydiscSingularitySet_iteratedSliceFun_empty_of_empty`, `hasContactOrderAt_iteratedDenom`,
  `localDerivIntegrabilityIndex_iteratedSliceFun_of_contactOrder`, `cor_thm_2main_bidisc`,
  `exists_singularity_enumeration_cor_thm_2main_bidisc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_08961

open MvPolynomial Complex Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology

/-! ### Univariate slice determinant power and algebraic contact order scaling -/

section AlgebraicContactScaling

/-- Under full multidegree in variable `0` of `iteratedDenom p c N`, its univariate slice
determinant polynomial equals `(sliceDetUnivar p c) ^ N`. -/
theorem sliceDetUnivar_iteratedDenom_eq_pow {p : MvPolynomial (Fin 2) ℂ} {c : ℂ} (hc : ‖c‖ = 1)
    {N : ℕ} (hdeg_i : ∀ i : Fin 1,
      (iteratedDenom p c N).degreeOf i.castSucc = N * p.degreeOf i.castSucc) :
    sliceDetUnivar (iteratedDenom p c N) (c ^ N) = sliceDetUnivar p c ^ N := by
  rw [sliceDetUnivar_def, sliceDetPoly_iteratedDenom_eq_pow hc hdeg_i, map_pow, sliceDetUnivar_def]

/-- Algebraic contact order scales by `N` under full-polydegree iterated slice composition,
without assuming nonempty singularities or irreducibility of `iteratedDenom p c N`. -/
theorem contactOrder_iteratedDenom_eq_mul {p : MvPolynomial (Fin 2) ℂ} (hirr : Irreducible p)
    (hator : p.IsAtoral) (hdeg : p.degreeOf (Fin.last 1) = 1) {c : ℂ} (hc : ‖c‖ = 1)
    {N : ℕ} (hfull : HasFullPolydegree p c N) (ζ : Fin 2 → ℂ) :
    contactOrder (iteratedDenom p c N) ζ = N * contactOrder p ζ := by
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  have hcN_ne : c ^ N ≠ 0 := pow_ne_zero N hc_ne
  have hP_ne : sliceDetUnivar p c ≠ 0 := sliceDetUnivar_ne_zero_of_irreducible hirr hator hdeg hc_ne
  rw [← rootMultiplicity_sliceDetUnivar_eq_contactOrder (iteratedDenom p c N) hcN_ne ζ,
    sliceDetUnivar_iteratedDenom_eq_pow hc (hasFullPolydegree_iff.mp hfull).2.1,
    rootMultiplicity_sliceDetUnivar_pow p c (ζ 0) N hP_ne,
    rootMultiplicity_sliceDetUnivar_eq_contactOrder p hc_ne ζ]

end AlgebraicContactScaling

/-! ### Singularity preservation without pre-assuming nonempty singularities -/

section SingularityPreservation

private lemma norm_ratInner_lt_one_of_irreducible {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hirr : Irreducible p) (hstab : p.IsStableOnPolydisc) (hator : p.IsAtoral) {c : ℂ}
    (hc : ‖c‖ = 1) {z : Fin (m + 1) → ℂ} (hz : z ∈ unitPolydisc (m + 1)) :
    ‖ratInner p c 0 z‖ < 1 := by
  have hinner : IsPolydiscInner (ratInner p c 0) :=
    isPolydiscInner_reflection_div hstab hc 0 fun w _ ↦ by simp [ratInner_apply]
  refine lt_of_le_of_ne (hinner.2.1 z hz) ?_
  intro hmax_val
  have hconv : Convex ℝ (unitPolydisc (m + 1)) := by
    have heq : unitPolydisc (m + 1) = univ.pi fun _ : Fin (m + 1) ↦ ball (0 : ℂ) 1 := by
      ext w; simp [mem_unitPolydisc_iff]
    rw [heq]
    exact convex_pi fun _ _ ↦ convex_ball 0 1
  have hmax : IsMaxOn (norm ∘ ratInner p c 0) (unitPolydisc (m + 1)) z := fun w hw ↦ by
    dsimp only [Function.comp_apply]
    rw [hmax_val]
    exact hinner.2.1 w hw
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hconv.isPreconnected
    (isOpen_unitPolydisc (m + 1)) hinner.1 hz hmax
  let a : ℂ := ratInner p c 0 z
  have hpoly_eq : C c * p.reflection = C a * p := by
    refine eq_of_eval_eq_on_nonempty_open (isOpen_unitPolydisc (m + 1))
      ⟨0, zero_mem_unitPolydisc (m + 1)⟩ fun w hw ↦ ?_
    have hwa := hconst hw
    dsimp only [Function.const_apply] at hwa
    have hwp : eval w p ≠ 0 := hstab w hw
    have hw_rat : ratInner p c 0 w = c * eval w p.reflection / eval w p := by
      simp [ratInner_apply]
    rw [hw_rat] at hwa
    have hmul : c * eval w p.reflection = a * eval w p := by
      calc c * eval w p.reflection = (c * eval w p.reflection / eval w p) * eval w p :=
            (div_mul_cancel₀ _ hwp).symm
        _ = a * eval w p := by rw [hwa]
    simpa [map_mul, eval_C] using hmul
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  have hdvd : p ∣ p.reflection := by
    refine ⟨C (c⁻¹ * a), ?_⟩
    have hmul := congrArg (fun q : MvPolynomial (Fin (m + 1)) ℂ ↦ C c⁻¹ * q) hpoly_eq
    calc p.reflection = (C c⁻¹ * C c) * p.reflection := by
          rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
      _ = C c⁻¹ * (C c * p.reflection) := by ring
      _ = C c⁻¹ * (C a * p) := hmul
      _ = p * C (c⁻¹ * a) := by rw [map_mul]; ring
  exact hirr.not_isUnit (hator dvd_rfl hdvd)

private lemma norm_iteratedSliceFun_lt_one_of_irreducible {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hirr : Irreducible p) (hstab : p.IsStableOnPolydisc)
    (hator : p.IsAtoral) {c : ℂ} (hc : ‖c‖ = 1) (k : ℕ) {z : Fin (m + 1) → ℂ}
    (hz : z ∈ unitPolydisc (m + 1)) :
    ‖iteratedSliceFun (ratInner p c 0) k z‖ < 1 := by
  induction k with
  | zero => simpa using mem_unitPolydisc_iff.mp hz (Fin.last m)
  | succ k ih =>
    rw [iteratedSliceFun_succ]
    refine norm_ratInner_lt_one_of_irreducible hirr hstab hator hc
      (mem_unitPolydisc_iff.mpr fun i ↦ ?_)
    cases i using Fin.lastCases with
    | last => simpa using ih
    | cast j => simpa [Fin.init_def] using mem_unitPolydisc_iff.mp hz j.castSucc

private lemma iteratedDenom_ne_zero_and_iteratedSliceFun_eq_of_irreducible {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hirr : Irreducible p) (hstab : p.IsStableOnPolydisc)
    (hator : p.IsAtoral) (hdeg : p.degreeOf (Fin.last m) = 1) {c : ℂ} (hc : ‖c‖ = 1)
    (k : ℕ) {z : Fin (m + 1) → ℂ} (hz : z ∈ unitPolydisc (m + 1)) :
    eval z (iteratedDenom p c k) ≠ 0 ∧
      iteratedSliceFun (ratInner p c 0) k z =
        eval z (iteratedNum p c k) / eval z (iteratedDenom p c k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨hv, hrat⟩
    let w : ℂ := iteratedSliceFun (ratInner p c 0) k z
    have hw_mem : Fin.snoc (Fin.init z) w ∈ unitPolydisc (m + 1) := by
      refine mem_unitPolydisc_iff.mpr fun i ↦ ?_
      cases i using Fin.lastCases with
      | last => simpa [w] using norm_iteratedSliceFun_lt_one_of_irreducible hirr hstab hator hc k hz
      | cast j => simpa [Fin.init_def] using mem_unitPolydisc_iff.mp hz j.castSucc
    have hp_ne : eval (Fin.snoc (Fin.init z) w) p ≠ 0 := hstab _ hw_mem
    have hden_eq : eval z (iteratedDenom p c (k + 1)) =
        eval z (iteratedDenom p c k) * eval (Fin.snoc (Fin.init z) w) p := by
      simpa [w, hrat] using eval_iteratedDenom_succ_eq_mul hdeg.le c k hv
    have hnum_eq : eval z (iteratedNum p c (k + 1)) =
        eval z (iteratedDenom p c k) * (c * eval (Fin.snoc (Fin.init z) w) p.reflection) := by
      simpa [w, hrat] using eval_iteratedNum_succ_eq_mul hdeg c k hv
    refine ⟨by rw [hden_eq]; exact mul_ne_zero hv hp_ne, ?_⟩
    rw [iteratedSliceFun_succ, ratInner_apply]
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hv]

/-- The uncancelled iterated denominator `iteratedDenom p c k` is polydisc-stable whenever `p` is
irreducible, polydisc-stable, atoral, and has degree `1` in `Fin.last m`, without assuming
nonempty singularities. -/
theorem isStableOnPolydisc_iteratedDenom_of_irreducible {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hirr : Irreducible p) (hstab : p.IsStableOnPolydisc) (hator : p.IsAtoral)
    (hdeg : p.degreeOf (Fin.last m) = 1) {c : ℂ} (hc : ‖c‖ = 1) (k : ℕ) :
    (iteratedDenom p c k).IsStableOnPolydisc := fun _ hz ↦
  (iteratedDenom_ne_zero_and_iteratedSliceFun_eq_of_irreducible hirr hstab hator hdeg hc k hz).1

/-- Under `HasFullPolydegree p c N`, `iteratedSliceFun (ratInner p c 0) N` agrees with
`ratInner (iteratedDenom p c N) (c ^ N) 0` on `unitPolydisc (m + 1)` without assuming nonempty
singularities. -/
theorem iteratedSliceFun_eq_ratInner_of_irreducible {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hirr : Irreducible p) (hstab : p.IsStableOnPolydisc) (hator : p.IsAtoral)
    (hdeg : p.degreeOf (Fin.last m) = 1) {c : ℂ} (hc : ‖c‖ = 1) {N : ℕ}
    (hfull : HasFullPolydegree p c N) {z : Fin (m + 1) → ℂ} (hz : z ∈ unitPolydisc (m + 1)) :
    iteratedSliceFun (ratInner p c 0) N z = ratInner (iteratedDenom p c N) (c ^ N) 0 z := by
  have hfull' := hasFullPolydegree_iff.mp hfull
  rw [(iteratedDenom_ne_zero_and_iteratedSliceFun_eq_of_irreducible
      hirr hstab hator hdeg hc N hz).2,
    iteratedNum_eq_C_mul_reflection hc hfull'.2.1 hfull'.2.2, ratInner_apply]
  simp

private lemma isFiniteSingularityPoly_of_bidisc_nonempty {p : MvPolynomial (Fin 2) ℂ}
    (hirr : Irreducible p) (hstab : p.IsStableOnPolydisc) (hator : p.IsAtoral)
    (hdeg : p.degreeOf (Fin.last 1) = 1) {c : ℂ} (hc : ‖c‖ = 1)
    (hne : (polydiscSingularitySet (ratInner p c 0)).Nonempty) :
    IsFiniteSingularityPoly p := by
  have hne1 : (polydiscSingularitySet (ratInner p 1 0)).Nonempty := by
    rwa [polydiscSingularitySet_ratInner_eq hstab hator norm_one 0 fun _ _ ↦ rfl,
      ← polydiscSingularitySet_ratInner_eq hstab hator hc 0 fun _ _ ↦ rfl]
  exact isFiniteSingularityPoly_of_bidisc hirr hstab hator hdeg hne1

private lemma finSuccEquiv'_last_rename_castSucc' {m : ℕ} (q : MvPolynomial (Fin m) ℂ) :
    finSuccEquiv' ℂ (Fin.last m) (rename Fin.castSucc q) = Polynomial.C q := by
  have h : rename Fin.castSucc q = (finSuccEquiv' ℂ (Fin.last m)).symm (Polynomial.C q) := by
    rw [finSuccEquiv'_symm_C, Fin.succAbove_last]
  rw [h, AlgEquiv.apply_symm_apply]

private lemma eval_slicePoly₁_or_slicePoly₂_ne_zero_of_irreducible' {p : MvPolynomial (Fin 2) ℂ}
    (hirr : Irreducible p) (hdeg : p.degreeOf (Fin.last 1) = 1) (ξ : ℂ) :
    eval (fun _ : Fin 1 ↦ ξ) (slicePoly₁ p) ≠ 0 ∨
      eval (fun _ : Fin 1 ↦ ξ) (slicePoly₂ p) ≠ 0 := by
  by_contra hboth
  push Not at hboth
  obtain ⟨h1, h2⟩ := hboth
  have hd1 : Polynomial.X - Polynomial.C ξ ∣ mvPolyFinOneEquiv (slicePoly₁ p) :=
    Polynomial.dvd_iff_isRoot.mpr (by rwa [Polynomial.IsRoot, eval_mvPolyFinOneEquiv])
  have hd2 : Polynomial.X - Polynomial.C ξ ∣ mvPolyFinOneEquiv (slicePoly₂ p) :=
    Polynomial.dvd_iff_isRoot.mpr (by rwa [Polynomial.IsRoot, eval_mvPolyFinOneEquiv])
  let lin : MvPolynomial (Fin 1) ℂ := X 0 - C ξ
  have hlin_map : mvPolyFinOneEquiv lin = Polynomial.X - Polynomial.C ξ := by
    simp [lin]
  have hd1' : lin ∣ slicePoly₁ p := by
    obtain ⟨q1, hq1⟩ := hd1
    refine ⟨mvPolyFinOneEquiv.symm q1, mvPolyFinOneEquiv.injective ?_⟩
    simp [hlin_map, hq1]
  have hd2' : lin ∣ slicePoly₂ p := by
    obtain ⟨q2, hq2⟩ := hd2
    refine ⟨mvPolyFinOneEquiv.symm q2, mvPolyFinOneEquiv.injective ?_⟩
    simp [hlin_map, hq2]
  have hdvd_p : rename Fin.castSucc lin ∣ p := by
    rw [eq_slicePoly₁_add_X_mul_slicePoly₂ hdeg.le]
    exact dvd_add (map_dvd (rename Fin.castSucc) hd1')
      (dvd_mul_of_dvd_right (map_dvd (rename Fin.castSucc) hd2') _)
  obtain ⟨q, hq⟩ := hdvd_p
  rcases hirr.isUnit_or_isUnit hq with hlin_u | hq_u
  · obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hlin_u
    have hev := congrArg (eval (fun _ : Fin 2 ↦ ξ)) hu
    simp [lin] at hev
  · have hmap := congrArg (finSuccEquiv' ℂ (Fin.last 1)) hq
    rw [map_mul, finSuccEquiv'_last_rename_castSucc'] at hmap
    have hqu : IsUnit (finSuccEquiv' ℂ (Fin.last 1) q) := hq_u.map _
    have hqdeg : (finSuccEquiv' ℂ (Fin.last 1) q).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hqu
    have hpdeg : (finSuccEquiv' ℂ (Fin.last 1) p).natDegree ≤ 0 := by
      rw [hmap]
      exact (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_C, hqdeg])
    rw [natDegree_finSuccEquiv'_last_eq_one hdeg] at hpdeg
    omega

private lemma nonempty_polydiscSingularitySet_of_sliceDet_eq_zero {p : MvPolynomial (Fin 2) ℂ}
    (hirr : Irreducible p) (hstab : p.IsStableOnPolydisc) (hator : p.IsAtoral)
    (hdeg : p.degreeOf (Fin.last 1) = 1) {c : ℂ} (hc : ‖c‖ = 1)
    {ξ : Fin 1 → ℂ} (hξ : ξ ∈ polytorus (Fin 1)) (hdet : sliceDet p c ξ = 0) :
    (polydiscSingularitySet (ratInner p c 0)).Nonempty := by
  have hnorm := norm_sliceDet_eq_polytorus p c hξ
  rw [hdet, norm_zero, hc, one_mul] at hnorm
  have h12 : ‖eval ξ (sliceRefl₁ p)‖ ^ 2 = ‖eval ξ (sliceRefl₂ p)‖ ^ 2 :=
    sub_eq_zero.mp (abs_eq_zero.mp hnorm.symm)
  rw [norm_eval_sliceRefl₁_polytorus p hξ, norm_eval_sliceRefl₂_polytorus p hξ] at h12
  have hnorm_eq : ‖eval ξ (slicePoly₁ p)‖ = ‖eval ξ (slicePoly₂ p)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h12
  have hξ_const : ξ = fun _ : Fin 1 ↦ ξ 0 := by ext i; rw [Subsingleton.elim i 0]
  have h2_ne : eval ξ (slicePoly₂ p) ≠ 0 := by
    intro h2
    have h1 : eval ξ (slicePoly₁ p) = 0 := by
      rw [h2, norm_zero] at hnorm_eq
      exact norm_eq_zero.mp hnorm_eq
    rw [hξ_const] at h1 h2
    exact (eval_slicePoly₁_or_slicePoly₂_ne_zero_of_irreducible' hirr hdeg (ξ 0)).elim
      (fun hn ↦ hn h1) (fun hn ↦ hn h2)
  let η : ℂ := -(eval ξ (slicePoly₁ p) / eval ξ (slicePoly₂ p))
  have hη_norm : ‖η‖ = 1 := by
    dsimp [η]; rw [norm_neg, norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr h2_ne)]
  refine ⟨Fin.snoc ξ η, ?_⟩
  rw [polydiscSingularitySet_ratInner_eq hstab hator hc 0 fun _ _ ↦ rfl]
  refine ⟨mem_polytorus_iff.mpr fun i ↦ ?_, ?_⟩
  · cases i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact hη_norm
    | cast j => rw [Fin.snoc_castSucc]; exact mem_polytorus_iff.mp hξ j
  · rw [eval_snoc_eq_of_degreeOf_last_le_one hdeg.le]
    dsimp [η]
    field_simp [h2_ne]
    ring

/-- **Bidisc singularity preservation without assuming nonempty singularities**: for any
irreducible, polydisc-stable, atoral bidegree `(n₁, 1)` polynomial `p`, `1 ≤ N`, and
`HasFullPolydegree p c N`, `iteratedSliceFun (ratInner p c 0) N` has the exact same boundary
singularity set as `ratInner p c 0`, including when the singularity set is empty. -/
theorem polydiscSingularitySet_iteratedSliceFun_eq_bidisc_of_irreducible
    {p : MvPolynomial (Fin 2) ℂ} (hirr : Irreducible p) (hstab : p.IsStableOnPolydisc)
    (hator : p.IsAtoral) (hdeg : p.degreeOf (Fin.last 1) = 1) {c : ℂ} (hc : ‖c‖ = 1)
    {N : ℕ} (hN : 1 ≤ N) (hfull : HasFullPolydegree p c N) :
    polydiscSingularitySet (iteratedSliceFun (ratInner p c 0) N) =
      polydiscSingularitySet (ratInner p c 0) := by
  ext ζ
  constructor
  · intro hζ
    have hfull' := hasFullPolydegree_iff.mp hfull
    have hcN : ‖c ^ N‖ = 1 := by rw [norm_pow, hc, one_pow]
    have hmem := hζ
    rw [polydiscSingularitySet_ratInner_eq
      (isStableOnPolydisc_iteratedDenom_of_irreducible hirr hstab hator hdeg hc N)
      (isAtoral_iteratedDenom hc hfull) hcN 0
      (fun z hz ↦ iteratedSliceFun_eq_ratInner_of_irreducible hirr hstab hator hdeg hc hfull hz)]
      at hmem
    let ξ : Fin 1 → ℂ := Fin.init ζ
    let η : ℂ := ζ (Fin.last 1)
    have hξ : ξ ∈ polytorus (Fin 1) :=
      mem_polytorus_iff.mpr fun i ↦ mem_polytorus_iff.mp hmem.1 i.castSucc
    have hη : ‖η‖ = 1 := mem_polytorus_iff.mp hmem.1 (Fin.last 1)
    have hζ_snoc : ζ = Fin.snoc ξ η := (Fin.snoc_init_self ζ).symm
    have hlin : eval ξ (slicePoly₁ (iteratedDenom p c N)) +
        η * eval ξ (slicePoly₂ (iteratedDenom p c N)) = 0 := by
      have h := hmem.2
      rwa [hζ_snoc, eval_snoc_eq_of_degreeOf_last_le_one hfull'.2.2.le] at h
    have hnorm_eq : ‖eval ξ (slicePoly₁ (iteratedDenom p c N))‖ =
        ‖eval ξ (slicePoly₂ (iteratedDenom p c N))‖ := by
      have heq := eq_neg_of_add_eq_zero_left hlin
      rw [heq, norm_neg, norm_mul, hη, one_mul]
    have hdetN : sliceDet (iteratedDenom p c N) (c ^ N) ξ = 0 := by
      rw [sliceDet_eq_polytorus _ _ hξ, norm_eval_sliceRefl₁_polytorus _ hξ,
        norm_eval_sliceRefl₂_polytorus _ hξ, hnorm_eq, sub_self, Complex.ofReal_zero, mul_zero]
    rw [sliceDet_iteratedDenom_eq_pow hc hfull'.2.1] at hdetN
    have hdet : sliceDet p c ξ = 0 := by
      by_contra hne0
      exact pow_ne_zero N hne0 hdetN
    have hne := nonempty_polydiscSingularitySet_of_sliceDet_eq_zero hirr hstab hator hdeg hc hξ hdet
    have hp := isFiniteSingularityPoly_of_bidisc_nonempty hirr hstab hator hdeg hc hne
    rwa [← polydiscSingularitySet_iteratedSliceFun_eq_bidisc hp hc hN hfull]
  · intro hζ
    have hp := isFiniteSingularityPoly_of_bidisc_nonempty hirr hstab hator hdeg hc ⟨ζ, hζ⟩
    rwa [polydiscSingularitySet_iteratedSliceFun_eq_bidisc hp hc hN hfull]

/-- **Empty singularity preservation (`s = 0` case)**: when `ratInner p c 0` has no boundary
singularities, neither does `iteratedSliceFun (ratInner p c 0) N`. -/
theorem polydiscSingularitySet_iteratedSliceFun_empty_of_empty {p : MvPolynomial (Fin 2) ℂ}
    (hirr : Irreducible p) (hstab : p.IsStableOnPolydisc) (hator : p.IsAtoral)
    (hdeg : p.degreeOf (Fin.last 1) = 1) {c : ℂ} (hc : ‖c‖ = 1) {N : ℕ} (hN : 1 ≤ N)
    (hfull : HasFullPolydegree p c N)
    (hemp : polydiscSingularitySet (ratInner p c 0) = ∅) :
    polydiscSingularitySet (iteratedSliceFun (ratInner p c 0) N) = ∅ := by
  rw [polydiscSingularitySet_iteratedSliceFun_eq_bidisc_of_irreducible
    hirr hstab hator hdeg hc hN hfull, hemp]

end SingularityPreservation

/-! ### Analytic contact order scaling and Corollary `\ref{thm:2main}` -/

section ContactScaling

/-- **Analytic contact order scaling** without assuming `Irreducible (iteratedDenom p c N)`: if
`ζ = Fin.snoc (polydiscChar θ₀) η` is a boundary singularity of `ratInner p c 0` with contact order
`2 * K`, then `iteratedDenom p c N` satisfies `HasContactOrderAt (iteratedDenom p c N) (θ₀ 0)`
with exponent `2 * (N * K)`. -/
theorem hasContactOrderAt_iteratedDenom {p : MvPolynomial (Fin 2) ℂ} (hirr : Irreducible p)
    (hstab : p.IsStableOnPolydisc) (hator : p.IsAtoral) (hdeg : p.degreeOf (Fin.last 1) = 1)
    {c : ℂ} (hc : ‖c‖ = 1) {N : ℕ} (hN : 1 ≤ N) (hfull : HasFullPolydegree p c N)
    {ζ : Fin 2 → ℂ} (hζ : ζ ∈ polydiscSingularitySet (ratInner p c 0))
    {θ₀ : Fin 1 → AddCircle (1 : ℝ)} {η : ℂ} (hsnoc : Fin.snoc (polydiscChar θ₀) η = ζ)
    {K : ℕ} (hK : contactOrder p ζ = 2 * K) :
    HasContactOrderAt (iteratedDenom p c N) (θ₀ 0) (2 * (N * K)) := by
  have hp := isFiniteSingularityPoly_of_bidisc_nonempty hirr hstab hator hdeg hc ⟨ζ, hζ⟩
  have hfull' := hasFullPolydegree_iff.mp hfull
  have hcN : ‖c ^ N‖ = 1 := by rw [norm_pow, hc, one_pow]
  have hco_p : HasContactOrderAt p (θ₀ 0) (2 * K) :=
    (hasContactOrderAt_iff_rootMultiplicity hp θ₀ η (2 * K)).mpr (by rw [hsnoc, hK])
  obtain ⟨c₁, c₂, ε, hc₁, hc₂, hε, hbd⟩ := hasContactOrderAt_iff.mp hco_p
  have hcont_p : Continuous (fun θ' : Fin 1 → AddCircle (1 : ℝ) ↦
      ‖eval (polydiscChar θ') (sliceRefl₁ p)‖ ^ 2) :=
    ((continuous_eval (sliceRefl₁ p)).comp (continuous_polydiscChar 1)).norm.pow 2
  obtain ⟨θp_min, _, hmin_p⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont_p.continuousOn
  obtain ⟨θp_max, _, hmax_p⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont_p.continuousOn
  let m₁' : ℝ := ‖eval (polydiscChar θp_min) (sliceRefl₁ p)‖ ^ 2
  let m₂' : ℝ := ‖eval (polydiscChar θp_max) (sliceRefl₁ p)‖ ^ 2
  have hm₁'_pos : 0 < m₁' := sq_pos_of_pos (norm_pos_iff.mpr
    (eval_sliceRefl₁_ne_zero_of_mem_polytorus hp (polydiscChar_mem_polytorus θp_min)))
  have hm₂'_pos : 0 < m₂' := lt_of_lt_of_le hm₁'_pos (hmin_p (Set.mem_univ θp_max))
  let q := iteratedDenom p c N
  have hB₁q_ne : ∀ ξ' ∈ polytorus (Fin 1), eval ξ' (sliceRefl₁ q) ≠ 0 := fun ξ' hξ h0 ↦ by
    have hn := norm_eval_sliceRefl₁_polytorus q hξ
    rw [h0, norm_zero] at hn
    exact eval_slicePoly₁_iteratedDenom_ne_zero_of_mem_polytorus hp hc hN hfull
      (fun w _ ↦ sliceMatrix_pow_ne_zero_of_hasFullPolydegree_bidisc hfull (Fin.init w))
      hξ (norm_eq_zero.mp hn.symm)
  have hcont_q : Continuous (fun θ' : Fin 1 → AddCircle (1 : ℝ) ↦
      ‖eval (polydiscChar θ') (sliceRefl₁ q)‖ ^ 2) :=
    ((continuous_eval (sliceRefl₁ q)).comp (continuous_polydiscChar 1)).norm.pow 2
  obtain ⟨θq_min, _, hmin_q⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont_q.continuousOn
  obtain ⟨θq_max, _, hmax_q⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont_q.continuousOn
  let m₁ : ℝ := ‖eval (polydiscChar θq_min) (sliceRefl₁ q)‖ ^ 2
  let m₂ : ℝ := ‖eval (polydiscChar θq_max) (sliceRefl₁ q)‖ ^ 2
  have hm₁_pos : 0 < m₁ :=
    sq_pos_of_pos (norm_pos_iff.mpr (hB₁q_ne _ (polydiscChar_mem_polytorus θq_min)))
  have hm₂_pos : 0 < m₂ := lt_of_lt_of_le hm₁_pos (hmin_q (Set.mem_univ θq_max))
  let a₁ : ℝ := c₁ * m₁'
  let a₂ : ℝ := c₂ * m₂'
  have ha₁ : 0 < a₁ := mul_pos hc₁ hm₁'_pos
  have ha₂ : 0 < a₂ := mul_pos hc₂ hm₂'_pos
  rw [hasContactOrderAt_iff]
  refine ⟨a₁ ^ N / m₂, a₂ ^ N / m₁, ε, div_pos (pow_pos ha₁ N) hm₂_pos,
    div_pos (pow_pos ha₂ N) hm₁_pos, hε, fun t ht ↦ ?_⟩
  let θt : Fin 1 → AddCircle (1 : ℝ) := θ₀ + fun _ ↦ (t : AddCircle (1 : ℝ))
  have hchar : (fun _ : Fin 1 ↦ PolydiscHardyCore.circleChar (θ₀ 0 + (t : AddCircle (1 : ℝ)))) =
      polydiscChar θt := by
    ext i; rw [Subsingleton.elim i 0]; simp [θt]
  have hBp_ne : eval (polydiscChar θt) (sliceRefl₁ p) ≠ 0 :=
    eval_sliceRefl₁_ne_zero_of_mem_polytorus hp (polydiscChar_mem_polytorus θt)
  have hBp_lo : m₁' ≤ ‖eval (polydiscChar θt) (sliceRefl₁ p)‖ ^ 2 := hmin_p (Set.mem_univ θt)
  have hBp_hi : ‖eval (polydiscChar θt) (sliceRefl₁ p)‖ ^ 2 ≤ m₂' := hmax_p (Set.mem_univ θt)
  have hBp_pos : 0 < ‖eval (polydiscChar θt) (sliceRefl₁ p)‖ ^ 2 :=
    lt_of_lt_of_le hm₁'_pos hBp_lo
  have h1sub_p : 1 - ‖sliceZeroPole p (polydiscChar θt)‖ ^ 2 =
      ‖sliceDet p c (polydiscChar θt)‖ / ‖eval (polydiscChar θt) (sliceRefl₁ p)‖ ^ 2 := by
    rw [one_sub_norm_sq_sliceZeroPole p hBp_ne,
      norm_sliceDet_eq_polytorus_of_isStable hp.2.1 hp.2.2.2.1.le c (polydiscChar_mem_polytorus θt),
      hc, one_mul]
  obtain ⟨hbd_lo, hbd_hi⟩ := hbd t ht
  rw [hchar, h1sub_p] at hbd_lo hbd_hi
  have hdetp_lo : a₁ * |t| ^ (2 * K) ≤ ‖sliceDet p c (polydiscChar θt)‖ := by
    have hmul := mul_le_mul_of_nonneg_right hbd_lo hBp_pos.le
    rw [div_mul_cancel₀ _ hBp_pos.ne'] at hmul
    calc a₁ * |t| ^ (2 * K) = (c₁ * |t| ^ (2 * K)) * m₁' := by dsimp [a₁]; ring
      _ ≤ (c₁ * |t| ^ (2 * K)) * ‖eval (polydiscChar θt) (sliceRefl₁ p)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hBp_lo (by positivity)
      _ ≤ ‖sliceDet p c (polydiscChar θt)‖ := hmul
  have hdetp_hi : ‖sliceDet p c (polydiscChar θt)‖ ≤ a₂ * |t| ^ (2 * K) := by
    have hmul := mul_le_mul_of_nonneg_right hbd_hi hBp_pos.le
    rw [div_mul_cancel₀ _ hBp_pos.ne'] at hmul
    calc ‖sliceDet p c (polydiscChar θt)‖
        ≤ (c₂ * |t| ^ (2 * K)) * ‖eval (polydiscChar θt) (sliceRefl₁ p)‖ ^ 2 := hmul
      _ ≤ (c₂ * |t| ^ (2 * K)) * m₂' := mul_le_mul_of_nonneg_left hBp_hi (by positivity)
      _ = a₂ * |t| ^ (2 * K) := by dsimp [a₂]; ring
  have hpow_exp : (|t| ^ (2 * K)) ^ N = |t| ^ (2 * (N * K)) := by
    rw [← pow_mul, show 2 * K * N = 2 * (N * K) by ring]
  have hdetq_eq : ‖sliceDet q (c ^ N) (polydiscChar θt)‖ =
      ‖sliceDet p c (polydiscChar θt)‖ ^ N := by
    dsimp [q]
    rw [sliceDet_iteratedDenom_eq_pow hc hfull'.2.1, norm_pow]
  have hdetq_lo : a₁ ^ N * |t| ^ (2 * (N * K)) ≤ ‖sliceDet q (c ^ N) (polydiscChar θt)‖ := by
    rw [hdetq_eq, ← hpow_exp, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hdetp_lo N
  have hdetq_hi : ‖sliceDet q (c ^ N) (polydiscChar θt)‖ ≤ a₂ ^ N * |t| ^ (2 * (N * K)) := by
    rw [hdetq_eq, ← hpow_exp, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hdetp_hi N
  have hBq_ne : eval (polydiscChar θt) (sliceRefl₁ q) ≠ 0 :=
    hB₁q_ne _ (polydiscChar_mem_polytorus θt)
  have hBq_lo : m₁ ≤ ‖eval (polydiscChar θt) (sliceRefl₁ q)‖ ^ 2 := hmin_q (Set.mem_univ θt)
  have hBq_hi : ‖eval (polydiscChar θt) (sliceRefl₁ q)‖ ^ 2 ≤ m₂ := hmax_q (Set.mem_univ θt)
  have hBq_pos : 0 < ‖eval (polydiscChar θt) (sliceRefl₁ q)‖ ^ 2 :=
    lt_of_lt_of_le hm₁_pos hBq_lo
  have h1sub_q : 1 - ‖sliceZeroPole q (polydiscChar θt)‖ ^ 2 =
      ‖sliceDet q (c ^ N) (polydiscChar θt)‖ / ‖eval (polydiscChar θt) (sliceRefl₁ q)‖ ^ 2 := by
    rw [one_sub_norm_sq_sliceZeroPole q hBq_ne,
      norm_sliceDet_eq_polytorus_of_isStable (isStableOnPolydisc_iteratedDenom hp hc N)
        hfull'.2.2.le (c ^ N) (polydiscChar_mem_polytorus θt),
      hcN, one_mul]
  change _ ≤ 1 - ‖sliceZeroPole q _‖ ^ 2 ∧ 1 - ‖sliceZeroPole q _‖ ^ 2 ≤ _
  rw [hchar, h1sub_q]
  constructor
  · calc (a₁ ^ N / m₂) * |t| ^ (2 * (N * K))
        = (a₁ ^ N * |t| ^ (2 * (N * K))) / m₂ := by ring
      _ ≤ ‖sliceDet q (c ^ N) (polydiscChar θt)‖ / m₂ :=
          div_le_div_of_nonneg_right hdetq_lo hm₂_pos.le
      _ ≤ ‖sliceDet q (c ^ N) (polydiscChar θt)‖ / ‖eval (polydiscChar θt) (sliceRefl₁ q)‖ ^ 2 :=
          div_le_div_of_nonneg_left (norm_nonneg _) hBq_pos hBq_hi
  · calc ‖sliceDet q (c ^ N) (polydiscChar θt)‖ / ‖eval (polydiscChar θt) (sliceRefl₁ q)‖ ^ 2
        ≤ (a₂ ^ N * |t| ^ (2 * (N * K))) / ‖eval (polydiscChar θt) (sliceRefl₁ q)‖ ^ 2 :=
          div_le_div_of_nonneg_right hdetq_hi hBq_pos.le
      _ ≤ (a₂ ^ N * |t| ^ (2 * (N * K))) / m₁ :=
          div_le_div_of_nonneg_left (by positivity) hm₁_pos hBq_lo
      _ = (a₂ ^ N / m₁) * |t| ^ (2 * (N * K)) := by ring

/-- Pointwise contact order and local $z_2$-derivative integrability index scaling at a boundary
singularity `ζ` of `ratInner p c 0` with contact order `2 * K`. -/
theorem localDerivIntegrabilityIndex_iteratedSliceFun_of_contactOrder
    {p : MvPolynomial (Fin 2) ℂ} (hirr : Irreducible p) (hstab : p.IsStableOnPolydisc)
    (hator : p.IsAtoral) (hdeg : p.degreeOf (Fin.last 1) = 1) {c : ℂ} (hc : ‖c‖ = 1)
    {N : ℕ} (hN : 1 ≤ N) (hfull : HasFullPolydegree p c N)
    {ζ : Fin 2 → ℂ} (hζ : ζ ∈ polydiscSingularitySet (ratInner p c 0))
    {K : ℕ} (hK : contactOrder p ζ = 2 * K) :
    contactOrder (iteratedDenom p c N) ζ = 2 * (N * K) ∧
      localDerivIntegrabilityIndex (iteratedSliceFun (ratInner p c 0) N) ζ =
        ((1 + 1 / ((2 * (N * K) : ℕ) : ℝ) : ℝ) : EReal) := by
  have hp := isFiniteSingularityPoly_of_bidisc_nonempty hirr hstab hator hdeg hc ⟨ζ, hζ⟩
  refine ⟨?_, ?_⟩
  · rw [contactOrder_iteratedDenom_eq_mul hirr hator hdeg hc hfull ζ, hK]
    ring
  · have hidx := localDerivIntegrabilityIndex_eq_one_add_inv_contactOrder hp hc hζ
    rw [hK] at hidx
    have hres := localDerivIntegrabilityIndex_iteratedSliceFun_bidisc hp hc hN hfull hζ
      (qStar := 1 / ((2 * K : ℕ) : ℝ)) (by positivity) hidx
    rw [hres, EReal.coe_eq_coe_iff]
    congr 1
    push_cast
    rw [div_div]
    ring_nf

/-- **Bidisc contact order scaling under full-polydegree iteration**: for any irreducible,
polydisc-stable, atoral bidegree `(n₁, 1)` polynomial `p`, `‖c‖ = 1`, `1 ≤ N`, and
`HasFullPolydegree p c N`, if `ratInner p c 0` has `s` boundary singularities
`ζ : Fin s ↪ Fin 2 → ℂ` (including `s = 0`) with contact orders `2 * K j`, then
`iteratedSliceFun (ratInner p c 0) N` has the exact same `s` singularities, each with `1 ≤ K j`,
algebraic contact order `2 * (N * K j)`, analytic contact order
`HasContactOrderAt (iteratedDenom p c N) (θ₀ 0) (2 * (N * K j))`, and local $z_2$-derivative
integrability index `1 + 1 / (2 * N * K j)`. -/
theorem cor_thm_2main_bidisc {p : MvPolynomial (Fin 2) ℂ} (hirr : Irreducible p)
    (hstab : p.IsStableOnPolydisc) (hator : p.IsAtoral) (hdeg : p.degreeOf (Fin.last 1) = 1)
    {c : ℂ} (hc : ‖c‖ = 1) {N : ℕ} (hN : 1 ≤ N) (hfull : HasFullPolydegree p c N)
    {s : ℕ} (ζ : Fin s ↪ Fin 2 → ℂ)
    (h_range : Set.range ζ = polydiscSingularitySet (ratInner p c 0))
    (K : Fin s → ℕ) (hK : ∀ j : Fin s, contactOrder p (ζ j) = 2 * K j) :
    Set.range ζ = polydiscSingularitySet (iteratedSliceFun (ratInner p c 0) N) ∧
      (polydiscSingularitySet (iteratedSliceFun (ratInner p c 0) N)).ncard = s ∧
      ∀ j : Fin s, 1 ≤ K j ∧
        contactOrder (iteratedDenom p c N) (ζ j) = 2 * (N * K j) ∧
        (∀ θ₀ : Fin 1 → AddCircle (1 : ℝ), ∀ η : ℂ,
          Fin.snoc (polydiscChar θ₀) η = ζ j →
            HasContactOrderAt (iteratedDenom p c N) (θ₀ 0) (2 * (N * K j))) ∧
        localDerivIntegrabilityIndex (iteratedSliceFun (ratInner p c 0) N) (ζ j) =
          ((1 + 1 / ((2 * (N * K j) : ℕ) : ℝ) : ℝ) : EReal) := by
  have hsing_eq : polydiscSingularitySet (iteratedSliceFun (ratInner p c 0) N) =
      polydiscSingularitySet (ratInner p c 0) :=
    polydiscSingularitySet_iteratedSliceFun_eq_bidisc_of_irreducible
      hirr hstab hator hdeg hc hN hfull
  have hrange_iter : Set.range ζ = polydiscSingularitySet (iteratedSliceFun (ratInner p c 0) N) :=
    h_range.trans hsing_eq.symm
  refine ⟨hrange_iter, ?_, fun j ↦ ?_⟩
  · rw [← hrange_iter, Set.ncard_range_of_injective ζ.injective, Nat.card_fin]
  · have hj : ζ j ∈ polydiscSingularitySet (ratInner p c 0) :=
      h_range ▸ Set.mem_range_self j
    have hp := isFiniteSingularityPoly_of_bidisc_nonempty hirr hstab hator hdeg hc ⟨ζ j, hj⟩
    obtain ⟨K₀, hK₀_pos, hK₀_eq⟩ := exists_pos_two_mul_contactOrder hp hc hj
    have hKj_pos : 1 ≤ K j := by
      have h2 := (hK j).symm.trans hK₀_eq
      omega
    obtain ⟨hco, hidx⟩ := localDerivIntegrabilityIndex_iteratedSliceFun_of_contactOrder
      hirr hstab hator hdeg hc hN hfull hj (hK j)
    refine ⟨hKj_pos, hco, fun θ₀ η hsnoc ↦ ?_, hidx⟩
    exact hasContactOrderAt_iteratedDenom hirr hstab hator hdeg hc hN hfull hj hsnoc (hK j)

/-- Existence of a finite singularity enumeration `(s, ζ, K)` (with `s = 0` when the boundary
singularity set is empty) satisfying the full contact-order and integrability scaling conclusion. -/
theorem exists_singularity_enumeration_cor_thm_2main_bidisc {p : MvPolynomial (Fin 2) ℂ}
    (hirr : Irreducible p) (hstab : p.IsStableOnPolydisc) (hator : p.IsAtoral)
    (hdeg : p.degreeOf (Fin.last 1) = 1) {c : ℂ} (hc : ‖c‖ = 1) {N : ℕ} (hN : 1 ≤ N)
    (hfull : HasFullPolydegree p c N) :
    ∃ (s : ℕ) (ζ : Fin s ↪ Fin 2 → ℂ) (K : Fin s → ℕ),
      Set.range ζ = polydiscSingularitySet (ratInner p c 0) ∧
        (∀ j : Fin s, contactOrder p (ζ j) = 2 * K j) ∧
        Set.range ζ = polydiscSingularitySet (iteratedSliceFun (ratInner p c 0) N) ∧
        (polydiscSingularitySet (iteratedSliceFun (ratInner p c 0) N)).ncard = s ∧
        ∀ j : Fin s, 1 ≤ K j ∧
          contactOrder (iteratedDenom p c N) (ζ j) = 2 * (N * K j) ∧
          (∀ θ₀ : Fin 1 → AddCircle (1 : ℝ), ∀ η : ℂ,
            Fin.snoc (polydiscChar θ₀) η = ζ j →
              HasContactOrderAt (iteratedDenom p c N) (θ₀ 0) (2 * (N * K j))) ∧
          localDerivIntegrabilityIndex (iteratedSliceFun (ratInner p c 0) N) (ζ j) =
            ((1 + 1 / ((2 * (N * K j) : ℕ) : ℝ) : ℝ) : EReal) := by
  have hfin : (polydiscSingularitySet (ratInner p c 0)).Finite :=
    finite_polydiscSingularitySet_of_bidisc hirr hstab hator hdeg hc
  let s : ℕ := (polydiscSingularitySet (ratInner p c 0)).ncard
  let e : polydiscSingularitySet (ratInner p c 0) ≃ Fin s := hfin.equivFin
  let ζ : Fin s ↪ Fin 2 → ℂ :=
    ⟨fun j ↦ (e.symm j : Fin 2 → ℂ), fun j₁ j₂ h ↦ e.symm.injective (Subtype.ext h)⟩
  have hrange : Set.range ζ = polydiscSingularitySet (ratInner p c 0) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩; exact (e.symm j).2
    · intro hx; exact ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩
  have hK_ex : ∀ j : Fin s, ∃ k : ℕ, 1 ≤ k ∧ contactOrder p (ζ j) = 2 * k := fun j ↦ by
    have hj : ζ j ∈ polydiscSingularitySet (ratInner p c 0) := hrange ▸ Set.mem_range_self j
    have hp := isFiniteSingularityPoly_of_bidisc_nonempty hirr hstab hator hdeg hc ⟨ζ j, hj⟩
    exact exists_pos_two_mul_contactOrder hp hc hj
  choose K hK_spec using hK_ex
  have hK : ∀ j : Fin s, contactOrder p (ζ j) = 2 * K j := fun j ↦ (hK_spec j).2
  obtain ⟨hrange_iter, hncard, hpt⟩ :=
    cor_thm_2main_bidisc hirr hstab hator hdeg hc hN hfull ζ hrange K hK
  exact ⟨s, ζ, K, hrange, hK, hrange_iter, hncard, hpt⟩

end ContactScaling

end Papers.arxiv_2207_08961
