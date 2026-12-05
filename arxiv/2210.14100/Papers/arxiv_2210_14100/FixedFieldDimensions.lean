module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, Jessica Claridge, "The
   Capacity of a Finite Field Matrix Channel", arXiv:2210.14100,
   https://arxiv.org/abs/2210.14100, DOI: https://doi.org/10.1109/tit.2025.3536077. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14100.FixedFieldSubspace

/-!
# Fixed-Field Generic Matrix Dimensions (`arXiv:2210.14100`, Section 7, Lemma 12)

This module formalizes Lemma 12 from Section 7 of Simon R. Blackburn and Jessica Claridge, *The
Capacity of a Finite
Field Matrix Channel* (`arXiv:2210.14100`), together with the refined three-condition joint
concentration event for $\mathrm{rank}(Y)$, $\dim(\mathrm{row}(X) \cap \mathrm{row}(Y))$, and
their difference $\mathrm{rank}(Y) - \dim(\mathrm{row}(X) \cap \mathrm{row}(Y))$ established by
the event $E_0$ in the proof of Lemma 12.

## Main declarations

- `probQFixedGenericRefined`, `probQFixedGenericRefined_def`,
  `probQFixedGenericRefined_eq_toOuterMeasure`, `probQFixedGenericRefined_eq_card_div`,
  `probQFixedGenericRefined_le_one`: probability of the refined three-condition event under the
  uniform product law on rank-$k$ inputs, rank-$t$ noise matrices, and $\mathrm{GL}_n(F)$.
- `probQFixedGenericDimensions`, `probQFixedGenericDimensions_def`,
  `probQFixedGenericDimensions_eq_toOuterMeasure`, `probQFixedGenericDimensions_eq_card_div`,
  `probQFixedGenericDimensions_le_one`: probability of the two-condition generic-dimensions event.
- `probQFixedGenericRefined_le_probQFixedGenericDimensions`: event inclusion and monotonicity
  whenever $|F|^9 < \ell$.
- `one_sub_inv_pow_three_lt_probQFixedGenericRefined`,
  `one_sub_inv_pow_three_lt_probQFixedGenericDimensions`,
  `lem_qfixed_generic_dimensions_refined`, `lem_qfixed_generic_dimensions`: strict
  $> 1 - \ell^{-3}$ lower bounds over arbitrary finite fields and in the Section 7 prime-power
  scaling regime.
- `exists_fixed_q_dimensions_witness`: joint non-vacuity witness on the intended Section 7 domain.

## Source correspondence

- `main.tex`:
  - , ,
    : `probQFixedGenericRefined`,
    `probQFixedGenericRefined_def`, `probQFixedGenericDimensions`,
    `probQFixedGenericDimensions_def`,
    `probQFixedGenericRefined_le_probQFixedGenericDimensions`,
    `one_sub_inv_pow_three_lt_probQFixedGenericRefined`,
    `one_sub_inv_pow_three_lt_probQFixedGenericDimensions`,
    `lem_qfixed_generic_dimensions_refined`, `lem_qfixed_generic_dimensions`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_14100

open Filter Topology
open scoped BigOperators ENNReal Matrix

section GenericMatrixDimensions

private noncomputable local instance instFintypeGLFixed {n : ℕ} {F : Type*}
    [CommRing F] [Fintype F] : Fintype (Matrix.GeneralLinearGroup (Fin n) F) :=
  Fintype.ofFinite _

private local instance instNonemptyGLFixed {n : ℕ} {F : Type*} [CommRing F] :
    Nonempty (Matrix.GeneralLinearGroup (Fin n) F) :=
  ⟨1⟩

private lemma intCast_natFloor_and_le {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {ℓ : ℕ} (hℓ0 : 0 < ℓ) :
    ((⌊α * (ℓ : ℝ)⌋₊ : ℕ) : ℤ) = ⌊α * (ℓ : ℝ)⌋ ∧ ⌊α * (ℓ : ℝ)⌋₊ ≤ ℓ := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ0
  exact ⟨Int.natCast_floor_eq_floor (mul_pos hα.1 hℓ_pos).le,
    Nat.floor_le_of_le (by nlinarith [hα.2])⟩

private lemma toReal_toOuterMeasure_uniformFintype {α : Type*} [Fintype α] [Nonempty α]
    (s : Set α) [DecidablePred (· ∈ s)] :
    ((PMF.uniformFintype α).toOuterMeasure s).toReal =
      ((Finset.univ.filter (· ∈ s)).card : ℝ) / (Fintype.card α : ℝ) := by
  have hsum : (PMF.uniformFintype α).toOuterMeasure s =
      ((Finset.univ.filter (· ∈ s)).card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    have hind : (∑ x : α, s.indicator (PMF.uniformFintype α) x) =
        ∑ x ∈ Finset.univ.filter (· ∈ s), (Fintype.card α : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by by_cases hxs : x ∈ s <;> simp [hxs]
    rw [hind, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]

private lemma natCard_subtype_congr_equiv {α β : Type*} (e : α ≃ β)
    (P : α → Prop) (Q : β → Prop) (hPQ : ∀ a, P a ↔ Q (e a)) :
    Nat.card {a // P a} = Nat.card {b // Q b} :=
  Nat.card_congr
    { toFun := fun ⟨a, ha⟩ ↦ ⟨e a, (hPQ a).mp ha⟩
      invFun := fun ⟨b, hb⟩ ↦ ⟨e.symm b, (hPQ (e.symm b)).mpr (by rwa [e.apply_symm_apply])⟩
      left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (e.symm_apply_apply a)
      right_inv := fun ⟨b, _⟩ ↦ Subtype.ext (e.apply_symm_apply b) }

/-- Probability under the uniform product distribution on triples $(X, W, A) \in
\{X \in M_{n \times m}(F) \mid \mathrm{rank}(X) = k\} \times
\{W \in M_{n \times m}(F) \mid \mathrm{rank}(W) = t\} \times \mathrm{GL}_n(F)$, with
$Y = A(X + W)$, $\delta = k + t - m$, $r = \min\{t + k, \min\{n, m\}\}$,
$s = \min\{k, n - (t - \delta)\}$, $w_1 = 3\sqrt{\log_{|F|} \ell}$, and
$w_2 = 12 \log_{|F|} \ell + w_1$, that simultaneously $\mathrm{rank}(Y) \in [r - w_2, r]$,
$\dim_F(\mathrm{row}(X) \cap \mathrm{row}(Y)) \in [s - w_2, s + w_1]$, and
$\mathrm{rank}(Y) - \dim_F(\mathrm{row}(X) \cap \mathrm{row}(Y)) \in
[t - \delta - w_1, t - \delta]$. -/
noncomputable def probQFixedGenericRefined (F : Type*) [Field F] [Fintype F]
    (n m k t : ℕ) (hk : k ≤ min n m) (ht : t ≤ min n m) (ℓ : ℕ) : ℝ :=
  ((@PMF.uniformFintype
      ({X : Matrix (Fin n) (Fin m) F // X.rank = k} ×
        {W : Matrix (Fin n) (Fin m) F // W.rank = t} × Matrix.GeneralLinearGroup (Fin n) F)
      (@instFintypeProd _ _ inferInstance
        (@instFintypeProd _ _ inferInstance
          (Fintype.ofFinite (Matrix.GeneralLinearGroup (Fin n) F))))
      (@instNonemptyProd _ _ (nonempty_matrix_rank_eq hk)
        (@instNonemptyProd _ _ (nonempty_matrix_rank_eq ht) ⟨1⟩))).toOuterMeasure
    {p | let Y := (p.2.2 : Matrix (Fin n) (Fin n) F) * (p.1.1 + p.2.1.1)
      let w1 := 3 * Real.sqrt (Real.logb (Fintype.card F) ℓ)
      let w2 := 12 * Real.logb (Fintype.card F) ℓ + w1
      (Y.rank : ℝ) ∈ Set.Icc (((min (t + k) (min n m) : ℕ) : ℝ) - w2)
          ((min (t + k) (min n m) : ℕ) : ℝ) ∧
        (Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ) ∈
          Set.Icc (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) - w2)
            (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) + w1) ∧
        ((Y.rank : ℝ) - (Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ)) ∈
          Set.Icc (((t - (k + t - m) : ℕ) : ℝ) - w1) ((t - (k + t - m) : ℕ) : ℝ)}).toReal

/-- Definitional unfolding of `probQFixedGenericRefined`. -/
theorem probQFixedGenericRefined_def (F : Type*) [Field F] [Fintype F]
    (n m k t : ℕ) (hk : k ≤ min n m) (ht : t ≤ min n m) (ℓ : ℕ) :
    probQFixedGenericRefined F n m k t hk ht ℓ =
      ((@PMF.uniformFintype
          ({X : Matrix (Fin n) (Fin m) F // X.rank = k} ×
            {W : Matrix (Fin n) (Fin m) F // W.rank = t} × Matrix.GeneralLinearGroup (Fin n) F)
          (@instFintypeProd _ _ inferInstance
            (@instFintypeProd _ _ inferInstance
              (Fintype.ofFinite (Matrix.GeneralLinearGroup (Fin n) F))))
          (@instNonemptyProd _ _ (nonempty_matrix_rank_eq hk)
            (@instNonemptyProd _ _ (nonempty_matrix_rank_eq ht) ⟨1⟩))).toOuterMeasure
        {p | let Y := (p.2.2 : Matrix (Fin n) (Fin n) F) * (p.1.1 + p.2.1.1)
          let w1 := 3 * Real.sqrt (Real.logb (Fintype.card F) ℓ)
          let w2 := 12 * Real.logb (Fintype.card F) ℓ + w1
          (Y.rank : ℝ) ∈ Set.Icc (((min (t + k) (min n m) : ℕ) : ℝ) - w2)
              ((min (t + k) (min n m) : ℕ) : ℝ) ∧
            (Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ) ∈
              Set.Icc (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) - w2)
                (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) + w1) ∧
            ((Y.rank : ℝ) - (Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ)) ∈
              Set.Icc (((t - (k + t - m) : ℕ) : ℝ) - w1) ((t - (k + t - m) : ℕ) : ℝ)}).toReal := by
  rfl

/-- Instance-independent `PMF.uniformFintype` unfolding of `probQFixedGenericRefined`. -/
theorem probQFixedGenericRefined_eq_toOuterMeasure (F : Type*) [Field F] [Fintype F]
    (n m k t : ℕ) (hk : k ≤ min n m) (ht : t ≤ min n m) (ℓ : ℕ)
    [ft : Fintype ({X : Matrix (Fin n) (Fin m) F // X.rank = k} ×
      {W : Matrix (Fin n) (Fin m) F // W.rank = t} × Matrix.GeneralLinearGroup (Fin n) F)]
    [ne : Nonempty ({X : Matrix (Fin n) (Fin m) F // X.rank = k} ×
      {W : Matrix (Fin n) (Fin m) F // W.rank = t} × Matrix.GeneralLinearGroup (Fin n) F)] :
    probQFixedGenericRefined F n m k t hk ht ℓ =
      ((@PMF.uniformFintype _ ft ne).toOuterMeasure
        {p | let Y := (p.2.2 : Matrix (Fin n) (Fin n) F) * (p.1.1 + p.2.1.1)
          let w1 := 3 * Real.sqrt (Real.logb (Fintype.card F) ℓ)
          let w2 := 12 * Real.logb (Fintype.card F) ℓ + w1
          (Y.rank : ℝ) ∈ Set.Icc (((min (t + k) (min n m) : ℕ) : ℝ) - w2)
              ((min (t + k) (min n m) : ℕ) : ℝ) ∧
            (Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ) ∈
              Set.Icc (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) - w2)
                (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) + w1) ∧
            ((Y.rank : ℝ) - (Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ)) ∈
              Set.Icc (((t - (k + t - m) : ℕ) : ℝ) - w1) ((t - (k + t - m) : ℕ) : ℝ)}).toReal := by
  rw [probQFixedGenericRefined_def]; congr!

/-- Finite-cardinality ratio representation of `probQFixedGenericRefined`. -/
theorem probQFixedGenericRefined_eq_card_div (F : Type*) [Field F] [Fintype F]
    (n m k t : ℕ) (hk : k ≤ min n m) (ht : t ≤ min n m) (ℓ : ℕ)
    [ft : Fintype ({X : Matrix (Fin n) (Fin m) F // X.rank = k} ×
      {W : Matrix (Fin n) (Fin m) F // W.rank = t} × Matrix.GeneralLinearGroup (Fin n) F)]
    [DecidablePred fun p : {X : Matrix (Fin n) (Fin m) F // X.rank = k} ×
        {W : Matrix (Fin n) (Fin m) F // W.rank = t} × Matrix.GeneralLinearGroup (Fin n) F ↦
      let Y := (p.2.2 : Matrix (Fin n) (Fin n) F) * (p.1.1 + p.2.1.1)
      let w1 := 3 * Real.sqrt (Real.logb (Fintype.card F) ℓ)
      let w2 := 12 * Real.logb (Fintype.card F) ℓ + w1
      (Y.rank : ℝ) ∈ Set.Icc (((min (t + k) (min n m) : ℕ) : ℝ) - w2)
          ((min (t + k) (min n m) : ℕ) : ℝ) ∧
        (Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ) ∈
          Set.Icc (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) - w2)
            (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) + w1) ∧
        ((Y.rank : ℝ) - (Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ)) ∈
          Set.Icc (((t - (k + t - m) : ℕ) : ℝ) - w1) ((t - (k + t - m) : ℕ) : ℝ)] :
    probQFixedGenericRefined F n m k t hk ht ℓ =
      ((Finset.univ.filter fun p : {X : Matrix (Fin n) (Fin m) F // X.rank = k} ×
          {W : Matrix (Fin n) (Fin m) F // W.rank = t} × Matrix.GeneralLinearGroup (Fin n) F ↦
        let Y := (p.2.2 : Matrix (Fin n) (Fin n) F) * (p.1.1 + p.2.1.1)
        let w1 := 3 * Real.sqrt (Real.logb (Fintype.card F) ℓ)
        let w2 := 12 * Real.logb (Fintype.card F) ℓ + w1
        (Y.rank : ℝ) ∈ Set.Icc (((min (t + k) (min n m) : ℕ) : ℝ) - w2)
            ((min (t + k) (min n m) : ℕ) : ℝ) ∧
          (Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ) ∈
            Set.Icc (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) - w2)
              (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) + w1) ∧
          ((Y.rank : ℝ) - (Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ)) ∈
            Set.Icc (((t - (k + t - m) : ℕ) : ℝ) - w1) ((t - (k + t - m) : ℕ) : ℝ)).card : ℝ) /
        (Fintype.card ({X : Matrix (Fin n) (Fin m) F // X.rank = k} ×
          {W : Matrix (Fin n) (Fin m) F // W.rank = t} ×
          Matrix.GeneralLinearGroup (Fin n) F) : ℝ) := by
  let ne : Nonempty ({X : Matrix (Fin n) (Fin m) F // X.rank = k} ×
      {W : Matrix (Fin n) (Fin m) F // W.rank = t} × Matrix.GeneralLinearGroup (Fin n) F) :=
    @instNonemptyProd _ _ (nonempty_matrix_rank_eq hk)
      (@instNonemptyProd _ _ (nonempty_matrix_rank_eq ht) ⟨1⟩)
  rw [probQFixedGenericRefined_eq_toOuterMeasure (ft := ft) (ne := ne)]
  exact toReal_toOuterMeasure_uniformFintype _

/-- `probQFixedGenericRefined` is bounded above by $1$. -/
theorem probQFixedGenericRefined_le_one (F : Type*) [Field F] [Fintype F]
    (n m k t : ℕ) (hk : k ≤ min n m) (ht : t ≤ min n m) (ℓ : ℕ) :
    probQFixedGenericRefined F n m k t hk ht ℓ ≤ 1 := by
  classical
  let _ : Nonempty ({X : Matrix (Fin n) (Fin m) F // X.rank = k} ×
      {W : Matrix (Fin n) (Fin m) F // W.rank = t} × Matrix.GeneralLinearGroup (Fin n) F) :=
    @instNonemptyProd _ _ (nonempty_matrix_rank_eq hk)
      (@instNonemptyProd _ _ (nonempty_matrix_rank_eq ht) ⟨1⟩)
  rw [probQFixedGenericRefined_eq_card_div, div_le_one (by positivity)]
  exact_mod_cast Finset.card_filter_le Finset.univ _

/-- Probability under the uniform product distribution on triples $(X, W, A) \in
\{X \in M_{n \times m}(F) \mid \mathrm{rank}(X) = k\} \times
\{W \in M_{n \times m}(F) \mid \mathrm{rank}(W) = t\} \times \mathrm{GL}_n(F)$, with
$Y = A(X + W)$, $\delta = k + t - m$, $r = \min\{t + k, \min\{n, m\}\}$,
$s = \min\{k, n - (t - \delta)\}$, and $f = 13 \log_{|F|} \ell$, that
$\mathrm{rank}(Y) \in [r - f, r]$ and
$\dim_F(\mathrm{row}(X) \cap \mathrm{row}(Y)) \in [s - f, s + f]$. -/
noncomputable def probQFixedGenericDimensions (F : Type*) [Field F] [Fintype F]
    (n m k t : ℕ) (hk : k ≤ min n m) (ht : t ≤ min n m) (ℓ : ℕ) : ℝ :=
  ((@PMF.uniformFintype
      ({X : Matrix (Fin n) (Fin m) F // X.rank = k} ×
        {W : Matrix (Fin n) (Fin m) F // W.rank = t} × Matrix.GeneralLinearGroup (Fin n) F)
      (@instFintypeProd _ _ inferInstance
        (@instFintypeProd _ _ inferInstance
          (Fintype.ofFinite (Matrix.GeneralLinearGroup (Fin n) F))))
      (@instNonemptyProd _ _ (nonempty_matrix_rank_eq hk)
        (@instNonemptyProd _ _ (nonempty_matrix_rank_eq ht) ⟨1⟩))).toOuterMeasure
    {p | let Y := (p.2.2 : Matrix (Fin n) (Fin n) F) * (p.1.1 + p.2.1.1)
      let f := 13 * Real.logb (Fintype.card F) ℓ
      (Y.rank : ℝ) ∈ Set.Icc (((min (t + k) (min n m) : ℕ) : ℝ) - f)
          ((min (t + k) (min n m) : ℕ) : ℝ) ∧
        (Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ) ∈
          Set.Icc (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) - f)
            (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) + f)}).toReal

/-- Definitional unfolding of `probQFixedGenericDimensions`. -/
theorem probQFixedGenericDimensions_def (F : Type*) [Field F] [Fintype F]
    (n m k t : ℕ) (hk : k ≤ min n m) (ht : t ≤ min n m) (ℓ : ℕ) :
    probQFixedGenericDimensions F n m k t hk ht ℓ =
      ((@PMF.uniformFintype
          ({X : Matrix (Fin n) (Fin m) F // X.rank = k} ×
            {W : Matrix (Fin n) (Fin m) F // W.rank = t} × Matrix.GeneralLinearGroup (Fin n) F)
          (@instFintypeProd _ _ inferInstance
            (@instFintypeProd _ _ inferInstance
              (Fintype.ofFinite (Matrix.GeneralLinearGroup (Fin n) F))))
          (@instNonemptyProd _ _ (nonempty_matrix_rank_eq hk)
            (@instNonemptyProd _ _ (nonempty_matrix_rank_eq ht) ⟨1⟩))).toOuterMeasure
        {p | let Y := (p.2.2 : Matrix (Fin n) (Fin n) F) * (p.1.1 + p.2.1.1)
          let f := 13 * Real.logb (Fintype.card F) ℓ
          (Y.rank : ℝ) ∈ Set.Icc (((min (t + k) (min n m) : ℕ) : ℝ) - f)
              ((min (t + k) (min n m) : ℕ) : ℝ) ∧
            (Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ) ∈
              Set.Icc (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) - f)
                (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) + f)}).toReal := by
  rfl

/-- Instance-independent `PMF.uniformFintype` unfolding of `probQFixedGenericDimensions`. -/
theorem probQFixedGenericDimensions_eq_toOuterMeasure (F : Type*) [Field F] [Fintype F]
    (n m k t : ℕ) (hk : k ≤ min n m) (ht : t ≤ min n m) (ℓ : ℕ)
    [ft : Fintype ({X : Matrix (Fin n) (Fin m) F // X.rank = k} ×
      {W : Matrix (Fin n) (Fin m) F // W.rank = t} × Matrix.GeneralLinearGroup (Fin n) F)]
    [ne : Nonempty ({X : Matrix (Fin n) (Fin m) F // X.rank = k} ×
      {W : Matrix (Fin n) (Fin m) F // W.rank = t} × Matrix.GeneralLinearGroup (Fin n) F)] :
    probQFixedGenericDimensions F n m k t hk ht ℓ =
      ((@PMF.uniformFintype _ ft ne).toOuterMeasure
        {p | let Y := (p.2.2 : Matrix (Fin n) (Fin n) F) * (p.1.1 + p.2.1.1)
          let f := 13 * Real.logb (Fintype.card F) ℓ
          (Y.rank : ℝ) ∈ Set.Icc (((min (t + k) (min n m) : ℕ) : ℝ) - f)
              ((min (t + k) (min n m) : ℕ) : ℝ) ∧
            (Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ) ∈
              Set.Icc (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) - f)
                (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) + f)}).toReal := by
  rw [probQFixedGenericDimensions_def]; congr!

/-- Finite-cardinality ratio representation of `probQFixedGenericDimensions`. -/
theorem probQFixedGenericDimensions_eq_card_div (F : Type*) [Field F] [Fintype F]
    (n m k t : ℕ) (hk : k ≤ min n m) (ht : t ≤ min n m) (ℓ : ℕ)
    [ft : Fintype ({X : Matrix (Fin n) (Fin m) F // X.rank = k} ×
      {W : Matrix (Fin n) (Fin m) F // W.rank = t} × Matrix.GeneralLinearGroup (Fin n) F)]
    [DecidablePred fun p : {X : Matrix (Fin n) (Fin m) F // X.rank = k} ×
        {W : Matrix (Fin n) (Fin m) F // W.rank = t} × Matrix.GeneralLinearGroup (Fin n) F ↦
      let Y := (p.2.2 : Matrix (Fin n) (Fin n) F) * (p.1.1 + p.2.1.1)
      let f := 13 * Real.logb (Fintype.card F) ℓ
      (Y.rank : ℝ) ∈ Set.Icc (((min (t + k) (min n m) : ℕ) : ℝ) - f)
          ((min (t + k) (min n m) : ℕ) : ℝ) ∧
        (Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ) ∈
          Set.Icc (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) - f)
            (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) + f)] :
    probQFixedGenericDimensions F n m k t hk ht ℓ =
      ((Finset.univ.filter fun p : {X : Matrix (Fin n) (Fin m) F // X.rank = k} ×
          {W : Matrix (Fin n) (Fin m) F // W.rank = t} × Matrix.GeneralLinearGroup (Fin n) F ↦
        let Y := (p.2.2 : Matrix (Fin n) (Fin n) F) * (p.1.1 + p.2.1.1)
        let f := 13 * Real.logb (Fintype.card F) ℓ
        (Y.rank : ℝ) ∈ Set.Icc (((min (t + k) (min n m) : ℕ) : ℝ) - f)
            ((min (t + k) (min n m) : ℕ) : ℝ) ∧
          (Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ) ∈
            Set.Icc (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) - f)
              (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) + f)).card : ℝ) /
        (Fintype.card ({X : Matrix (Fin n) (Fin m) F // X.rank = k} ×
          {W : Matrix (Fin n) (Fin m) F // W.rank = t} ×
          Matrix.GeneralLinearGroup (Fin n) F) : ℝ) := by
  let ne : Nonempty ({X : Matrix (Fin n) (Fin m) F // X.rank = k} ×
      {W : Matrix (Fin n) (Fin m) F // W.rank = t} × Matrix.GeneralLinearGroup (Fin n) F) :=
    @instNonemptyProd _ _ (nonempty_matrix_rank_eq hk)
      (@instNonemptyProd _ _ (nonempty_matrix_rank_eq ht) ⟨1⟩)
  rw [probQFixedGenericDimensions_eq_toOuterMeasure (ft := ft) (ne := ne)]
  exact toReal_toOuterMeasure_uniformFintype _

/-- `probQFixedGenericDimensions` is bounded above by $1$. -/
theorem probQFixedGenericDimensions_le_one (F : Type*) [Field F] [Fintype F]
    (n m k t : ℕ) (hk : k ≤ min n m) (ht : t ≤ min n m) (ℓ : ℕ) :
    probQFixedGenericDimensions F n m k t hk ht ℓ ≤ 1 := by
  classical
  let _ : Nonempty ({X : Matrix (Fin n) (Fin m) F // X.rank = k} ×
      {W : Matrix (Fin n) (Fin m) F // W.rank = t} × Matrix.GeneralLinearGroup (Fin n) F) :=
    @instNonemptyProd _ _ (nonempty_matrix_rank_eq hk)
      (@instNonemptyProd _ _ (nonempty_matrix_rank_eq ht) ⟨1⟩)
  rw [probQFixedGenericDimensions_eq_card_div, div_le_one (by positivity)]
  exact_mod_cast Finset.card_filter_le Finset.univ _

private lemma nine_lt_logb_and_three_mul_sqrt_lt {q ℓ : ℕ}
    (hq1 : 1 < (q : ℝ)) (hℓ : (q : ℝ) ^ 9 < (ℓ : ℝ)) :
    9 < Real.logb q ℓ ∧ 3 * Real.sqrt (Real.logb q ℓ) < Real.logb q ℓ := by
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ 9 := pow_pos (by linarith) 9
  have h9 : (9 : ℝ) < Real.logb q ℓ := by
    have hlog := (Real.strictMonoOn_logb hq1) hpow_pos (hpow_pos.trans hℓ) hℓ
    rwa [Real.logb_pow, Real.logb_self_eq_one hq1, mul_one, Nat.cast_ofNat] at hlog
  have hsqrt_gt : 3 < Real.sqrt (Real.logb q ℓ) := Real.lt_sqrt_of_sq_lt (by linarith)
  refine ⟨h9, ?_⟩
  calc 3 * Real.sqrt (Real.logb q ℓ)
      < Real.sqrt (Real.logb q ℓ) * Real.sqrt (Real.logb q ℓ) :=
        mul_lt_mul_of_pos_right hsqrt_gt (by linarith)
    _ = Real.logb q ℓ := Real.mul_self_sqrt (by linarith)

/-- Whenever $|F|^9 < \ell$, we have $9 < \log_{|F|} \ell$, hence
$w_1 = 3\sqrt{\log_{|F|} \ell} < \log_{|F|} \ell$ and
$w_2 = 12 \log_{|F|} \ell + w_1 < 13 \log_{|F|} \ell = f$, so the refined three-condition event is
contained in the two-condition generic-dimensions event and
`probQFixedGenericRefined ≤ probQFixedGenericDimensions`. -/
theorem probQFixedGenericRefined_le_probQFixedGenericDimensions {F : Type*} [Field F] [Fintype F]
    {n m k t ℓ : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m)
    (hℓ : (Fintype.card F : ℝ) ^ 9 < (ℓ : ℝ)) :
    probQFixedGenericRefined F n m k t hk ht ℓ ≤
      probQFixedGenericDimensions F n m k t hk ht ℓ := by
  classical
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  obtain ⟨h9, hw1_lt⟩ := nine_lt_logb_and_three_mul_sqrt_lt hq1 hℓ
  rw [probQFixedGenericRefined_eq_card_div, probQFixedGenericDimensions_eq_card_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  rcases hp with ⟨hrk, hinf, _⟩
  exact ⟨⟨by linarith [hrk.1], hrk.2⟩, ⟨by linarith [hinf.1], by linarith [hinf.2]⟩⟩

private lemma natCard_arrow_le_four_mul_rowSpace_eq {F : Type*} [Field F] [Finite F]
    {n m k : ℕ} (hkn : k ≤ n) {U : Submodule F (Fin m → F)} (hU : Module.finrank F U = k) :
    (Nat.card (Fin n → U) : ℝ) ≤
      4 * (Nat.card {M : Matrix (Fin n) (Fin m) F // rowSpace M = U} : ℝ) := by
  cases nonempty_fintype U; classical
  set S_span := Finset.univ.filter fun x : Fin n → U ↦
    Module.finrank F (Submodule.span F (Set.range x)) = min (Module.finrank F U) n
  have hprob : (1 / 4 : ℝ) < (S_span.card : ℝ) / (Fintype.card (Fin n → U) : ℝ) := by
    have hgt := one_fourth_lt_probSpanDimEqMin_of_le (F := F) (U := U) (b := n) (hU.le.trans hkn)
    rwa [probSpanDimEqMin_eq_card_div] at hgt
  have hrow_eq : ∀ x ∈ S_span, rowSpace (Matrix.of fun i ↦ (x i).1) = U := by
    intro x hx
    simp only [S_span, Finset.mem_filter, Finset.mem_univ, true_and, hU,
      Nat.min_eq_left hkn] at hx
    have hrange : Set.range (Matrix.of fun i ↦ (x i).1).row = U.subtype '' Set.range x := by
      ext v; simp
    have hmap : rowSpace (Matrix.of fun i ↦ (x i).1) =
        (Submodule.span F (Set.range x)).map U.subtype := by
      rw [rowSpace_eq_span_row, hrange, Submodule.map_span]
    refine Submodule.eq_of_le_of_finrank_eq (hmap ▸ Submodule.map_subtype_le U _) ?_
    rw [hmap, Submodule.finrank_map_subtype_eq, hx, hU]
  have hcard_le : S_span.card ≤ Nat.card {M : Matrix (Fin n) (Fin m) F // rowSpace M = U} := by
    cases nonempty_fintype F; classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_le_card_of_injOn (fun x : Fin n → U ↦ Matrix.of fun i ↦ (x i).1)
      (fun x hx ↦ by simp [hrow_eq x hx]) fun x₁ _ x₂ _ h ↦ ?_
    funext i; exact Subtype.ext (funext fun j ↦ congrFun (congrFun h i) j)
  have h1 : (Fintype.card (Fin n → U) : ℝ) < 4 * (S_span.card : ℝ) := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (Fintype.card (Fin n → U) : ℝ))).mp hprob
    linarith
  have h2 : (S_span.card : ℝ) ≤
      (Nat.card {M : Matrix (Fin n) (Fin m) F // rowSpace M = U} : ℝ) := by exact_mod_cast hcard_le
  rw [Nat.card_eq_fintype_card]; linarith

private lemma natCard_fiber_bad_refined_le {F : Type*} [Field F] [Fintype F]
    {n m k t ℓ : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m) (hℓ0 : 0 < ℓ)
    (h9 : 9 < Real.logb (Fintype.card F) ℓ)
    {U V : Submodule F (Fin m → F)} (hU : Module.finrank F U = k) (hV : Module.finrank F V = t)
    (huv : (Module.finrank F ↥(U ⊓ V) : ℝ) ∈
      Set.Icc ((k + t - m : ℕ) : ℝ)
        (((k + t - m : ℕ) : ℝ) + 3 * Real.sqrt (Real.logb (Fintype.card F) ℓ))) :
    (Nat.card {f : {X : Matrix (Fin n) (Fin m) F // rowSpace X = U} ×
        {W : Matrix (Fin n) (Fin m) F // rowSpace W = V} //
      ¬ ((((f.1.1 + f.2.1).rank : ℝ) ∈
          Set.Icc (((min (t + k) (min n m) : ℕ) : ℝ) -
            (12 * Real.logb (Fintype.card F) ℓ +
              3 * Real.sqrt (Real.logb (Fintype.card F) ℓ)))
            ((min (t + k) (min n m) : ℕ) : ℝ)) ∧
        ((Module.finrank F ↥(rowSpace f.1.1 ⊓ rowSpace (f.1.1 + f.2.1)) : ℝ) ∈
          Set.Icc (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) -
            (12 * Real.logb (Fintype.card F) ℓ +
              3 * Real.sqrt (Real.logb (Fintype.card F) ℓ)))
            (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) +
              3 * Real.sqrt (Real.logb (Fintype.card F) ℓ))) ∧
        ((((f.1.1 + f.2.1).rank : ℝ) -
          (Module.finrank F ↥(rowSpace f.1.1 ⊓ rowSpace (f.1.1 + f.2.1)) : ℝ)) ∈
          Set.Icc (((t - (k + t - m) : ℕ) : ℝ) -
            3 * Real.sqrt (Real.logb (Fintype.card F) ℓ))
            ((t - (k + t - m) : ℕ) : ℝ)))} : ℝ) ≤
      16 * (((t : ℝ) + (n : ℝ)) / (ℓ : ℝ) ^ 6) *
        (Nat.card ({X : Matrix (Fin n) (Fin m) F // rowSpace X = U} ×
          {W : Matrix (Fin n) (Fin m) F // rowSpace W = V}) : ℝ) := by
  have hkn : k ≤ n := hk.trans (Nat.min_le_left n m)
  have hkm : k ≤ m := hk.trans (Nat.min_le_right n m)
  have htn : t ≤ n := ht.trans (Nat.min_le_left n m)
  set L : ℝ := Real.logb (Fintype.card F) ℓ
  set δ : ℕ := k + t - m; set r : ℕ := min (t + k) (min n m); set s : ℕ := min k (n - (t - δ))
  set w1 : ℝ := 3 * Real.sqrt L; set w2 : ℝ := 12 * L + w1
  set z : ℕ := Module.finrank F ↥(U ⊓ V)
  set m₁ : ℕ := ⌈max (0 : ℝ) (((t - δ : ℕ) : ℝ) - w1 - 6 * L)⌉₊
  set m₂ : ℕ := ⌈max (0 : ℝ) ((s : ℝ) - 6 * L)⌉₊
  have htδ_r : ((t - δ : ℕ) : ℝ) = (t : ℝ) - (δ : ℝ) := Nat.cast_sub (by omega)
  have hm₁_step : ∀ i < m₁, ((i + z : ℕ) : ℝ) < (t : ℝ) - 6 * L := fun i hi ↦ by
    have hi_lt : (i : ℝ) < ((t - δ : ℕ) : ℝ) - w1 - 6 * L :=
      (lt_max_iff.mp (Nat.lt_ceil.mp hi)).elim (fun _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) i]) id
    rw [Nat.cast_add]; linarith [huv.2]
  have hm₂_step : ∀ j < m₂, (j : ℝ) < (k : ℝ) - 6 * L := fun j hj ↦ by
    have hj_lt : (j : ℝ) < (s : ℝ) - 6 * L :=
      (lt_max_iff.mp (Nat.lt_ceil.mp hj)).elim (fun _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]) id
    have hs_le_k : (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.min_le_left k (n - (t - δ))
    linarith
  have hm₁_le : m₁ ≤ t - δ := by
    rcases Nat.eq_zero_or_pos m₁ with h0 | hpos
    · omega
    · have hnat : (m₁ - 1) + z < t := by
        exact_mod_cast (show (((m₁ - 1) + z : ℕ) : ℝ) < (t : ℝ) by
          linarith [hm₁_step (m₁ - 1) (by omega)])
      have hz_ge : δ ≤ z := by exact_mod_cast huv.1
      omega
  have hm₂_le : m₂ ≤ n - (t - δ) := by
    rcases Nat.eq_zero_or_pos m₂ with h0 | hpos
    · omega
    · have h1 : ((m₂ - 1 : ℕ) : ℝ) < (s : ℝ) - 6 * L :=
        (lt_max_iff.mp (Nat.lt_ceil.mp (show m₂ - 1 < m₂ by omega))).elim
          (fun _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) (m₂ - 1)]) id
      have hnat : m₂ - 1 < s := by exact_mod_cast (show ((m₂ - 1 : ℕ) : ℝ) < (s : ℝ) by linarith)
      have hs_le : s ≤ n - (t - δ) := Nat.min_le_right k (n - (t - δ))
      omega
  have hm₁₂ : m₁ + m₂ ≤ n := by omega
  have hr₀_ge : ((min (t + k) (min n m) : ℕ) : ℝ) - w2 ≤ ((m₁ + m₂ : ℕ) : ℝ) := by
    have hc1 : ((t - δ : ℕ) : ℝ) - w1 - 6 * L ≤ (m₁ : ℝ) :=
      (le_max_right _ _).trans (Nat.le_ceil _)
    have hc2 : (s : ℝ) - 6 * L ≤ (m₂ : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
    have hrs : ((t - δ : ℕ) : ℝ) + (s : ℝ) = ((min (t + k) (min n m) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (t - δ) + s = min (t + k) (min n m))
    rw [Nat.cast_add]; linarith
  let Fib := {X : Matrix (Fin n) (Fin m) F // rowSpace X = U} ×
    {W : Matrix (Fin n) (Fin m) F // rowSpace W = V}
  let toRows (f : Fib) : (Fin n → U) × (Fin n → V) :=
    (fun i ↦ ⟨f.1.1.row i, Eq.mp (congrArg (fun S ↦ f.1.1.row i ∈ S) f.1.2)
        (row_mem_rowSpace f.1.1 i)⟩,
      fun i ↦ ⟨f.2.1.row i, Eq.mp (congrArg (fun S ↦ f.2.1.row i ∈ S) f.2.2)
        (row_mem_rowSpace f.2.1 i)⟩)
  have htoRows_inj : Function.Injective toRows := fun f₁ f₂ h ↦
    Prod.ext
      (Subtype.ext (Matrix.ext fun i j ↦
        congrFun (congrArg Subtype.val (congrFun (Prod.mk.inj h).1 i)) j))
      (Subtype.ext (Matrix.ext fun i j ↦
        congrFun (congrArg Subtype.val (congrFun (Prod.mk.inj h).2 i)) j))
  have hfib_le_rows :
      Nat.card {f : Fib // ¬ ((((f.1.1 + f.2.1).rank : ℝ) ∈ Set.Icc ((r : ℝ) - w2) (r : ℝ)) ∧
        ((Module.finrank F ↥(rowSpace f.1.1 ⊓ rowSpace (f.1.1 + f.2.1)) : ℝ) ∈
          Set.Icc ((s : ℝ) - w2) ((s : ℝ) + w1)) ∧
        ((((f.1.1 + f.2.1).rank : ℝ) -
          (Module.finrank F ↥(rowSpace f.1.1 ⊓ rowSpace (f.1.1 + f.2.1)) : ℝ)) ∈
          Set.Icc (((t - δ : ℕ) : ℝ) - w1) ((t - δ : ℕ) : ℝ)))} ≤
      Nat.card {p : (Fin n → U) × (Fin n → V) //
        ¬ LinearIndependent F (fun i : Fin (m₁ + m₂) ↦
          (p.1 (Fin.castLE hm₁₂ i)).1 + (p.2 (Fin.castLE hm₁₂ i)).1)} := by
    refine Nat.card_le_card_of_injective (fun f ↦ ⟨toRows f.1, fun hli ↦ f.2 ?_⟩)
      (fun _ _ h ↦ Subtype.ext (htoRows_inj (congrArg Subtype.val h)))
    exact refined_bounds_of_rowSpace_eq_and_linearIndependent hk ht hm₁₂ hU hV
      f.1.1.2 f.1.2.2 huv hr₀_ge hli
  have hrows_bad := natCard_not_linearIndependent_prefix_sum_le hℓ0 hm₁₂ U V hU hV hm₁_step hm₂_step
  have h16_span : (Nat.card ((Fin n → U) × (Fin n → V)) : ℝ) ≤ 16 * (Nat.card Fib : ℝ) := by
    have hu := natCard_arrow_le_four_mul_rowSpace_eq hkn hU
    have hv := natCard_arrow_le_four_mul_rowSpace_eq htn hV
    rw [Nat.card_prod, Nat.cast_mul, Nat.card_prod, Nat.cast_mul]
    calc (Nat.card (Fin n → U) : ℝ) * (Nat.card (Fin n → V) : ℝ)
        ≤ (4 * (Nat.card {M : Matrix (Fin n) (Fin m) F // rowSpace M = U} : ℝ)) *
            (4 * (Nat.card {M : Matrix (Fin n) (Fin m) F // rowSpace M = V} : ℝ)) :=
          mul_le_mul hu hv (by positivity) (by positivity)
      _ = 16 * ((Nat.card {M : Matrix (Fin n) (Fin m) F // rowSpace M = U} : ℝ) *
            (Nat.card {M : Matrix (Fin n) (Fin m) F // rowSpace M = V} : ℝ)) := by ring
  calc (Nat.card {f : Fib // ¬ ((((f.1.1 + f.2.1).rank : ℝ) ∈ Set.Icc ((r : ℝ) - w2) (r : ℝ)) ∧
          ((Module.finrank F ↥(rowSpace f.1.1 ⊓ rowSpace (f.1.1 + f.2.1)) : ℝ) ∈
            Set.Icc ((s : ℝ) - w2) ((s : ℝ) + w1)) ∧
          ((((f.1.1 + f.2.1).rank : ℝ) -
            (Module.finrank F ↥(rowSpace f.1.1 ⊓ rowSpace (f.1.1 + f.2.1)) : ℝ)) ∈
            Set.Icc (((t - δ : ℕ) : ℝ) - w1) ((t - δ : ℕ) : ℝ)))} : ℝ)
      ≤ (Nat.card {p : (Fin n → U) × (Fin n → V) //
          ¬ LinearIndependent F (fun i : Fin (m₁ + m₂) ↦
            (p.1 (Fin.castLE hm₁₂ i)).1 + (p.2 (Fin.castLE hm₁₂ i)).1)} : ℝ) := by
        exact_mod_cast hfib_le_rows
    _ ≤ (((t : ℝ) + (n : ℝ)) / (ℓ : ℝ) ^ 6) * (Nat.card ((Fin n → U) × (Fin n → V)) : ℝ) :=
        hrows_bad
    _ ≤ (((t : ℝ) + (n : ℝ)) / (ℓ : ℝ) ^ 6) * (16 * (Nat.card Fib : ℝ)) :=
        mul_le_mul_of_nonneg_left h16_span (by positivity)
    _ = 16 * (((t : ℝ) + (n : ℝ)) / (ℓ : ℝ) ^ 6) * (Nat.card Fib : ℝ) := by ring

/-- **Refined Fixed-Field Generic Matrix Dimensions Theorem**: for any finite field $F$, matrix
dimensions $k, t \le \min\{n, m\}$, and $\ell \in \mathbb{N}$ satisfying $t \le \ell$ and
$16 + \sqrt{1 + t + n} + |F|^9 < \ell$, the refined three-condition joint concentration event for
$Y = A(X + W)$ holds with probability strictly greater than $1 - 1 / \ell^3$. -/
theorem one_sub_inv_pow_three_lt_probQFixedGenericRefined {F : Type*} [Field F] [Fintype F]
    {n m k t ℓ : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m)
    (hℓ : 16 + Real.sqrt (1 + (t : ℝ) + (n : ℝ)) + (Fintype.card F : ℝ) ^ 9 < (ℓ : ℝ))
    (htℓ : t ≤ ℓ) :
    1 - 1 / (ℓ : ℝ) ^ 3 < probQFixedGenericRefined F n m k t hk ht ℓ := by
  classical
  set q : ℕ := Fintype.card F
  have hkn : k ≤ n := hk.trans (Nat.min_le_left n m)
  have hkm : k ≤ m := hk.trans (Nat.min_le_right n m)
  have htn : t ≤ n := ht.trans (Nat.min_le_left n m)
  have htm : t ≤ m := ht.trans (Nat.min_le_right n m)
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt Fintype.one_lt_card)
  have hq1 : (1 : ℝ) < (q : ℝ) := by linarith
  have hsqrt_nn : 0 ≤ Real.sqrt (1 + (t : ℝ) + (n : ℝ)) := Real.sqrt_nonneg _
  have hq9_pos : (0 : ℝ) < (q : ℝ) ^ 9 := by positivity
  have hℓ16 : (16 : ℝ) < (ℓ : ℝ) := by linarith
  have hℓ0 : 0 < ℓ := Nat.cast_pos.mp (by linarith : (0 : ℝ) < (ℓ : ℝ))
  have hq9_lt : (q : ℝ) ^ 9 < (ℓ : ℝ) := by linarith
  obtain ⟨h9_lt, -⟩ := nine_lt_logb_and_three_mul_sqrt_lt hq1 hq9_lt
  set L : ℝ := Real.logb q ℓ; set δ : ℕ := k + t - m
  set r : ℕ := min (t + k) (min n m); set s : ℕ := min k (n - (t - δ))
  set w1 : ℝ := 3 * Real.sqrt L; set w2 : ℝ := 12 * L + w1
  let MatK := {X : Matrix (Fin n) (Fin m) F // X.rank = k}
  let MatT := {W : Matrix (Fin n) (Fin m) F // W.rank = t}
  let GLn := Matrix.GeneralLinearGroup (Fin n) F
  let SubK := {U : Submodule F (Fin m → F) // Module.finrank F U = k}
  let SubT := {V : Submodule F (Fin m → F) // Module.finrank F V = t}
  let _ : Nonempty MatK := nonempty_matrix_rank_eq hk
  let _ : Nonempty MatT := nonempty_matrix_rank_eq ht
  let _ : Nonempty SubK := nonempty_submodule_finrank_eq hkm
  let _ : Nonempty SubT := nonempty_submodule_finrank_eq htm
  set GoodMat : MatK × MatT → Prop := fun xw ↦
    let Y := xw.1.1 + xw.2.1
    (Y.rank : ℝ) ∈ Set.Icc ((r : ℝ) - w2) (r : ℝ) ∧
      (Module.finrank F ↥(rowSpace xw.1.1 ⊓ rowSpace Y) : ℝ) ∈
        Set.Icc ((s : ℝ) - w2) ((s : ℝ) + w1) ∧
      ((Y.rank : ℝ) - (Module.finrank F ↥(rowSpace xw.1.1 ⊓ rowSpace Y) : ℝ)) ∈
        Set.Icc (((t - δ : ℕ) : ℝ) - w1) ((t - δ : ℕ) : ℝ)
  have hred : probQFixedGenericRefined F n m k t hk ht ℓ =
      ((Finset.univ.filter GoodMat).card : ℝ) / (Fintype.card (MatK × MatT) : ℝ) := by
    rw [probQFixedGenericRefined_eq_card_div]
    let eAssoc : (MatK × MatT) × GLn ≃ MatK × MatT × GLn := Equiv.prodAssoc MatK MatT GLn
    have hcard_f : (Finset.univ.filter fun p : MatK × MatT × GLn ↦
          let Y := (p.2.2 : Matrix (Fin n) (Fin n) F) * (p.1.1 + p.2.1.1)
          let w1' := 3 * Real.sqrt (Real.logb (Fintype.card F) ℓ)
          let w2' := 12 * Real.logb (Fintype.card F) ℓ + w1'
          (Y.rank : ℝ) ∈ Set.Icc (((min (t + k) (min n m) : ℕ) : ℝ) - w2')
              ((min (t + k) (min n m) : ℕ) : ℝ) ∧
            (Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ) ∈
              Set.Icc (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) - w2')
                (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) + w1') ∧
            ((Y.rank : ℝ) - (Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ)) ∈
              Set.Icc (((t - (k + t - m) : ℕ) : ℝ) - w1') ((t - (k + t - m) : ℕ) : ℝ)).card =
        (Finset.univ.filter GoodMat).card * Fintype.card GLn := by
      have hLHS : (Finset.univ.filter fun p : MatK × MatT × GLn ↦
            let Y := (p.2.2 : Matrix (Fin n) (Fin n) F) * (p.1.1 + p.2.1.1)
            let w1' := 3 * Real.sqrt (Real.logb (Fintype.card F) ℓ)
            let w2' := 12 * Real.logb (Fintype.card F) ℓ + w1'
            (Y.rank : ℝ) ∈ Set.Icc (((min (t + k) (min n m) : ℕ) : ℝ) - w2')
                ((min (t + k) (min n m) : ℕ) : ℝ) ∧
              (Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ) ∈
                Set.Icc (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) - w2')
                  (((min k (n - (t - (k + t - m))) : ℕ) : ℝ) + w1') ∧
              ((Y.rank : ℝ) - (Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ)) ∈
                Set.Icc (((t - (k + t - m) : ℕ) : ℝ) - w1') ((t - (k + t - m) : ℕ) : ℝ)).card =
          Nat.card {p : MatK × MatT × GLn //
            let Y := (p.2.2 : Matrix (Fin n) (Fin n) F) * (p.1.1 + p.2.1.1)
            (Y.rank : ℝ) ∈ Set.Icc ((r : ℝ) - w2) (r : ℝ) ∧
              (Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ) ∈
                Set.Icc ((s : ℝ) - w2) ((s : ℝ) + w1) ∧
              ((Y.rank : ℝ) - (Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ)) ∈
                Set.Icc (((t - δ : ℕ) : ℝ) - w1) ((t - δ : ℕ) : ℝ)} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hRHS : (Finset.univ.filter GoodMat).card * Fintype.card GLn =
          Nat.card ({xw : MatK × MatT // GoodMat xw} × GLn) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_subtype]
      rw [hLHS, hRHS]
      calc Nat.card {p : MatK × MatT × GLn //
              let Y := (p.2.2 : Matrix (Fin n) (Fin n) F) * (p.1.1 + p.2.1.1)
              (Y.rank : ℝ) ∈ Set.Icc ((r : ℝ) - w2) (r : ℝ) ∧
                (Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ) ∈
                  Set.Icc ((s : ℝ) - w2) ((s : ℝ) + w1) ∧
                ((Y.rank : ℝ) - (Module.finrank F ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ)) ∈
                  Set.Icc (((t - δ : ℕ) : ℝ) - w1) ((t - δ : ℕ) : ℝ)}
          = Nat.card {qp : (MatK × MatT) × GLn // GoodMat qp.1} := by
            symm
            refine natCard_subtype_congr_equiv eAssoc _ _ fun ⟨⟨X, W⟩, A⟩ ↦ ?_
            have hrow := rowSpace_gl_mul A (X.1 + W.1)
            have hrk : ((A : Matrix (Fin n) (Fin n) F) * (X.1 + W.1)).rank = (X.1 + W.1).rank := by
              rw [← finrank_rowSpace, hrow, finrank_rowSpace]
            change GoodMat (X, W) ↔
              let Y := (A : Matrix (Fin n) (Fin n) F) * (X.1 + W.1)
              (Y.rank : ℝ) ∈ Set.Icc ((r : ℝ) - w2) (r : ℝ) ∧
                (Module.finrank F ↥(rowSpace X.1 ⊓ rowSpace Y) : ℝ) ∈
                  Set.Icc ((s : ℝ) - w2) ((s : ℝ) + w1) ∧
                ((Y.rank : ℝ) - (Module.finrank F ↥(rowSpace X.1 ⊓ rowSpace Y) : ℝ)) ∈
                  Set.Icc (((t - δ : ℕ) : ℝ) - w1) ((t - δ : ℕ) : ℝ)
            dsimp only [GoodMat]; rw [hrow, hrk]
        _ = Nat.card ({xw : MatK × MatT // GoodMat xw} × GLn) :=
            Nat.card_congr ⟨fun ⟨⟨xw, A⟩, h⟩ ↦ (⟨xw, h⟩, A), fun ⟨⟨xw, h⟩, A⟩ ↦ ⟨(xw, A), h⟩,
              fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
    have hden_eq : Fintype.card (MatK × MatT × GLn) =
        Fintype.card (MatK × MatT) * Fintype.card GLn := by
      rw [← Fintype.card_prod, Fintype.card_congr eAssoc]
    rw [hcard_f, hden_eq, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_right _ _ (by positivity : (0 : ℝ) < (Fintype.card GLn : ℝ)).ne']
  rw [hred]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (MatK × MatT))) (p := GoodMat)
  rw [Finset.card_univ] at hpart
  suffices hbad_lt : ((Finset.univ.filter (fun xw : MatK × MatT ↦ ¬ GoodMat xw)).card : ℝ) <
      (1 / (ℓ : ℝ) ^ 3) * (Fintype.card (MatK × MatT) : ℝ) by
    have hp : ((Finset.univ.filter GoodMat).card : ℝ) +
        ((Finset.univ.filter (fun xw : MatK × MatT ↦ ¬ GoodMat xw)).card : ℝ) =
        (Fintype.card (MatK × MatT) : ℝ) := by exact_mod_cast hpart
    exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
  set M_span : ℕ :=
    (∏ i ∈ Finset.range k, (q ^ n - q ^ i)) * (∏ i ∈ Finset.range t, (q ^ n - q ^ i))
  let Fib (uv : SubK × SubT) :=
    {X : Matrix (Fin n) (Fin m) F // rowSpace X = uv.1.1} ×
      {W : Matrix (Fin n) (Fin m) F // rowSpace W = uv.2.1}
  have hFib_card : ∀ uv : SubK × SubT, Fintype.card (Fib uv) = M_span := fun uv ↦ by
    rw [Fintype.card_prod, card_matrix_rowSpace_eq uv.1.2 hkn,
      card_matrix_rowSpace_eq uv.2.2 htn]
  let eFib : (Σ uv : SubK × SubT, Fib uv) ≃ MatK × MatT :=
    { toFun := fun ⟨uv, xw⟩ ↦
        (⟨xw.1.1, by rw [← finrank_rowSpace, xw.1.2, uv.1.2]⟩,
          ⟨xw.2.1, by rw [← finrank_rowSpace, xw.2.2, uv.2.2]⟩)
      invFun := fun ⟨xX, wW⟩ ↦
        ⟨(⟨rowSpace xX.1, by rw [finrank_rowSpace, xX.2]⟩,
            ⟨rowSpace wW.1, by rw [finrank_rowSpace, wW.2]⟩),
          (⟨xX.1, rfl⟩, ⟨wW.1, rfl⟩)⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, hX⟩, ⟨_, hW⟩⟩⟩ ↦ by
        dsimp only at hX hW ⊢; subst hX; subst hW; rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have htot_eq : Fintype.card (MatK × MatT) = Fintype.card (SubK × SubT) * M_span := by
    rw [← Fintype.card_congr eFib, Fintype.card_sigma]
    simp_rw [hFib_card]; rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hbad_sum : (Finset.univ.filter (fun xw : MatK × MatT ↦ ¬ GoodMat xw)).card =
      ∑ uv : SubK × SubT,
        (Finset.univ.filter (fun f : Fib uv ↦ ¬ GoodMat (eFib ⟨uv, f⟩))).card := by
    have h1 : (Finset.univ.filter (fun xw : MatK × MatT ↦ ¬ GoodMat xw)).card =
        (Finset.univ.filter (fun s : Σ uv : SubK × SubT, Fib uv ↦ ¬ GoodMat (eFib s))).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card]
      symm; exact natCard_subtype_congr_equiv eFib _ _ fun _ ↦ Iff.rfl
    rw [h1]; simp only [Finset.card_filter, Fintype.sum_sigma]
  set GoodUV : SubK × SubT → Prop := fun uv ↦
    (Module.finrank F ↥(uv.1.1 ⊓ uv.2.1) : ℝ) ∈ Set.Icc (δ : ℝ) ((δ : ℝ) + w1)
  have hlem10_hyp : Real.sqrt (t : ℝ) * (q : ℝ) ^ 2 < (ℓ : ℝ) := by
    have h32 : (32 : ℝ) * (q : ℝ) ^ 4 ≤ (q : ℝ) ^ 9 := by
      have h25 : (32 : ℝ) ≤ (q : ℝ) ^ 5 :=
        (by norm_num : (32 : ℝ) = (2 : ℝ) ^ 5) ▸ pow_le_pow_left₀ (by norm_num) hq2 5
      calc (32 : ℝ) * (q : ℝ) ^ 4 ≤ (q : ℝ) ^ 5 * (q : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_right h25 (by positivity)
        _ = (q : ℝ) ^ 9 := by ring
    have hq4_lt : (q : ℝ) ^ 4 < (ℓ : ℝ) := by linarith
    have ht_le_r : (t : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast htℓ
    have hsq_lt : (Real.sqrt (t : ℝ) * (q : ℝ) ^ 2) ^ 2 < (ℓ : ℝ) ^ 2 := by
      have h1 : (t : ℝ) * (q : ℝ) ^ 4 ≤ (ℓ : ℝ) * (q : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right ht_le_r (by positivity)
      have h2 : (ℓ : ℝ) * (q : ℝ) ^ 4 < (ℓ : ℝ) * (ℓ : ℝ) :=
        mul_lt_mul_of_pos_left hq4_lt (by linarith)
      calc (Real.sqrt (t : ℝ) * (q : ℝ) ^ 2) ^ 2
          = (t : ℝ) * (q : ℝ) ^ 4 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg t)]; ring
        _ < (ℓ : ℝ) ^ 2 := by nlinarith
    nlinarith [Real.sqrt_nonneg (t : ℝ), pow_nonneg (by linarith : (0 : ℝ) ≤ (q : ℝ)) 2]
  have hbad_UV : ((Finset.univ.filter (fun uv : SubK × SubT ↦ ¬ GoodUV uv)).card : ℝ) ≤
      (1 / (ℓ : ℝ) ^ 7) * (Fintype.card (SubK × SubT) : ℝ) := by
    have h10 := one_sub_inv_pow_seven_le_probQFixedSubspaceInf (F := F) hkm htm hℓ0 hlem10_hyp
    rw [probQFixedSubspaceInf_eq_card_div] at h10
    have hpartUV := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (SubK × SubT))) (p := GoodUV)
    rw [Finset.card_univ] at hpartUV
    have hgoodUV :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < (Fintype.card (SubK × SubT) : ℝ))).mp h10
    have hpUV : ((Finset.univ.filter GoodUV).card : ℝ) +
        ((Finset.univ.filter (fun uv : SubK × SubT ↦ ¬ GoodUV uv)).card : ℝ) =
        (Fintype.card (SubK × SubT) : ℝ) := by exact_mod_cast hpartUV
    linarith
  have hsplitUV := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (SubK × SubT))) (p := GoodUV)
    (f := fun uv : SubK × SubT ↦
      ((Finset.univ.filter (fun f : Fib uv ↦ ¬ GoodMat (eFib ⟨uv, f⟩))).card : ℝ))
  have hsum_good : ∑ uv ∈ Finset.univ.filter GoodUV,
      ((Finset.univ.filter (fun f : Fib uv ↦ ¬ GoodMat (eFib ⟨uv, f⟩))).card : ℝ) ≤
      16 * (((t : ℝ) + (n : ℝ)) / (ℓ : ℝ) ^ 6) *
        ((Fintype.card (SubK × SubT) : ℝ) * (M_span : ℝ)) := by
    have h1 : ∑ uv ∈ Finset.univ.filter GoodUV,
        ((Finset.univ.filter (fun f : Fib uv ↦ ¬ GoodMat (eFib ⟨uv, f⟩))).card : ℝ) ≤
        ∑ _uv ∈ Finset.univ.filter GoodUV,
          (16 * (((t : ℝ) + (n : ℝ)) / (ℓ : ℝ) ^ 6) * (M_span : ℝ)) :=
      Finset.sum_le_sum fun uv huv ↦ by
        have hfb := natCard_fiber_bad_refined_le hk ht hℓ0 h9_lt uv.1.2 uv.2.2
          (Finset.mem_filter.mp huv).2
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at hfb
        have hM : Fintype.card ({X : Matrix (Fin n) (Fin m) F // rowSpace X = uv.1.1} ×
            {W : Matrix (Fin n) (Fin m) F // rowSpace W = uv.2.1}) = M_span := hFib_card uv
        rw [hM] at hfb
        exact hfb
    have hc : ((Finset.univ.filter GoodUV).card : ℝ) ≤ (Fintype.card (SubK × SubT) : ℝ) := by
      exact_mod_cast Finset.card_filter_le Finset.univ GoodUV
    calc ∑ uv ∈ Finset.univ.filter GoodUV,
            ((Finset.univ.filter (fun f : Fib uv ↦ ¬ GoodMat (eFib ⟨uv, f⟩))).card : ℝ)
        ≤ ((Finset.univ.filter GoodUV).card : ℝ) *
            (16 * (((t : ℝ) + (n : ℝ)) / (ℓ : ℝ) ^ 6) * (M_span : ℝ)) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using h1
      _ ≤ (Fintype.card (SubK × SubT) : ℝ) *
            (16 * (((t : ℝ) + (n : ℝ)) / (ℓ : ℝ) ^ 6) * (M_span : ℝ)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 16 * (((t : ℝ) + (n : ℝ)) / (ℓ : ℝ) ^ 6) *
            ((Fintype.card (SubK × SubT) : ℝ) * (M_span : ℝ)) := by ring
  have hsum_bad : ∑ uv ∈ Finset.univ.filter (fun uv ↦ ¬ GoodUV uv),
      ((Finset.univ.filter (fun f : Fib uv ↦ ¬ GoodMat (eFib ⟨uv, f⟩))).card : ℝ) ≤
      (16 / (ℓ : ℝ) ^ 6) * ((Fintype.card (SubK × SubT) : ℝ) * (M_span : ℝ)) := by
    have h1 : ∑ uv ∈ Finset.univ.filter (fun uv ↦ ¬ GoodUV uv),
        ((Finset.univ.filter (fun f : Fib uv ↦ ¬ GoodMat (eFib ⟨uv, f⟩))).card : ℝ) ≤
        ∑ _uv ∈ Finset.univ.filter (fun uv ↦ ¬ GoodUV uv), (M_span : ℝ) :=
      Finset.sum_le_sum fun uv _ ↦ by
        rw [← hFib_card uv]; exact_mod_cast Finset.card_filter_le Finset.univ _
    have h76 : 1 / (ℓ : ℝ) ^ 7 ≤ 16 / (ℓ : ℝ) ^ 6 := by
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
      rw [div_le_div_iff₀ (pow_pos hℓ_pos 7) (pow_pos hℓ_pos 6)]
      calc 1 * (ℓ : ℝ) ^ 6 ≤ (16 * (ℓ : ℝ)) * (ℓ : ℝ) ^ 6 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 16 * (ℓ : ℝ) ^ 7 := by ring
    calc ∑ uv ∈ Finset.univ.filter (fun uv ↦ ¬ GoodUV uv),
            ((Finset.univ.filter (fun f : Fib uv ↦ ¬ GoodMat (eFib ⟨uv, f⟩))).card : ℝ)
        ≤ ((Finset.univ.filter (fun uv ↦ ¬ GoodUV uv)).card : ℝ) * (M_span : ℝ) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using h1
      _ ≤ ((1 / (ℓ : ℝ) ^ 7) * (Fintype.card (SubK × SubT) : ℝ)) * (M_span : ℝ) :=
          mul_le_mul_of_nonneg_right (by rwa [Finset.filter_congr_decidable]) (by positivity)
      _ ≤ ((16 / (ℓ : ℝ) ^ 6) * (Fintype.card (SubK × SubT) : ℝ)) * (M_span : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h76 (by positivity)) (by positivity)
      _ = (16 / (ℓ : ℝ) ^ 6) * ((Fintype.card (SubK × SubT) : ℝ) * (M_span : ℝ)) := by ring
  have h1tn_lt : 16 * (1 + (t : ℝ) + (n : ℝ)) < (ℓ : ℝ) ^ 3 := by
    have hsq : 1 + (t : ℝ) + (n : ℝ) < (ℓ : ℝ) ^ 2 := by
      have h := pow_lt_pow_left₀ (show Real.sqrt (1 + (t : ℝ) + (n : ℝ)) < (ℓ : ℝ) by linarith)
        (by positivity) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at h
    nlinarith [pow_pos (by positivity : (0 : ℝ) < (ℓ : ℝ)) 2]
  have hfrac_lt : 16 * ((1 + (t : ℝ) + (n : ℝ)) / (ℓ : ℝ) ^ 6) < 1 / (ℓ : ℝ) ^ 3 := by
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    rw [← mul_div_assoc, div_lt_div_iff₀ (pow_pos hℓ_pos 6) (pow_pos hℓ_pos 3)]
    calc 16 * (1 + (t : ℝ) + (n : ℝ)) * (ℓ : ℝ) ^ 3
        < (ℓ : ℝ) ^ 3 * (ℓ : ℝ) ^ 3 := mul_lt_mul_of_pos_right h1tn_lt (pow_pos hℓ_pos 3)
      _ = 1 * (ℓ : ℝ) ^ 6 := by ring
  have htot_r : (Fintype.card (MatK × MatT) : ℝ) =
      (Fintype.card (SubK × SubT) : ℝ) * (M_span : ℝ) := by exact_mod_cast htot_eq
  rw [hbad_sum, Nat.cast_sum, ← hsplitUV]
  calc ∑ uv ∈ Finset.univ.filter GoodUV,
          ((Finset.univ.filter (fun f : Fib uv ↦ ¬ GoodMat (eFib ⟨uv, f⟩))).card : ℝ) +
          ∑ uv ∈ Finset.univ.filter (fun uv ↦ ¬ GoodUV uv),
          ((Finset.univ.filter (fun f : Fib uv ↦ ¬ GoodMat (eFib ⟨uv, f⟩))).card : ℝ)
      ≤ 16 * ((1 + (t : ℝ) + (n : ℝ)) / (ℓ : ℝ) ^ 6) * (Fintype.card (MatK × MatT) : ℝ) := by
        rw [htot_r]
        have hcomb : 16 * (((t : ℝ) + (n : ℝ)) / (ℓ : ℝ) ^ 6) *
              ((Fintype.card (SubK × SubT) : ℝ) * (M_span : ℝ)) +
            (16 / (ℓ : ℝ) ^ 6) * ((Fintype.card (SubK × SubT) : ℝ) * (M_span : ℝ)) =
            16 * ((1 + (t : ℝ) + (n : ℝ)) / (ℓ : ℝ) ^ 6) *
              ((Fintype.card (SubK × SubT) : ℝ) * (M_span : ℝ)) := by ring
        linarith
    _ < (1 / (ℓ : ℝ) ^ 3) * (Fintype.card (MatK × MatT) : ℝ) :=
        mul_lt_mul_of_pos_right hfrac_lt (by positivity)

/-- **Fixed-Field Generic Matrix Dimensions Bound (General Finite Field Form)**: for any finite
field $F$, matrix dimensions $k, t \le \min\{n, m\}$, and $\ell \in \mathbb{N}$ satisfying
$t \le \ell$ and $16 + \sqrt{1 + t + n} + |F|^9 < \ell$, the two-condition generic-dimensions
event for $Y = A(X + W)$ holds with probability strictly greater than $1 - 1 / \ell^3$. -/
theorem one_sub_inv_pow_three_lt_probQFixedGenericDimensions {F : Type*} [Field F] [Fintype F]
    {n m k t ℓ : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m)
    (hℓ : 16 + Real.sqrt (1 + (t : ℝ) + (n : ℝ)) + (Fintype.card F : ℝ) ^ 9 < (ℓ : ℝ))
    (htℓ : t ≤ ℓ) :
    1 - 1 / (ℓ : ℝ) ^ 3 < probQFixedGenericDimensions F n m k t hk ht ℓ := by
  have hq9 : (Fintype.card F : ℝ) ^ 9 < (ℓ : ℝ) := by
    linarith [Real.sqrt_nonneg (1 + (t : ℝ) + (n : ℝ))]
  exact (one_sub_inv_pow_three_lt_probQFixedGenericRefined hk ht hℓ htℓ).trans_le
    (probQFixedGenericRefined_le_probQFixedGenericDimensions hk ht hq9)

/-- **Refined Fixed-Field Generic Matrix Dimensions (Prime-Power Scaling Regime)**: for a prime
power $q$, parameters $\nu, \mu, \tau \in (0, 1)$ with $\tau \le \min\{\nu, \mu\}$, positive
integer $\ell$, $n = \lfloor \nu \ell \rfloor_+$, $m = \lfloor \mu \ell \rfloor_+$,
$t = \lfloor \tau \ell \rfloor_+$, $k \le \min\{n, m\}$, and
$\delta = \max\{0, k + t - m\} \in \mathbb{Z}$, whenever
$16 + \sqrt{1 + t + n} + q^9 < \ell$, the refined three-condition joint concentration event for
$Y = A(X + W)$ holds with probability strictly greater than $1 - 1 / \ell^3$. -/
theorem lem_qfixed_generic_dimensions_refined (q : {q : ℕ // IsPrimePow q}) {ν μ τ : ℝ}
    (hν : ν ∈ Set.Ioo 0 1) (hμ : μ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    (hτ_le : τ ≤ min ν μ) {ℓ : ℕ} (hℓ0 : 0 < ℓ)
    (k : ℕ) (hk : k ≤ min ⌊ν * (ℓ : ℝ)⌋₊ ⌊μ * (ℓ : ℝ)⌋₊)
    (hℓ : 16 + Real.sqrt (1 + (⌊τ * (ℓ : ℝ)⌋₊ : ℝ) + (⌊ν * (ℓ : ℝ)⌋₊ : ℝ)) +
      (q.1 : ℝ) ^ 9 < (ℓ : ℝ)) :
    let n : ℕ := ⌊ν * (ℓ : ℝ)⌋₊
    let m : ℕ := ⌊μ * (ℓ : ℝ)⌋₊
    let t : ℕ := ⌊τ * (ℓ : ℝ)⌋₊
    let δ : ℤ := max 0 ((k : ℤ) + (t : ℤ) - (m : ℤ))
    let ht : t ≤ min n m := le_min
      (Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_left _ _))
        (Nat.cast_nonneg ℓ)))
      (Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_right _ _))
        (Nat.cast_nonneg ℓ)))
    (((n : ℤ) = ⌊ν * (ℓ : ℝ)⌋ ∧ n ≤ ℓ) ∧ ((m : ℤ) = ⌊μ * (ℓ : ℝ)⌋ ∧ m ≤ ℓ) ∧
      ((t : ℤ) = ⌊τ * (ℓ : ℝ)⌋ ∧ t ≤ ℓ) ∧ (δ : ℝ) = ((k + t - m : ℕ) : ℝ) ∧
      ((t : ℤ) - δ) = ((t - (k + t - m) : ℕ) : ℤ) ∧
      min (k : ℤ) ((n : ℤ) - ((t : ℤ) - δ)) = ((min k (n - (t - (k + t - m))) : ℕ) : ℤ)) ∧
      1 - 1 / (ℓ : ℝ) ^ 3 < probQFixedGenericRefined (PrimePowField q) n m k t hk ht ℓ ∧
      1 - 1 / (ℓ : ℝ) ^ 3 <
        ((@PMF.uniformFintype
            ({X : Matrix (Fin n) (Fin m) (PrimePowField q) // X.rank = k} ×
              {W : Matrix (Fin n) (Fin m) (PrimePowField q) // W.rank = t} ×
              Matrix.GeneralLinearGroup (Fin n) (PrimePowField q))
            (@instFintypeProd _ _ inferInstance
              (@instFintypeProd _ _ inferInstance
                (Fintype.ofFinite (Matrix.GeneralLinearGroup (Fin n) (PrimePowField q)))))
            (@instNonemptyProd _ _ (nonempty_matrix_rank_eq hk)
              (@instNonemptyProd _ _ (nonempty_matrix_rank_eq ht) ⟨1⟩))).toOuterMeasure
          {p |
            let Y := (p.2.2 : Matrix (Fin n) (Fin n) (PrimePowField q)) * (p.1.1 + p.2.1.1)
            let w1 := 3 * Real.sqrt (Real.logb q.1 ℓ)
            let w2 := 12 * Real.logb q.1 ℓ + w1
            (Y.rank : ℝ) ∈ Set.Icc (((min (t + k) (min n m) : ℕ) : ℝ) - w2)
                ((min (t + k) (min n m) : ℕ) : ℝ) ∧
              (Module.finrank (PrimePowField q) ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ) ∈
                Set.Icc (((min (k : ℤ) ((n : ℤ) - ((t : ℤ) - δ)) : ℤ) : ℝ) - w2)
                  (((min (k : ℤ) ((n : ℤ) - ((t : ℤ) - δ)) : ℤ) : ℝ) + w1) ∧
              ((Y.rank : ℝ) -
                  (Module.finrank (PrimePowField q) ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ)) ∈
                Set.Icc ((((t : ℤ) - δ : ℤ) : ℝ) - w1) (((t : ℤ) - δ : ℤ) : ℝ)}).toReal := by
  intro n m t δ ht
  have hn_fl := intCast_natFloor_and_le hν hℓ0; have hm_fl := intCast_natFloor_and_le hμ hℓ0
  have ht_fl := intCast_natFloor_and_le hτ hℓ0
  have hkm : k ≤ m := hk.trans (Nat.min_le_right n m)
  have htn : t ≤ n := ht.trans (Nat.min_le_left n m)
  have hδ : (δ : ℝ) = ((k + t - m : ℕ) : ℝ) := by
    exact_mod_cast (by omega : δ = ((k + t - m : ℕ) : ℤ))
  have htδ_z : (t : ℤ) - δ = ((t - (k + t - m) : ℕ) : ℤ) := by omega
  have hs_z : min (k : ℤ) ((n : ℤ) - ((t : ℤ) - δ)) =
      ((min k (n - (t - (k + t - m))) : ℕ) : ℤ) := by omega
  have htδ_r : (((t : ℤ) - δ : ℤ) : ℝ) = ((t - (k + t - m) : ℕ) : ℝ) := by exact_mod_cast htδ_z
  have hs_r : ((min (k : ℤ) ((n : ℤ) - ((t : ℤ) - δ)) : ℤ) : ℝ) =
      ((min k (n - (t - (k + t - m))) : ℕ) : ℝ) := by exact_mod_cast hs_z
  have hℓ' : 16 + Real.sqrt (1 + (t : ℝ) + (n : ℝ)) +
      (Fintype.card (PrimePowField q) : ℝ) ^ 9 < (ℓ : ℝ) := by rwa [card_primePowField]
  have hmain := one_sub_inv_pow_three_lt_probQFixedGenericRefined hk ht hℓ' ht_fl.2
  refine ⟨⟨hn_fl, hm_fl, ht_fl, hδ, htδ_z, hs_z⟩, hmain, ?_⟩
  rw [probQFixedGenericRefined_def] at hmain
  simpa only [card_primePowField, htδ_r, hs_r] using hmain

/-- **Fixed-Field Generic Matrix Dimensions (Prime-Power Scaling Regime)**: for a prime power $q$,
parameters $\nu, \mu, \tau \in (0, 1)$ with $\tau \le \min\{\nu, \mu\}$, positive integer $\ell$,
$n = \lfloor \nu \ell \rfloor_+$, $m = \lfloor \mu \ell \rfloor_+$,
$t = \lfloor \tau \ell \rfloor_+$, $k \le \min\{n, m\}$,
$\delta = \max\{0, k + t - m\} \in \mathbb{Z}$, and $f = 13 \log_q \ell$, whenever
$16 + \sqrt{1 + t + n} + q^9 < \ell$, the output $Y = A(X + W)$ satisfies
$\mathrm{rank}(Y) \in [\min\{t + k, \min\{n, m\}\} - f,\, \min\{t + k, \min\{n, m\}\}]$ and
$\dim_{\mathbb{F}_q}(\mathrm{row}(X) \cap \mathrm{row}(Y)) \in
[\min\{k, n - (t - \delta)\} - f,\, \min\{k, n - (t - \delta)\} + f]$ with probability strictly
greater than $1 - 1 / \ell^3$. -/
theorem lem_qfixed_generic_dimensions (q : {q : ℕ // IsPrimePow q}) {ν μ τ : ℝ}
    (hν : ν ∈ Set.Ioo 0 1) (hμ : μ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1)
    (hτ_le : τ ≤ min ν μ) {ℓ : ℕ} (hℓ0 : 0 < ℓ)
    (k : ℕ) (hk : k ≤ min ⌊ν * (ℓ : ℝ)⌋₊ ⌊μ * (ℓ : ℝ)⌋₊)
    (hℓ : 16 + Real.sqrt (1 + (⌊τ * (ℓ : ℝ)⌋₊ : ℝ) + (⌊ν * (ℓ : ℝ)⌋₊ : ℝ)) +
      (q.1 : ℝ) ^ 9 < (ℓ : ℝ)) :
    let n : ℕ := ⌊ν * (ℓ : ℝ)⌋₊
    let m : ℕ := ⌊μ * (ℓ : ℝ)⌋₊
    let t : ℕ := ⌊τ * (ℓ : ℝ)⌋₊
    let δ : ℤ := max 0 ((k : ℤ) + (t : ℤ) - (m : ℤ))
    let f : ℝ := 13 * Real.logb q.1 ℓ
    let ht : t ≤ min n m := le_min
      (Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_left _ _))
        (Nat.cast_nonneg ℓ)))
      (Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_right _ _))
        (Nat.cast_nonneg ℓ)))
    (((n : ℤ) = ⌊ν * (ℓ : ℝ)⌋ ∧ n ≤ ℓ) ∧ ((m : ℤ) = ⌊μ * (ℓ : ℝ)⌋ ∧ m ≤ ℓ) ∧
      ((t : ℤ) = ⌊τ * (ℓ : ℝ)⌋ ∧ t ≤ ℓ) ∧ (δ : ℝ) = ((k + t - m : ℕ) : ℝ) ∧
      min (k : ℤ) ((n : ℤ) - ((t : ℤ) - δ)) = ((min k (n - (t - (k + t - m))) : ℕ) : ℤ)) ∧
      1 - 1 / (ℓ : ℝ) ^ 3 < probQFixedGenericDimensions (PrimePowField q) n m k t hk ht ℓ ∧
      1 - 1 / (ℓ : ℝ) ^ 3 <
        ((@PMF.uniformFintype
            ({X : Matrix (Fin n) (Fin m) (PrimePowField q) // X.rank = k} ×
              {W : Matrix (Fin n) (Fin m) (PrimePowField q) // W.rank = t} ×
              Matrix.GeneralLinearGroup (Fin n) (PrimePowField q))
            (@instFintypeProd _ _ inferInstance
              (@instFintypeProd _ _ inferInstance
                (Fintype.ofFinite (Matrix.GeneralLinearGroup (Fin n) (PrimePowField q)))))
            (@instNonemptyProd _ _ (nonempty_matrix_rank_eq hk)
              (@instNonemptyProd _ _ (nonempty_matrix_rank_eq ht) ⟨1⟩))).toOuterMeasure
          {p |
            let Y := (p.2.2 : Matrix (Fin n) (Fin n) (PrimePowField q)) * (p.1.1 + p.2.1.1)
            (Y.rank : ℝ) ∈ Set.Icc (((min (t + k) (min n m) : ℕ) : ℝ) - f)
                ((min (t + k) (min n m) : ℕ) : ℝ) ∧
              (Module.finrank (PrimePowField q) ↥(rowSpace p.1.1 ⊓ rowSpace Y) : ℝ) ∈
                Set.Icc (((min (k : ℤ) ((n : ℤ) - ((t : ℤ) - δ)) : ℤ) : ℝ) - f)
                  (((min (k : ℤ) ((n : ℤ) - ((t : ℤ) - δ)) : ℤ) : ℝ) + f)}).toReal := by
  intro n m t δ f ht
  obtain ⟨⟨hn_fl, hm_fl, ht_fl, hδ, -, hs_z⟩, href, -⟩ :=
    lem_qfixed_generic_dimensions_refined q hν hμ hτ hτ_le hℓ0 k hk hℓ
  have hq9 : (Fintype.card (PrimePowField q) : ℝ) ^ 9 < (ℓ : ℝ) := by
    rw [card_primePowField]; linarith [Real.sqrt_nonneg (1 + (t : ℝ) + (n : ℝ))]
  have hmain := href.trans_le (probQFixedGenericRefined_le_probQFixedGenericDimensions hk ht hq9)
  have hs_r : ((min (k : ℤ) ((n : ℤ) - ((t : ℤ) - δ)) : ℤ) : ℝ) =
      ((min k (n - (t - (k + t - m))) : ℕ) : ℝ) := by
    have hz : min (k : ℤ) ((n : ℤ) - ((t : ℤ) - δ)) =
        ((min k (n - (t - (k + t - m))) : ℕ) : ℤ) := hs_z
    rw [hz, Int.cast_natCast]
  refine ⟨⟨hn_fl, hm_fl, ht_fl, hδ, hs_z⟩, hmain, ?_⟩
  rw [probQFixedGenericDimensions_def] at hmain
  simpa only [card_primePowField, hs_r, f] using hmain

/-- Joint non-vacuity witness in the fixed-field prime-power scaling regime: at $q = 2$,
$\nu = 3/4$, $\mu = 4/5$, $\tau = 1/4$, $\ell = 1000$, and $k = 300$ (giving nontrivial positive
dimensions $n = 750$, $m = 800$, $t = 250$ with $0 < t < k < n < m$), all scaling hypotheses hold
simultaneously and the subspace-intersection and generic-matrix-dimensions concentration
probabilities satisfy $\ge 1 - 10^{-21}$ and $> 1 - 10^{-9}$, respectively. -/
theorem exists_fixed_q_dimensions_witness :
    ∃ (q : {q : ℕ // IsPrimePow q}) (ν μ τ : ℝ) (ℓ k : ℕ),
      ν ∈ Set.Ioo 0 1 ∧ μ ∈ Set.Ioo 0 1 ∧ τ ∈ Set.Ioo 0 1 ∧ τ ≤ min ν μ ∧
        0 < ℓ ∧ 0 < ⌊τ * (ℓ : ℝ)⌋₊ ∧ ⌊τ * (ℓ : ℝ)⌋₊ < k ∧
        k < min ⌊ν * (ℓ : ℝ)⌋₊ ⌊μ * (ℓ : ℝ)⌋₊ ∧
        Real.sqrt (⌊τ * (ℓ : ℝ)⌋₊ : ℝ) * (q.1 : ℝ) ^ 2 < (ℓ : ℝ) ∧
        16 + Real.sqrt (1 + (⌊τ * (ℓ : ℝ)⌋₊ : ℝ) + (⌊ν * (ℓ : ℝ)⌋₊ : ℝ)) +
          (q.1 : ℝ) ^ 9 < (ℓ : ℝ) ∧
        ∃ (hk : k ≤ min ⌊ν * (ℓ : ℝ)⌋₊ ⌊μ * (ℓ : ℝ)⌋₊)
          (ht : ⌊τ * (ℓ : ℝ)⌋₊ ≤ min ⌊ν * (ℓ : ℝ)⌋₊ ⌊μ * (ℓ : ℝ)⌋₊),
          1 - 1 / (ℓ : ℝ) ^ 7 ≤
            probQFixedSubspaceInf (PrimePowField q) ⌊μ * (ℓ : ℝ)⌋₊ k ⌊τ * (ℓ : ℝ)⌋₊
              (hk.trans (Nat.min_le_right _ _)) (ht.trans (Nat.min_le_right _ _)) ℓ ∧
          1 - 1 / (ℓ : ℝ) ^ 3 <
            probQFixedGenericRefined (PrimePowField q) ⌊ν * (ℓ : ℝ)⌋₊ ⌊μ * (ℓ : ℝ)⌋₊
              k ⌊τ * (ℓ : ℝ)⌋₊ hk ht ℓ := by
  let q : {q : ℕ // IsPrimePow q} := ⟨2, Nat.prime_two.isPrimePow⟩
  have hn : ⌊(3 / 4 : ℝ) * ((1000 : ℕ) : ℝ)⌋₊ = 750 :=
    (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hm : ⌊(4 / 5 : ℝ) * ((1000 : ℕ) : ℝ)⌋₊ = 800 :=
    (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have ht : ⌊(1 / 4 : ℝ) * ((1000 : ℕ) : ℝ)⌋₊ = 250 :=
    (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have h10 : Real.sqrt (250 : ℝ) * ((2 : ℕ) : ℝ) ^ 2 < ((1000 : ℕ) : ℝ) := by
    have hs : Real.sqrt (250 : ℝ) < 16 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    norm_num; linarith
  have h11 : 16 + Real.sqrt (1 + (250 : ℝ) + (750 : ℝ)) + ((2 : ℕ) : ℝ) ^ 9 <
      ((1000 : ℕ) : ℝ) := by
    have hs : Real.sqrt (1 + (250 : ℝ) + (750 : ℝ)) < 32 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    norm_num at hs ⊢; linarith
  have h10' : Real.sqrt (⌊(1 / 4 : ℝ) * ((1000 : ℕ) : ℝ)⌋₊ : ℝ) * (q.1 : ℝ) ^ 2 <
      ((1000 : ℕ) : ℝ) := by rw [ht]; exact h10
  have h11' : 16 + Real.sqrt (1 + (⌊(1 / 4 : ℝ) * ((1000 : ℕ) : ℝ)⌋₊ : ℝ) +
      (⌊(3 / 4 : ℝ) * ((1000 : ℕ) : ℝ)⌋₊ : ℝ)) + (q.1 : ℝ) ^ 9 < ((1000 : ℕ) : ℝ) := by
    rw [ht, hn]; exact h11
  refine ⟨q, 3 / 4, 4 / 5, 1 / 4, 1000, 300, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by omega,
    by omega, by omega, by omega, h10', h11', ?_⟩
  have hk_le : 300 ≤ min ⌊(3 / 4 : ℝ) * ((1000 : ℕ) : ℝ)⌋₊
      ⌊(4 / 5 : ℝ) * ((1000 : ℕ) : ℝ)⌋₊ := by omega
  have ht_le : ⌊(1 / 4 : ℝ) * ((1000 : ℕ) : ℝ)⌋₊ ≤
      min ⌊(3 / 4 : ℝ) * ((1000 : ℕ) : ℝ)⌋₊ ⌊(4 / 5 : ℝ) * ((1000 : ℕ) : ℝ)⌋₊ := by omega
  refine ⟨hk_le, ht_le, ?_, ?_⟩
  · exact one_sub_inv_pow_seven_le_probQFixedSubspaceInf _ _ (by omega)
      (by rwa [card_primePowField])
  · exact one_sub_inv_pow_three_lt_probQFixedGenericRefined hk_le ht_le
      (by rwa [card_primePowField]) (by omega)

end GenericMatrixDimensions

end Papers.arxiv_2210_14100

end
