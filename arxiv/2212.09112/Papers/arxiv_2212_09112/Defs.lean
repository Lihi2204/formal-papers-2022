module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "On the Dotsenko-Fateev
   complex twin of the Selberg integral and its extensions", arXiv:2212.09112 (arXiv:2212.09112v1),
   https://arxiv.org/abs/2212.09112, DOI: https://doi.org/10.1007/s11139-023-00804-3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexFieldBeta.Dirichlet

/-!
# Neretin Complex Selberg Configuration Spaces, Dirichlet Proposition, and Triangle Integral

Defines the configuration spaces $\mathcal{C}_n^m$ and $\mathcal{C}_n$ with their
volume-preserving row-peeling equivalences, Proposition 2.1, the Main and Dual Selberg Lemmas,
and Theorem 1 from
Neretin (`arXiv:2212.09112v1`):

1. **Configuration spaces & volume-preserving equivalences**:
   `NeretinTrapezoidSpace`, `NeretinTriangleSpace`, `neretinTrapezoidSelfEquiv`,
   `neretinTrapezoidSplitTopEquiv`, `neretinTriangleOneEquiv`, `neretinTriangleSuccEquiv`.
2. **Proposition 2.1**:
   `IsNeretinDirichletConv`, `neretinExtendedBeta_eq`, `integrable_neretinDirichlet_iff`,
   `neretinDirichlet_succ`, `neretinDirichlet_eq`, `neretinDirichlet_eq_prod_of_sum_eq_unit`.
3. **Main Lemma**:
   `neretinMainLemmaIntegrand`, `neretinMainLemmaIntegral`, `neretinMainLemmaRHS`,
   `IsNeretinMainLemmaConv`.
4. **Dual Lemma**:
   `neretinDualLemmaIntegrand`, `neretinDualLemmaIntegral`, `neretinDualLemmaRHS`,
   `IsNeretinDualLemmaConv`.
5. **Theorem 1**:
   `neretinTriangleIntegrand`, `neretinTriangleIntegral`, `neretinTriangleRHS`,
   `IsNeretinTriangleConv`, and `isNeretinTriangleConv_nonzeroSpin_witness`.

## Main declarations

- `Papers.arxiv_2212_09112.NeretinTrapezoidSpace`,
  `Papers.arxiv_2212_09112.NeretinTriangleSpace`,
  `Papers.arxiv_2212_09112.neretinTrapezoidSelfEquiv`,
  `Papers.arxiv_2212_09112.volume_preserving_neretinTrapezoidSelfEquiv`,
  `Papers.arxiv_2212_09112.neretinTrapezoidSplitTopEquiv`,
  `Papers.arxiv_2212_09112.volume_preserving_neretinTrapezoidSplitTopEquiv`,
  `Papers.arxiv_2212_09112.neretinTriangleOneEquiv`,
  `Papers.arxiv_2212_09112.volume_preserving_neretinTriangleOneEquiv`,
  `Papers.arxiv_2212_09112.neretinTriangleSuccEquiv`,
  `Papers.arxiv_2212_09112.volume_preserving_neretinTriangleSuccEquiv`.
- `Papers.arxiv_2212_09112.IsNeretinDirichletConv`,
  `Papers.arxiv_2212_09112.neretinExtendedBeta_eq`,
  `Papers.arxiv_2212_09112.integrable_neretinDirichlet_iff`,
  `Papers.arxiv_2212_09112.neretinDirichlet_succ`,
  `Papers.arxiv_2212_09112.neretinDirichlet_eq`,
  `Papers.arxiv_2212_09112.neretinDirichlet_eq_prod_of_sum_eq_unit`.
- `Papers.arxiv_2212_09112.neretinMainLemmaIntegrand`,
  `Papers.arxiv_2212_09112.neretinMainLemmaIntegral`,
  `Papers.arxiv_2212_09112.neretinMainLemmaRHS`,
  `Papers.arxiv_2212_09112.IsNeretinMainLemmaConv`,
  `Papers.arxiv_2212_09112.measurable_neretinMainLemmaIntegrand`,
  `Papers.arxiv_2212_09112.norm_neretinMainLemmaIntegrand`,
  `Papers.arxiv_2212_09112.norm_neretinMainLemmaIntegrand_eq_ofComplex`.
- `Papers.arxiv_2212_09112.neretinDualLemmaIntegrand`,
  `Papers.arxiv_2212_09112.neretinDualLemmaIntegral`,
  `Papers.arxiv_2212_09112.neretinDualLemmaRHS`,
  `Papers.arxiv_2212_09112.IsNeretinDualLemmaConv`,
  `Papers.arxiv_2212_09112.measurable_neretinDualLemmaIntegrand`,
  `Papers.arxiv_2212_09112.norm_neretinDualLemmaIntegrand`,
  `Papers.arxiv_2212_09112.norm_neretinDualLemmaIntegrand_eq_ofComplex`.
- `Papers.arxiv_2212_09112.neretinTriangleIntegrand`,
  `Papers.arxiv_2212_09112.neretinTriangleIntegral`,
  `Papers.arxiv_2212_09112.neretinTriangleRHS`,
  `Papers.arxiv_2212_09112.IsNeretinTriangleConv`,
  `Papers.arxiv_2212_09112.measurable_neretinTriangleIntegrand`,
  `Papers.arxiv_2212_09112.norm_neretinTriangleIntegrand_eq_ofComplex`,
  `Papers.arxiv_2212_09112.isNeretinTriangleConv_nonzeroSpin_witness`,
  `Papers.arxiv_2212_09112.gammaC_paper_sin_reflection_discrepancy_witness`.

## Source correspondence

- Yu. A. Neretin, *On the Dotsenko-Fateev complex twin of the Selberg integral and its
  extensions*, `arXiv:2212.09112v1`: `\label{eq:gamma}`, Proposition 2.1,
  `\label{th:2}` space $\mathcal{C}_n^m$, and
  `\label{l:dual}`.

## Formalization Notes

- In `arXiv:2212.09112v1`, the final expression of `\label{eq:gamma}` (line 483) writes
  `i^{a' - a} / π · Γ(a) Γ(a') sin(π a')` instead of `i^{a - a'} / π · Γ(a) Γ(a') sin(π a')`,
  which differs by `-1` whenever `a - a'` is odd
  (`Papers.arxiv_2212_09112.gammaC_paper_sin_reflection_discrepancy_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2212_09112

open Complex Filter MeasureTheory Set
open scoped BigOperators ENNReal Real

/-! ### Private helpers -/

private lemma floor_sum {ι : Type*} (s : Finset ι) (α : ι → FieldExponent) :
    (∑ j ∈ s, α j).floor = ∑ j ∈ s, (α j).floor := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, FieldExponent.floor_add, ih]

private lemma ofComplex_floor_sub_unit (α : FieldExponent) :
    FieldExponent.ofComplex α.floor - FieldExponent.unit =
      FieldExponent.ofComplex (α - FieldExponent.unit).floor := by
  rw [FieldExponent.floor_sub, FieldExponent.floor_unit, FieldExponent.unit_def,
    ← FieldExponent.ofComplex_sub, ofReal_sub, ofReal_one]

private lemma ofComplex_floor_sub_sub (α β γ : FieldExponent) :
    FieldExponent.ofComplex α.floor - FieldExponent.ofComplex β.floor -
        FieldExponent.ofComplex γ.floor =
      FieldExponent.ofComplex (α - β - γ).floor := by
  rw [← FieldExponent.ofComplex_sub, ← FieldExponent.ofComplex_sub,
    FieldExponent.floor_sub, FieldExponent.floor_sub, ofReal_sub, ofReal_sub]

private lemma fieldPow_ofComplex_unit (z : ℂ) :
    fieldPow z (FieldExponent.ofComplex FieldExponent.unit.floor) =
      fieldPow z FieldExponent.unit := by
  rw [FieldExponent.floor_unit, ofReal_one, ← FieldExponent.unit_def]

private lemma measurable_fieldPow_sub {α : Type*} [MeasurableSpace α] {f g : α → ℂ}
    (hf : Measurable f) (hg : Measurable g) (e : FieldExponent) :
    Measurable (fun x ↦ fieldPow (f x - g x) e) :=
  (measurable_fieldPow e).comp (hf.sub hg)

private lemma measurable_fieldPow_pair {α : Type*} [MeasurableSpace α] {f : α → ℂ}
    (hf : Measurable f) (e₁ e₂ : FieldExponent) :
    Measurable (fun x ↦ fieldPow (f x) e₁ * fieldPow (1 - f x) e₂) :=
  ((measurable_fieldPow e₁).comp hf).mul
    ((measurable_fieldPow e₂).comp (measurable_const.sub hf))

/-! ### 1. Configuration spaces and measure-preserving equivalences -/

/-- Trapezoidal configuration space
$\mathcal{C}_n^m = \mathbb{C}^m \times \mathbb{C}^{m+1} \times \dots \times \mathbb{C}^n$. -/
abbrev NeretinTrapezoidSpace (m n : ℕ) : Type :=
  (j : Fin (n + 1 - m)) → (Fin (m + j.1) → ℂ)

/-- Triangular configuration space
$\mathcal{C}_n = \mathbb{C}^1 \times \mathbb{C}^2 \times \dots \times \mathbb{C}^n$. -/
abbrev NeretinTriangleSpace (n : ℕ) : Type :=
  NeretinTrapezoidSpace 1 n

/-- Measurable equivalence identifying `NeretinTrapezoidSpace n n` with `Fin n → ℂ`. -/
noncomputable def neretinTrapezoidSelfEquiv (n : ℕ) :
    NeretinTrapezoidSpace n n ≃ᵐ (Fin n → ℂ) where
  toFun Z p := Z ⟨0, by omega⟩ p
  invFun z _ p := z (Fin.cast (by omega) p)
  left_inv Z := by
    funext j p; rcases j with ⟨v, hv⟩; obtain rfl : v = 0 := by omega
    exact congrArg (Z ⟨0, hv⟩) (Fin.ext rfl)
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun p ↦
    (measurable_pi_apply p).comp (measurable_pi_apply (⟨0, by omega⟩ : Fin (n + 1 - n)))
  measurable_invFun := measurable_pi_iff.mpr fun _ ↦
    measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (Fin.cast (by omega) p)

@[simp]
theorem neretinTrapezoidSelfEquiv_apply (n : ℕ) (Z : NeretinTrapezoidSpace n n) (p : Fin n) :
    neretinTrapezoidSelfEquiv n Z p = Z ⟨0, by omega⟩ p := rfl

@[simp]
theorem neretinTrapezoidSelfEquiv_symm_apply (n : ℕ) (z : Fin n → ℂ)
    (j : Fin (n + 1 - n)) (p : Fin (n + j.1)) :
    (neretinTrapezoidSelfEquiv n).symm z j p = z (Fin.cast (by omega) p) := rfl

/-- `neretinTrapezoidSelfEquiv n` preserves Lebesgue volume. -/
theorem volume_preserving_neretinTrapezoidSelfEquiv (n : ℕ) :
    MeasurePreserving (neretinTrapezoidSelfEquiv n) volume volume := by
  let f : Fin 1 ≃ Fin (n + 1 - n) := finCongr (by omega)
  let e1 := (MeasurableEquiv.piCongrLeft (fun j : Fin (n + 1 - n) ↦ Fin (n + j.1) → ℂ) f).symm
  let e2 := MeasurableEquiv.piUnique (fun i : Fin 1 ↦ Fin (n + (f i).1) → ℂ)
  let e3 := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℂ)
    (finCongr (show n + (f default).1 = n by dsimp [f]))
  have h1 : MeasurePreserving e1 volume volume := (volume_measurePreserving_piCongrLeft _ f).symm
  have h2 : MeasurePreserving e2 volume volume := volume_preserving_piUnique _
  have h3 : MeasurePreserving e3 volume volume := volume_measurePreserving_piCongrLeft _ _
  have hcomp : MeasurePreserving (e1.trans (e2.trans e3)) volume volume := h3.comp (h2.comp h1)
  have heq : ⇑(neretinTrapezoidSelfEquiv n) = ⇑(e1.trans (e2.trans e3)) := by funext Z p; rfl
  exact ⟨(neretinTrapezoidSelfEquiv n).measurable, by rw [heq]; exact hcomp.map_eq⟩

/-- Measurable equivalence peeling off the top row `Fin k → ℂ` from
`NeretinTrapezoidSpace k n` when `k < n`. -/
noncomputable def neretinTrapezoidSplitTopEquiv {k n : ℕ} (hk : k < n) :
    NeretinTrapezoidSpace k n ≃ᵐ (Fin k → ℂ) × NeretinTrapezoidSpace (k + 1) n where
  toEquiv :=
    { toFun Z :=
        (fun α ↦ Z ⟨0, by omega⟩ α,
          fun j α ↦ Z ⟨j.1 + 1, by have hj := j.isLt; omega⟩
            (Fin.cast (Nat.add_right_comm k 1 j.1) α))
      invFun p j α :=
        if hj : j.1 = 0 then p.1 (Fin.cast (show k + j.1 = k by rw [hj, add_zero]) α)
        else p.2 ⟨j.1 - 1, by have hj' := j.isLt; omega⟩
          (Fin.cast (show k + j.1 = k + 1 + (j.1 - 1) by omega) α)
      left_inv Z := by
        funext j α; rcases j with ⟨v, hv⟩; rcases Nat.eq_zero_or_pos v with rfl | hvpos
        · rfl
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hvpos.ne'; simp [Fin.cast_cast]
      right_inv p := by rcases p with ⟨z, Z'⟩; ext α <;> simp [Fin.cast_cast] }
  measurable_toFun :=
    (measurable_pi_iff.mpr fun α ↦
      (measurable_pi_apply α).comp (measurable_pi_apply (⟨0, by omega⟩ : Fin (n + 1 - k)))).prodMk
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun α ↦
        (measurable_pi_apply (Fin.cast (Nat.add_right_comm k 1 j.1) α)).comp
          (measurable_pi_apply (⟨j.1 + 1, by have hj := j.isLt; omega⟩ : Fin (n + 1 - k))))
  measurable_invFun := measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun α ↦ by
    rcases j with ⟨v, hv⟩; rcases Nat.eq_zero_or_pos v with rfl | hvpos
    · exact (measurable_pi_apply α).comp measurable_fst
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hvpos.ne'
      let idx : Fin (n + 1 - (k + 1)) := ⟨m, by omega⟩
      let h1 : Measurable (fun Z' : NeretinTrapezoidSpace (k + 1) n ↦ Z' idx) :=
        measurable_pi_apply idx
      let h2 : Measurable (fun f : Fin (k + 1 + idx.1) → ℂ ↦
          f (Fin.cast (show k + (m + 1) = k + 1 + idx.1 by dsimp [idx]; omega) α)) :=
        measurable_pi_apply _
      exact (h2.comp h1).comp measurable_snd

@[simp]
theorem neretinTrapezoidSplitTopEquiv_apply_fst {k n : ℕ} (hk : k < n)
    (Z : NeretinTrapezoidSpace k n) (α : Fin k) :
    (neretinTrapezoidSplitTopEquiv hk Z).1 α = Z ⟨0, by omega⟩ α := rfl

@[simp]
theorem neretinTrapezoidSplitTopEquiv_apply_snd {k n : ℕ} (hk : k < n)
    (Z : NeretinTrapezoidSpace k n) (j : Fin (n + 1 - (k + 1))) (α : Fin (k + 1 + j.1)) :
    (neretinTrapezoidSplitTopEquiv hk Z).2 j α =
      Z ⟨j.1 + 1, by have hj := j.isLt; omega⟩
        (Fin.cast (Nat.add_right_comm k 1 j.1) α) := rfl

@[simp]
theorem neretinTrapezoidSplitTopEquiv_symm_apply {k n : ℕ} (hk : k < n)
    (z : Fin k → ℂ) (Z' : NeretinTrapezoidSpace (k + 1) n)
    (j : Fin (n + 1 - k)) (α : Fin (k + j.1)) :
    (neretinTrapezoidSplitTopEquiv hk).symm (z, Z') j α =
      if hj : j.1 = 0 then z (Fin.cast (show k + j.1 = k by rw [hj, add_zero]) α)
      else Z' ⟨j.1 - 1, by have hj' := j.isLt; omega⟩
        (Fin.cast (show k + j.1 = k + 1 + (j.1 - 1) by omega) α) := rfl

/-- `neretinTrapezoidSplitTopEquiv` preserves Lebesgue volume. -/
theorem volume_preserving_neretinTrapezoidSplitTopEquiv {k n : ℕ} (hk : k < n) :
    MeasurePreserving (neretinTrapezoidSplitTopEquiv hk) volume volume := by
  let f : Fin (n - k + 1) ≃ Fin (n + 1 - k) := finCongr (by omega)
  let g : Fin (n - k) ≃ Fin (n + 1 - (k + 1)) := finCongr (by omega)
  let e1 := (MeasurableEquiv.piCongrLeft (fun j : Fin (n + 1 - k) ↦ Fin (k + j.1) → ℂ) f).symm
  let e2 := MeasurableEquiv.piFinSuccAbove (fun i : Fin (n - k + 1) ↦ Fin (k + (f i).1) → ℂ) 0
  let eTop := MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℂ)
    (finCongr (show k + (f 0).1 = k by dsimp [f]))
  let eRow := fun i : Fin (n - k) ↦
    MeasurableEquiv.piCongrLeft (fun _ : Fin (k + 1 + (g i).1) ↦ ℂ)
      (finCongr (show k + (f i.succ).1 = k + 1 + (g i).1 by dsimp [f, g]; omega))
  let eTail := (MeasurableEquiv.piCongrRight eRow).trans
    (MeasurableEquiv.piCongrLeft (fun j : Fin (n + 1 - (k + 1)) ↦ Fin (k + 1 + j.1) → ℂ) g)
  have h1 : MeasurePreserving e1 volume volume := (volume_measurePreserving_piCongrLeft _ f).symm
  have h2 : MeasurePreserving e2 volume volume := volume_preserving_piFinSuccAbove _ 0
  have hTop : MeasurePreserving eTop volume volume := volume_measurePreserving_piCongrLeft _ _
  have hRow_fn : MeasurePreserving
      (fun (a : (i : Fin (n - k)) → Fin (k + (f i.succ).1) → ℂ) (i : Fin (n - k)) ↦
        (eRow i) (a i)) volume volume :=
    volume_preserving_pi (f := fun i ↦ ⇑(eRow i)) fun _ ↦ volume_measurePreserving_piCongrLeft _ _
  have hRow : MeasurePreserving (MeasurableEquiv.piCongrRight eRow) volume volume :=
    ⟨(MeasurableEquiv.piCongrRight eRow).measurable, hRow_fn.map_eq⟩
  have hLeft : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun j : Fin (n + 1 - (k + 1)) ↦ Fin (k + 1 + j.1) → ℂ) g)
      volume volume :=
    volume_measurePreserving_piCongrLeft
      (fun j : Fin (n + 1 - (k + 1)) ↦ Fin (k + 1 + j.1) → ℂ) g
  have hTail : MeasurePreserving eTail volume volume := hLeft.comp hRow
  have hcomp : MeasurePreserving (e1.trans (e2.trans (eTop.prodCongr eTail))) volume volume := by
    rw [Measure.volume_eq_prod]; exact (hTop.prod hTail).comp (h2.comp h1)
  have heq : ⇑(neretinTrapezoidSplitTopEquiv hk) =
      ⇑(e1.trans (e2.trans (eTop.prodCongr eTail))) := by
    funext Z; refine Prod.ext (funext fun _ ↦ rfl) (funext fun α ↦ funext fun β ↦ ?_)
    obtain ⟨i, rfl⟩ := g.surjective α
    have h1_eq : (e1.trans (e2.trans (eTop.prodCongr eTail)) Z).2 (g i) =
        MeasurableEquiv.piCongrRight eRow (e2 (e1 Z)).2 i :=
      MeasurableEquiv.piCongrLeft_apply_apply g (β := fun j ↦ Fin (k + 1 + j.1) → ℂ)
        (MeasurableEquiv.piCongrRight eRow (e2 (e1 Z)).2) i
    rw [h1_eq]
    let fg := finCongr (show k + (f i.succ).1 = k + 1 + (g i).1 by dsimp [f, g]; omega)
    obtain ⟨γ, rfl⟩ := fg.surjective β
    have h2_eq : MeasurableEquiv.piCongrRight eRow (e2 (e1 Z)).2 i (fg γ) =
        (e2 (e1 Z)).2 i γ :=
      MeasurableEquiv.piCongrLeft_apply_apply fg (β := fun _ ↦ ℂ) ((e2 (e1 Z)).2 i) γ
    rw [h2_eq]
    have hidx : f (Fin.succAbove 0 i) = ⟨(g i).1 + 1, by have hj := (g i).isLt; omega⟩ := by
      ext; dsimp [f, g]
    have hrow : ∀ (a b : Fin (n + 1 - k)) (hab : a = b) (q : Fin (k + a.1)),
        Z a q = Z b (Fin.cast (by rw [hab]) q) := by rintro a b rfl q; rfl
    exact (hrow _ _ hidx γ).symm
  exact ⟨(neretinTrapezoidSplitTopEquiv hk).measurable, by rw [heq]; exact hcomp.map_eq⟩

/-- Measurable equivalence identifying `NeretinTriangleSpace 1` with `Fin 1 → ℂ`. -/
noncomputable def neretinTriangleOneEquiv : NeretinTriangleSpace 1 ≃ᵐ (Fin 1 → ℂ) :=
  neretinTrapezoidSelfEquiv 1

@[simp]
theorem neretinTriangleOneEquiv_apply (Z : NeretinTriangleSpace 1) (p : Fin 1) :
    neretinTriangleOneEquiv Z p = Z 0 p := rfl

@[simp]
theorem neretinTriangleOneEquiv_symm_apply (z : Fin 1 → ℂ) (j : Fin 1) (p : Fin (1 + j.1)) :
    neretinTriangleOneEquiv.symm z j p = z (Fin.cast (by omega) p) := rfl

/-- `neretinTriangleOneEquiv` preserves Lebesgue volume. -/
theorem volume_preserving_neretinTriangleOneEquiv :
    MeasurePreserving neretinTriangleOneEquiv volume volume :=
  volume_preserving_neretinTrapezoidSelfEquiv 1

/-- Measurable equivalence peeling off the bottom row `Fin (n + 1) → ℂ` from
`NeretinTriangleSpace (n + 1)`. -/
noncomputable def neretinTriangleSuccEquiv (n : ℕ) :
    NeretinTriangleSpace (n + 1) ≃ᵐ (Fin (n + 1) → ℂ) × NeretinTriangleSpace n where
  toEquiv :=
    { toFun Z :=
        (fun p ↦ Z (Fin.last n) (Fin.cast (Nat.add_comm n 1) p), fun j ↦ Z j.castSucc)
      invFun p :=
        Fin.lastCases (motive := fun j : Fin (n + 1) ↦ Fin (1 + j.1) → ℂ)
          (fun q ↦ p.1 (Fin.cast (Nat.add_comm 1 n) q)) p.2
      left_inv Z := by
        funext j α; revert α; refine Fin.lastCases ?_ (fun i α ↦ ?_) j
        · simp [Fin.cast_cast]
        · simp
      right_inv p := by rcases p with ⟨u, Z'⟩; ext q <;> simp [Fin.cast_cast] }
  measurable_toFun :=
    (measurable_pi_iff.mpr fun p ↦
      (measurable_pi_apply (Fin.cast (Nat.add_comm n 1) p)).comp
        (measurable_pi_apply (Fin.last n))).prodMk
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc)
  measurable_invFun := measurable_pi_iff.mpr fun j ↦ by
    change Measurable fun p : (Fin (n + 1) → ℂ) × NeretinTriangleSpace n ↦
      Fin.lastCases (motive := fun j : Fin (n + 1) ↦ Fin (1 + j.1) → ℂ)
        (fun q ↦ p.1 (Fin.cast (Nat.add_comm 1 n) q)) p.2 j
    revert j; refine Fin.lastCases ?_ (fun i ↦ ?_)
    · simp only [Fin.lastCases_last]
      exact measurable_pi_iff.mpr fun q ↦
        (measurable_pi_apply (Fin.cast (Nat.add_comm 1 n) q)).comp measurable_fst
    · simp only [Fin.lastCases_castSucc]; exact (measurable_pi_apply i).comp measurable_snd

@[simp]
theorem neretinTriangleSuccEquiv_apply_fst (n : ℕ) (Z : NeretinTriangleSpace (n + 1))
    (p : Fin (n + 1)) :
    (neretinTriangleSuccEquiv n Z).1 p = Z (Fin.last n) (Fin.cast (Nat.add_comm n 1) p) := rfl

@[simp]
theorem neretinTriangleSuccEquiv_apply_snd (n : ℕ) (Z : NeretinTriangleSpace (n + 1))
    (j : Fin n) :
    (neretinTriangleSuccEquiv n Z).2 j = Z j.castSucc := rfl

@[simp]
theorem neretinTriangleSuccEquiv_symm_apply_castSucc (n : ℕ) (u : Fin (n + 1) → ℂ)
    (Z' : NeretinTriangleSpace n) (j : Fin n) :
    (neretinTriangleSuccEquiv n).symm (u, Z') j.castSucc = Z' j := by
  change Fin.lastCases (motive := fun i : Fin (n + 1) ↦ Fin (1 + i.1) → ℂ)
    (fun q ↦ u (Fin.cast (Nat.add_comm 1 n) q)) Z' j.castSucc = Z' j
  rw [Fin.lastCases_castSucc]

@[simp]
theorem neretinTriangleSuccEquiv_symm_apply_last (n : ℕ) (u : Fin (n + 1) → ℂ)
    (Z' : NeretinTriangleSpace n) (p : Fin (1 + n)) :
    (neretinTriangleSuccEquiv n).symm (u, Z') (Fin.last n) p =
      u (Fin.cast (Nat.add_comm 1 n) p) := by
  change Fin.lastCases (motive := fun j : Fin (n + 1) ↦ Fin (1 + j.1) → ℂ)
    (fun q ↦ u (Fin.cast (Nat.add_comm 1 n) q)) Z' (Fin.last n) p = _
  rw [Fin.lastCases_last]

/-- `neretinTriangleSuccEquiv n` preserves Lebesgue volume. -/
theorem volume_preserving_neretinTriangleSuccEquiv (n : ℕ) :
    MeasurePreserving (neretinTriangleSuccEquiv n) volume volume := by
  let e1 := MeasurableEquiv.piFinSuccAbove
    (fun j : Fin (n + 1) ↦ Fin (1 + j.1) → ℂ) (Fin.last n)
  let e2 := MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ ℂ) (finCongr (Nat.add_comm 1 n))
  let eRow := fun j : Fin n ↦
    MeasurableEquiv.piCongrLeft (fun _ : Fin (1 + j.1) ↦ ℂ)
      (finCongr (show 1 + ((Fin.last n).succAbove j).1 = 1 + j.1 by simp))
  let e3 := MeasurableEquiv.piCongrRight eRow
  have hRow_fn : MeasurePreserving
      (fun (a : (j : Fin n) → Fin (1 + ((Fin.last n).succAbove j).1) → ℂ) (i : Fin n) ↦
        (eRow i) (a i)) volume volume :=
    volume_preserving_pi (f := fun i ↦ ⇑(eRow i)) fun _ ↦ volume_measurePreserving_piCongrLeft _ _
  have hRow : MeasurePreserving e3 volume volume := ⟨e3.measurable, hRow_fn.map_eq⟩
  have hcomp : MeasurePreserving (e1.trans (e2.prodCongr e3)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact ((volume_measurePreserving_piCongrLeft _ _).prod hRow).comp
      (volume_preserving_piFinSuccAbove _ (Fin.last n))
  have heq : ⇑(neretinTriangleSuccEquiv n) = ⇑(e1.trans (e2.prodCongr e3)) := by
    funext Z; refine Prod.ext (funext fun p ↦ ?_) (funext fun p ↦ funext fun α ↦ ?_)
    · obtain ⟨q, rfl⟩ := (finCongr (Nat.add_comm 1 n)).surjective p
      change Z (Fin.last n) (Fin.cast (Nat.add_comm n 1) (finCongr (Nat.add_comm 1 n) q)) =
        e2 (e1 Z).1 (finCongr (Nat.add_comm 1 n) q)
      dsimp only [e2]; rw [MeasurableEquiv.piCongrLeft_apply_apply]; rfl
    · let fp := finCongr (show 1 + ((Fin.last n).succAbove p).1 = 1 + p.1 by simp)
      obtain ⟨β, rfl⟩ := fp.surjective α
      have h2_eq : (e1.trans (e2.prodCongr e3) Z).2 p (fp β) = (e1 Z).2 p β :=
        MeasurableEquiv.piCongrLeft_apply_apply fp (β := fun _ ↦ ℂ) ((e1 Z).2 p) β
      rw [h2_eq]
      have hrow : ∀ (a b : Fin (n + 1)) (hab : a = b) (γ : Fin (1 + a.1)),
          Z a γ = Z b (Fin.cast (by rw [hab]) γ) := by rintro a b rfl γ; rfl
      exact (hrow _ _ (congrFun Fin.succAbove_last p) β).symm
  exact ⟨(neretinTriangleSuccEquiv n).measurable, by rw [heq]; exact hcomp.map_eq⟩

/-! ### 2. Main Lemma (`l:main`) and Dual Lemma (`l:dual`) -/

/-- Integrand of Neretin's Main Lemma on `Fin (m + 1) → ℂ`. -/
noncomputable def neretinMainLemmaIntegrand {m : ℕ} (z : Fin m → ℂ) (σ τ : FieldExponent)
    (θ : Fin m → FieldExponent) (u : Fin (m + 1) → ℂ) : ℂ :=
  (∏ p : Fin (m + 1), fieldPow (u p) (σ - FieldExponent.unit) *
      fieldPow (1 - u p) (τ - FieldExponent.unit)) *
    (∏ α : Fin m, ∏ p : Fin (m + 1), fieldPow (u p - z α) (θ α - FieldExponent.unit)) *
    (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, fieldPow (u p - u q) FieldExponent.unit)

/-- Unfolding identity for `neretinMainLemmaIntegrand`. -/
theorem neretinMainLemmaIntegrand_def {m : ℕ} (z : Fin m → ℂ) (σ τ : FieldExponent)
    (θ : Fin m → FieldExponent) (u : Fin (m + 1) → ℂ) :
    neretinMainLemmaIntegrand z σ τ θ u =
      (∏ p : Fin (m + 1), fieldPow (u p) (σ - FieldExponent.unit) *
          fieldPow (1 - u p) (τ - FieldExponent.unit)) *
        (∏ α : Fin m, ∏ p : Fin (m + 1), fieldPow (u p - z α) (θ α - FieldExponent.unit)) *
        (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, fieldPow (u p - u q) FieldExponent.unit) := rfl

@[simp, grind =]
theorem neretinMainLemmaIntegrand_zero (z : Fin 0 → ℂ) (σ τ : FieldExponent)
    (θ : Fin 0 → FieldExponent) (u : Fin 1 → ℂ) :
    neretinMainLemmaIntegrand z σ τ θ u = betaCIntegrand σ τ (u 0) := by
  rw [neretinMainLemmaIntegrand_def, betaCIntegrand_def]; simp

/-- Measurability of `u ↦ neretinMainLemmaIntegrand z σ τ θ u` on `Fin (m + 1) → ℂ`. -/
theorem measurable_neretinMainLemmaIntegrand {m : ℕ} (z : Fin m → ℂ) (σ τ : FieldExponent)
    (θ : Fin m → FieldExponent) : Measurable (neretinMainLemmaIntegrand z σ τ θ) := by
  rw [show neretinMainLemmaIntegrand z σ τ θ = _ from
    funext (neretinMainLemmaIntegrand_def z σ τ θ)]
  refine ((Finset.measurable_prod Finset.univ fun p _ ↦
      measurable_fieldPow_pair (continuous_apply p).measurable _ _).mul
    (Finset.measurable_prod Finset.univ fun α _ ↦ Finset.measurable_prod Finset.univ fun p _ ↦
      measurable_fieldPow_sub (continuous_apply p).measurable measurable_const _)).mul ?_
  exact Finset.measurable_prod Finset.univ fun p _ ↦ Finset.measurable_prod (Finset.Ioi p) fun q _ ↦
    measurable_fieldPow_sub (continuous_apply p).measurable (continuous_apply q).measurable _

/-- Modulus of `neretinMainLemmaIntegrand` away from zeros and diagonals. -/
theorem norm_neretinMainLemmaIntegrand {m : ℕ} (z : Fin m → ℂ) (σ τ : FieldExponent)
    (θ : Fin m → FieldExponent) {u : Fin (m + 1) → ℂ} (hu0 : ∀ p, u p ≠ 0)
    (hu1 : ∀ p, u p ≠ 1) (huz : ∀ α p, u p ≠ z α) (huu : ∀ p q, p < q → u p ≠ u q) :
    ‖neretinMainLemmaIntegrand z σ τ θ u‖ =
      (∏ p : Fin (m + 1), ‖u p‖ ^ (2 * σ.floor - 2) * ‖1 - u p‖ ^ (2 * τ.floor - 2)) *
        (∏ α : Fin m, ∏ p : Fin (m + 1), ‖u p - z α‖ ^ (2 * (θ α).floor - 2)) *
        (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, ‖u p - u q‖ ^ (2 : ℝ)) := by
  rw [neretinMainLemmaIntegrand_def, norm_mul, norm_mul, norm_prod, norm_prod, norm_prod]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [norm_mul, norm_fieldPow (hu0 p), norm_fieldPow (sub_ne_zero.mpr (hu1 p).symm),
        FieldExponent.floor_sub, FieldExponent.floor_sub, FieldExponent.floor_unit]; ring_nf
    · refine Finset.prod_congr rfl fun α _ ↦ ?_
      rw [norm_prod]; refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [norm_fieldPow (sub_ne_zero.mpr (huz α p)), FieldExponent.floor_sub,
        FieldExponent.floor_unit]; ring_nf
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [norm_prod]; refine Finset.prod_congr rfl fun q hq ↦ ?_
    rw [norm_fieldPow (sub_ne_zero.mpr (huu p q (Finset.mem_Ioi.mp hq))),
      FieldExponent.floor_unit]; norm_num

/-- Embedding of `‖neretinMainLemmaIntegrand z σ τ θ u‖` into `ℂ` for all `u`. -/
theorem norm_neretinMainLemmaIntegrand_eq_ofComplex {m : ℕ} (z : Fin m → ℂ)
    (σ τ : FieldExponent) (θ : Fin m → FieldExponent) (u : Fin (m + 1) → ℂ) :
    (‖neretinMainLemmaIntegrand z σ τ θ u‖ : ℂ) =
      neretinMainLemmaIntegrand z (FieldExponent.ofComplex σ.floor)
        (FieldExponent.ofComplex τ.floor) (fun α ↦ FieldExponent.ofComplex (θ α).floor) u := by
  rw [neretinMainLemmaIntegrand_def, neretinMainLemmaIntegrand_def]
  simp only [norm_mul, ofReal_mul, norm_prod, ofReal_prod, norm_fieldPow_eq_fieldPow_ofComplex,
    ofComplex_floor_sub_unit, fieldPow_ofComplex_unit]

/-- Integral of Neretin's Main Lemma over `Fin (m + 1) → ℂ`. -/
noncomputable def neretinMainLemmaIntegral {m : ℕ} (z : Fin m → ℂ) (σ τ : FieldExponent)
    (θ : Fin m → FieldExponent) : ℂ :=
  ∫ u : Fin (m + 1) → ℂ, neretinMainLemmaIntegrand z σ τ θ u

/-- Unfolding identity for `neretinMainLemmaIntegral`. -/
theorem neretinMainLemmaIntegral_def {m : ℕ} (z : Fin m → ℂ) (σ τ : FieldExponent)
    (θ : Fin m → FieldExponent) :
    neretinMainLemmaIntegral z σ τ θ =
      ∫ u : Fin (m + 1) → ℂ, neretinMainLemmaIntegrand z σ τ θ u := rfl

@[simp, grind =]
theorem neretinMainLemmaIntegral_zero (z : Fin 0 → ℂ) (σ τ : FieldExponent)
    (θ : Fin 0 → FieldExponent) :
    neretinMainLemmaIntegral z σ τ θ = (π : ℂ) * betaC σ τ := by
  rw [neretinMainLemmaIntegral_def]; simp_rw [neretinMainLemmaIntegrand_zero]
  have hcomp : ∫ u : Fin 1 → ℂ, betaCIntegrand σ τ (u 0) = ∫ w : ℂ, betaCIntegrand σ τ w :=
    (volume_preserving_funUnique (Fin 1) ℂ).integral_comp
      (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding (betaCIntegrand σ τ)
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hcomp, betaC_def]; field_simp [hpi]

/-- Closed-form right-hand side of Neretin's Main Lemma (`eq:lemma-1`). -/
noncomputable def neretinMainLemmaRHS {m : ℕ} (z : Fin m → ℂ) (σ τ : FieldExponent)
    (θ : Fin m → FieldExponent) : ℂ :=
  (-1 : ℂ) ^ (∑ α : Fin m, (θ α).diff) * (π : ℂ) ^ (m + 1) * ((m + 1).factorial : ℂ) *
    ((gammaC σ * gammaC τ * ∏ α : Fin m, gammaC (θ α)) /
      gammaC (σ + τ + ∑ α : Fin m, θ α)) *
    (∏ α : Fin m, fieldPow (z α) (σ + θ α - FieldExponent.unit) *
      fieldPow (1 - z α) (τ + θ α - FieldExponent.unit)) *
    (∏ α : Fin m, ∏ β ∈ Finset.univ.erase α, fieldPow (z β - z α) (θ α - FieldExponent.half))

/-- Unfolding identity for `neretinMainLemmaRHS`. -/
theorem neretinMainLemmaRHS_def {m : ℕ} (z : Fin m → ℂ) (σ τ : FieldExponent)
    (θ : Fin m → FieldExponent) :
    neretinMainLemmaRHS z σ τ θ =
      (-1 : ℂ) ^ (∑ α : Fin m, (θ α).diff) * (π : ℂ) ^ (m + 1) * ((m + 1).factorial : ℂ) *
        ((gammaC σ * gammaC τ * ∏ α : Fin m, gammaC (θ α)) /
          gammaC (σ + τ + ∑ α : Fin m, θ α)) *
        (∏ α : Fin m, fieldPow (z α) (σ + θ α - FieldExponent.unit) *
          fieldPow (1 - z α) (τ + θ α - FieldExponent.unit)) *
        (∏ α : Fin m, ∏ β ∈ Finset.univ.erase α,
          fieldPow (z β - z α) (θ α - FieldExponent.half)) := rfl

@[simp, grind =]
theorem neretinMainLemmaRHS_zero (z : Fin 0 → ℂ) (σ τ : FieldExponent)
    (θ : Fin 0 → FieldExponent) :
    neretinMainLemmaRHS z σ τ θ = (π : ℂ) * (gammaC σ * gammaC τ / gammaC (σ + τ)) := by
  rw [neretinMainLemmaRHS_def]; simp

/-- Parameter convergence predicate for Neretin's Main Lemma (`l:main`). -/
def IsNeretinMainLemmaConv {m : ℕ} (σ τ : FieldExponent) (θ : Fin m → FieldExponent) : Prop :=
  0 < σ.floor ∧ 0 < τ.floor ∧ (∀ α : Fin m, 0 < (θ α).floor) ∧
    (σ + τ + ∑ α : Fin m, θ α).floor < 1

@[simp, grind =]
theorem isNeretinMainLemmaConv_iff {m : ℕ} (σ τ : FieldExponent) (θ : Fin m → FieldExponent) :
    IsNeretinMainLemmaConv σ τ θ ↔
      0 < σ.floor ∧ 0 < τ.floor ∧ (∀ α : Fin m, 0 < (θ α).floor) ∧
        (σ + τ + ∑ α : Fin m, θ α).floor < 1 := Iff.rfl

/-- Integrand of Neretin's Dual Lemma on `Fin n → ℂ`. -/
noncomputable def neretinDualLemmaIntegrand {n : ℕ} (u : Fin (n + 1) → ℂ)
    (θ : FieldExponent) (z : Fin n → ℂ) : ℂ :=
  (∏ α : Fin n, ∏ p : Fin (n + 1), fieldPow (z α - u p) (θ - FieldExponent.unit)) *
    (∏ α : Fin n, ∏ β ∈ Finset.Ioi α, fieldPow (z β - z α) FieldExponent.unit)

/-- Unfolding identity for `neretinDualLemmaIntegrand`. -/
theorem neretinDualLemmaIntegrand_def {n : ℕ} (u : Fin (n + 1) → ℂ) (θ : FieldExponent)
    (z : Fin n → ℂ) :
    neretinDualLemmaIntegrand u θ z =
      (∏ α : Fin n, ∏ p : Fin (n + 1), fieldPow (z α - u p) (θ - FieldExponent.unit)) *
        (∏ α : Fin n, ∏ β ∈ Finset.Ioi α, fieldPow (z β - z α) FieldExponent.unit) := rfl

@[simp, grind =]
theorem neretinDualLemmaIntegrand_zero (u : Fin 1 → ℂ) (θ : FieldExponent) (z : Fin 0 → ℂ) :
    neretinDualLemmaIntegrand u θ z = 1 := by
  rw [neretinDualLemmaIntegrand_def]; simp

/-- Measurability of `z ↦ neretinDualLemmaIntegrand u θ z` on `Fin n → ℂ`. -/
theorem measurable_neretinDualLemmaIntegrand {n : ℕ} (u : Fin (n + 1) → ℂ)
    (θ : FieldExponent) : Measurable (neretinDualLemmaIntegrand u θ) := by
  rw [show neretinDualLemmaIntegrand u θ = _ from funext (neretinDualLemmaIntegrand_def u θ)]
  refine (Finset.measurable_prod Finset.univ fun α _ ↦ Finset.measurable_prod Finset.univ fun p _ ↦
    measurable_fieldPow_sub (continuous_apply α).measurable measurable_const _).mul ?_
  exact Finset.measurable_prod Finset.univ fun α _ ↦ Finset.measurable_prod (Finset.Ioi α) fun β _ ↦
    measurable_fieldPow_sub (continuous_apply β).measurable (continuous_apply α).measurable _

/-- Modulus of `neretinDualLemmaIntegrand` away from poles and diagonals. -/
theorem norm_neretinDualLemmaIntegrand {n : ℕ} (u : Fin (n + 1) → ℂ) (θ : FieldExponent)
    {z : Fin n → ℂ} (hzu : ∀ α p, z α ≠ u p) (hzz : ∀ α β, α < β → z α ≠ z β) :
    ‖neretinDualLemmaIntegrand u θ z‖ =
      (∏ α : Fin n, ∏ p : Fin (n + 1), ‖z α - u p‖ ^ (2 * θ.floor - 2)) *
        (∏ α : Fin n, ∏ β ∈ Finset.Ioi α, ‖z β - z α‖ ^ (2 : ℝ)) := by
  rw [neretinDualLemmaIntegrand_def, norm_mul, norm_prod, norm_prod]
  congr 1
  · refine Finset.prod_congr rfl fun α _ ↦ ?_
    rw [norm_prod]; refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [norm_fieldPow (sub_ne_zero.mpr (hzu α p)), FieldExponent.floor_sub,
      FieldExponent.floor_unit]; ring_nf
  · refine Finset.prod_congr rfl fun α _ ↦ ?_
    rw [norm_prod]; refine Finset.prod_congr rfl fun β hβ ↦ ?_
    rw [norm_fieldPow (sub_ne_zero.mpr (hzz α β (Finset.mem_Ioi.mp hβ)).symm),
      FieldExponent.floor_unit]; norm_num

/-- Embedding of `‖neretinDualLemmaIntegrand u θ z‖` into `ℂ` for all `z`. -/
theorem norm_neretinDualLemmaIntegrand_eq_ofComplex {n : ℕ} (u : Fin (n + 1) → ℂ)
    (θ : FieldExponent) (z : Fin n → ℂ) :
    (‖neretinDualLemmaIntegrand u θ z‖ : ℂ) =
      neretinDualLemmaIntegrand u (FieldExponent.ofComplex θ.floor) z := by
  rw [neretinDualLemmaIntegrand_def, neretinDualLemmaIntegrand_def]
  simp only [norm_mul, ofReal_mul, norm_prod, ofReal_prod, norm_fieldPow_eq_fieldPow_ofComplex,
    ofComplex_floor_sub_unit, fieldPow_ofComplex_unit]

/-- Integral of Neretin's Dual Lemma over `Fin n → ℂ`. -/
noncomputable def neretinDualLemmaIntegral {n : ℕ} (u : Fin (n + 1) → ℂ)
    (θ : FieldExponent) : ℂ :=
  ∫ z : Fin n → ℂ, neretinDualLemmaIntegrand u θ z

/-- Unfolding identity for `neretinDualLemmaIntegral`. -/
theorem neretinDualLemmaIntegral_def {n : ℕ} (u : Fin (n + 1) → ℂ) (θ : FieldExponent) :
    neretinDualLemmaIntegral u θ = ∫ z : Fin n → ℂ, neretinDualLemmaIntegrand u θ z := rfl

@[simp, grind =]
theorem neretinDualLemmaIntegral_zero (u : Fin 1 → ℂ) (θ : FieldExponent) :
    neretinDualLemmaIntegral u θ = 1 := by
  rw [neretinDualLemmaIntegral_def]; simp_rw [neretinDualLemmaIntegrand_zero]
  rw [integral_const, measureReal_def, Measure.volume_pi_eq_dirac, measure_univ,
    ENNReal.toReal_one, one_smul]

/-- Closed-form right-hand side of Neretin's Dual Lemma (`eq:int-dual`). -/
noncomputable def neretinDualLemmaRHS {n : ℕ} (u : Fin (n + 1) → ℂ) (θ : FieldExponent) : ℂ :=
  (n.factorial : ℂ) * (π : ℂ) ^ n * (gammaC θ ^ (n + 1) / gammaC ((n + 1) • θ)) *
    (∏ p : Fin (n + 1), ∏ q ∈ Finset.univ.erase p, fieldPow (u p - u q) (θ - FieldExponent.half))

/-- Unfolding identity for `neretinDualLemmaRHS`. -/
theorem neretinDualLemmaRHS_def {n : ℕ} (u : Fin (n + 1) → ℂ) (θ : FieldExponent) :
    neretinDualLemmaRHS u θ =
      (n.factorial : ℂ) * (π : ℂ) ^ n * (gammaC θ ^ (n + 1) / gammaC ((n + 1) • θ)) *
        (∏ p : Fin (n + 1), ∏ q ∈ Finset.univ.erase p,
          fieldPow (u p - u q) (θ - FieldExponent.half)) := rfl

@[simp, grind =]
theorem neretinDualLemmaRHS_zero (u : Fin 1 → ℂ) (θ : FieldExponent) :
    neretinDualLemmaRHS u θ = gammaC θ / gammaC θ := by
  rw [neretinDualLemmaRHS_def]; simp

/-- In dimension `0`, `neretinDualLemmaRHS u θ = 1` whenever `gammaC θ ≠ 0`. -/
theorem neretinDualLemmaRHS_zero_of_ne_zero (u : Fin 1 → ℂ) {θ : FieldExponent}
    (hθ : gammaC θ ≠ 0) : neretinDualLemmaRHS u θ = 1 := by
  rw [neretinDualLemmaRHS_zero, div_self hθ]

/-- Convergence predicate for Neretin's Dual Lemma (`l:dual`). -/
def IsNeretinDualLemmaConv (n : ℕ) (θ : FieldExponent) : Prop :=
  0 < θ.floor ∧ ((n + 1) • θ).floor < 1

@[simp, grind =]
theorem isNeretinDualLemmaConv_iff (n : ℕ) (θ : FieldExponent) :
    IsNeretinDualLemmaConv n θ ↔ 0 < θ.floor ∧ ((n + 1) • θ).floor < 1 := Iff.rfl

/-- Division form of `IsNeretinDualLemmaConv`: `0 < θ.floor ∧ θ.floor < 1 / (n + 1)`. -/
theorem isNeretinDualLemmaConv_iff_div (n : ℕ) (θ : FieldExponent) :
    IsNeretinDualLemmaConv n θ ↔ 0 < θ.floor ∧ θ.floor < 1 / ((n : ℝ) + 1) := by
  rw [isNeretinDualLemmaConv_iff, FieldExponent.floor_nsmul, Nat.cast_succ,
    lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1), mul_comm]

/-! ### 3. Theorem 1: Triangular Selberg Integral (`th:1`) -/

/-- Integrand of Theorem 1 on `NeretinTriangleSpace n`. -/
noncomputable def neretinTriangleIntegrand (n : ℕ) (σ τ : Fin n → FieldExponent)
    (θ : (j : Fin (n - 1)) → Fin (1 + j.1) → FieldExponent) (Z : NeretinTriangleSpace n) : ℂ :=
  if hn : 1 ≤ n then
    (∏ j : Fin (n - 1), ∏ α : Fin (1 + j.1),
      fieldPow (Z ⟨j.1, by have hj := j.isLt; omega⟩ α)
        (σ ⟨j.1, by have hj := j.isLt; omega⟩ - σ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ - θ j α) *
      fieldPow (1 - Z ⟨j.1, by have hj := j.isLt; omega⟩ α)
        (τ ⟨j.1, by have hj := j.isLt; omega⟩ - τ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ - θ j α)) *
    (∏ p : Fin (1 + (n - 1)),
      fieldPow (Z ⟨n - 1, by omega⟩ p) (σ ⟨n - 1, by omega⟩ - FieldExponent.unit) *
        fieldPow (1 - Z ⟨n - 1, by omega⟩ p) (τ ⟨n - 1, by omega⟩ - FieldExponent.unit)) *
    (∏ j : Fin (n - 1),
      (∏ α : Fin (1 + j.1), ∏ p : Fin (1 + (j.1 + 1)),
        fieldPow (Z ⟨j.1, by have hj := j.isLt; omega⟩ α -
          Z ⟨j.1 + 1, by have hj := j.isLt; omega⟩ p) (θ j α - FieldExponent.unit)) /
      (∏ α : Fin (1 + j.1), ∏ β ∈ Finset.univ.erase α,
        fieldPow (Z ⟨j.1, by have hj := j.isLt; omega⟩ α -
          Z ⟨j.1, by have hj := j.isLt; omega⟩ β) (θ j α - FieldExponent.unit))) *
    (∏ p : Fin (1 + (n - 1)), ∏ q ∈ Finset.Ioi p,
      fieldPow (Z ⟨n - 1, by omega⟩ p - Z ⟨n - 1, by omega⟩ q) FieldExponent.unit)
  else 0

/-- Unfolding identity for `neretinTriangleIntegrand` when `1 ≤ n`. -/
theorem neretinTriangleIntegrand_def {n : ℕ} (hn : 1 ≤ n) (σ τ : Fin n → FieldExponent)
    (θ : (j : Fin (n - 1)) → Fin (1 + j.1) → FieldExponent) (Z : NeretinTriangleSpace n) :
    neretinTriangleIntegrand n σ τ θ Z =
      (∏ j : Fin (n - 1), ∏ α : Fin (1 + j.1),
        fieldPow (Z ⟨j.1, by have hj := j.isLt; omega⟩ α)
          (σ ⟨j.1, by have hj := j.isLt; omega⟩ -
            σ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ - θ j α) *
        fieldPow (1 - Z ⟨j.1, by have hj := j.isLt; omega⟩ α)
          (τ ⟨j.1, by have hj := j.isLt; omega⟩ -
            τ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ - θ j α)) *
      (∏ p : Fin (1 + (n - 1)),
        fieldPow (Z ⟨n - 1, by omega⟩ p) (σ ⟨n - 1, by omega⟩ - FieldExponent.unit) *
          fieldPow (1 - Z ⟨n - 1, by omega⟩ p) (τ ⟨n - 1, by omega⟩ - FieldExponent.unit)) *
      (∏ j : Fin (n - 1),
        (∏ α : Fin (1 + j.1), ∏ p : Fin (1 + (j.1 + 1)),
          fieldPow (Z ⟨j.1, by have hj := j.isLt; omega⟩ α -
            Z ⟨j.1 + 1, by have hj := j.isLt; omega⟩ p) (θ j α - FieldExponent.unit)) /
        (∏ α : Fin (1 + j.1), ∏ β ∈ Finset.univ.erase α,
          fieldPow (Z ⟨j.1, by have hj := j.isLt; omega⟩ α -
            Z ⟨j.1, by have hj := j.isLt; omega⟩ β) (θ j α - FieldExponent.unit))) *
      (∏ p : Fin (1 + (n - 1)), ∏ q ∈ Finset.Ioi p,
        fieldPow (Z ⟨n - 1, by omega⟩ p - Z ⟨n - 1, by omega⟩ q) FieldExponent.unit) :=
  dite_eq_left hn

@[simp, grind =]
theorem neretinTriangleIntegrand_of_not_one_le {n : ℕ} (hn : ¬ 1 ≤ n)
    (σ τ : Fin n → FieldExponent) (θ : (j : Fin (n - 1)) → Fin (1 + j.1) → FieldExponent)
    (Z : NeretinTriangleSpace n) : neretinTriangleIntegrand n σ τ θ Z = 0 :=
  dite_eq_right hn

@[simp, grind =]
theorem neretinTriangleIntegrand_one (σ τ : Fin 1 → FieldExponent)
    (θ : (j : Fin 0) → Fin (1 + j.1) → FieldExponent) (Z : NeretinTriangleSpace 1) :
    neretinTriangleIntegrand 1 σ τ θ Z = betaCIntegrand (σ 0) (τ 0) (Z 0 0) := by
  rw [neretinTriangleIntegrand_def le_rfl, betaCIntegrand_def]; simp

/-- Measurability of `Z ↦ neretinTriangleIntegrand n σ τ θ Z`. -/
theorem measurable_neretinTriangleIntegrand (n : ℕ) (σ τ : Fin n → FieldExponent)
    (θ : (j : Fin (n - 1)) → Fin (1 + j.1) → FieldExponent) :
    Measurable (neretinTriangleIntegrand n σ τ θ) := by
  by_cases hn : 1 ≤ n
  · have hc : ∀ (j : Fin n) (α : Fin (1 + j.1)),
        Measurable (fun Z : NeretinTriangleSpace n ↦ Z j α) := fun j α ↦
      (measurable_pi_apply α).comp (measurable_pi_apply j)
    rw [show neretinTriangleIntegrand n σ τ θ = _ from
      funext (neretinTriangleIntegrand_def hn σ τ θ)]
    refine (((Finset.measurable_prod Finset.univ fun j _ ↦
        Finset.measurable_prod Finset.univ fun α _ ↦
          measurable_fieldPow_pair (hc ⟨j.1, by have hj := j.isLt; omega⟩ α) _ _).mul
      (Finset.measurable_prod Finset.univ fun p _ ↦
        measurable_fieldPow_pair (hc ⟨n - 1, by omega⟩ p) _ _)).mul
      (Finset.measurable_prod Finset.univ fun j _ ↦
        (Finset.measurable_prod Finset.univ fun α _ ↦ Finset.measurable_prod Finset.univ fun p _ ↦
          measurable_fieldPow_sub (hc ⟨j.1, by have hj := j.isLt; omega⟩ α)
            (hc ⟨j.1 + 1, by have hj := j.isLt; omega⟩ p) _).div
        (Finset.measurable_prod Finset.univ fun α _ ↦
          Finset.measurable_prod (Finset.univ.erase α) fun β _ ↦ measurable_fieldPow_sub
            (hc ⟨j.1, by have hj := j.isLt; omega⟩ α)
            (hc ⟨j.1, by have hj := j.isLt; omega⟩ β) _))).mul ?_
    exact Finset.measurable_prod Finset.univ fun p _ ↦ Finset.measurable_prod (Finset.Ioi p)
      fun q _ ↦ measurable_fieldPow_sub (hc ⟨n - 1, by omega⟩ p) (hc ⟨n - 1, by omega⟩ q) _
  · rw [show neretinTriangleIntegrand n σ τ θ = 0 from funext fun _ ↦ dite_eq_right hn]
    exact measurable_const

/-- Embedding of `‖neretinTriangleIntegrand n σ τ θ Z‖` into `ℂ` for all `Z`. -/
theorem norm_neretinTriangleIntegrand_eq_ofComplex (n : ℕ) (σ τ : Fin n → FieldExponent)
    (θ : (j : Fin (n - 1)) → Fin (1 + j.1) → FieldExponent) (Z : NeretinTriangleSpace n) :
    (‖neretinTriangleIntegrand n σ τ θ Z‖ : ℂ) =
      neretinTriangleIntegrand n (fun j ↦ FieldExponent.ofComplex (σ j).floor)
        (fun j ↦ FieldExponent.ofComplex (τ j).floor)
        (fun j α ↦ FieldExponent.ofComplex (θ j α).floor) Z := by
  by_cases hn : 1 ≤ n
  · rw [neretinTriangleIntegrand_def hn, neretinTriangleIntegrand_def hn]
    simp only [norm_mul, norm_div, norm_prod, ofReal_mul, ofReal_div, ofReal_prod,
      norm_fieldPow_eq_fieldPow_ofComplex, ofComplex_floor_sub_unit, ofComplex_floor_sub_sub,
      fieldPow_ofComplex_unit]
  · simp [neretinTriangleIntegrand, hn]

/-- Integral of Theorem 1 over `NeretinTriangleSpace n`. -/
noncomputable def neretinTriangleIntegral (n : ℕ) (σ τ : Fin n → FieldExponent)
    (θ : (j : Fin (n - 1)) → Fin (1 + j.1) → FieldExponent) : ℂ :=
  ∫ Z : NeretinTriangleSpace n, neretinTriangleIntegrand n σ τ θ Z

/-- Unfolding identity for `neretinTriangleIntegral`. -/
theorem neretinTriangleIntegral_def (n : ℕ) (σ τ : Fin n → FieldExponent)
    (θ : (j : Fin (n - 1)) → Fin (1 + j.1) → FieldExponent) :
    neretinTriangleIntegral n σ τ θ =
      ∫ Z : NeretinTriangleSpace n, neretinTriangleIntegrand n σ τ θ Z := rfl

@[simp, grind =]
theorem neretinTriangleIntegral_one (σ τ : Fin 1 → FieldExponent)
    (θ : (j : Fin 0) → Fin (1 + j.1) → FieldExponent) :
    neretinTriangleIntegral 1 σ τ θ = (π : ℂ) * betaC (σ 0) (τ 0) := by
  rw [neretinTriangleIntegral_def]; simp_rw [neretinTriangleIntegrand_one]
  have h1 : ∫ Z : NeretinTriangleSpace 1, betaCIntegrand (σ 0) (τ 0) (Z 0 0) =
      ∫ z : Fin 1 → ℂ, betaCIntegrand (σ 0) (τ 0) (z 0) :=
    volume_preserving_neretinTriangleOneEquiv.integral_comp
      neretinTriangleOneEquiv.measurableEmbedding
      (fun z : Fin 1 → ℂ ↦ betaCIntegrand (σ 0) (τ 0) (z 0))
  have h2 : ∫ z : Fin 1 → ℂ, betaCIntegrand (σ 0) (τ 0) (z 0) =
      ∫ w : ℂ, betaCIntegrand (σ 0) (τ 0) w :=
    (volume_preserving_funUnique (Fin 1) ℂ).integral_comp
      (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding (betaCIntegrand (σ 0) (τ 0))
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [h1, h2, betaC_def]; field_simp [hpi]

/-- Closed-form right-hand side of Theorem 1 (`eq:main`). -/
noncomputable def neretinTriangleRHS (n : ℕ) (σ τ : Fin n → FieldExponent)
    (θ : (j : Fin (n - 1)) → Fin (1 + j.1) → FieldExponent) : ℂ :=
  if hn : 1 ≤ n then
    (-1 : ℂ) ^ (∑ j : Fin (n - 1), ∑ α : Fin (1 + j.1), (θ j α).diff) *
      (π : ℂ) ^ (n * (n + 1) / 2) * (∏ j ∈ Finset.Icc 1 n, (j.factorial : ℂ)) *
      (∏ j : Fin (n - 1), ∏ α : Fin (1 + j.1), gammaC (θ j α)) *
      (∏ j : Fin n, gammaC (σ j) * gammaC (τ j) / gammaC (σ j + τ j +
        if hj : j.1 = 0 then 0
        else ∑ α : Fin (1 + (j.1 - 1)), θ ⟨j.1 - 1, by have hj' := j.isLt; omega⟩ α))
  else 0

/-- Unfolding identity for `neretinTriangleRHS` when `1 ≤ n`. -/
theorem neretinTriangleRHS_def {n : ℕ} (hn : 1 ≤ n) (σ τ : Fin n → FieldExponent)
    (θ : (j : Fin (n - 1)) → Fin (1 + j.1) → FieldExponent) :
    neretinTriangleRHS n σ τ θ =
      (-1 : ℂ) ^ (∑ j : Fin (n - 1), ∑ α : Fin (1 + j.1), (θ j α).diff) *
        (π : ℂ) ^ (n * (n + 1) / 2) * (∏ j ∈ Finset.Icc 1 n, (j.factorial : ℂ)) *
        (∏ j : Fin (n - 1), ∏ α : Fin (1 + j.1), gammaC (θ j α)) *
        (∏ j : Fin n, gammaC (σ j) * gammaC (τ j) / gammaC (σ j + τ j +
          if hj : j.1 = 0 then 0
          else ∑ α : Fin (1 + (j.1 - 1)), θ ⟨j.1 - 1, by have hj' := j.isLt; omega⟩ α)) :=
  dite_eq_left hn

@[simp, grind =]
theorem neretinTriangleRHS_of_not_one_le {n : ℕ} (hn : ¬ 1 ≤ n) (σ τ : Fin n → FieldExponent)
    (θ : (j : Fin (n - 1)) → Fin (1 + j.1) → FieldExponent) :
    neretinTriangleRHS n σ τ θ = 0 :=
  dite_eq_right hn

@[simp, grind =]
theorem neretinTriangleRHS_one (σ τ : Fin 1 → FieldExponent)
    (θ : (j : Fin 0) → Fin (1 + j.1) → FieldExponent) :
    neretinTriangleRHS 1 σ τ θ = (π : ℂ) * (gammaC (σ 0) * gammaC (τ 0) / gammaC (σ 0 + τ 0)) := by
  rw [neretinTriangleRHS_def le_rfl]; simp

/-- Convergence predicate for Theorem 1 (`th:1`). -/
def IsNeretinTriangleConv (n : ℕ) (σ τ : Fin n → FieldExponent)
    (θ : (j : Fin (n - 1)) → Fin (1 + j.1) → FieldExponent) : Prop :=
  1 ≤ n ∧ (∀ j : Fin n, 0 < (σ j).floor) ∧ (∀ j : Fin n, 0 < (τ j).floor) ∧
    (∀ (j : Fin (n - 1)) (α : Fin (1 + j.1)), 0 < (θ j α).floor) ∧
    (∀ j : Fin n, (σ j + τ j + (if hj : j.1 = 0 then 0 else
      ∑ α : Fin (1 + (j.1 - 1)), θ ⟨j.1 - 1, by have hj' := j.isLt; omega⟩ α)).floor < 1)

@[simp, grind =]
theorem isNeretinTriangleConv_iff (n : ℕ) (σ τ : Fin n → FieldExponent)
    (θ : (j : Fin (n - 1)) → Fin (1 + j.1) → FieldExponent) :
    IsNeretinTriangleConv n σ τ θ ↔
      1 ≤ n ∧ (∀ j : Fin n, 0 < (σ j).floor) ∧ (∀ j : Fin n, 0 < (τ j).floor) ∧
        (∀ (j : Fin (n - 1)) (α : Fin (1 + j.1)), 0 < (θ j α).floor) ∧
        (∀ j : Fin n, (σ j + τ j + (if hj : j.1 = 0 then 0 else
          ∑ α : Fin (1 + (j.1 - 1)), θ ⟨j.1 - 1, by have hj' := j.isLt; omega⟩ α)).floor < 1) :=
  Iff.rfl

private lemma witnessSpin_floor : (⟨5 / 8, 1⟩ : FieldExponent).floor = 1 / 8 := by
  rw [FieldExponent.floor_eq_fst_sub]; norm_num

/-- Concrete nonzero-spin witness inhabiting `IsNeretinTriangleConv` for `n = 3`. -/
theorem isNeretinTriangleConv_nonzeroSpin_witness :
    IsNeretinTriangleConv 3 (fun _ ↦ ⟨5 / 8, 1⟩) (fun _ ↦ ⟨5 / 8, 1⟩)
      (fun _ _ ↦ ⟨5 / 8, 1⟩) := by
  refine ⟨by norm_num, fun _ ↦ ?_, fun _ ↦ ?_, fun _ _ ↦ ?_, fun j ↦ ?_⟩
  · rw [witnessSpin_floor]; norm_num
  · rw [witnessSpin_floor]; norm_num
  · rw [witnessSpin_floor]; norm_num
  · fin_cases j <;> dsimp only
    · rw [dite_eq_left rfl, add_zero, FieldExponent.floor_add, witnessSpin_floor]
      norm_num
    · rw [dite_eq_right (by norm_num), FieldExponent.floor_add, FieldExponent.floor_add,
        floor_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        witnessSpin_floor]
      norm_num
    · rw [dite_eq_right (by norm_num), FieldExponent.floor_add, FieldExponent.floor_add,
        floor_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        witnessSpin_floor]
      norm_num

/-- Discrepancy witness for `arXiv:2212.09112v1`, `\label{eq:gamma}` (line 483): at
`α = ⟨5 / 4, 1⟩` (`a = 5 / 4`, `a' = 1 / 4`, `a - a' = 1`), `Complex.gammaC α` differs by `-1`
from `I ^ (-α.diff) / π * Gamma α.fst * Gamma α.snd * sin (π * α.snd)`. -/
theorem gammaC_paper_sin_reflection_discrepancy_witness :
    gammaC ⟨5 / 4, 1⟩ ≠
      I ^ (-(⟨5 / 4, 1⟩ : FieldExponent).diff) / (π : ℂ) *
        Gamma (⟨5 / 4, 1⟩ : FieldExponent).fst *
        Gamma (⟨5 / 4, 1⟩ : FieldExponent).snd *
        sin ((π : ℂ) * (⟨5 / 4, 1⟩ : FieldExponent).snd) :=
  gammaC_five_fourths_one_fourth_ne_neg_sin

/-! ### Proposition 2.1: Complex-field Dirichlet integral -/

/-- Convergence condition (`\lfloor \mathbf{a}_j \rfloor > 0` and
`\lfloor \sum \mathbf{a}_j \rfloor < 1`) for Neretin's Proposition 2.1. -/
def IsNeretinDirichletConv (n : ℕ) (α : Fin (n + 1) → FieldExponent) : Prop :=
  (∀ j : Fin (n + 1), 0 < (α j).floor) ∧ (∑ j : Fin (n + 1), α j).floor < 1

@[simp, grind =]
theorem isNeretinDirichletConv_iff (n : ℕ) (α : Fin (n + 1) → FieldExponent) :
    IsNeretinDirichletConv n α ↔
      (∀ j : Fin (n + 1), 0 < (α j).floor) ∧ (∑ j : Fin (n + 1), α j).floor < 1 :=
  Iff.rfl

/-- Extended Beta convolution identity (`\label{eq:beta-extended}`, `main.tex` lines 818–820):
for `0 < α.floor`, `0 < β.floor`, `(α + β).floor < 1`, and every `u : ℂ`,
`(1 / π) * ∫ t : ℂ, fieldPow t (α - 1) * fieldPow (u - t) (β - 1) =
  fieldPow u (α + β - 1) * (gammaC α * gammaC β / gammaC (α + β))`. -/
theorem neretinExtendedBeta_eq {α β : FieldExponent} (hα : 0 < α.floor) (hβ : 0 < β.floor)
    (hαβ : (α + β).floor < 1) (u : ℂ) :
    (1 / (π : ℂ)) *
        (∫ t : ℂ, fieldPow t (α - FieldExponent.unit) * fieldPow (u - t) (β - FieldExponent.unit)) =
      fieldPow u (α + β - FieldExponent.unit) * (gammaC α * gammaC β / gammaC (α + β)) := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [integral_fieldPow_mul_sub_eq hα hβ hαβ u]
  field_simp [hpi]

/-- Proposition 2.1 sharp convergence equivalence: in positive dimension
`1 ≤ n`, `dirichletCIntegrand α` is Lebesgue integrable if and only if `IsNeretinDirichletConv n α`
holds. -/
theorem integrable_neretinDirichlet_iff {n : ℕ} (hn : 1 ≤ n)
    (α : Fin (n + 1) → FieldExponent) :
    Integrable (dirichletCIntegrand α) volume ↔ IsNeretinDirichletConv n α :=
  integrable_dirichletCIntegrand_iff hn α

/-- Inductive dimension reduction (`main.tex` lines 827–829) in the proof of Proposition 2.1:
integrating out the last variable reduces `dirichletC α` (`α : Fin (n + 2) → FieldExponent`) to
`dirichletC` at `Fin.snoc (fun i ↦ α i.castSucc.castSucc) (α_n + α_{n+1})`. -/
theorem neretinDirichlet_succ {n : ℕ} {α : Fin (n + 2) → FieldExponent}
    (h : IsNeretinDirichletConv (n + 1) α) :
    dirichletC α =
      (π : ℂ) *
        (gammaC (α (Fin.last n).castSucc) * gammaC (α (Fin.last (n + 1))) /
          gammaC (α (Fin.last n).castSucc + α (Fin.last (n + 1)))) *
        dirichletC (Fin.snoc (fun i : Fin n ↦ α i.castSucc.castSucc)
          (α (Fin.last n).castSucc + α (Fin.last (n + 1)))) := by
  let β : Fin (n + 1) → FieldExponent :=
    Fin.snoc (fun i : Fin n ↦ α i.castSucc.castSucc)
      (α (Fin.last n).castSucc + α (Fin.last (n + 1)))
  have hβ_pos : ∀ j : Fin (n + 1), 0 < (β j).floor :=
    Fin.lastCases
      (by simp only [β, Fin.snoc_last, FieldExponent.floor_add]; exact add_pos (h.1 _) (h.1 _))
      fun i ↦ by simpa only [β, Fin.snoc_castSucc] using h.1 i.castSucc.castSucc
  have hβ_sum : ∑ j : Fin (n + 1), β j = ∑ j : Fin (n + 2), α j := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [β, Fin.snoc_last, Fin.snoc_castSucc]; abel
  have hpair_pos : 0 < (α (Fin.last n).castSucc + α (Fin.last (n + 1))).floor := by
    rw [FieldExponent.floor_add]; exact add_pos (h.1 _) (h.1 _)
  have hpair_lt : (α (Fin.last n).castSucc + α (Fin.last (n + 1))).floor < 1 := by
    have hsum_fl := h.2
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, FieldExponent.floor_add,
      FieldExponent.floor_add, floor_sum] at hsum_fl
    have hrest_nn : 0 ≤ ∑ i : Fin n, (α i.castSucc.castSucc).floor :=
      Finset.sum_nonneg fun i _ ↦ (h.1 _).le
    rw [FieldExponent.floor_add]
    linarith
  have hG_ne : gammaC (α (Fin.last n).castSucc + α (Fin.last (n + 1))) ≠ 0 :=
    gammaC_ne_zero_of_floor_mem_Ioo hpair_pos hpair_lt
  change dirichletC α = _ * dirichletC β
  rw [dirichletC_eq h.1 h.2, dirichletC_eq hβ_pos (by rw [hβ_sum]; exact h.2), hβ_sum]
  have hprod_β : ∏ j : Fin (n + 1), gammaC (β j) =
      (∏ i : Fin n, gammaC (α i.castSucc.castSucc)) *
        gammaC (α (Fin.last n).castSucc + α (Fin.last (n + 1))) := by
    rw [Fin.prod_univ_castSucc]; simp only [β, Fin.snoc_castSucc, Fin.snoc_last]
  rw [hprod_β, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, pow_succ]
  field_simp [hG_ne]

/-- Proposition 2.1: under `IsNeretinDirichletConv n α`,
`dirichletC α = π^n * (∏ j, gammaC (α j)) / gammaC (∑ j, α j)`. -/
theorem neretinDirichlet_eq {n : ℕ} {α : Fin (n + 1) → FieldExponent}
    (h : IsNeretinDirichletConv n α) :
    dirichletC α =
      (π : ℂ) ^ n * (∏ j : Fin (n + 1), gammaC (α j)) / gammaC (∑ j : Fin (n + 1), α j) :=
  dirichletC_eq h.1 h.2

/-- Reflection-symmetric `(n + 2)`-parameter corollary of Proposition 2.1: when
`∀ k : Fin (n + 2), 0 < (β k).floor` and `∑ k : Fin (n + 2), β k = FieldExponent.unit`,
`dirichletC (fun j : Fin (n + 1) ↦ β j.castSucc) =
  (-1) ^ (β (Fin.last (n + 1))).diff * π ^ n * ∏ k : Fin (n + 2), gammaC (β k)`. -/
theorem neretinDirichlet_eq_prod_of_sum_eq_unit {n : ℕ} {β : Fin (n + 2) → FieldExponent}
    (hpos : ∀ k : Fin (n + 2), 0 < (β k).floor)
    (hsum : ∑ k : Fin (n + 2), β k = FieldExponent.unit) :
    dirichletC (fun j : Fin (n + 1) ↦ β j.castSucc) =
      (-1 : ℂ) ^ (β (Fin.last (n + 1))).diff * (π : ℂ) ^ n *
        ∏ k : Fin (n + 2), gammaC (β k) := by
  let α : Fin (n + 1) → FieldExponent := fun j ↦ β j.castSucc
  have hsum_α : ∑ j : Fin (n + 1), α j = FieldExponent.unit - β (Fin.last (n + 1)) := by
    have hsplit := Fin.sum_univ_castSucc β
    rw [hsum] at hsplit
    exact eq_sub_of_add_eq hsplit.symm
  have hα_pos : 0 < (∑ j : Fin (n + 1), α j).floor := by
    rw [floor_sum]
    exact Finset.sum_pos (fun j _ ↦ hpos j.castSucc) Finset.univ_nonempty
  have hlast_pos : 0 < (β (Fin.last (n + 1))).floor := hpos _
  have hlast_lt : (β (Fin.last (n + 1))).floor < 1 := by
    rw [hsum_α, FieldExponent.floor_sub, FieldExponent.floor_unit] at hα_pos
    linarith
  have hα_lt : (∑ j : Fin (n + 1), α j).floor < 1 := by
    rw [hsum_α, FieldExponent.floor_sub, FieldExponent.floor_unit]
    linarith
  have hconv : IsNeretinDirichletConv n α := ⟨fun j ↦ hpos j.castSucc, hα_lt⟩
  have hrefl := gammaC_mul_gammaC_unit_sub_of_floor_mem_Ioo hlast_pos hlast_lt
  have hG_ne : gammaC (FieldExponent.unit - β (Fin.last (n + 1))) ≠ 0 := by
    rw [← hsum_α]
    exact gammaC_ne_zero_of_floor_mem_Ioo hα_pos hα_lt
  change dirichletC α = _
  rw [neretinDirichlet_eq hconv, hsum_α, div_eq_iff hG_ne,
    Fin.prod_univ_castSucc (fun k ↦ gammaC (β k))]
  symm
  calc
    (-1 : ℂ) ^ (β (Fin.last (n + 1))).diff * (π : ℂ) ^ n *
        ((∏ i : Fin (n + 1), gammaC (β i.castSucc)) * gammaC (β (Fin.last (n + 1)))) *
        gammaC (FieldExponent.unit - β (Fin.last (n + 1)))
        = (-1 : ℂ) ^ (β (Fin.last (n + 1))).diff *
            (gammaC (β (Fin.last (n + 1))) * gammaC (FieldExponent.unit - β (Fin.last (n + 1)))) *
            ((π : ℂ) ^ n * ∏ i : Fin (n + 1), gammaC (α i)) := by ring
    _ = ((-1 : ℂ) ^ (β (Fin.last (n + 1))).diff * (-1 : ℂ) ^ (β (Fin.last (n + 1))).diff) *
          ((π : ℂ) ^ n * ∏ i : Fin (n + 1), gammaC (α i)) := by rw [hrefl, mul_assoc]
    _ = (π : ℂ) ^ n * ∏ i : Fin (n + 1), gammaC (α i) := by
          rw [← mul_zpow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_zpow, one_mul]

end Papers.arxiv_2212_09112
