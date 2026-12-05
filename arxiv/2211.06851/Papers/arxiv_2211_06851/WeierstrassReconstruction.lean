module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmine Fittouhi, Anthony Joseph, "The
   composition tableau and reconstruction of the canonical Weierstrass section for parabolic
   adjoint action in type A", arXiv:2211.06851, https://arxiv.org/abs/2211.06851, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.04.030. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2211_06851.ParabolicConjugation

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Canonical Weierstrass Section and Polynomiality of Parabolic Adjoint Invariants

Proves over $\mathbb{C}$ that the affine translate $e + V$ reconstructed from the completed
composition tableau $\mathscr{T}(\infty)$ is a Weierstrass section for the adjoint action of the
derived parabolic subgroup $P'$ on the parabolic nilradical $\mathfrak{m}$, that the
Benlolo--Sanderson invariants freely generate $\mathbb{C}[\mathfrak{m}]^{P'}$, and that the
saturation $P' \cdot (e + V)$ intersects the invariant nilfibre in the single orbit $P' \cdot e$.
All results are proved under standard Lean axioms.

## Main declarations and source correspondence (`main.tex`)

- §§1.1–1.4, §3.1, §5.9 (L1009–1018): `isWeierstrassSection_canonical`,
  `bijective_aeval_bsInvariantGen`, `eCoord_mem_invariantNilfibre`,
  `add_mem_invariantNilfibre_canonical_iff`, `orbit_inter_invariantNilfibre_canonical`.
- Concrete witness on $(1, 2, 1)$: `comp121_weierstrass_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2211_06851

open LieAlgebra.SpecialLinear
  (NilradicalIdx parabolicNilradical nilradicalToMatrix nilradicalEquiv
   nilradicalToMatrix_apply nilradicalToMatrix_apply_of_le nilradicalEquiv_apply_val
   nilradicalEquiv_symm_apply mem_parabolicNilradical_iff
   derivedParabolicLie mem_derivedParabolicLie_iff
   derivedParabolicSubgroup mem_derivedParabolicSubgroup_iff
   derivedParabolicTransvection derivedParabolicTransvection_val
   derivedParabolicTransvection_apply derivedParabolicTransvection_inv_apply
   derivedParabolicDiagCoroot derivedParabolicDiagCoroot_val derivedParabolicDiagCoroot_apply
   derivedParabolic_smul_apply nilradicalToMatrix_smul eval_derivedParabolic_smul
   IsNeighbouringBlock isNeighbouringBlock_def
   benloloSandersonPoly constantCoeff_benloloSandersonPoly)

/-! ### Section 3: Generator-Product Submersion, Trace Duality, and Surjective Differential -/

section Submersion

variable {n : ℕ}

private abbrev TransIdx (c : Composition n) : Type :=
  {p : Fin n × Fin n // p.1 ≠ p.2 ∧ c.index p.1 ≤ c.index p.2}

private abbrev CorootIdx (c : Composition n) : Type :=
  {p : Σ b : Fin c.length, Fin (c.blocksFun b) // p.2.val ≠ 0}

private abbrev GenIdx (c : Composition n) : Type := TransIdx c ⊕ CorootIdx c

private noncomputable def expUnit (t : ℂ) : ℂˣ :=
  ⟨Complex.exp t, Complex.exp (-t),
    by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero],
    by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]⟩

private noncomputable def genGroup (c : Composition n) :
    GenIdx c → ℂ → derivedParabolicSubgroup c ℂ
  | Sum.inl p, t => derivedParabolicTransvection c p.1.1 p.1.2 p.2.1 p.2.2 t
  | Sum.inr p, t =>
    derivedParabolicDiagCoroot c p.1.1 p.1.2 ⟨0, c.one_le_blocksFun p.1.1⟩
      (fun h ↦ p.2 (congrArg Fin.val h)) (expUnit t)

private noncomputable def genLie (c : Composition n) : GenIdx c → derivedParabolicLie c ℂ
  | Sum.inl p => ⟨⟨Matrix.single p.1.1 p.1.2 (1 : ℂ), by
      change Matrix.trace (Matrix.single p.1.1 p.1.2 (1 : ℂ)) = 0
      exact Matrix.trace_single_eq_of_ne p.1.1 p.1.2 (1 : ℂ) p.2.1⟩,
      single_mem_derivedParabolicLie c p.2.1 p.2.2⟩
  | Sum.inr p => ⟨⟨Matrix.single (c.embedding p.1.1 p.1.2) (c.embedding p.1.1 p.1.2) (1 : ℂ) -
        Matrix.single (c.embedding p.1.1 ⟨0, c.one_le_blocksFun p.1.1⟩)
          (c.embedding p.1.1 ⟨0, c.one_le_blocksFun p.1.1⟩) (1 : ℂ), by
      change Matrix.trace (Matrix.single (c.embedding p.1.1 p.1.2) (c.embedding p.1.1 p.1.2)
          (1 : ℂ) - Matrix.single (c.embedding p.1.1 ⟨0, c.one_le_blocksFun p.1.1⟩)
          (c.embedding p.1.1 ⟨0, c.one_le_blocksFun p.1.1⟩) (1 : ℂ)) = 0
      rw [Matrix.trace_sub, Matrix.trace_single_eq_same _ (1 : ℂ),
        Matrix.trace_single_eq_same _ (1 : ℂ), sub_self]⟩,
      diagDiff_mem_derivedParabolicLie c p.1.1 p.1.2 ⟨0, c.one_le_blocksFun p.1.1⟩⟩

private lemma genGroup_zero (c : Composition n) (k : GenIdx c) : genGroup c k 0 = 1 := by
  apply Subtype.ext; apply Units.ext; ext i j
  cases k with
  | inl p =>
    change ((derivedParabolicTransvection c p.1.1 p.1.2 p.2.1 p.2.2 (0 : ℂ)).1 :
      Matrix (Fin n) (Fin n) ℂ) i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j
    simp [Matrix.one_apply]
  | inr p =>
    change ((derivedParabolicDiagCoroot c p.1.1 p.1.2 ⟨0, c.one_le_blocksFun p.1.1⟩
      (fun h ↦ p.2 (congrArg Fin.val h)) (expUnit 0)).1 :
      Matrix (Fin n) (Fin n) ℂ) i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j
    simp [expUnit, Matrix.one_apply]

private lemma genLie_span (c : Composition n) (X : derivedParabolicLie c ℂ) :
    ∃ u : GenIdx c → ℂ, ∑ k : GenIdx c, u k • (genLie c k).1.1 = X.1.1 := by
  let u : GenIdx c → ℂ := fun k ↦ match k with
    | Sum.inl p => X.1.1 p.1.1 p.1.2
    | Sum.inr p => X.1.1 (c.embedding p.1.1 p.1.2) (c.embedding p.1.1 p.1.2)
  refine ⟨u, ?_⟩; ext i j
  rw [Matrix.sum_apply, Fintype.sum_sum_type]
  simp only [Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    have hL : ∑ p : TransIdx c, u (Sum.inl p) * (genLie c (Sum.inl p)).1.1 i i = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by
        change u (Sum.inl p) * Matrix.single p.1.1 p.1.2 (1 : ℂ) i i = 0
        simp only [Matrix.single_apply]
        rw [ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h1.trans h2.symm) p.2.1, mul_zero]
    rw [hL, zero_add]
    let b := c.index i; let r := c.invEmbedding i
    have hi_eq : c.embedding b r = i := c.embedding_comp_inv i
    by_cases hr0 : r.val = 0
    · have hr_eq : r = ⟨0, c.one_le_blocksFun b⟩ := Fin.ext hr0
      have hterm : ∀ p : CorootIdx c,
          u (Sum.inr p) * (genLie c (Sum.inr p)).1.1 i i =
            if p.1.1 = b then
              -X.1.1 (c.embedding p.1.1 p.1.2) (c.embedding p.1.1 p.1.2) else 0 := by
        intro p
        change X.1.1 (c.embedding p.1.1 p.1.2) (c.embedding p.1.1 p.1.2) *
          (Matrix.single (c.embedding p.1.1 p.1.2) (c.embedding p.1.1 p.1.2) (1 : ℂ) i i -
           Matrix.single (c.embedding p.1.1 ⟨0, c.one_le_blocksFun p.1.1⟩)
             (c.embedding p.1.1 ⟨0, c.one_le_blocksFun p.1.1⟩) (1 : ℂ) i i) = _
        by_cases hpb : p.1.1 = b
        · rcases p with ⟨⟨b', r'⟩, hr'⟩; dsimp only at hpb ⊢; subst hpb
          have h1 : c.embedding b r' ≠ i := fun heq ↦ hr' <| by
            rw [← hi_eq, (c.embedding b).injective.eq_iff] at heq; simpa [heq] using hr0
          have h2 : c.embedding b ⟨0, c.one_le_blocksFun b⟩ = i := hr_eq ▸ hi_eq
          simp only [Matrix.single_apply, h1, h2, and_self, ↓reduceIte, zero_sub, mul_neg, mul_one]
        · have h1 : c.embedding p.1.1 p.1.2 ≠ i := fun heq ↦
            hpb (by simpa [c.index_embedding] using congrArg c.index heq)
          have h2 : c.embedding p.1.1 ⟨0, c.one_le_blocksFun p.1.1⟩ ≠ i := fun heq ↦
            hpb (by simpa [c.index_embedding] using congrArg c.index heq)
          simp only [Matrix.single_apply, hpb, h1, h2, and_self, ↓reduceIte, sub_self, mul_zero]
      simp_rw [hterm]
      have hsum : (∑ p : CorootIdx c,
          if p.1.1 = b then
            -X.1.1 (c.embedding p.1.1 p.1.2) (c.embedding p.1.1 p.1.2) else 0) =
          -∑ r' ∈ Finset.univ.erase ⟨0, c.one_le_blocksFun b⟩,
            X.1.1 (c.embedding b r') (c.embedding b r') := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_filter]
        refine Finset.sum_bij (fun p hp ↦ (Finset.mem_filter.mp hp).2 ▸ p.1.2)
          (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun r' hr' ↦ ?_) (fun p hp ↦ ?_)
        · rcases p with ⟨⟨b', r'⟩, hr'⟩; have hpb : b' = b := (Finset.mem_filter.mp hp).2
          subst hpb
          exact Finset.mem_erase.mpr ⟨fun h ↦ hr' (congrArg Fin.val h), Finset.mem_univ _⟩
        · rcases p₁ with ⟨⟨b₁, r₁⟩, _⟩; rcases p₂ with ⟨⟨b₂, r₂⟩, _⟩
          have hb₁ : b₁ = b := (Finset.mem_filter.mp hp₁).2
          have hb₂ : b₂ = b := (Finset.mem_filter.mp hp₂).2
          subst hb₁; subst hb₂; exact Subtype.ext (Sigma.ext rfl (heq_of_eq heq))
        · refine ⟨⟨⟨b, r'⟩, fun h ↦ (Finset.mem_erase.mp hr').1 (Fin.ext h)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · rcases p with ⟨⟨b', r'⟩, _⟩; have hpb : b' = b := (Finset.mem_filter.mp hp).2
          subst hpb; rfl
      rw [hsum]
      have htr0 := X.2.2 b
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, c.one_le_blocksFun b⟩)] at htr0
      have hbi : c.embedding b ⟨0, c.one_le_blocksFun b⟩ = i := hr_eq ▸ hi_eq
      rw [hbi] at htr0; exact eq_of_sub_eq_zero (by linear_combination -htr0)
    · let p₀ : CorootIdx c := ⟨⟨b, r⟩, hr0⟩
      rw [Finset.sum_eq_single p₀]
      · change X.1.1 (c.embedding b r) (c.embedding b r) *
          (Matrix.single (c.embedding b r) (c.embedding b r) (1 : ℂ) i i -
           Matrix.single (c.embedding b ⟨0, c.one_le_blocksFun b⟩)
             (c.embedding b ⟨0, c.one_le_blocksFun b⟩) (1 : ℂ) i i) = X.1.1 i i
        have hne : c.embedding b ⟨0, c.one_le_blocksFun b⟩ ≠ i := fun heq ↦ hr0 <| by
          rw [← hi_eq, (c.embedding b).injective.eq_iff] at heq; exact congrArg Fin.val heq.symm
        simp only [Matrix.single_apply, hi_eq, hne, and_self, ↓reduceIte, sub_zero, mul_one]
      · intro p _ hne
        change u (Sum.inr p) *
          (Matrix.single (c.embedding p.1.1 p.1.2) (c.embedding p.1.1 p.1.2) (1 : ℂ) i i -
           Matrix.single (c.embedding p.1.1 ⟨0, c.one_le_blocksFun p.1.1⟩)
             (c.embedding p.1.1 ⟨0, c.one_le_blocksFun p.1.1⟩) (1 : ℂ) i i) = 0
        have h1 : c.embedding p.1.1 p.1.2 ≠ i := fun heq ↦ hne <| by
          have hb : p.1.1 = b := by simpa [c.index_embedding] using congrArg c.index heq
          rcases p with ⟨⟨b', r'⟩, hr'⟩; dsimp only [p₀] at hb heq ⊢; subst hb
          rw [← hi_eq, (c.embedding b).injective.eq_iff] at heq; subst heq; rfl
        have h2 : c.embedding p.1.1 ⟨0, c.one_le_blocksFun p.1.1⟩ ≠ i := fun heq ↦ hr0 <| by
          have hb : p.1.1 = b := by simpa [c.index_embedding] using congrArg c.index heq
          rcases p with ⟨⟨b', r'⟩, hr'⟩; dsimp only at hb heq; subst hb
          rw [← hi_eq, (c.embedding b).injective.eq_iff] at heq; exact congrArg Fin.val heq.symm
        simp only [Matrix.single_apply, h1, h2, and_self, ↓reduceIte, sub_self, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ p₀) hnot
  · have hR : ∑ p : CorootIdx c, u (Sum.inr p) * (genLie c (Sum.inr p)).1.1 i j = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by
        change u (Sum.inr p) * (Matrix.single _ _ (1 : ℂ) i j - Matrix.single _ _ (1 : ℂ) i j) = 0
        simp [show ∀ x, ¬ (x = i ∧ x = j) from fun x ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)]
    rw [hR, add_zero]
    by_cases hle : c.index i ≤ c.index j
    · let p₀ : TransIdx c := ⟨(i, j), hij, hle⟩
      rw [Finset.sum_eq_single p₀]
      · change X.1.1 i j * Matrix.single i j (1 : ℂ) i j = X.1.1 i j; simp
      · intro p _ hne
        change u (Sum.inl p) * Matrix.single p.1.1 p.1.2 (1 : ℂ) i j = 0
        simp only [Matrix.single_apply]
        rw [ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (Subtype.ext (Prod.ext h1 h2)) hne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ p₀) hnot
    · rw [X.2.1 i j (not_le.mp hle)]
      refine Finset.sum_eq_zero fun p _ ↦ by
        change u (Sum.inl p) * Matrix.single p.1.1 p.1.2 (1 : ℂ) i j = 0
        simp only [Matrix.single_apply]
        rw [ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h1 ▸ h2 ▸ p.2.2) hle, mul_zero]

private noncomputable def genList (c : Composition n) : List (GenIdx c) :=
  (Finset.univ : Finset (GenIdx c)).toList

private noncomputable def genProd (c : Composition n) (u : GenIdx c → ℂ) :
    derivedParabolicSubgroup c ℂ :=
  ((genList c).map fun k ↦ genGroup c k (u k)).prod

private lemma hasStrictFDerivAt_finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) {f : ι → E → ℂ} {f' : ι → E →L[ℂ] ℂ} {a : E}
    (hf : ∀ i ∈ s, HasStrictFDerivAt (f i) (f' i) a) :
    HasStrictFDerivAt (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) a := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasStrictFDerivAt_const (0 : ℂ) a
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    exact (hf i (Finset.mem_cons_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma hasStrictFDerivAt_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : E → Matrix (Fin n) (Fin n) ℂ} {dA dB : Fin n → Fin n → E →L[ℂ] ℂ} {a : E}
    (hA : ∀ i j, HasStrictFDerivAt (fun x ↦ A x i j) (dA i j) a)
    (hB : ∀ i j, HasStrictFDerivAt (fun x ↦ B x i j) (dB i j) a) (i j : Fin n) :
    HasStrictFDerivAt (fun x ↦ (A x * B x) i j)
      (∑ k : Fin n, (A a i k • dB k j + B a k j • dA i k)) a := by
  simp_rw [Matrix.mul_apply]
  exact hasStrictFDerivAt_finset_sum Finset.univ fun k _ ↦ (hA i k).mul (hB k j)

private lemma hasStrictFDerivAt_genGroup_entry (c : Composition n) (k : GenIdx c) (i j : Fin n) :
    HasStrictFDerivAt
      (fun u : GenIdx c → ℂ ↦ ((genGroup c k (u k)).1 : Matrix (Fin n) (Fin n) ℂ) i j)
      (((genLie c k).1.1 i j) • ContinuousLinearMap.proj (R := ℂ) k) 0 ∧
    HasStrictFDerivAt
      (fun u : GenIdx c → ℂ ↦ (((genGroup c k (u k))⁻¹).1 : Matrix (Fin n) (Fin n) ℂ) i j)
      ((-((genLie c k).1.1 i j)) • ContinuousLinearMap.proj (R := ℂ) k) 0 := by
  let pk : (GenIdx c → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) k
  have hpk : HasStrictFDerivAt (fun u : GenIdx c → ℂ ↦ u k) pk 0 := pk.hasStrictFDerivAt
  cases k with
  | inl p =>
    constructor
    · have hfn : (fun u : GenIdx c → ℂ ↦
          ((genGroup c (Sum.inl p) (u (Sum.inl p))).1 : Matrix (Fin n) (Fin n) ℂ) i j) =
          fun u ↦ (if i = j then (1 : ℂ) else 0) +
            (if p.1.1 = i ∧ p.1.2 = j then u (Sum.inl p) else 0) :=
        funext fun u ↦
          derivedParabolicTransvection_apply c p.1.1 p.1.2 p.2.1 p.2.2 (u (Sum.inl p)) i j
      rw [hfn]; change HasStrictFDerivAt _ ((Matrix.single p.1.1 p.1.2 (1 : ℂ) i j) • pk) 0
      by_cases h : p.1.1 = i ∧ p.1.2 = j
      · simp only [Matrix.single_apply, h.1, h.2, and_self, ↓reduceIte, one_smul]
        have hadd :=
          (hasStrictFDerivAt_const (if i = j then (1 : ℂ) else 0) (0 : GenIdx c → ℂ)).add hpk
        rw [zero_add] at hadd; exact hadd
      · simp only [Matrix.single_apply, h, ↓reduceIte, add_zero]
        rw [zero_smul ℂ pk]; exact hasStrictFDerivAt_const _ 0
    · have hfn : (fun u : GenIdx c → ℂ ↦
          (((genGroup c (Sum.inl p) (u (Sum.inl p)))⁻¹).1 : Matrix (Fin n) (Fin n) ℂ) i j) =
          fun u ↦ (if i = j then (1 : ℂ) else 0) +
            (if p.1.1 = i ∧ p.1.2 = j then -(u (Sum.inl p)) else 0) :=
        funext fun u ↦ derivedParabolicTransvection_inv_apply c p.1.1 p.1.2 p.2.1 p.2.2
          (u (Sum.inl p)) i j
      rw [hfn]; change HasStrictFDerivAt _ ((-(Matrix.single p.1.1 p.1.2 (1 : ℂ) i j)) • pk) 0
      by_cases h : p.1.1 = i ∧ p.1.2 = j
      · simp only [Matrix.single_apply, h.1, h.2, and_self, ↓reduceIte]
        rw [neg_one_smul ℂ pk]
        have hadd :=
          (hasStrictFDerivAt_const (if i = j then (1 : ℂ) else 0) (0 : GenIdx c → ℂ)).add hpk.neg
        rw [zero_add] at hadd; exact hadd
      · simp only [Matrix.single_apply, h, ↓reduceIte, neg_zero, add_zero]
        rw [zero_smul ℂ pk]; exact hasStrictFDerivAt_const _ 0
  | inr p =>
    let b := p.1.1; let r := p.1.2; let r0 : Fin (c.blocksFun b) := ⟨0, c.one_le_blocksFun b⟩
    have hrne : c.embedding b r ≠ c.embedding b r0 := fun h ↦
      p.2 (congrArg Fin.val ((c.embedding b).injective h))
    have hexp1 : HasStrictFDerivAt (fun u : GenIdx c → ℂ ↦ Complex.exp (u (Sum.inr p))) pk 0 := by
      have h := (Complex.hasStrictDerivAt_exp
        ((0 : GenIdx c → ℂ) (Sum.inr p))).comp_hasStrictFDerivAt
        (0 : GenIdx c → ℂ) hpk
      have h1 : Complex.exp ((0 : GenIdx c → ℂ) (Sum.inr p)) • pk = pk := by
        rw [Pi.zero_apply, Complex.exp_zero, one_smul]
      rwa [h1] at h
    have hexp2 :
        HasStrictFDerivAt (fun u : GenIdx c → ℂ ↦ Complex.exp (-(u (Sum.inr p)))) (-pk) 0 := by
      have h := (Complex.hasStrictDerivAt_exp
        (-((0 : GenIdx c → ℂ) (Sum.inr p)))).comp_hasStrictFDerivAt
        (0 : GenIdx c → ℂ) hpk.neg
      have h1 : Complex.exp (-((0 : GenIdx c → ℂ) (Sum.inr p))) • (-pk) = -pk := by
        rw [Pi.zero_apply, neg_zero, Complex.exp_zero, one_smul]
      rwa [h1] at h
    have hinv_apply : ∀ (u : GenIdx c → ℂ),
        (((genGroup c (Sum.inr p) (u (Sum.inr p)))⁻¹).1 : Matrix (Fin n) (Fin n) ℂ) i j =
          if i = j then (if i = c.embedding b r then Complex.exp (-(u (Sum.inr p)))
            else if i = c.embedding b r0 then Complex.exp (u (Sum.inr p)) else 1)
            else 0 := fun u ↦ by
      change (Matrix.diagonal (fun m : Fin n ↦
        if m = c.embedding b r then ((expUnit (u (Sum.inr p)))⁻¹).val
        else if m = c.embedding b r0 then (expUnit (u (Sum.inr p))).val else 1)) i j = _
      simp [Matrix.diagonal_apply, expUnit]
    constructor
    · have hfn : (fun u : GenIdx c → ℂ ↦
          ((genGroup c (Sum.inr p) (u (Sum.inr p))).1 : Matrix (Fin n) (Fin n) ℂ) i j) =
          fun u ↦ if i = j then (if i = c.embedding b r then Complex.exp (u (Sum.inr p))
            else if i = c.embedding b r0 then Complex.exp (-(u (Sum.inr p))) else 1) else 0 :=
        funext fun u ↦ by
          change ((derivedParabolicDiagCoroot c b r r0 (fun h ↦ p.2 (congrArg Fin.val h))
            (expUnit (u (Sum.inr p)))).1 : Matrix (Fin n) (Fin n) ℂ) i j = _
          rw [derivedParabolicDiagCoroot_apply]; simp [expUnit]
      rw [hfn]
      change HasStrictFDerivAt _ ((Matrix.single (c.embedding b r) (c.embedding b r) (1 : ℂ) i j -
        Matrix.single (c.embedding b r0) (c.embedding b r0) (1 : ℂ) i j) • pk) 0
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        by_cases h1 : i = c.embedding b r
        · subst h1
          simp only [↓reduceIte, Matrix.single_apply, hrne.symm, and_self, sub_zero, one_smul]
          exact hexp1
        · by_cases h2 : i = c.embedding b r0
          · subst h2
            simp only [h1, ↓reduceIte, Matrix.single_apply, hrne, and_self, zero_sub]
            rw [neg_one_smul ℂ pk]; exact hexp2
          · simp only [h1, h2, ↓reduceIte, Matrix.single_apply, Ne.symm h1, Ne.symm h2, and_self,
              sub_self]
            rw [zero_smul ℂ pk]; exact hasStrictFDerivAt_const 1 0
      · simp only [hij, ↓reduceIte]
        have h0 : Matrix.single (c.embedding b r) (c.embedding b r) (1 : ℂ) i j -
            Matrix.single (c.embedding b r0) (c.embedding b r0) (1 : ℂ) i j = 0 := by
          simp [show ∀ x, ¬ (x = i ∧ x = j) from fun x ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)]
        rw [h0, zero_smul ℂ pk]; exact hasStrictFDerivAt_const 0 0
    · rw [funext hinv_apply]
      change HasStrictFDerivAt _ ((-(Matrix.single (c.embedding b r) (c.embedding b r) (1 : ℂ) i j -
        Matrix.single (c.embedding b r0) (c.embedding b r0) (1 : ℂ) i j)) • pk) 0
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        by_cases h1 : i = c.embedding b r
        · subst h1
          simp only [↓reduceIte, Matrix.single_apply, hrne.symm, and_self, sub_zero]
          rw [neg_one_smul ℂ pk]; exact hexp2
        · by_cases h2 : i = c.embedding b r0
          · subst h2
            simp only [h1, ↓reduceIte, Matrix.single_apply, hrne, and_self, zero_sub, neg_neg,
              one_smul]
            exact hexp1
          · simp only [h1, h2, ↓reduceIte, Matrix.single_apply, Ne.symm h1, Ne.symm h2, and_self,
              sub_self, neg_zero]
            rw [zero_smul ℂ pk]; exact hasStrictFDerivAt_const 1 0
      · simp only [hij, ↓reduceIte]
        have h0 : -(Matrix.single (c.embedding b r) (c.embedding b r) (1 : ℂ) i j -
            Matrix.single (c.embedding b r0) (c.embedding b r0) (1 : ℂ) i j) = 0 := by
          simp [show ∀ x, ¬ (x = i ∧ x = j) from fun x ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)]
        rw [h0, zero_smul ℂ pk]; exact hasStrictFDerivAt_const 0 0

private lemma hasStrictFDerivAt_genList_prod (c : Composition n) (l : List (GenIdx c)) :
    let P (u : GenIdx c → ℂ) : derivedParabolicSubgroup c ℂ :=
      (l.map fun k ↦ genGroup c k (u k)).prod
    P 0 = 1 ∧
    (∀ i j, HasStrictFDerivAt (fun u ↦ ((P u).1 : Matrix (Fin n) (Fin n) ℂ) i j)
      ((l.map fun k ↦ ((genLie c k).1.1 i j) • ContinuousLinearMap.proj (R := ℂ) k).sum) 0) ∧
    (∀ i j, HasStrictFDerivAt (fun u ↦ (((P u)⁻¹).1 : Matrix (Fin n) (Fin n) ℂ) i j)
      ((l.map fun k ↦ (-((genLie c k).1.1 i j)) • ContinuousLinearMap.proj (R := ℂ) k).sum) 0) := by
  induction l with
  | nil =>
    refine ⟨rfl, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
      simpa using hasStrictFDerivAt_const ((1 : Matrix (Fin n) (Fin n) ℂ) i j) (0 : GenIdx c → ℂ)
  | cons k tl ih =>
    obtain ⟨htl0, htl_d, htl_inv_d⟩ := ih
    let g (u : GenIdx c → ℂ) := genGroup c k (u k)
    let Q (u : GenIdx c → ℂ) := (tl.map fun k' ↦ genGroup c k' (u k')).prod
    let proj (k' : GenIdx c) : (GenIdx c → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) k'
    have h0 : g 0 * Q 0 = 1 := by
      dsimp only [g, Q] at *
      rw [Pi.zero_apply, genGroup_zero, one_mul]; exact htl0
    refine ⟨h0, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have hmul := hasStrictFDerivAt_matrix_mul
        (A := fun u ↦ ((g u).1 : Matrix (Fin n) (Fin n) ℂ))
        (B := fun u ↦ ((Q u).1 : Matrix (Fin n) (Fin n) ℂ))
        (fun a b ↦ (hasStrictFDerivAt_genGroup_entry c k a b).1) htl_d i j
      have hdg : ((g 0).1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by simp [g, genGroup_zero]
      have hdQ : ((Q 0).1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by simp [Q, htl0]
      have hsum : (∑ m : Fin n, (((g 0).1 : Matrix (Fin n) (Fin n) ℂ) i m •
            (tl.map fun k' ↦ ((genLie c k').1.1 m j) • proj k').sum +
          ((Q 0).1 : Matrix (Fin n) (Fin n) ℂ) m j •
            (((genLie c k).1.1 i m) • proj k))) =
          (((genLie c k).1.1 i j) • proj k) +
            (tl.map fun k' ↦ ((genLie c k').1.1 i j) • proj k').sum := by
        rw [hdg, hdQ, Finset.sum_add_distrib, Finset.sum_eq_single i, Finset.sum_eq_single j]
        · simp [add_comm]
        · intro m _ hmj; simp [hmj]
        · intro h; exact absurd (Finset.mem_univ j) h
        · intro m _ hmi; simp [hmi.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hmul_eq : (fun u ↦ (((g u * Q u).1 : Matrix (Fin n) (Fin n) ℂ)) i j) =
          fun u ↦ (((g u).1 : Matrix (Fin n) (Fin n) ℂ) *
            ((Q u).1 : Matrix (Fin n) (Fin n) ℂ)) i j := rfl
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      change HasStrictFDerivAt (fun u ↦ (((g u * Q u).1 : Matrix (Fin n) (Fin n) ℂ)) i j) _ 0
      rw [hmul_eq, ← hsum]
      exact hmul
    · have hinv : (fun u ↦ (((g u * Q u)⁻¹).1 : Matrix (Fin n) (Fin n) ℂ) i j) =
          fun u ↦ ((((Q u)⁻¹).1 : Matrix (Fin n) (Fin n) ℂ) *
            (((g u)⁻¹).1 : Matrix (Fin n) (Fin n) ℂ)) i j :=
        funext fun u ↦ by rw [mul_inv_rev]; rfl
      have hmul := hasStrictFDerivAt_matrix_mul
        (A := fun u ↦ (((Q u)⁻¹).1 : Matrix (Fin n) (Fin n) ℂ))
        (B := fun u ↦ (((g u)⁻¹).1 : Matrix (Fin n) (Fin n) ℂ))
        htl_inv_d (fun a b ↦ (hasStrictFDerivAt_genGroup_entry c k a b).2) i j
      have hdg : (((g 0)⁻¹).1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by simp [g, genGroup_zero]
      have hdQ : (((Q 0)⁻¹).1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by simp [Q, htl0]
      have hsum : (∑ m : Fin n, ((((Q 0)⁻¹).1 : Matrix (Fin n) (Fin n) ℂ) i m •
            ((-((genLie c k).1.1 m j)) • proj k) +
          (((g 0)⁻¹).1 : Matrix (Fin n) (Fin n) ℂ) m j •
            (tl.map fun k' ↦ (-((genLie c k').1.1 i m)) • proj k').sum)) =
          ((-((genLie c k).1.1 i j)) • proj k) +
            (tl.map fun k' ↦ (-((genLie c k').1.1 i j)) • proj k').sum := by
        rw [hdg, hdQ, Finset.sum_add_distrib, Finset.sum_eq_single i, Finset.sum_eq_single j]
        · simp
        · intro m _ hmj; simp [hmj]
        · intro h; exact absurd (Finset.mem_univ j) h
        · intro m _ hmi; simp [hmi.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      change HasStrictFDerivAt (fun u ↦ (((g u * Q u)⁻¹).1 : Matrix (Fin n) (Fin n) ℂ) i j) _ 0
      rw [hinv, ← hsum]
      exact hmul

private lemma hasStrictFDerivAt_genProd (c : Composition n) :
    genProd c 0 = 1 ∧
    (∀ i j, HasStrictFDerivAt (fun u ↦ ((genProd c u).1 : Matrix (Fin n) (Fin n) ℂ) i j)
      (∑ k : GenIdx c, ((genLie c k).1.1 i j) • ContinuousLinearMap.proj (R := ℂ) k) 0) ∧
    (∀ i j, HasStrictFDerivAt (fun u ↦ (((genProd c u)⁻¹).1 : Matrix (Fin n) (Fin n) ℂ) i j)
      (∑ k : GenIdx c, (-((genLie c k).1.1 i j)) • ContinuousLinearMap.proj (R := ℂ) k) 0) := by
  obtain ⟨h0, h1, h2⟩ := hasStrictFDerivAt_genList_prod c (genList c)
  have hsum : ∀ (f : GenIdx c → (GenIdx c → ℂ) →L[ℂ] ℂ),
      ((genList c).map f).sum = ∑ k : GenIdx c, f k := fun f ↦ by
    dsimp only [genList]; rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  exact ⟨h0, fun i j ↦ by simpa [genProd, hsum] using h1 i j,
    fun i j ↦ by simpa [genProd, hsum] using h2 i j⟩

private def adMap (c : Composition n) (Z : Matrix (Fin n) (Fin n) ℂ) :
    derivedParabolicLie c ℂ →ₗ[ℂ] (NilradicalIdx c → ℂ) where
  toFun X p := (X.1.1 * Z - Z * X.1.1) p.1.1 p.1.2
  map_add' X Y := funext fun p ↦ by
    change ((X.1.1 + Y.1.1) * Z - Z * (X.1.1 + Y.1.1)) p.1.1 p.1.2 = _
    rw [add_mul, mul_add]; simp only [Matrix.sub_apply, Matrix.add_apply, Pi.add_apply]; ring
  map_smul' a X := funext fun p ↦ by
    change ((a • X.1.1) * Z - Z * (a • X.1.1)) p.1.1 p.1.2 = _
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]; rfl

private lemma adMap_finrank_add_annihilator (c : Composition n) (Z : Matrix (Fin n) (Fin n) ℂ)
    (hZ : ∀ i j : Fin n, c.index j ≤ c.index i → Z i j = 0) :
    Fintype.card (NilradicalIdx c) ≤
      Module.finrank ℂ (LinearMap.range (adMap c Z)) +
      Module.finrank ℂ (annihilatorSubspace c Z) := by
  let R := LinearMap.range (adMap c Z)
  let φ : (NilradicalIdx c → ℂ) →ₗ[ℂ] Module.Dual ℂ R :=
    { toFun := fun y ↦
        { toFun := fun x ↦ ∑ p : NilradicalIdx c, x.1 p * y p
          map_add' := fun x₁ x₂ ↦ by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun a x ↦ by simp [mul_assoc, Finset.mul_sum] }
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun x ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a y ↦ LinearMap.ext fun x ↦ by
        simp [mul_left_comm, Finset.mul_sum] }
  have hker : LinearMap.ker φ = annihilatorSubspace c Z := by
    ext y
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply,
      mem_annihilatorSubspace_iff]
    change (∀ x : R, ∑ p : NilradicalIdx c, x.1 p * y p = 0) ↔
      ∀ X : derivedParabolicLie c ℂ,
        Matrix.trace (X.1.1 * (Z * oppNilMatrix c ℂ y - oppNilMatrix c ℂ y * Z)) = 0
    have htr_eq : ∀ X : derivedParabolicLie c ℂ,
        ∑ p : NilradicalIdx c, adMap c Z X p * y p =
          Matrix.trace (X.1.1 * (Z * oppNilMatrix c ℂ y - oppNilMatrix c ℂ y * Z)) := fun X ↦ by
      have hcomm_nil : nilradicalToMatrix c ℂ (adMap c Z X) = X.1.1 * Z - Z * X.1.1 := by
        ext i j; rw [nilradicalToMatrix_apply]; split_ifs with hij
        · rfl
        · have hle : c.index j ≤ c.index i := not_lt.mp hij
          have h1 : (X.1.1 * Z) i j = 0 := by
            rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by
              by_cases hkj : c.index j ≤ c.index k
              · rw [hZ k j hkj, mul_zero]
              · rw [X.2.1 i k (lt_of_lt_of_le (not_le.mp hkj) hle), zero_mul]
          have h2 : (Z * X.1.1) i j = 0 := by
            rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by
              by_cases hik : c.index k ≤ c.index i
              · rw [hZ i k hik, zero_mul]
              · rw [X.2.1 k j (lt_of_le_of_lt hle (not_le.mp hik)), mul_zero]
          simp [h1, h2]
      rw [← trace_nilradical_mul_oppNil, hcomm_nil, sub_mul, Matrix.trace_sub,
        Matrix.mul_assoc, Matrix.trace_mul_cycle Z X.1.1 (oppNilMatrix c ℂ y),
        Matrix.trace_mul_cycle (oppNilMatrix c ℂ y) Z X.1.1,
        Matrix.mul_assoc, ← Matrix.trace_sub, ← Matrix.mul_sub]
    constructor
    · intro h X; rw [← htr_eq X]; exact h ⟨adMap c Z X, ⟨X, rfl⟩⟩
    · rintro h ⟨_, X, rfl⟩; rw [htr_eq X]; exact h X
  have hdim := LinearMap.finrank_range_add_finrank_ker φ
  rw [Module.finrank_pi, hker] at hdim
  have hle : Module.finrank ℂ (LinearMap.range φ) ≤ Module.finrank ℂ R :=
    (Submodule.finrank_le _).trans_eq (Subspace.dual_finrank_eq)
  dsimp only [R] at hdim hle; omega

private lemma finrank_adRange_conj_eq (c : Composition n)
    {G : Matrix.GeneralLinearGroup (Fin n) ℂ} (hGbt : G.val.BlockTriangular c.index)
    {Z₁ Z₂ : Matrix (Fin n) (Fin n) ℂ} (hZ₁ : ∀ i j, c.index j ≤ c.index i → Z₁ i j = 0)
    (hconj : Z₂ * G.val = G.val * Z₁) :
    Module.finrank ℂ (LinearMap.range (adMap c Z₂)) =
      Module.finrank ℂ (LinearMap.range (adMap c Z₁)) := by
  have hGinv_bt : G⁻¹.val.BlockTriangular c.index := by
    have : Invertible G.val := G.invertible
    rw [Matrix.GeneralLinearGroup.coe_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular hGbt
  have hZ2_eq : Z₂ = G.val * Z₁ * G⁻¹.val := by
    calc Z₂ = Z₂ * (G.val * G⁻¹.val) := by
          rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.GeneralLinearGroup.coe_one, mul_one]
      _ = (Z₂ * G.val) * G⁻¹.val := (Matrix.mul_assoc _ _ _).symm
      _ = G.val * Z₁ * G⁻¹.val := by rw [hconj]
  have hsub_mul : ∀ {A B : Matrix (Fin n) (Fin n) ℂ},
      A.BlockTriangular c.index → B.BlockTriangular c.index → ∀ b : Fin c.length,
      (A * B).submatrix (c.embedding b) (c.embedding b) =
        A.submatrix (c.embedding b) (c.embedding b) * B.submatrix (c.embedding b) (c.embedding b) :=
    fun hA hB b ↦ by
      ext r s; simp only [Matrix.submatrix_apply, Matrix.mul_apply]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (c.embedding b)))]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ (c.embedding b).injective h)]
      · intro k _ hnot
        have hkb : c.index k ≠ b := fun hk ↦ hnot <| Finset.mem_image.mpr
          ⟨⟨(c.invEmbedding k).val, by rw [← hk]; exact (c.invEmbedding k).isLt⟩,
            Finset.mem_univ _, by have := c.embedding_comp_inv k; subst hk; exact this⟩
        rcases lt_or_gt_of_ne hkb with hlt | hgt
        · rw [hA (by rw [c.index_embedding]; exact hlt), zero_mul]
        · rw [hB (by rw [c.index_embedding]; exact hgt), mul_zero]
  have hGiG : G⁻¹.val * G.val = 1 := by
    rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
  have hGGi : G.val * G⁻¹.val = 1 := by
    rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
  have hconjLie_mem : ∀ (H : Matrix.GeneralLinearGroup (Fin n) ℂ),
      H.val.BlockTriangular c.index → H⁻¹.val.BlockTriangular c.index →
      ∀ X : derivedParabolicLie c ℂ,
        (⟨H.val * X.1.1 * H⁻¹.val, by
          change Matrix.trace (H.val * X.1.1 * H⁻¹.val) = 0
          rw [Matrix.trace_mul_cycle, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.GeneralLinearGroup.coe_one, Matrix.one_mul]; exact X.1.2⟩ :
          LieAlgebra.SpecialLinear.sl (Fin n) ℂ) ∈ derivedParabolicLie c ℂ := by
    intro H hH hHi X; rw [mem_derivedParabolicLie_iff]
    have hXbt : X.1.1.BlockTriangular c.index := fun i j h ↦ X.2.1 i j h
    refine ⟨fun i j hij ↦ (hH.mul hXbt).mul hHi hij, fun b ↦ ?_⟩
    change ((H.val * X.1.1 * H⁻¹.val).submatrix (c.embedding b) (c.embedding b)).trace = 0
    rw [hsub_mul (hH.mul hXbt) hHi b, hsub_mul hH hXbt b, Matrix.trace_mul_cycle,
      ← hsub_mul hHi hH b, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.GeneralLinearGroup.coe_one]
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ).submatrix (c.embedding b) (c.embedding b) = 1 := by
      ext r s; simp [Matrix.one_apply, (c.embedding b).injective.eq_iff]
    rw [h1, Matrix.one_mul]; exact X.2.2 b
  let conjNilFun (H : Matrix.GeneralLinearGroup (Fin n) ℂ) (x : NilradicalIdx c → ℂ) :
      NilradicalIdx c → ℂ :=
    fun p ↦ (H.val * nilradicalToMatrix c ℂ x * H⁻¹.val) p.1.1 p.1.2
  have hnil_conj : ∀ (H : Matrix.GeneralLinearGroup (Fin n) ℂ),
      H.val.BlockTriangular c.index → H⁻¹.val.BlockTriangular c.index →
      ∀ x : NilradicalIdx c → ℂ,
        nilradicalToMatrix c ℂ (conjNilFun H x) = H.val * nilradicalToMatrix c ℂ x * H⁻¹.val :=
    fun H hH hHi x ↦ by
      ext i j; rw [nilradicalToMatrix_apply]; split_ifs with hij
      · rfl
      · have hle : c.index j ≤ c.index i := not_lt.mp hij
        symm; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hjk : c.index j < c.index k
        · rw [hHi hjk, mul_zero]
        · have h1 : (H.val * nilradicalToMatrix c ℂ x) i k = 0 := by
            rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun l _ ↦ by
              by_cases hlk : c.index k ≤ c.index l
              · rw [nilradicalToMatrix_apply_of_le c ℂ x hlk, mul_zero]
              · rw [hH (lt_of_lt_of_le (not_le.mp hlk) (le_trans (not_lt.mp hjk) hle)), zero_mul]
          rw [h1, zero_mul]
  let conjNil : (NilradicalIdx c → ℂ) ≃ₗ[ℂ] (NilradicalIdx c → ℂ) :=
    { toFun := conjNilFun G
      map_add' := fun x y ↦ funext fun p ↦ by
        simp only [conjNilFun, map_add, mul_add, add_mul, Matrix.add_apply, Pi.add_apply]
      map_smul' := fun a x ↦ funext fun p ↦ by
        simp only [conjNilFun, map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
          smul_eq_mul, Pi.smul_apply, RingHom.id_apply]
      invFun := conjNilFun G⁻¹
      left_inv := fun x ↦ funext fun p ↦ by
        change (G⁻¹.val * nilradicalToMatrix c ℂ (conjNilFun G x) * (G⁻¹)⁻¹.val) p.1.1 p.1.2 = x p
        rw [hnil_conj G hGbt hGinv_bt x, inv_inv]
        have h : G⁻¹.val * (G.val * nilradicalToMatrix c ℂ x * G⁻¹.val) * G.val =
            nilradicalToMatrix c ℂ x := by
          calc G⁻¹.val * (G.val * nilradicalToMatrix c ℂ x * G⁻¹.val) * G.val
              = (G⁻¹.val * G.val) * nilradicalToMatrix c ℂ x * (G⁻¹.val * G.val) := by
                simp only [Matrix.mul_assoc]
            _ = nilradicalToMatrix c ℂ x := by rw [hGiG, Matrix.one_mul, Matrix.mul_one]
        rw [h, nilradicalToMatrix_apply, dite_eq_left p.2]
      right_inv := fun x ↦ funext fun p ↦ by
        change (G.val * nilradicalToMatrix c ℂ (conjNilFun G⁻¹ x) * G⁻¹.val) p.1.1 p.1.2 = x p
        rw [hnil_conj G⁻¹ hGinv_bt (by rwa [inv_inv]) x, inv_inv]
        have h : G.val * (G⁻¹.val * nilradicalToMatrix c ℂ x * G.val) * G⁻¹.val =
            nilradicalToMatrix c ℂ x := by
          calc G.val * (G⁻¹.val * nilradicalToMatrix c ℂ x * G.val) * G⁻¹.val
              = (G.val * G⁻¹.val) * nilradicalToMatrix c ℂ x * (G.val * G⁻¹.val) := by
                simp only [Matrix.mul_assoc]
            _ = nilradicalToMatrix c ℂ x := by rw [hGGi, Matrix.one_mul, Matrix.mul_one]
        rw [h, nilradicalToMatrix_apply, dite_eq_left p.2] }
  have hrange : LinearMap.range (adMap c Z₂) =
      Submodule.map (conjNil : (NilradicalIdx c → ℂ) →ₗ[ℂ] (NilradicalIdx c → ℂ))
        (LinearMap.range (adMap c Z₁)) := by
    have hcomm_nil : ∀ X : derivedParabolicLie c ℂ,
        nilradicalToMatrix c ℂ (adMap c Z₁ X) = X.1.1 * Z₁ - Z₁ * X.1.1 := fun X ↦ by
      ext i j; rw [nilradicalToMatrix_apply]; split_ifs with hij
      · rfl
      · have hle : c.index j ≤ c.index i := not_lt.mp hij
        have h1 : (X.1.1 * Z₁) i j = 0 := by
          rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by
            by_cases hkj : c.index j ≤ c.index k
            · rw [hZ₁ k j hkj, mul_zero]
            · rw [X.2.1 i k (lt_of_lt_of_le (not_le.mp hkj) hle), zero_mul]
        have h2 : (Z₁ * X.1.1) i j = 0 := by
          rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by
            by_cases hik : c.index k ≤ c.index i
            · rw [hZ₁ i k hik, zero_mul]
            · rw [X.2.1 k j (lt_of_le_of_lt hle (not_le.mp hik)), mul_zero]
        simp [h1, h2]
    ext y; simp only [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨X, rfl⟩
      let X' : derivedParabolicLie c ℂ := ⟨_, hconjLie_mem G⁻¹ hGinv_bt (by rwa [inv_inv]) X⟩
      refine ⟨adMap c Z₁ X', ⟨X', rfl⟩, funext fun p ↦ ?_⟩
      change (G.val * nilradicalToMatrix c ℂ (adMap c Z₁ X') * G⁻¹.val) p.1.1 p.1.2 =
        (X.1.1 * Z₂ - Z₂ * X.1.1) p.1.1 p.1.2
      rw [hcomm_nil X', hZ2_eq]
      have hX' : X'.1.1 = G⁻¹.val * X.1.1 * G.val := by simp [X']
      rw [hX', mul_sub, sub_mul]
      have h1 : G.val * (G⁻¹.val * X.1.1 * G.val * Z₁) * G⁻¹.val =
          X.1.1 * (G.val * Z₁ * G⁻¹.val) := by
        simp only [← Matrix.mul_assoc, hGGi, Matrix.one_mul]
      have h2 : G.val * (Z₁ * (G⁻¹.val * X.1.1 * G.val)) * G⁻¹.val =
          G.val * Z₁ * G⁻¹.val * X.1.1 := by
        simp only [Matrix.mul_assoc, hGGi, Matrix.mul_one]
      rw [h1, h2]
    · rintro ⟨_, ⟨X, rfl⟩, rfl⟩
      let X' : derivedParabolicLie c ℂ := ⟨_, hconjLie_mem G hGbt hGinv_bt X⟩
      refine ⟨X', funext fun p ↦ ?_⟩
      change (X'.1.1 * Z₂ - Z₂ * X'.1.1) p.1.1 p.1.2 =
        (G.val * nilradicalToMatrix c ℂ (adMap c Z₁ X) * G⁻¹.val) p.1.1 p.1.2
      rw [hcomm_nil X, hZ2_eq]
      have hX' : X'.1.1 = G.val * X.1.1 * G⁻¹.val := rfl
      rw [hX', mul_sub, sub_mul]
      have h1 : G.val * X.1.1 * G⁻¹.val * (G.val * Z₁ * G⁻¹.val) =
          G.val * (X.1.1 * Z₁) * G⁻¹.val := by
        calc
          G.val * X.1.1 * G⁻¹.val * (G.val * Z₁ * G⁻¹.val)
              = G.val * X.1.1 * (G⁻¹.val * G.val) * Z₁ * G⁻¹.val := by simp only [Matrix.mul_assoc]
          _ = G.val * (X.1.1 * Z₁) * G⁻¹.val := by
            rw [hGiG, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have h2 : G.val * Z₁ * G⁻¹.val * (G.val * X.1.1 * G⁻¹.val) =
          G.val * (Z₁ * X.1.1) * G⁻¹.val := by
        calc
          G.val * Z₁ * G⁻¹.val * (G.val * X.1.1 * G⁻¹.val)
              = G.val * Z₁ * (G⁻¹.val * G.val) * X.1.1 * G⁻¹.val := by simp only [Matrix.mul_assoc]
          _ = G.val * (Z₁ * X.1.1) * G⁻¹.val := by
            rw [hGiG, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [h1, h2]
  rw [hrange, LinearEquiv.finrank_map_eq]

private lemma differentiableAt_mvPolynomial_eval (c : Composition n)
    (p : MvPolynomial (NilradicalIdx c) ℂ) (x : NilradicalIdx c → ℂ) :
    DifferentiableAt ℂ (fun y : NilradicalIdx c → ℂ ↦ MvPolynomial.eval y p) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp_rw [MvPolynomial.eval_C]; exact differentiableAt_const a
  | add p q hp hq =>
    simp_rw [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp_rw [map_mul, MvPolynomial.eval_X]
    exact hp.mul
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : NilradicalIdx c ↦ ℂ) i).differentiableAt

private lemma exists_canonical_submersion (c : Composition n) :
    ∃ (Φ : (GenIdx c → ℂ) × (StarIdx c → ℂ) → (NilradicalIdx c → ℂ))
      (L : ((GenIdx c → ℂ) × (StarIdx c → ℂ)) →L[ℂ] (NilradicalIdx c → ℂ))
      (a : (GenIdx c → ℂ) × (StarIdx c → ℂ)),
      HasStrictFDerivAt Φ L a ∧ Function.Surjective L ∧
      (∀ u : (GenIdx c → ℂ) × (StarIdx c → ℂ),
        ∃ g : derivedParabolicSubgroup c ℂ, ∃ v : StarIdx c → ℂ,
          Φ u = g • (eCoord c ℂ + starIncl c ℂ v)) := by
  let E := (GenIdx c → ℂ) × (StarIdx c → ℂ)
  let a : E := (0, fun _ ↦ 1)
  let Φ : E → (NilradicalIdx c → ℂ) := fun uv ↦ genProd c uv.1 • (eCoord c ℂ + starIncl c ℂ uv.2)
  let Llin : E →ₗ[ℂ] (NilradicalIdx c → ℂ) :=
    { toFun := fun duv ↦
        adMap c (zOne c) (∑ k : GenIdx c, duv.1 k • genLie c k) + starIncl c ℂ duv.2
      map_add' := fun ⟨x1, x2⟩ ⟨y1, y2⟩ ↦ by
        change adMap c (zOne c) (∑ k : GenIdx c, (x1 k + y1 k) • genLie c k) +
          starIncl c ℂ (x2 + y2) = _
        simp only [add_smul, Finset.sum_add_distrib, map_add]
        abel
      map_smul' := fun r ⟨x1, x2⟩ ↦ by
        change adMap c (zOne c) (∑ k : GenIdx c, (r * x1 k) • genLie c k) +
          starIncl c ℂ (r • x2) = _
        simp only [mul_smul, ← Finset.smul_sum, map_smul, RingHom.id_apply, smul_add] }
  let L : E →L[ℂ] (NilradicalIdx c → ℂ) := Llin.toContinuousLinearMap
  obtain ⟨hgp0, hgp_d, hgp_inv_d⟩ := hasStrictFDerivAt_genProd c
  have hΦ : HasStrictFDerivAt Φ L a := by
    let p1 : E →L[ℂ] (GenIdx c → ℂ) := ContinuousLinearMap.fst ℂ (GenIdx c → ℂ) (StarIdx c → ℂ)
    let p2 : E →L[ℂ] (StarIdx c → ℂ) := ContinuousLinearMap.snd ℂ (GenIdx c → ℂ) (StarIdx c → ℂ)
    let A : E → Matrix (Fin n) (Fin n) ℂ := fun uv ↦ ((genProd c uv.1).1 : Matrix (Fin n) (Fin n) ℂ)
    let B : E → Matrix (Fin n) (Fin n) ℂ := fun uv ↦
      nilradicalToMatrix c ℂ (eCoord c ℂ + starIncl c ℂ uv.2)
    let C : E → Matrix (Fin n) (Fin n) ℂ := fun uv ↦
      (((genProd c uv.1)⁻¹).1 : Matrix (Fin n) (Fin n) ℂ)
    let dA (i j : Fin n) : E →L[ℂ] ℂ :=
      (∑ k : GenIdx c, ((genLie c k).1.1 i j) • ContinuousLinearMap.proj (R := ℂ) k).comp p1
    let dC (i j : Fin n) : E →L[ℂ] ℂ :=
      (∑ k : GenIdx c, (-((genLie c k).1.1 i j)) • ContinuousLinearMap.proj (R := ℂ) k).comp p1
    let dB (i j : Fin n) : E →L[ℂ] ℂ :=
      ({ toFun := fun v : StarIdx c → ℂ ↦ nilradicalToMatrix c ℂ (starIncl c ℂ v) i j
         map_add' := fun v₁ v₂ ↦ by
           simp only [map_add, nilradicalToMatrix_apply]; split_ifs <;> simp
         map_smul' := fun r v ↦ by
           simp only [map_smul, nilradicalToMatrix_apply, RingHom.id_apply]; split_ifs <;> simp } :
        (StarIdx c → ℂ) →ₗ[ℂ] ℂ).toContinuousLinearMap.comp p2
    have hA : ∀ i j, HasStrictFDerivAt (fun uv : E ↦ A uv i j) (dA i j) a := fun i j ↦
      (hgp_d i j).comp a p1.hasStrictFDerivAt
    have hC : ∀ i j, HasStrictFDerivAt (fun uv : E ↦ C uv i j) (dC i j) a := fun i j ↦
      (hgp_inv_d i j).comp a p1.hasStrictFDerivAt
    have hB : ∀ i j, HasStrictFDerivAt (fun uv : E ↦ B uv i j) (dB i j) a := fun i j ↦ by
      have hfn : (fun uv : E ↦ B uv i j) =
          fun uv ↦ nilradicalToMatrix c ℂ (eCoord c ℂ) i j + dB i j uv := funext fun uv ↦ by
        dsimp only [B, dB, p2]
        rw [map_add, Matrix.add_apply]; rfl
      rw [hfn]
      have hadd := (hasStrictFDerivAt_const (nilradicalToMatrix c ℂ (eCoord c ℂ) i j) a).add
        (dB i j).hasStrictFDerivAt
      rw [zero_add] at hadd; exact hadd
    have hAB := hasStrictFDerivAt_matrix_mul hA hB
    have hABC := hasStrictFDerivAt_matrix_mul hAB hC
    have hAa : A a = 1 := by simp [A, a, hgp0]
    have hCa : C a = 1 := by simp [C, a, hgp0]
    have hBa : B a = zOne c := (zOne_def c).symm
    have hLpi : L = ContinuousLinearMap.pi fun p ↦ (ContinuousLinearMap.proj (R := ℂ) p).comp L :=
      ContinuousLinearMap.ext fun _ ↦ funext fun _ ↦ rfl
    rw [hLpi, hasStrictFDerivAt_pi]; intro p
    have heq : (fun uv : E ↦ Φ uv p) = fun uv ↦ (A uv * B uv * C uv) p.1.1 p.1.2 :=
      funext fun uv ↦ derivedParabolic_smul_apply _ _ _
    rw [heq]
    have hderiv := hABC p.1.1 p.1.2
    suffices hLeq : (ContinuousLinearMap.proj (R := ℂ) p).comp L =
        ∑ k : Fin n, ((A a * B a) p.1.1 k • dC k p.1.2 +
          C a k p.1.2 • ∑ m : Fin n, (A a p.1.1 m • dB m k + B a m k • dA p.1.1 m)) by
      rwa [hLeq]
    refine ContinuousLinearMap.ext fun ⟨du, dv⟩ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, L,
      LinearMap.coe_toContinuousLinearMap', Llin, LinearMap.coe_mk, AddHom.coe_mk,
      FunLike.coe_sum, Finset.sum_apply, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hAa, hCa, hBa, Matrix.one_mul]
    rw [Finset.sum_add_distrib]
    have hsum1 : (∑ k : Fin n, (1 : Matrix (Fin n) (Fin n) ℂ) k p.1.2 *
        ∑ m : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) p.1.1 m * dB m k (du, dv) +
          zOne c m k * dA p.1.1 m (du, dv))) =
        dB p.1.1 p.1.2 (du, dv) + ∑ m : Fin n, zOne c m p.1.2 * dA p.1.1 m (du, dv) := by
      rw [Finset.sum_eq_single p.1.2]
      · rw [Matrix.one_apply_eq, one_mul, Finset.sum_add_distrib, Finset.sum_eq_single p.1.1]
        · rw [Matrix.one_apply_eq, one_mul]
        · intro m _ hmp; rw [Matrix.one_apply_ne (Ne.symm hmp), zero_mul]
        · intro h; exact absurd (Finset.mem_univ p.1.1) h
      · intro k _ hkp; rw [Matrix.one_apply_ne hkp, zero_mul]
      · intro h; exact absurd (Finset.mem_univ p.1.2) h
    rw [hsum1]
    have hX : (∑ k : GenIdx c, du k • genLie c k).1.1 =
        ∑ k : GenIdx c, du k • (genLie c k).1.1 := by
      ext i j; simp [Matrix.sum_apply]
    have hdB_val : dB p.1.1 p.1.2 (du, dv) = starIncl c ℂ dv p := by
      simp [dB, p2, nilradicalToMatrix_apply, p.2]; rfl
    have hdA_val : ∀ m, dA p.1.1 m (du, dv) =
        (∑ k : GenIdx c, du k • (genLie c k).1.1) p.1.1 m := fun m ↦ by
      simp [dA, p1, Matrix.sum_apply, mul_comm]; rfl
    have hdC_val : ∀ k, dC k p.1.2 (du, dv) =
        -((∑ k' : GenIdx c, du k' • (genLie c k').1.1) k p.1.2) := fun k ↦ by
      simp [dC, p1, Matrix.sum_apply, mul_comm, Finset.sum_neg_distrib]; rfl
    simp only [adMap, LinearMap.coe_mk, AddHom.coe_mk, hX, Matrix.sub_apply, Matrix.mul_apply,
      hdB_val, hdA_val, hdC_val, mul_neg, Finset.sum_neg_distrib]
    have hcomm : (∑ m : Fin n, zOne c m p.1.2 *
        (∑ k : GenIdx c, du k • (genLie c k).1.1) p.1.1 m) =
        ∑ m : Fin n, (∑ k : GenIdx c, du k • (genLie c k).1.1) p.1.1 m * zOne c m p.1.2 :=
      Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    rw [hcomm]; ring
  have hdisj : LinearMap.range (adMap c (zOne c)) ⊓ vSubspace c ℂ = ⊥ := by
    rw [eq_bot_iff]; intro w ⟨⟨X, hX⟩, ⟨v, hv⟩⟩
    rw [Submodule.mem_bot]
    obtain ⟨du, hdu⟩ := genLie_span c X
    have hL0 : L (du, -v) = 0 := by
      change adMap c (zOne c) (∑ k : GenIdx c, du k • genLie c k) + starIncl c ℂ (-v) = 0
      have hsumX : (∑ k : GenIdx c, du k • genLie c k) = X := by
        apply Subtype.ext; apply Subtype.ext
        have : (∑ k : GenIdx c, du k • genLie c k).1.1 =
            ∑ k : GenIdx c, du k • (genLie c k).1.1 := by
          ext i j; simp [Matrix.sum_apply]
        exact this.trans hdu
      rw [hsumX, hX, map_neg, hv, add_neg_cancel]
    have hv0 : v = 0 := by
      ext s
      let f : (NilradicalIdx c → ℂ) → ℂ := fun x ↦
        MvPolynomial.eval x (bsInvariantGen c ℂ s : MvPolynomial (NilradicalIdx c) ℂ)
      have hf : DifferentiableAt ℂ f (Φ a) := differentiableAt_mvPolynomial_eval c _ _
      have hcomp : HasFDerivAt (f ∘ Φ) ((fderiv ℂ f (Φ a)).comp L) a :=
        hf.hasFDerivAt.comp a hΦ.hasFDerivAt
      let M_s : E →L[ℂ] ℂ :=
        ((bsSliceSign c s : ℤ) : ℂ) •
          ((ContinuousLinearMap.proj (R := ℂ) s).comp
            (ContinuousLinearMap.snd ℂ (GenIdx c → ℂ) (StarIdx c → ℂ)))
      have hlin : f ∘ Φ = fun uv : E ↦ M_s uv := funext fun uv ↦ by
        change MvPolynomial.eval (genProd c uv.1 • (eCoord c ℂ + starIncl c ℂ uv.2))
          (bsInvariantGen c ℂ s : MvPolynomial (NilradicalIdx c) ℂ) = _
        rw [MvPolynomial.eval_smul_eq_of_mem_fixedPoints eval_derivedParabolic_smul
          (bsInvariantGen c ℂ s).2, eval_benloloSandersonPoly_slice]
        simp [M_s]; rfl
      have huniq : (fderiv ℂ f (Φ a)).comp L = M_s :=
        hcomp.unique (hlin ▸ M_s.hasFDerivAt)
      have hval := congrArg (fun T : E →L[ℂ] ℂ ↦ T (du, -v)) huniq
      simp only [ContinuousLinearMap.comp_apply, hL0, map_zero, M_s,
        FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] at hval
      change (0 : ℂ) = ((bsSliceSign c s : ℤ) : ℂ) * (-v s) at hval
      rw [mul_neg, eq_comm, neg_eq_zero] at hval
      have hne : ((bsSliceSign c s : ℤ) : ℂ) ≠ 0 := by
        have hu := (Units.map (Int.castRingHom ℂ).toMonoidHom (bsSliceSign c s)).ne_zero
        exact hu
      exact (mul_eq_zero.mp hval).resolve_left hne
    rw [← hv, hv0, map_zero]
  have htop : LinearMap.range (adMap c (zOne c)) ⊔ vSubspace c ℂ = ⊤ := by
    obtain ⟨G, hGbt, hconj⟩ := exists_blockTriangular_conj_stdRichardson_eq_zOne c
    have hZstd_le : ∀ i j, c.index j ≤ c.index i → stdRichardson c ℂ i j = 0 :=
      fun _ _ h ↦ stdRichardson_apply_of_le c ℂ h
    have h1 := adMap_finrank_add_annihilator c (stdRichardson c ℂ) hZstd_le
    have h2 := finrank_annihilatorSubspace_stdRichardson_le c
    have h3 := finrank_adRange_conj_eq c hGbt hZstd_le hconj
    have h4 : Module.finrank ℂ (vSubspace c ℂ) = Fintype.card (StarIdx c) := by
      rw [vSubspace_def, LinearMap.finrank_range_of_inj (starIncl_injective c ℂ), Module.finrank_pi]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (adMap c (zOne c)))
      (vSubspace c ℂ)
    rw [hdisj, finrank_bot, add_zero] at hsup
    have hle := Submodule.finrank_le (LinearMap.range (adMap c (zOne c)) ⊔ vSubspace c ℂ)
    rw [Module.finrank_pi] at hle
    exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi]; omega)
  have hLsurj : Function.Surjective L := fun y ↦ by
    have hy : y ∈ LinearMap.range (adMap c (zOne c)) ⊔ vSubspace c ℂ := htop ▸ Submodule.mem_top
    obtain ⟨_, ⟨X, rfl⟩, _, ⟨v, rfl⟩, hy_eq⟩ := Submodule.mem_sup.mp hy
    obtain ⟨du, hdu⟩ := genLie_span c X
    refine ⟨(du, v), ?_⟩
    change adMap c (zOne c) (∑ k : GenIdx c, du k • genLie c k) + starIncl c ℂ v = y
    have hsumX : (∑ k : GenIdx c, du k • genLie c k) = X := by
      apply Subtype.ext; apply Subtype.ext
      have : (∑ k : GenIdx c, du k • genLie c k).1.1 =
          ∑ k : GenIdx c, du k • (genLie c k).1.1 := by
        ext i j; simp [Matrix.sum_apply]
      exact this.trans hdu
    rw [hsumX, hy_eq]
  exact ⟨Φ, L, a, hΦ, hLsurj, fun u ↦ ⟨genProd c u.1, u.2, rfl⟩⟩

end Submersion

/-! ### Section 4: Canonical Weierstrass Section, Polynomiality, Nilfibre, and Witness -/

section MainResults

variable {n : ℕ}

/-- The affine slice `e + V` reconstructed from $\mathscr{T}(\infty)$ is a Weierstrass section for
the adjoint action of the derived parabolic subgroup $P'$ on $\mathfrak{m}$ over $\mathbb{C}$
(§5.9). -/
theorem isWeierstrassSection_canonical (c : Composition n) :
    MvPolynomial.IsWeierstrassSection (derivedParabolicSubgroup c ℂ)
      (eCoord c ℂ) (starIncl c ℂ) := by
  obtain ⟨Φ, L, a, hΦ, hL, horb⟩ := exists_canonical_submersion c
  exact MvPolynomial.isWeierstrassSection_of_gen_and_submersion
    (gen := bsInvariantGen c ℂ)
    (ε := fun s ↦ Units.map (Int.castRingHom ℂ).toMonoidHom (bsSliceSign c s))
    (Φ := Φ) (L := L) (a := a) (s := Set.univ)
    eval_derivedParabolic_smul (invariantRestrictionHom_bsInvariantGen c ℂ)
    Filter.univ_mem hΦ hL (fun u _ ↦ horb u)

/-- The invariant ring $\mathbb{C}[\mathfrak{m}]^{P'}$ is a polynomial algebra freely generated by
the Benlolo--Sanderson invariants `bsInvariantGen c ℂ` (§3.1, §5.9). -/
theorem bijective_aeval_bsInvariantGen (c : Composition n) :
    Function.Bijective (MvPolynomial.aeval (R := ℂ) (bsInvariantGen c ℂ)) := by
  obtain ⟨Φ, L, a, hΦ, hL, horb⟩ := exists_canonical_submersion c
  exact MvPolynomial.bijective_aeval_of_gen_and_submersion
    (gen := bsInvariantGen c ℂ)
    (ε := fun s ↦ Units.map (Int.castRingHom ℂ).toMonoidHom (bsSliceSign c s))
    (Φ := Φ) (L := L) (a := a) (s := Set.univ)
    eval_derivedParabolic_smul (invariantRestrictionHom_bsInvariantGen c ℂ)
    Filter.univ_mem hΦ hL (fun u _ ↦ horb u)

/-- The canonical basepoint $e \in \mathfrak{m}$ lies in the invariant nilfibre of the derived
parabolic adjoint action (§5.9). -/
theorem eCoord_mem_invariantNilfibre (c : Composition n) :
    eCoord c ℂ ∈ MvPolynomial.invariantNilfibre (derivedParabolicSubgroup c ℂ) := by
  rw [MvPolynomial.mem_invariantNilfibre_iff]
  intro f hf hf0
  obtain ⟨q, hq⟩ := (bijective_aeval_bsInvariantGen c).2 ⟨f, hf⟩
  have hfq : (MvPolynomial.aeval (R := ℂ) (fun s ↦
      (bsInvariantGen c ℂ s : MvPolynomial (NilradicalIdx c) ℂ))) q = f := by
    have hval := congrArg Subtype.val hq
    have hcomp : ((FixedPoints.subalgebra ℂ (MvPolynomial (NilradicalIdx c) ℂ)
        (derivedParabolicSubgroup c ℂ)).val.comp (MvPolynomial.aeval (bsInvariantGen c ℂ))) =
        MvPolynomial.aeval (fun s ↦ (bsInvariantGen c ℂ s : MvPolynomial (NilradicalIdx c) ℂ)) := by
      refine MvPolynomial.algHom_ext fun s ↦ by simp
    exact (DFunLike.congr_fun hcomp q).symm.trans hval
  have heval_comp : ∀ (x : NilradicalIdx c → ℂ),
      MvPolynomial.eval x f =
        MvPolynomial.eval (fun s ↦ MvPolynomial.eval x
          (bsInvariantGen c ℂ s : MvPolynomial (NilradicalIdx c) ℂ)) q := fun x ↦ by
    rw [← hfq]
    have hcomp : (MvPolynomial.aeval x).comp
        (MvPolynomial.aeval (R := ℂ) (fun s ↦
          (bsInvariantGen c ℂ s : MvPolynomial (NilradicalIdx c) ℂ))) =
        MvPolynomial.aeval (fun s ↦ MvPolynomial.eval x
          (bsInvariantGen c ℂ s : MvPolynomial (NilradicalIdx c) ℂ)) :=
      MvPolynomial.algHom_ext fun s ↦ by simp
    simpa [MvPolynomial.aeval_eq_eval] using DFunLike.congr_fun hcomp q
  have hzero_gen : (fun s ↦ MvPolynomial.eval (0 : NilradicalIdx c → ℂ)
      (bsInvariantGen c ℂ s : MvPolynomial (NilradicalIdx c) ℂ)) = 0 := funext fun s ↦ by
    rw [MvPolynomial.eval_zero]; exact constantCoeff_benloloSandersonPoly c ℂ _ _
  have he_gen : (fun s ↦ MvPolynomial.eval (eCoord c ℂ)
      (bsInvariantGen c ℂ s : MvPolynomial (NilradicalIdx c) ℂ)) = 0 := funext fun s ↦ by
    have h := eval_benloloSandersonPoly_slice c ℂ s 0
    simpa using h
  rw [heval_comp (eCoord c ℂ), he_gen, ← hzero_gen, ← heval_comp 0, MvPolynomial.eval_zero, hf0]

/-- A slice element $e + v$ ($v \in V$) lies in the invariant nilfibre if and only if $v = 0$
(§5.9). -/
theorem add_mem_invariantNilfibre_canonical_iff (c : Composition n) (v : StarIdx c → ℂ) :
    eCoord c ℂ + starIncl c ℂ v ∈
      MvPolynomial.invariantNilfibre (derivedParabolicSubgroup c ℂ) ↔ v = 0 :=
  (isWeierstrassSection_canonical c).add_mem_invariantNilfibre_iff
    (eCoord_mem_invariantNilfibre c) v

/-- The $P'$-saturation of the canonical Weierstrass section $e + V$ intersects the invariant
nilfibre in the single orbit $P' \cdot e$ (§5.9). -/
theorem orbit_inter_invariantNilfibre_canonical (c : Composition n) :
    {y : NilradicalIdx c → ℂ |
      ∃ g : derivedParabolicSubgroup c ℂ, ∃ v : StarIdx c → ℂ,
        y = g • (eCoord c ℂ + starIncl c ℂ v)} ∩
      MvPolynomial.invariantNilfibre (derivedParabolicSubgroup c ℂ) =
      MulAction.orbit (derivedParabolicSubgroup c ℂ) (eCoord c ℂ) :=
  (isWeierstrassSection_canonical c).orbit_inter_invariantNilfibre
    eval_derivedParabolic_smul (eCoord_mem_invariantNilfibre c)

/-- Concrete non-vacuity witness on `comp121 = (1, 2, 1)`: the canonical Weierstrass isomorphism
sends every Benlolo--Sanderson generator `bsInvariantGen comp121 ℂ s` to `-X s`, the basepoint `e`
lies in the invariant nilfibre, and the translated point `e + ι(1)` does not. -/
theorem comp121_weierstrass_witness :
    let hW := isWeierstrassSection_canonical comp121
    (∀ s : StarIdx comp121,
      hW.algEquiv (bsInvariantGen comp121 ℂ s) = -(MvPolynomial.X s)) ∧
    eCoord comp121 ℂ ∈
      MvPolynomial.invariantNilfibre (derivedParabolicSubgroup comp121 ℂ) ∧
    eCoord comp121 ℂ + starIncl comp121 ℂ (fun _ ↦ 1) ∉
      MvPolynomial.invariantNilfibre (derivedParabolicSubgroup comp121 ℂ) := by
  intro hW
  have hpq : IsNeighbouringBlock comp121 ⟨0, by decide⟩ ⟨2, by decide⟩ :=
    (isNeighbouringBlock_def comp121 ⟨0, by decide⟩ ⟨2, by decide⟩).mpr
      ⟨by decide, by decide, fun r hr1 hr2 hreq ↦ by
        have h1 : 0 < r.val := hr1; have h2 : r.val < 2 := hr2
        have hr : r = ⟨1, by decide⟩ := Fin.ext (by change r.val = 1; omega)
        subst hr; revert hreq; decide⟩
  let s₀ : StarIdx comp121 := neighbourStarIdx comp121 hpq
  refine ⟨fun s ↦ ?_, eCoord_mem_invariantNilfibre comp121, ?_⟩
  · have hs_eq : s = s₀ := Subtype.ext <| by
      rcases s with ⟨⟨jv, hj⟩, ⟨iv, hi⟩, hij, hblk⟩
      have hji : iv < jv := hij
      have hlen : comp121.length = 3 := by decide
      have hblkv : ∀ (k : ℕ) (hk : k < comp121.length),
          comp121.blocksFun ⟨k, hk⟩ = if k = 1 then 2 else 1 := by
        intro k hk; have hk3 : k < 3 := hlen ▸ hk
        interval_cases k
        · change comp121.blocksFun ⟨0, by decide⟩ = 1; decide
        · change comp121.blocksFun ⟨1, by decide⟩ = 2; decide
        · change comp121.blocksFun ⟨2, by decide⟩ = 1; decide
      have hblk' : comp121.blocksFun ⟨jv, hj⟩ = comp121.blocksFun ⟨iv, hi⟩ := hblk.symm
      rw [hblkv jv hj, hblkv iv hi] at hblk'
      change (⟨jv, hj⟩ : Fin comp121.length) = (neighbourStarIdx comp121 hpq).1
      rw [neighbourStarIdx_val]; apply Fin.ext; dsimp only
      have hi3 : iv < 3 := hlen ▸ hi
      have hj3 : jv < 3 := hlen ▸ hj
      interval_cases iv <;> interval_cases jv <;> first | rfl | omega | simp at hblk'
    subst hs_eq
    have hex := (example121_compositeLines_and_bsRestriction ℂ).2.2.2
    simpa [hW, s₀] using hex
  · rw [add_mem_invariantNilfibre_canonical_iff]
    intro h0
    have h1 := congrFun h0 s₀
    simp at h1

end MainResults

end Papers.arxiv_2211_06851
