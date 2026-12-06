module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minjia Shi, Yaya Li, Wei Cheng, Dean
   Crnković, Denis Krotov, Patrick Solé, "Self-dual Hadamard bent sequences", arXiv:2203.16439,
   https://arxiv.org/abs/2203.16439, DOI: https://doi.org/10.1007/s11424-023-2276-8. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HadamardMatrix.BentSequence

/-!
# Section 2 Definitions, Order Conditions, and Hadamard Code Covering Radius

This module formalizes the background definitions and results of Section 2 of Shi et al.,
"Self-dual Hadamard bent sequences" (`arXiv:2203.16439v1`), on top of
`PaperLib.Combinatorics.HadamardMatrix.BentSequence`:

1. **Bent and self-dual bent sequence sets**: `bentSeqSet`, `selfDualBentSet`, and the scoped
   notation `S(H)`, together with duality (`dualSeq_isBentSeq`, `dualSeq_dualSeq`) and
   Boolean-function specializations (`sylvester_bent_iff_bool`, `sylvester_selfDualBent_iff_bool`)
   on `Matrix.sylvesterZMod2 h`.
2. **Order and regularity constraints**: `hadamard_order_four_dvd`, `bentSeq_order_isSquare`,
   `bentSeq_order_four_mul_sq`, and `regularHadamard_order_and_lineSum`.
3. **Section 2.4 Lemma 1 (column vs. row code erratum and repair)**:
   - Explicit disproof `lemmaOne_literal_colCode_disproof` (witnessed by
     `hadamardFourDiagFlip_colCode_witness` on `Matrix.hadamardFourDiagFlip`), showing that the
     column code of `H` governs bent sequences of `Hᵀ`, not `H`.
   - Exact covering-radius characterizations `lemmaOne_coveringRadius_colCode_iff` and
     `lemmaOne_coveringRadius_rowCode_iff`, showing `r(C) = (v - √v) / 2` holds iff a bent
     sequence exists for `Hᵀ` (resp. `H`).
   - Repaired equivalences `lemmaOne_colCode_repaired`, `lemmaOne_rowCode_repaired`, and their
     covering-radius variants.

## Verification

All declarations are proved using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2203_16439

open scoped Matrix

section SetsAndDuality

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The set of real Hadamard bent sequences attached to a matrix `H`. -/
def bentSeqSet (H : Matrix n n ℝ) : Set (n → ℝ) :=
  {X | H.IsBentSeq X}

/-- Definitional unfolding of `bentSeqSet`. -/
theorem bentSeqSet_def (H : Matrix n n ℝ) :
    bentSeqSet H = {X | H.IsBentSeq X} := by
  ext X
  rfl

/-- Membership characterization for `bentSeqSet`. -/
@[simp, grind =]
theorem mem_bentSeqSet {H : Matrix n n ℝ} {X : n → ℝ} :
    X ∈ bentSeqSet H ↔ H.IsBentSeq X := Iff.rfl

/-- The set of self-dual Hadamard bent sequences attached to a matrix `H`, denoted `S(H)` in
the paper. -/
def selfDualBentSet (H : Matrix n n ℝ) : Set (n → ℝ) :=
  {X | H.IsSelfDualBentSeq X}

/-- Definitional unfolding of `selfDualBentSet`. -/
theorem selfDualBentSet_def (H : Matrix n n ℝ) :
    selfDualBentSet H = {X | H.IsSelfDualBentSeq X} := by
  ext X
  rfl

/-- Membership characterization for `selfDualBentSet`. -/
@[simp, grind =]
theorem mem_selfDualBentSet {H : Matrix n n ℝ} {X : n → ℝ} :
    X ∈ selfDualBentSet H ↔ H.IsSelfDualBentSeq X := Iff.rfl

/-- Paper notation `S(H)` for `selfDualBentSet H`. -/
scoped notation "S(" H ")" => selfDualBentSet H

/-- If `X` is a bent sequence attached to `H`, then its normalized dual `Matrix.dualBentSeq H X`
is a bent sequence attached to `Hᵀ`. -/
theorem dualSeq_isBentSeq {H : Matrix n n ℝ} {X : n → ℝ} (hHX : H.IsBentSeq X) :
    Hᵀ.IsBentSeq (Matrix.dualBentSeq H X) :=
  Matrix.dualBentSeq_isBentSeq hHX

/-- Applying `Matrix.dualBentSeq Hᵀ` to `Matrix.dualBentSeq H X` recovers `X` for any real
Hadamard matrix `H` on a nonempty index type. -/
theorem dualSeq_dualSeq [Nonempty n] {H : Matrix n n ℝ} (hH : H.IsHadamard) (X : n → ℝ) :
    Matrix.dualBentSeq Hᵀ (Matrix.dualBentSeq H X) = X :=
  Matrix.dualBentSeq_dualBentSeq hH X

end SetsAndDuality

section SylvesterSpecialization

/-- A Boolean function on `Fin h → Bool` is bent if and only if its `±1` sign vector transported
to `Fin h → ZMod 2` is a bent sequence for `Matrix.sylvesterZMod2 h`. -/
theorem sylvester_bent_iff_bool (h : ℕ) (f : (Fin h → Bool) → Bool) :
    (Matrix.sylvesterZMod2 h).IsBentSeq
        (Matrix.boolToSignVec (f ∘ (BooleanFunction.boolVecEquivZMod2 h).symm)) ↔
      BooleanFunction.IsBentFunction f :=
  Matrix.isBentSeq_sylvesterZMod2_iff h f

/-- A Boolean function on `Fin h → Bool` yields a self-dual bent sequence for
`Matrix.sylvesterZMod2 h` if and only if its normalized Walsh–Hadamard transform equals its
`±1` sign function everywhere. -/
theorem sylvester_selfDualBent_iff_bool (h : ℕ) (f : (Fin h → Bool) → Bool) :
    (Matrix.sylvesterZMod2 h).IsSelfDualBentSeq
        (Matrix.boolToSignVec (f ∘ (BooleanFunction.boolVecEquivZMod2 h).symm)) ↔
      ∀ ω : Fin h → Bool,
        BooleanFunction.walshHadamardTransform f ω = CommunicationComplexity.boolSign (f ω) :=
  Matrix.isSelfDualBentSeq_sylvesterZMod2_iff h f

/-- Any bent Boolean function on `Fin h → Bool` has even arity. -/
theorem sylvester_bent_even {h : ℕ} {f : (Fin h → Bool) → Bool}
    (hf : BooleanFunction.IsBentFunction f) : Even h :=
  hf.even

end SylvesterSpecialization

section OrderAndRegularity

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Any real Hadamard matrix of order greater than `2` has order divisible by `4`. -/
theorem hadamard_order_four_dvd {H : Matrix n n ℝ} (hcard : 2 < Fintype.card n)
    (hH : H.IsHadamard) : 4 ∣ Fintype.card n := by
  classical
  obtain ⟨i₀, i₁, h01⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card n)
  have hnot : ¬ (Finset.univ : Finset n) ⊆ {i₀, i₁} := fun hsub ↦ by
    have hle : ({i₀, i₁} : Finset n).card ≤ 2 := (Finset.card_insert_le i₀ {i₁}).trans (by simp)
    have := (Finset.card_le_card hsub).trans hle
    simp only [Finset.card_univ] at this
    omega
  obtain ⟨i₂, -, hi₂⟩ := Finset.not_subset.mp hnot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi₂
  have hdot : ∀ {a b : n}, a ≠ b → ∑ j : n, H a j * H b j = 0 := fun {a b} hab ↦ by
    simpa [Matrix.mul_apply, hab] using congrFun (congrFun hH.mul_transpose a) b
  have hsq : ∀ j : n, H i₀ j * H i₀ j = 1 := fun j ↦ by
    rcases hH.apply_eq_one_or_neg_one_of_trivialStar i₀ j with h | h <;> rw [h] <;> norm_num
  have hf_expand : ∀ j : n,
      (1 + H i₀ j * H i₁ j) * (1 + H i₀ j * H i₂ j) =
        1 + H i₀ j * H i₁ j + H i₀ j * H i₂ j + H i₁ j * H i₂ j := fun j ↦ by
    rw [show (1 + H i₀ j * H i₁ j) * (1 + H i₀ j * H i₂ j) =
        1 + H i₀ j * H i₁ j + H i₀ j * H i₂ j + (H i₀ j * H i₀ j) * (H i₁ j * H i₂ j) by ring,
      hsq j, one_mul]
  have hsum_expand :
      ∑ j : n, (1 + H i₀ j * H i₁ j) * (1 + H i₀ j * H i₂ j) = (Fintype.card n : ℝ) := by
    simp_rw [hf_expand, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, hdot h01, hdot (Ne.symm hi₂.1), hdot (Ne.symm hi₂.2), add_zero]
  have hf_ite : ∀ j : n,
      (1 + H i₀ j * H i₁ j) * (1 + H i₀ j * H i₂ j) =
        if H i₀ j = H i₁ j ∧ H i₀ j = H i₂ j then (4 : ℝ) else 0 := fun j ↦ by
    rcases hH.apply_eq_one_or_neg_one_of_trivialStar i₀ j with h0 | h0 <;>
      rcases hH.apply_eq_one_or_neg_one_of_trivialStar i₁ j with h1 | h1 <;>
      rcases hH.apply_eq_one_or_neg_one_of_trivialStar i₂ j with h2 | h2 <;>
      simp [h0, h1, h2] <;> norm_num
  have hsum_ite :
      ∑ j : n, (1 + H i₀ j * H i₁ j) * (1 + H i₀ j * H i₂ j) =
        4 * ((Finset.univ.filter fun j : n ↦ H i₀ j = H i₁ j ∧ H i₀ j = H i₂ j).card : ℝ) := by
    simp_rw [hf_ite, Finset.sum_ite, Finset.sum_const, nsmul_zero, add_zero, nsmul_eq_mul]
    ring
  have hnat : 4 * (Finset.univ.filter fun j : n ↦ H i₀ j = H i₁ j ∧ H i₀ j = H i₂ j).card =
      Fintype.card n := by
    exact_mod_cast (hsum_ite.symm.trans hsum_expand)
  exact ⟨_, hnat.symm⟩

/-- If `H` admits a bent sequence, then its order `Fintype.card n` is a perfect square. -/
theorem bentSeq_order_isSquare {H : Matrix n n ℝ} {X : n → ℝ} (hHX : H.IsBentSeq X) :
    IsSquare (Fintype.card n) :=
  hHX.isSquare_card

/-- If `H` of order greater than `2` admits a bent sequence, then `Fintype.card n = 4 * u ^ 2`
for some positive natural number `u`. -/
theorem bentSeq_order_four_mul_sq {H : Matrix n n ℝ} {X : n → ℝ}
    (hcard : 2 < Fintype.card n) (hHX : H.IsBentSeq X) :
    ∃ u : ℕ, 0 < u ∧ Fintype.card n = 4 * u ^ 2 :=
  hHX.exists_four_mul_sq hcard

/-- A regular real Hadamard matrix of order greater than `2` and constant line sum `σ` has
order `4 * u ^ 2` for some `u > 0` with `σ = 2 * u` or `σ = -2 * u`. -/
theorem regularHadamard_order_and_lineSum {H : Matrix n n ℝ} {σ : ℝ}
    (hcard : 2 < Fintype.card n) (hH : H.IsRegularHadamard σ) :
    ∃ u : ℕ, 0 < u ∧ Fintype.card n = 4 * u ^ 2 ∧ (σ = 2 * (u : ℝ) ∨ σ = -2 * (u : ℝ)) :=
  hH.exists_sq_eq hcard

end OrderAndRegularity

section LemmaOneAndCoveringRadius

/-- Concrete counterexample witnessing that the literal column-code equivalence of Lemma 1 fails
at order `4`: `Matrix.hadamardFourDiagFlip` is a real Hadamard matrix whose column code has
covering radius `(4 - 2) / 2 = 1`, and for which the all-ones vector
`boolToSignVec (fun _ ↦ false)` is bent for `hadamardFourDiagFlip`, fails bentness for
`hadamardFourDiagFlipᵀ`, and lies at distance `0 ≠ (4 - 2) / 2` from the column code. -/
theorem hadamardFourDiagFlip_colCode_witness :
    Matrix.hadamardFourDiagFlip.IsHadamard ∧
      Matrix.hadamardFourDiagFlip.IsBentSeq (Matrix.boolToSignVec (fun _ : Fin 4 ↦ false)) ∧
      ¬ Matrix.hadamardFourDiagFlipᵀ.IsBentSeq (Matrix.boolToSignVec (fun _ : Fin 4 ↦ false)) ∧
      TauCeti.coveringRadius (Matrix.hadamardColCode Matrix.hadamardFourDiagFlip) =
        (4 - 2) / 2 ∧
      TauCeti.hammingDistInf (fun _ : Fin 4 ↦ false)
        (Matrix.hadamardColCode Matrix.hadamardFourDiagFlip) = 0 ∧
      TauCeti.hammingDistInf (fun _ : Fin 4 ↦ false)
        (Matrix.hadamardColCode Matrix.hadamardFourDiagFlip) ≠ (4 - 2) / 2 := by
  have hvec : Matrix.boolToSignVec (fun _ : Fin 4 ↦ false) = fun _ : Fin 4 ↦ (1 : ℝ) := by
    ext i
    simp
  have hcov :
      TauCeti.coveringRadius (Matrix.hadamardColCode Matrix.hadamardFourDiagFlip) =
        (4 - 2) / 2 := by
    have hbentT : Matrix.hadamardFourDiagFlipᵀ.IsBentSeq
        (fun i : Fin 4 ↦ if i = 0 then -1 else 1) := by
      have hsq : Real.sqrt (Fintype.card (Fin 4) : ℝ) = 2 := by
        rw [Fintype.card_fin, Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [Matrix.isBentSeq_iff_mulVec, hsq]
      refine ⟨Matrix.isHadamard_hadamardFourDiagFlip.transpose,
        Discrepancy.isSignVector_iff.mpr fun i ↦ by fin_cases i <;> simp, fun i ↦ ?_⟩
      fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simpa using (Matrix.isHadamard_hadamardFourDiagFlip.coveringRadius_hadamardColCode_eq_iff
      (s := 2) (by decide) (by decide)).mpr ⟨_, hbentT⟩
  rw [hvec]
  refine ⟨Matrix.isHadamard_hadamardFourDiagFlip, Matrix.isBentSeq_hadamardFourDiagFlip_const_one,
    Matrix.not_isBentSeq_hadamardFourDiagFlip_transpose_const_one, hcov,
    Matrix.hammingDistInf_const_false_hadamardColCode_hadamardFourDiagFlip, ?_⟩
  rw [Matrix.hammingDistInf_const_false_hadamardColCode_hadamardFourDiagFlip]
  decide

/-- Explicit disproof of the literal column-code equivalence stated in Section 2.4 Lemma 1:
for an even-square Hadamard matrix `H` of order `4 * u ^ 2`, bentness of `boolToSignVec X`
for `H` is not equivalent to `TauCeti.hammingDistInf X (hadamardColCode H) = (4 * u^2 - 2 * u)/2`
(nor to `hammingDistInf X (hadamardColCode H) = coveringRadius (hadamardColCode H)`). -/
theorem lemmaOne_literal_colCode_disproof :
    ¬ (∀ (n : Type) [Fintype n] [DecidableEq n] (u : ℕ), 0 < u → Fintype.card n = 4 * u ^ 2 →
      ∀ (H : Matrix n n ℝ), H.IsHadamard → ∀ (X : n → Bool),
        H.IsBentSeq (Matrix.boolToSignVec X) ↔
          TauCeti.hammingDistInf X (Matrix.hadamardColCode H) = (4 * u ^ 2 - 2 * u) / 2) := by
  intro hfor
  obtain ⟨hH, hbent, _, _, _, hne⟩ := hadamardFourDiagFlip_colCode_witness
  have heq := (hfor (Fin 4) 1 (by decide) (by decide) Matrix.hadamardFourDiagFlip hH
    (fun _ : Fin 4 ↦ false)).mp hbent
  norm_num at heq
  exact hne heq

/-- Even when restricting to Hadamard matrices whose column code attains covering radius
`(4 * u ^ 2 - 2 * u) / 2`, bentness of `boolToSignVec X` for `H` is not equivalent to `X`
attaining `TauCeti.coveringRadius (Matrix.hadamardColCode H)`. -/
theorem lemmaOne_literal_colCode_coveringRadius_disproof :
    ¬ (∀ (n : Type) [Fintype n] [DecidableEq n] (u : ℕ), 0 < u → Fintype.card n = 4 * u ^ 2 →
      ∀ (H : Matrix n n ℝ), H.IsHadamard →
        TauCeti.coveringRadius (Matrix.hadamardColCode H) = (4 * u ^ 2 - 2 * u) / 2 →
        ∀ (X : n → Bool),
          H.IsBentSeq (Matrix.boolToSignVec X) ↔
            TauCeti.hammingDistInf X (Matrix.hadamardColCode H) =
              TauCeti.coveringRadius (Matrix.hadamardColCode H)) := by
  intro hfor
  obtain ⟨hH, hbent, _, hcov, hdist0, _⟩ := hadamardFourDiagFlip_colCode_witness
  have heq := (hfor (Fin 4) 1 (by decide) (by decide) Matrix.hadamardFourDiagFlip hH
    hcov (fun _ : Fin 4 ↦ false)).mp hbent
  rw [hdist0, hcov] at heq
  norm_num at heq

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Covering radius condition (column code)**: for a real Hadamard matrix `H` of even square
order `4 * u ^ 2` (`u > 0`), the covering radius of `Matrix.hadamardColCode H` equals
`(4 * u ^ 2 - 2 * u) / 2` if and only if `Hᵀ` admits a bent sequence. -/
theorem lemmaOne_coveringRadius_colCode_iff {H : Matrix n n ℝ} (hH : H.IsHadamard)
    {u : ℕ} (hu : 0 < u) (hcard : Fintype.card n = 4 * u ^ 2) :
    TauCeti.coveringRadius (Matrix.hadamardColCode H) = (4 * u ^ 2 - 2 * u) / 2 ↔
      ∃ X : n → ℝ, Hᵀ.IsBentSeq X := by
  have hs : Fintype.card n = (2 * u) ^ 2 := by rw [hcard]; ring
  have hiff := hH.coveringRadius_hadamardColCode_eq_iff (s := 2 * u) hs (by omega)
  simpa [hcard] using hiff

/-- **Covering radius condition (row code)**: for a real Hadamard matrix `H` of even square
order `4 * u ^ 2` (`u > 0`), the covering radius of `Matrix.hadamardRowCode H` equals
`(4 * u ^ 2 - 2 * u) / 2` if and only if `H` admits a bent sequence. -/
theorem lemmaOne_coveringRadius_rowCode_iff {H : Matrix n n ℝ} (hH : H.IsHadamard)
    {u : ℕ} (hu : 0 < u) (hcard : Fintype.card n = 4 * u ^ 2) :
    TauCeti.coveringRadius (Matrix.hadamardRowCode H) = (4 * u ^ 2 - 2 * u) / 2 ↔
      ∃ X : n → ℝ, H.IsBentSeq X := by
  have hs : Fintype.card n = (2 * u) ^ 2 := by rw [hcard]; ring
  have hiff := hH.coveringRadius_hadamardRowCode_eq_iff (s := 2 * u) hs (by omega)
  simpa [hcard] using hiff

/-- **Repaired Lemma 1 (column code)**: for a real Hadamard matrix `H` of even square order
`4 * u ^ 2` (`u > 0`), `Matrix.boolToSignVec X` is a bent sequence for `Hᵀ` if and only if
`TauCeti.hammingDistInf X (Matrix.hadamardColCode H) = (4 * u ^ 2 - 2 * u) / 2`. -/
theorem lemmaOne_colCode_repaired {H : Matrix n n ℝ} (hH : H.IsHadamard)
    {u : ℕ} (hu : 0 < u) (hcard : Fintype.card n = 4 * u ^ 2) (X : n → Bool) :
    Hᵀ.IsBentSeq (Matrix.boolToSignVec X) ↔
      TauCeti.hammingDistInf X (Matrix.hadamardColCode H) = (4 * u ^ 2 - 2 * u) / 2 := by
  have hs : Fintype.card n = (2 * u) ^ 2 := by rw [hcard]; ring
  have hiff :=
    hH.isBentSeq_transpose_iff_hammingDistInf_hadamardColCode_eq (s := 2 * u) hs (by omega) X
  simpa [hcard] using hiff

/-- **Repaired Lemma 1 (column code with covering radius)**: `Matrix.boolToSignVec X` is a bent
sequence for `Hᵀ` if and only if `X` attains the covering radius of `Matrix.hadamardColCode H`
and that covering radius equals `(4 * u ^ 2 - 2 * u) / 2`. -/
theorem lemmaOne_colCode_repaired_coveringRadius {H : Matrix n n ℝ} (hH : H.IsHadamard)
    {u : ℕ} (hu : 0 < u) (hcard : Fintype.card n = 4 * u ^ 2) (X : n → Bool) :
    Hᵀ.IsBentSeq (Matrix.boolToSignVec X) ↔
      TauCeti.hammingDistInf X (Matrix.hadamardColCode H) =
          TauCeti.coveringRadius (Matrix.hadamardColCode H) ∧
        TauCeti.coveringRadius (Matrix.hadamardColCode H) = (4 * u ^ 2 - 2 * u) / 2 := by
  constructor
  · intro hbent
    have hdist := (lemmaOne_colCode_repaired hH hu hcard X).mp hbent
    have hcov := (lemmaOne_coveringRadius_colCode_iff hH hu hcard).mpr ⟨_, hbent⟩
    exact ⟨hdist.trans hcov.symm, hcov⟩
  · rintro ⟨h1, h2⟩
    exact (lemmaOne_colCode_repaired hH hu hcard X).mpr (h1.trans h2)

/-- **Repaired Lemma 1 (row code)**: for a real Hadamard matrix `H` of even square order
`4 * u ^ 2` (`u > 0`), `Matrix.boolToSignVec X` is a bent sequence for `H` if and only if
`TauCeti.hammingDistInf X (Matrix.hadamardRowCode H) = (4 * u ^ 2 - 2 * u) / 2`. -/
theorem lemmaOne_rowCode_repaired {H : Matrix n n ℝ} (hH : H.IsHadamard)
    {u : ℕ} (hu : 0 < u) (hcard : Fintype.card n = 4 * u ^ 2) (X : n → Bool) :
    H.IsBentSeq (Matrix.boolToSignVec X) ↔
      TauCeti.hammingDistInf X (Matrix.hadamardRowCode H) = (4 * u ^ 2 - 2 * u) / 2 := by
  have hs : Fintype.card n = (2 * u) ^ 2 := by rw [hcard]; ring
  have hiff := hH.isBentSeq_iff_hammingDistInf_hadamardRowCode_eq (s := 2 * u) hs (by omega) X
  simpa [hcard] using hiff

/-- **Repaired Lemma 1 (row code with covering radius)**: `Matrix.boolToSignVec X` is a bent
sequence for `H` if and only if `X` attains the covering radius of `Matrix.hadamardRowCode H`
and that covering radius equals `(4 * u ^ 2 - 2 * u) / 2`. -/
theorem lemmaOne_rowCode_repaired_coveringRadius {H : Matrix n n ℝ} (hH : H.IsHadamard)
    {u : ℕ} (hu : 0 < u) (hcard : Fintype.card n = 4 * u ^ 2) (X : n → Bool) :
    H.IsBentSeq (Matrix.boolToSignVec X) ↔
      TauCeti.hammingDistInf X (Matrix.hadamardRowCode H) =
          TauCeti.coveringRadius (Matrix.hadamardRowCode H) ∧
        TauCeti.coveringRadius (Matrix.hadamardRowCode H) = (4 * u ^ 2 - 2 * u) / 2 := by
  constructor
  · intro hbent
    have hdist := (lemmaOne_rowCode_repaired hH hu hcard X).mp hbent
    have hcov := (lemmaOne_coveringRadius_rowCode_iff hH hu hcard).mpr ⟨_, hbent⟩
    exact ⟨hdist.trans hcov.symm, hcov⟩
  · rintro ⟨h1, h2⟩
    exact (lemmaOne_rowCode_repaired hH hu hcard X).mpr (h1.trans h2)

end LemmaOneAndCoveringRadius

end Papers.arxiv_2203_16439
