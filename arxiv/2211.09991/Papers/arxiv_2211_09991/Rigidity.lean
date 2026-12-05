module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizheng Li, Dingguo Wang, "Cohomology and
   Deformation theory of Modified Rota-Baxter Leibniz algebras", arXiv:2211.09991v1,
   https://arxiv.org/abs/2211.09991v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09991.Obstructions

/-!
# Cohomological Rigidity of Modified Rota–Baxter Leibniz Algebras

This module formalizes Section 4.3 (Theorem 4.7) of Li and Wang (`arXiv:2211.09991`), proving that
a modified Rota–Baxter Leibniz algebra `(L, [·, ·], K)` with `H^2_MLeib(L, L) = 0`
(`Subsingleton (HMLeib2 hK (ModifiedRotaBaxterRep.regular R L hK))`) is rigid: every `1`-parameter
formal deformation is equivalent to the trivial deformation.

## Main declarations

- `isRigid_of_subsingleton_HMLeib2`: Theorem 4.7 showing that `H^2_MLeib(L, L) = 0` implies
  `IsRigid hK`.
-/

@[expose] public section

namespace Papers.arxiv_2211_09991

universe u v

section Rigidity

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable {wt : R} {K : L →ₗ[R] L} {hK : IsModifiedRotaBaxterOp wt K}

/-! ### Theorem 4.7: Cohomological rigidity -/

/-- Partial formal isomorphism from `trivialDeformation hK` to `D` constructed up to order `n`. -/
private structure PartialTrivialIso (D : FormalDeformation hK) (n : ℕ) where
  seq : ℕ → L →ₗ[R] L
  seq_zero : seq 0 = LinearMap.id
  seq_gt : ∀ m > n, seq m = 0
  hb : ∀ m ≤ n, ∀ x y : L, seq m ⁅x, y⁆ = obstructionBracket D seq m x y
  ho : ∀ m ≤ n, ∀ x : L, seq m (K x) = obstructionOp D seq m x

private theorem exists_extend_partialTrivialIso
    (hsub : Subsingleton (HMLeib2 hK (ModifiedRotaBaxterRep.regular R L hK)))
    (D : FormalDeformation hK) (n : ℕ) (P : PartialTrivialIso D n) :
    ∃ φ : L →ₗ[R] L,
      (∀ x y : L, extendAt P.seq (n + 1) φ (n + 1) ⁅x, y⁆ =
        obstructionBracket D (extendAt P.seq (n + 1) φ) (n + 1) x y) ∧
      (∀ x : L, extendAt P.seq (n + 1) φ (n + 1) (K x) =
        obstructionOp D (extendAt P.seq (n + 1) φ) (n + 1) x) := by
  let rep := ModifiedRotaBaxterRep.regular R L hK
  have hc : obstructionCochain D P.seq (n + 1) ∈ MLeibCocycle hK rep 2 :=
    obstructionCochain_mem_mLeibCocycle D P.seq_zero (by omega) (P.seq_gt (n + 1) (by omega))
      (fun m hm x y ↦ P.hb m (by omega) x y)
      (fun m hm x ↦ P.ho m (by omega) x)
  have hcl : mkMLeibCohomology hK rep 1 ⟨obstructionCochain D P.seq (n + 1), hc⟩ =
      mkMLeibCohomology hK rep 1 0 :=
    Subsingleton.elim _ _
  rw [mkMLeibCohomology_eq_iff, Submodule.coe_zero, sub_zero] at hcl
  obtain ⟨⟨γ₁, γ₀⟩, hz⟩ := hcl
  rw [mLeibCoboundary_succ_apply] at hz
  obtain ⟨hγ₁, hγ₀⟩ := Prod.mk_inj.mp hz
  let γ : LeibnizCochain R L L 1 := γ₁ + leibnizCoboundary rep.toLeibnizBimodule 0 γ₀
  have hγ_b : leibnizCoboundary rep.toLeibnizBimodule 1 γ =
      (cochain2Equiv R L L).symm (obstructionBracket D P.seq (n + 1)) := by
    dsimp only [γ]
    rw [map_add, leibnizCoboundary_leibnizCoboundary, add_zero]
    exact hγ₁
  have hγ_o : -phiMap hK rep 1 γ =
      (cochain1Equiv R L L).symm (obstructionOp D P.seq (n + 1)) := by
    dsimp only [γ]
    rw [map_add, neg_add, ← opCoboundary_phiMap, phiMap_zero, ← hγ₀]
    abel
  let φ : L →ₗ[R] L := -(cochain1Equiv R L L γ)
  refine ⟨φ, ?_, ?_⟩
  · intro x y
    rw [extendAt_self, obstructionBracket_extendAt D P.seq_zero (by omega)
      (P.seq_gt (n + 1) (by omega))]
    have hb_xy := congrArg (fun f ↦ cochain2Equiv R L L f x y) hγ_b
    rw [cochain2Equiv_leibnizCoboundary_one, LinearEquiv.apply_symm_apply,
      LeibnizBimodule.d1_apply] at hb_xy
    simp only [rep, ModifiedRotaBaxterRep.regular_lact_apply,
      ModifiedRotaBaxterRep.regular_ract_apply] at hb_xy
    have hφ_xy : ⁅x, φ y⁆ + ⁅φ x, y⁆ - φ ⁅x, y⁆ = -obstructionBracket D P.seq (n + 1) x y := by
      dsimp only [φ]
      rw [LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply,
        ← @LeftLeibnizAlgebra.bracketBil_apply R L _ _ _, map_neg,
        @LeftLeibnizAlgebra.bracketBil_apply R L _ _ _]
      conv_lhs =>
        arg 1; arg 2
        rw [← @LeftLeibnizAlgebra.bracketBil_apply R L _ _ _, map_neg, LinearMap.neg_apply,
          @LeftLeibnizAlgebra.bracketBil_apply R L _ _ _]
      rw [← hb_xy]
      abel
    calc
      φ ⁅x, y⁆ = (obstructionBracket D P.seq (n + 1) x y + ⁅φ x, y⁆ + ⁅x, φ y⁆) -
          (⁅x, φ y⁆ + ⁅φ x, y⁆ - φ ⁅x, y⁆ + obstructionBracket D P.seq (n + 1) x y) := by abel
      _ = (obstructionBracket D P.seq (n + 1) x y + ⁅φ x, y⁆ + ⁅x, φ y⁆) -
            (-obstructionBracket D P.seq (n + 1) x y + obstructionBracket D P.seq (n + 1) x y) := by
          rw [hφ_xy]
      _ = obstructionBracket D P.seq (n + 1) x y + ⁅φ x, y⁆ + ⁅x, φ y⁆ := by
          rw [neg_add_cancel, sub_zero]
  · intro x
    rw [extendAt_self, obstructionOp_extendAt D (by omega) (P.seq_gt (n + 1) (by omega))]
    have ho_x := congrArg (fun f ↦ cochain1Equiv R L L f x) hγ_o
    have hx_vec : (fun _ : Fin 1 ↦ x) = ![x] := by ext i; fin_cases i; rfl
    have hKx_vec : (fun _ : Fin 1 ↦ K x) = ![K x] := by ext i; fin_cases i; rfl
    rw [cochain1Equiv_apply, neg_apply, hx_vec, phiMap_one_apply,
      LinearEquiv.apply_symm_apply] at ho_x
    simp only [rep, ModifiedRotaBaxterRep.regular_opV] at ho_x
    have hφ_x : φ (K x) - K (φ x) = obstructionOp D P.seq (n + 1) x := by
      dsimp only [φ]
      rw [LinearMap.neg_apply, LinearMap.neg_apply, cochain1Equiv_apply, cochain1Equiv_apply,
        hx_vec, hKx_vec, map_neg, ← ho_x]
      abel
    calc
      φ (K x) = (obstructionOp D P.seq (n + 1) x + K (φ x)) -
          (obstructionOp D P.seq (n + 1) x - (φ (K x) - K (φ x))) := by abel
      _ = obstructionOp D P.seq (n + 1) x + K (φ x) := by
          rw [hφ_x, sub_self, sub_zero]

private noncomputable def buildPartialTrivialIso
    (hsub : Subsingleton (HMLeib2 hK (ModifiedRotaBaxterRep.regular R L hK)))
    (D : FormalDeformation hK) : (n : ℕ) → PartialTrivialIso D n
  | 0 =>
    { seq := fun m ↦ if m = 0 then LinearMap.id else 0
      seq_zero := by simp
      seq_gt := fun m hm ↦ by
        have hm0 : m ≠ 0 := by omega
        simp [hm0]
      hb := fun m hm x y ↦ by
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
        subst hm0
        simp [obstructionBracket_apply, D.μ_zero]
      ho := fun m hm x ↦ by
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
        subst hm0
        simp [obstructionOp_apply, D.K_zero] }
  | n + 1 =>
    let P := buildPartialTrivialIso hsub D n
    let hex := exists_extend_partialTrivialIso hsub D n P
    let φ := Classical.choose hex
    let hφ := Classical.choose_spec hex
    { seq := extendAt P.seq (n + 1) φ
      seq_zero := by
        rw [extendAt_of_ne P.seq (by omega), P.seq_zero]
      seq_gt := fun m hm ↦ by
        rw [extendAt_of_ne P.seq (by omega), P.seq_gt m (by omega)]
      hb := fun m hm x y ↦ by
        by_cases hmeq : m = n + 1
        · subst hmeq; exact hφ.1 x y
        · have hle : m ≤ n := by omega
          rw [extendAt_of_ne P.seq hmeq, P.hb m hle x y]
          exact obstructionBracket_congr D
            (fun k hk ↦ (extendAt_of_ne P.seq (by omega) φ).symm) x y
      ho := fun m hm x ↦ by
        by_cases hmeq : m = n + 1
        · subst hmeq; exact hφ.2 x
        · have hle : m ≤ n := by omega
          rw [extendAt_of_ne P.seq hmeq, P.ho m hle x]
          exact obstructionOp_congr D
            (fun k hk ↦ (extendAt_of_ne P.seq (by omega) φ).symm) x }

private theorem buildPartialTrivialIso_agree
    (hsub : Subsingleton (HMLeib2 hK (ModifiedRotaBaxterRep.regular R L hK)))
    (D : FormalDeformation hK) :
    ∀ {m n : ℕ}, m ≤ n →
      (buildPartialTrivialIso hsub D n).seq m = (buildPartialTrivialIso hsub D m).seq m
  | m, 0, hmn => by
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm0; rfl
  | m, n + 1, hmn => by
    by_cases hmeq : m = n + 1
    · subst hmeq; rfl
    · have hle : m ≤ n := by omega
      change extendAt (buildPartialTrivialIso hsub D n).seq (n + 1) _ m = _
      rw [extendAt_of_ne _ hmeq]
      exact buildPartialTrivialIso_agree hsub D hle

/-- Theorem 4.7: If `H^2_MLeib(L, L) = 0`
(`Subsingleton (HMLeib2 hK (ModifiedRotaBaxterRep.regular R L hK))`), then `(L, [·, ·], K)` is
rigid. -/
theorem isRigid_of_subsingleton_HMLeib2
    (hsub : Subsingleton (HMLeib2 hK (ModifiedRotaBaxterRep.regular R L hK))) :
    IsRigid hK := by
  intro D
  let ψ : ℕ → L →ₗ[R] L := fun n ↦ (buildPartialTrivialIso hsub D n).seq n
  refine ⟨{
    ψ := ψ
    ψ_zero := (buildPartialTrivialIso hsub D 0).seq_zero
    hom_bracket := fun n x y ↦ by
      rw [Finset.sum_eq_single (n, 0)]
      · simp only [trivialDeformation_μ, ↓reduceIte, LeftLeibnizAlgebra.bracketBil_apply]
        have hbn := (buildPartialTrivialIso hsub D n).hb n (le_refl n) x y
        dsimp only [ψ]
        rw [hbn]
        exact obstructionBracket_congr D
          (fun m hm ↦ buildPartialTrivialIso_agree hsub D hm) x y
      · intro ij hij hne
        rw [Finset.mem_antidiagonal] at hij
        have hij2 : ij.2 ≠ 0 := by
          intro h0; apply hne; ext <;> omega
        simp [trivialDeformation_μ, hij2]
      · intro hmem
        exact absurd (Finset.mem_antidiagonal.mpr (add_zero n)) hmem
    hom_op := fun n x ↦ by
      rw [Finset.sum_eq_single (n, 0)]
      · simp only [trivialDeformation_K_ser, ↓reduceIte]
        have hon := (buildPartialTrivialIso hsub D n).ho n (le_refl n) x
        dsimp only [ψ]
        rw [hon]
        exact obstructionOp_congr D
          (fun m hm ↦ buildPartialTrivialIso_agree hsub D hm) x
      · intro ij hij hne
        rw [Finset.mem_antidiagonal] at hij
        have hij2 : ij.2 ≠ 0 := by
          intro h0; apply hne; ext <;> omega
        simp [trivialDeformation_K_ser, hij2]
      · intro hmem
        exact absurd (Finset.mem_antidiagonal.mpr (add_zero n)) hmem
  }⟩

end Rigidity

end Papers.arxiv_2211_09991
