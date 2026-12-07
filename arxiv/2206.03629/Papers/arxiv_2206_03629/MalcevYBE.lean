module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Harrathi, S. Mabrouk, O. Ncib, S.
   Silvestrov, "Malcev Yang-Baxter equation, weighted $\mathcal{O}$-operators on Malcev algebras
   and post-Malcev algebras", arXiv:2206.03629v1, https://arxiv.org/abs/2206.03629. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03629.MalcevYBE.Basic
public import Mathlib.Data.List.TFAE

/-!
# Split Abelian Semidirect Products, Unified MYBE Theorem, and Split Octonion Witnesses

Formalization under standard Lean axioms of Sections 1 and 2 of Harrathi, Mabrouk, Ncib, and
Silvestrov (`arXiv:2206.03629v1`), re-exporting `Papers.arxiv_2206_03629.MalcevYBE.Basic` and
establishing:

1. **Split abelian semidirect Malcev algebra**:
   - `semidirectAbelianMalcevRing` and `semidirectAbelianMalcevAlgebra`: characteristic-free
     Malcev algebra structure on `MalcevSemidirect (abelianizeRep ρ) wt` for any `IsMalcevRep R ρ`.
   - `semidirectInl`, `semidirectInr`, `semidirectFst`, `semidirectSnd`, and bracket formulas.
2. **Unified $\mathcal{O}$-operator / MYBE correspondence**:
   - `homEquivMalcevTensorDual`, `oOperatorCurvature`, `oOperatorTensor`, `oOperatorRMatrix`.
   - `oOperatorRMatrix_injective`, `satisfiesMalcevYBE_oOperatorRMatrix_iff`, and
     `satisfiesMalcevYBE_oOperatorRMatrix_tfae`.
3. **Domain-authentic non-Lie split octonion witnesses**:
   - `exists_nontrivial_rotaBaxterPreMalcev_octonion`, `exists_nontrivial_malcevYBE_octonion`, and
     `exists_nontrivial_oOperatorRMatrix_octonion` on `AltMalcev (TauCeti.Octonion ℚ)`.

## Main declarations

- `Papers.arxiv_2206_03629.semidirectAbelianMalcevRing`,
  `Papers.arxiv_2206_03629.semidirectAbelianMalcevAlgebra`,
  `Papers.arxiv_2206_03629.semidirectInl`, `Papers.arxiv_2206_03629.semidirectInr`
- `Papers.arxiv_2206_03629.homEquivMalcevTensorDual`,
  `Papers.arxiv_2206_03629.oOperatorCurvature`,
  `Papers.arxiv_2206_03629.oOperatorRMatrix`,
  `Papers.arxiv_2206_03629.satisfiesMalcevYBE_oOperatorRMatrix_iff`,
  `Papers.arxiv_2206_03629.satisfiesMalcevYBE_oOperatorRMatrix_tfae`
- `Papers.arxiv_2206_03629.exists_nontrivial_rotaBaxterPreMalcev_octonion`,
  `Papers.arxiv_2206_03629.exists_nontrivial_malcevYBE_octonion`,
  `Papers.arxiv_2206_03629.exists_nontrivial_oOperatorRMatrix_octonion`

## Source correspondence

- `main.tex`:
  - Section 1, Theorem 1.1 (lines 284–288) — `exists_nontrivial_rotaBaxterPreMalcev_octonion`
  - Section 2, Theorem 2.2 and Corollary 2.2 —
    `semidirectAbelianMalcevRing`, `semidirectAbelianMalcevAlgebra`, `homEquivMalcevTensorDual`,
    `oOperatorTensor`, `oOperatorRMatrix`, `satisfiesMalcevYBE_oOperatorRMatrix_iff`,
    `satisfiesMalcevYBE_oOperatorRMatrix_tfae`, `exists_nontrivial_malcevYBE_octonion`,
    `exists_nontrivial_oOperatorRMatrix_octonion`
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2206_03629

/-! ### 4. Semidirect Product `A ⋉_{ρ*} V*` and Unified $\mathcal{O}$-Operator Theorem -/

section AbelianSemidirect

variable {R A V : Type*} [CommRing R] [MalcevRing A] [MalcevAlgebra R A]
  [AddCommGroup V] [Module R V]

private def semidirectCurvature (ρ : A →ₗ[R] Module.End R V) (x y : A) : Module.End R V :=
  ρ ⁅x, y⁆ - ρ x ∘ₗ ρ y + ρ y ∘ₗ ρ x

@[simp] private lemma semidirectCurvature_apply (ρ : A →ₗ[R] Module.End R V) (x y : A) (v : V) :
    semidirectCurvature ρ x y v = ρ ⁅x, y⁆ v - ρ x (ρ y v) + ρ y (ρ x v) := rfl

private lemma malcevJacobian_semidirect_snd (ρ : A →ₗ[R] Module.End R V) (wt : R)
    (p q r : MalcevSemidirect (abelianizeRep ρ) wt) :
    (malcevJacobian p q r).snd.toMod =
      semidirectCurvature ρ q.fst r.fst p.snd.toMod +
        semidirectCurvature ρ r.fst p.fst q.snd.toMod +
        semidirectCurvature ρ p.fst q.fst r.snd.toMod := by
  simp only [malcevJacobian_apply, MalcevSemidirect.add_snd, AbelianMalcev.toMod_add,
    MalcevSemidirect.lie_snd, MalcevSemidirect.lie_fst, abelianizeRep_apply,
    AbelianMalcev.lie_eq_zero, smul_zero, add_zero, AbelianMalcev.toMod_sub,
    AbelianMalcev.toMod_of, semidirectCurvature_apply, map_sub]
  abel

private lemma semidirect_abelian_jacobi_snd {ρ : A →ₗ[R] Module.End R V} (hρ : IsMalcevRep R ρ)
    (wt : R) (p q r : MalcevSemidirect (abelianizeRep ρ) wt) :
    (malcevJacobian p q ⁅p, r⁆).snd.toMod = (⁅malcevJacobian p q r, p⁆).snd.toMod := by
  let x := p.fst; let y := q.fst; let z := r.fst
  let a := p.snd.toMod; let b := q.snd.toMod; let c := r.snd.toMod
  rw [malcevJacobian_semidirect_snd]
  simp only [MalcevSemidirect.lie_fst, MalcevSemidirect.lie_snd, abelianizeRep_apply,
    AbelianMalcev.lie_eq_zero, smul_zero, add_zero, AbelianMalcev.toMod_sub,
    AbelianMalcev.toMod_of, malcevJacobian_semidirect_snd]
  change semidirectCurvature ρ y ⁅x, z⁆ a + semidirectCurvature ρ ⁅x, z⁆ x b +
      semidirectCurvature ρ x y (ρ x c - ρ z a) =
    ρ (malcevJacobian x y z) a -
      ρ x (semidirectCurvature ρ y z a + semidirectCurvature ρ z x b +
        semidirectCurvature ρ x y c)
  refine sub_eq_zero.mp ?_
  simp only [semidirectCurvature_apply, map_sub, map_add, malcevJacobian_apply]
  have h1 := hρ.apply_eq x y z a
  have h2 := hρ.apply_eq y z x a
  have h3 := hρ.apply_eq z x y a
  have h4 := hρ.apply_eq x z y a
  have hb := hρ.apply_eq x z x b
  have hc := hρ.apply_eq x x y c
  have h4' : ρ ⁅⁅z, x⁆, y⁆ a + ρ ⁅⁅x, z⁆, y⁆ a = 0 := by
    rw [MalcevRing.lie_skew x z, MalcevRing.neg_lie, map_neg, LinearMap.neg_apply, add_neg_cancel]
  have hc' : ρ ⁅⁅x, x⁆, y⁆ c = 0 := by
    rw [MalcevRing.lie_self, MalcevRing.zero_lie, map_zero, LinearMap.zero_apply]
  have hzx : ρ ⁅x, z⁆ = -ρ ⁅z, x⁆ := by rw [MalcevRing.lie_skew x z, map_neg]
  have hyx : ρ ⁅y, x⁆ = -ρ ⁅x, y⁆ := by rw [MalcevRing.lie_skew y x, map_neg]
  have hzy : ρ ⁅z, y⁆ = -ρ ⁅y, z⁆ := by rw [MalcevRing.lie_skew z y, map_neg]
  have hyxz : ρ ⁅y, ⁅x, z⁆⁆ = ρ ⁅⁅z, x⁆, y⁆ := by
    rw [MalcevRing.lie_skew y ⁅x, z⁆, MalcevRing.lie_skew x z, MalcevRing.neg_lie, neg_neg]
  rw [MalcevRing.lie_self, map_zero, LinearMap.zero_apply] at hb
  rw [hyx, hzy, LinearMap.neg_apply, LinearMap.neg_apply] at h4
  rw [hyx, LinearMap.neg_apply] at hc
  rw [hc'] at hc
  have hzx_apply : ∀ u : V, ρ ⁅x, z⁆ u = -ρ ⁅z, x⁆ u := fun u ↦ by rw [hzx, LinearMap.neg_apply]
  have hc_term :
      (ρ ⁅x, y⁆ (ρ x c) - ρ x (ρ y (ρ x c)) + ρ y (ρ x (ρ x c))) +
        ρ x (ρ ⁅x, y⁆ c - ρ x (ρ y c) + ρ y (ρ x c)) = 0 := by
    simp only [map_add, map_sub, map_neg] at hc ⊢
    have hc0 :
        ρ x (ρ x (ρ y c)) - ρ y (ρ x (ρ x c)) + -ρ x (ρ ⁅x, y⁆ c) - ρ ⁅x, y⁆ (ρ x c) = 0 :=
      hc.symm
    rw [← add_zero (_ + _)]
    nth_rw 1 [← hc0]
    abel
  have hb_term :
      (ρ ⁅⁅x, z⁆, x⁆ b - ρ ⁅x, z⁆ (ρ x b) + ρ x (ρ ⁅x, z⁆ b)) +
        ρ x (ρ ⁅z, x⁆ b - ρ z (ρ x b) + ρ x (ρ z b)) = 0 := by
    simp only [map_zero, add_zero, map_add, map_sub, map_neg, hzx_apply] at hb ⊢
    rw [hb]
    abel
  have ha_term :
      (ρ ⁅⁅z, x⁆, y⁆ a - ρ y (ρ ⁅x, z⁆ a) + ρ ⁅x, z⁆ (ρ y a)) +
        (ρ ⁅x, y⁆ (-ρ z a) - ρ x (ρ y (-ρ z a)) + ρ y (ρ x (-ρ z a))) -
        (ρ ⁅⁅x, y⁆, z⁆ a + ρ ⁅⁅y, z⁆, x⁆ a + ρ ⁅⁅z, x⁆, y⁆ a) +
        ρ x (ρ ⁅y, z⁆ a - ρ y (ρ z a) + ρ z (ρ y a)) = 0 := by
    have hsum34 : ρ ⁅⁅z, x⁆, y⁆ a + ρ ⁅⁅x, z⁆, y⁆ a =
        (ρ z (ρ x (ρ y a)) - ρ y (ρ z (ρ x a)) + ρ x (ρ ⁅y, z⁆ a) - ρ ⁅x, y⁆ (ρ z a)) +
          (ρ x (ρ z (ρ y a)) - ρ y (ρ x (ρ z a)) - ρ z (ρ ⁅x, y⁆ a) + ρ ⁅y, z⁆ (ρ x a)) := by
      rw [h3, h4]
      simp only [map_neg]
      abel
    rw [h4'] at hsum34
    have hfull :
        (ρ ⁅⁅z, x⁆, y⁆ a - ρ y (ρ ⁅x, z⁆ a) + ρ ⁅x, z⁆ (ρ y a)) +
            (ρ ⁅x, y⁆ (-ρ z a) - ρ x (ρ y (-ρ z a)) + ρ y (ρ x (-ρ z a))) -
            (ρ ⁅⁅x, y⁆, z⁆ a + ρ ⁅⁅y, z⁆, x⁆ a + ρ ⁅⁅z, x⁆, y⁆ a) +
            ρ x (ρ ⁅y, z⁆ a - ρ y (ρ z a) + ρ z (ρ y a)) =
          (ρ z (ρ x (ρ y a)) - ρ y (ρ z (ρ x a)) + ρ x (ρ ⁅y, z⁆ a) - ρ ⁅x, y⁆ (ρ z a)) +
            (ρ x (ρ z (ρ y a)) - ρ y (ρ x (ρ z a)) - ρ z (ρ ⁅x, y⁆ a) + ρ ⁅y, z⁆ (ρ x a)) := by
      simp only [map_neg, map_add, map_sub, h1, h2, hzx_apply]
      abel
    rw [hfull, ← hsum34]
  have hsum :
      ((ρ ⁅⁅z, x⁆, y⁆ a - ρ y (ρ ⁅x, z⁆ a) + ρ ⁅x, z⁆ (ρ y a)) +
          (ρ ⁅x, y⁆ (-ρ z a) - ρ x (ρ y (-ρ z a)) + ρ y (ρ x (-ρ z a))) -
          (ρ ⁅⁅x, y⁆, z⁆ a + ρ ⁅⁅y, z⁆, x⁆ a + ρ ⁅⁅z, x⁆, y⁆ a) +
          ρ x (ρ ⁅y, z⁆ a - ρ y (ρ z a) + ρ z (ρ y a))) +
        ((ρ ⁅⁅x, z⁆, x⁆ b - ρ ⁅x, z⁆ (ρ x b) + ρ x (ρ ⁅x, z⁆ b)) +
          ρ x (ρ ⁅z, x⁆ b - ρ z (ρ x b) + ρ x (ρ z b))) +
        ((ρ ⁅x, y⁆ (ρ x c) - ρ x (ρ y (ρ x c)) + ρ y (ρ x (ρ x c))) +
          ρ x (ρ ⁅x, y⁆ c - ρ x (ρ y c) + ρ y (ρ x c))) = 0 := by
    rw [ha_term, hb_term, hc_term, add_zero, add_zero]
  refine Eq.trans ?_ hsum
  simp only [sub_eq_add_neg, map_add, map_neg, LinearMap.add_apply, hyxz]
  abel

/-- Characteristic-free `MalcevRing` structure on the split abelian extension
`MalcevSemidirect (abelianizeRep ρ) wt` for any Malcev representation `ρ`. -/
@[expose, instance_reducible] def semidirectAbelianMalcevRing {ρ : A →ₗ[R] Module.End R V}
    (hρ : IsMalcevRep R ρ) (wt : R) :
    MalcevRing (MalcevSemidirect (abelianizeRep ρ) wt) where
  __ := (inferInstance : AddCommGroup (MalcevSemidirect (abelianizeRep ρ) wt))
  __ := (inferInstance : Bracket (MalcevSemidirect (abelianizeRep ρ) wt) _)
  add_lie p q r := by
    ext
    · simp [MalcevRing.add_lie]
    · simp only [MalcevSemidirect.lie_snd, MalcevSemidirect.add_fst, MalcevSemidirect.add_snd,
        AbelianMalcev.lie_eq_zero, smul_zero, add_zero, map_add, LinearMap.add_apply]
      abel
  lie_add p q r := by
    ext
    · simp [MalcevRing.lie_add]
    · simp only [MalcevSemidirect.lie_snd, MalcevSemidirect.add_fst, MalcevSemidirect.add_snd,
        AbelianMalcev.lie_eq_zero, smul_zero, add_zero, map_add, LinearMap.add_apply]
      abel
  lie_self p := by
    ext
    · simp
    · simp only [MalcevSemidirect.lie_snd, MalcevRing.lie_self, smul_zero, add_zero, sub_self,
        MalcevSemidirect.zero_snd]
  malcev_jacobi p q r := by
    ext
    · simp only [malcevJacobian_apply, MalcevSemidirect.add_fst, MalcevSemidirect.lie_fst]
      exact MalcevRing.malcev_jacobi p.fst q.fst r.fst
    · exact congrArg AbelianMalcev.of (semidirect_abelian_jacobi_snd hρ wt p q r)

/-- Characteristic-free `MalcevAlgebra R` structure on `MalcevSemidirect (abelianizeRep ρ) wt`
for any Malcev representation `ρ`. -/
@[expose, instance_reducible] def semidirectAbelianMalcevAlgebra {ρ : A →ₗ[R] Module.End R V}
    (hρ : IsMalcevRep R ρ) (wt : R) :
    @MalcevAlgebra R (MalcevSemidirect (abelianizeRep ρ) wt) _
      (semidirectAbelianMalcevRing hρ wt) :=
  let _ : MalcevRing (MalcevSemidirect (abelianizeRep ρ) wt) :=
    semidirectAbelianMalcevRing hρ wt
  { toModule := inferInstance
    smul_lie := fun s p q ↦ by
      ext
      · simp
      · simp only [MalcevSemidirect.lie_snd, MalcevSemidirect.smul_fst,
          MalcevSemidirect.smul_snd, AbelianMalcev.lie_eq_zero, smul_zero, add_zero, map_smul,
          LinearMap.smul_apply, smul_sub]
    lie_smul := fun s p q ↦ by
      ext
      · simp
      · simp only [MalcevSemidirect.lie_snd, MalcevSemidirect.smul_fst,
          MalcevSemidirect.smul_snd, AbelianMalcev.lie_eq_zero, smul_zero, add_zero, map_smul,
          LinearMap.smul_apply, smul_sub] }

/-- Inclusion of `A` into `MalcevSemidirect (abelianizeRep ρ) wt`. -/
@[expose] def semidirectInl (ρ : A →ₗ[R] Module.End R V) (wt : R) :
    A →ₗ[R] MalcevSemidirect (abelianizeRep ρ) wt :=
  MalcevSemidirect.inl (abelianizeRep ρ) wt

/-- Inclusion of `V` into `MalcevSemidirect (abelianizeRep ρ) wt`. -/
@[expose] def semidirectInr (ρ : A →ₗ[R] Module.End R V) (wt : R) :
    V →ₗ[R] MalcevSemidirect (abelianizeRep ρ) wt :=
  (MalcevSemidirect.inr (abelianizeRep ρ) wt).comp (AbelianMalcev.linearEquiv R V).toLinearMap

/-- First projection from `MalcevSemidirect (abelianizeRep ρ) wt` onto `A`. -/
@[expose] def semidirectFst (ρ : A →ₗ[R] Module.End R V) (wt : R) :
    MalcevSemidirect (abelianizeRep ρ) wt →ₗ[R] A :=
  MalcevSemidirect.fstLinearMap (abelianizeRep ρ) wt

/-- Second projection from `MalcevSemidirect (abelianizeRep ρ) wt` onto `V`. -/
@[expose] def semidirectSnd (ρ : A →ₗ[R] Module.End R V) (wt : R) :
    MalcevSemidirect (abelianizeRep ρ) wt →ₗ[R] V :=
  (AbelianMalcev.linearEquiv R V).symm.toLinearMap.comp
    (MalcevSemidirect.sndLinearMap (abelianizeRep ρ) wt)

@[simp] theorem semidirectInl_fst (ρ : A →ₗ[R] Module.End R V) (wt : R) (x : A) :
    (semidirectInl ρ wt x).fst = x := rfl
@[simp] theorem semidirectInl_snd (ρ : A →ₗ[R] Module.End R V) (wt : R) (x : A) :
    (semidirectInl ρ wt x).snd = 0 := rfl
@[simp] theorem semidirectInr_fst (ρ : A →ₗ[R] Module.End R V) (wt : R) (v : V) :
    (semidirectInr ρ wt v).fst = 0 := rfl
@[simp] theorem semidirectInr_snd (ρ : A →ₗ[R] Module.End R V) (wt : R) (v : V) :
    (semidirectInr ρ wt v).snd = AbelianMalcev.of v := rfl
@[simp] theorem semidirectFst_apply (ρ : A →ₗ[R] Module.End R V) (wt : R)
    (p : MalcevSemidirect (abelianizeRep ρ) wt) : semidirectFst ρ wt p = p.fst := rfl
@[simp] theorem semidirectSnd_apply (ρ : A →ₗ[R] Module.End R V) (wt : R)
    (p : MalcevSemidirect (abelianizeRep ρ) wt) : semidirectSnd ρ wt p = p.snd.toMod := rfl

@[simp] theorem semidirectFst_apply_semidirectInl (ρ : A →ₗ[R] Module.End R V) (wt : R)
    (x : A) : semidirectFst ρ wt (semidirectInl ρ wt x) = x := rfl

@[simp] theorem semidirectFst_apply_semidirectInr (ρ : A →ₗ[R] Module.End R V) (wt : R)
    (v : V) : semidirectFst ρ wt (semidirectInr ρ wt v) = 0 := rfl

@[simp] theorem semidirectSnd_apply_semidirectInl (ρ : A →ₗ[R] Module.End R V) (wt : R)
    (x : A) : semidirectSnd ρ wt (semidirectInl ρ wt x) = 0 := rfl

@[simp] theorem semidirectSnd_apply_semidirectInr (ρ : A →ₗ[R] Module.End R V) (wt : R)
    (v : V) : semidirectSnd ρ wt (semidirectInr ρ wt v) = v := rfl

@[simp] theorem semidirectFst_comp_semidirectInl (ρ : A →ₗ[R] Module.End R V) (wt : R) :
    (semidirectFst ρ wt).comp (semidirectInl ρ wt) = LinearMap.id := by ext; simp

@[simp] theorem semidirectSnd_comp_semidirectInr (ρ : A →ₗ[R] Module.End R V) (wt : R) :
    (semidirectSnd ρ wt).comp (semidirectInr ρ wt) = LinearMap.id := by ext; simp

@[simp] theorem lie_semidirectInl_semidirectInl (ρ : A →ₗ[R] Module.End R V) (wt : R)
    (x y : A) : ⁅semidirectInl ρ wt x, semidirectInl ρ wt y⁆ = semidirectInl ρ wt ⁅x, y⁆ := by
  ext <;> simp

@[simp] theorem lie_semidirectInl_semidirectInr (ρ : A →ₗ[R] Module.End R V) (wt : R)
    (x : A) (v : V) :
    ⁅semidirectInl ρ wt x, semidirectInr ρ wt v⁆ = semidirectInr ρ wt (ρ x v) := by
  ext <;> simp

@[simp] theorem lie_semidirectInr_semidirectInl (ρ : A →ₗ[R] Module.End R V) (wt : R)
    (v : V) (x : A) :
    ⁅semidirectInr ρ wt v, semidirectInl ρ wt x⁆ = -semidirectInr ρ wt (ρ x v) := by
  ext <;> simp

@[simp] theorem lie_semidirectInr_semidirectInr (ρ : A →ₗ[R] Module.End R V) (wt : R)
    (u v : V) : ⁅semidirectInr ρ wt u, semidirectInr ρ wt v⁆ = 0 := by
  ext <;> simp

end AbelianSemidirect

section HomTensorDual

/-- Canonical `R`-linear equivalence `(V →ₗ[R] A) ≃ₗ[R] (A ⊗[R] Module.Dual R V)` for a finite
projective `R`-module `V`. -/
@[expose] noncomputable def homEquivMalcevTensorDual (R A V : Type*) [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
    [Module.Finite R V] [Module.Projective R V] :
    (V →ₗ[R] A) ≃ₗ[R] (A ⊗[R] Module.Dual R V) :=
  (dualTensorHomEquiv R V A).symm.trans (TensorProduct.comm R (Module.Dual R V) A)

variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Definitional unfolding of `homEquivMalcevTensorDual`. -/
theorem homEquivMalcevTensorDual_def [Module.Finite R V] [Module.Projective R V] :
    homEquivMalcevTensorDual R A V =
      (dualTensorHomEquiv R V A).symm.trans (TensorProduct.comm R (Module.Dual R V) A) := rfl

/-- Evaluation of `(homEquivMalcevTensorDual R A V).symm` on a pure tensor `x ⊗ₜ α`. -/
@[simp, grind =] theorem homEquivMalcevTensorDual_symm_tmul
    [Module.Finite R V] [Module.Projective R V] (x : A) (α : Module.Dual R V) (v : V) :
    (homEquivMalcevTensorDual R A V).symm (x ⊗ₜ[R] α) v = α v • x := rfl

/-- Explicit dual-basis expansion `T = ∑ i, T (b i) ⊗ₜ b.coord i` in `A ⊗[R] Module.Dual R V`. -/
theorem homEquivMalcevTensorDual_eq_sum_basis {ι : Type*} [Fintype ι]
    [Module.Finite R V] [Module.Projective R V] (b : Module.Basis ι R V) (T : V →ₗ[R] A) :
    homEquivMalcevTensorDual R A V T = ∑ i : ι, T (b i) ⊗ₜ[R] b.coord i := by
  classical
  apply (homEquivMalcevTensorDual R A V).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  refine b.ext fun j ↦ ?_
  simp only [map_sum, LinearMap.sum_apply, homEquivMalcevTensorDual_symm_tmul,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end HomTensorDual

section SemidirectOOperatorMYBE

variable {R A V : Type*} [CommRing R] [MalcevRing A] [MalcevAlgebra R A]
  [AddCommGroup V] [Module R V]

/-- Skew-symmetric bilinear $\mathcal{O}$-operator curvature
`(u, v) ↦ ⁅T u, T v⁆ - T (ρ (T u) v - ρ (T v) u)` of a linear map `T : V →ₗ[R] A`. -/
@[expose] def oOperatorCurvature (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) : V →ₗ[R] V →ₗ[R] A :=
  LinearMap.mk₂ R
    (fun u v ↦ ⁅T u, T v⁆ - T (ρ (T u) v - ρ (T v) u))
    (fun _ _ _ ↦ by
      simp only [map_add, map_sub, LinearMap.add_apply, MalcevRing.add_lie]; abel)
    (fun _ _ _ ↦ by
      simp only [map_smul, map_sub, LinearMap.smul_apply, MalcevAlgebra.smul_lie, smul_sub])
    (fun _ _ _ ↦ by
      simp only [map_add, map_sub, LinearMap.add_apply, MalcevRing.lie_add]; abel)
    (fun _ _ _ ↦ by
      simp only [map_smul, map_sub, LinearMap.smul_apply, MalcevAlgebra.lie_smul, smul_sub])

/-- Definitional unfolding of `oOperatorCurvature`. -/
theorem oOperatorCurvature_def (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) (u v : V) :
    oOperatorCurvature ρ T u v = ⁅T u, T v⁆ - T (ρ (T u) v - ρ (T v) u) := rfl

/-- Pointwise evaluation of `oOperatorCurvature`. -/
@[simp, grind =] theorem oOperatorCurvature_apply (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A)
    (u v : V) : oOperatorCurvature ρ T u v = ⁅T u, T v⁆ - T (ρ (T u) v - ρ (T v) u) := rfl

/-- `T` is an unweighted $\mathcal{O}$-operator for `ρ` iff `oOperatorCurvature ρ T = 0`. -/
theorem isMalcevOOp_iff_oOperatorCurvature_eq_zero (ρ : A →ₗ[R] Module.End R V)
    (T : V →ₗ[R] A) :
    IsMalcevOOp ρ T ↔ oOperatorCurvature ρ T = 0 := by
  rw [isMalcevOOp_iff, LinearMap.ext_iff₂]
  refine forall₂_congr fun u v ↦ ?_
  rw [oOperatorCurvature_apply, LinearMap.zero_apply, LinearMap.zero_apply, sub_eq_zero]

/-- Embedding of `T : V →ₗ[R] A` as a $2$-tensor in
`(A ⋉_{ρ*} V*) ⊗[R] (A ⋉_{ρ*} V*)`. -/
@[expose] noncomputable def oOperatorTensor [Module.Finite R V] [Module.Projective R V]
    (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) :
    MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R) ⊗[R]
      MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R) :=
  TensorProduct.map
    (semidirectInl (dualRep ρ) (1 : R))
    (semidirectInr (dualRep ρ) (1 : R))
    (homEquivMalcevTensorDual R A V T)

/-- Definitional unfolding of `oOperatorTensor`. -/
theorem oOperatorTensor_def [Module.Finite R V] [Module.Projective R V]
    (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) :
    oOperatorTensor ρ T =
      TensorProduct.map
        (semidirectInl (dualRep ρ) (1 : R))
        (semidirectInr (dualRep ρ) (1 : R))
        (homEquivMalcevTensorDual R A V T) := rfl

/-- Antisymmetrized $r$-matrix `r_T = T - σ(T)` associated to `T : V →ₗ[R] A` in
`(A ⋉_{ρ*} V*) ⊗[R] (A ⋉_{ρ*} V*)`. -/
@[expose] noncomputable def oOperatorRMatrix [Module.Finite R V] [Module.Projective R V]
    (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) :
    MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R) ⊗[R]
      MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R) :=
  oOperatorTensor ρ T -
    malcevTensorSwap R (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R))
      (oOperatorTensor ρ T)

/-- Definitional unfolding of `oOperatorRMatrix`. -/
theorem oOperatorRMatrix_def [Module.Finite R V] [Module.Projective R V]
    (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) :
    oOperatorRMatrix ρ T =
      oOperatorTensor ρ T -
        malcevTensorSwap R (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R))
          (oOperatorTensor ρ T) := rfl

/-- `oOperatorRMatrix ρ T` is always skew-symmetric (`σ(r_T) = -r_T`). -/
theorem isSkewSymmRMatrix_oOperatorRMatrix [Module.Finite R V] [Module.Projective R V]
    (ρ : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) :
    IsSkewSymmRMatrix (oOperatorRMatrix ρ T) :=
  isSkewSymmRMatrix_sub_swap (oOperatorTensor ρ T)

/-- Basis expansion `r_T = ∑ i, (T(v_i) ⊗ₜ v_i* - v_i* ⊗ₜ T(v_i))` in
`(A ⋉_{ρ*} V*) ⊗[R] (A ⋉_{ρ*} V*)`. -/
theorem oOperatorRMatrix_eq_sum_basis {ι : Type*} [Fintype ι]
    [Module.Finite R V] [Module.Projective R V] (ρ : A →ₗ[R] Module.End R V)
    (b : Module.Basis ι R V) (T : V →ₗ[R] A) :
    oOperatorRMatrix ρ T =
      ∑ i : ι,
        (semidirectInl (dualRep ρ) (1 : R) (T (b i)) ⊗ₜ[R]
            semidirectInr (dualRep ρ) (1 : R) (b.coord i) -
          semidirectInr (dualRep ρ) (1 : R) (b.coord i) ⊗ₜ[R]
            semidirectInl (dualRep ρ) (1 : R) (T (b i))) := by
  rw [oOperatorRMatrix_def, oOperatorTensor_def, homEquivMalcevTensorDual_eq_sum_basis b T,
    map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- `oOperatorRMatrix ρ` is injective: `r_{T₁} = r_{T₂}` implies `T₁ = T₂`. -/
theorem oOperatorRMatrix_injective [Module.Finite R V] [Module.Projective R V]
    (ρ : A →ₗ[R] Module.End R V) :
    Function.Injective (oOperatorRMatrix ρ : (V →ₗ[R] A) → _) := by
  let proj :
      (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R) ⊗[R]
        MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R)) →ₗ[R] (A ⊗[R] Module.Dual R V) :=
    TensorProduct.map (semidirectFst (dualRep ρ) (1 : R)) (semidirectSnd (dualRep ρ) (1 : R))
  have hleft : ∀ T : V →ₗ[R] A, proj (oOperatorRMatrix ρ T) = homEquivMalcevTensorDual R A V T := by
    intro T
    rw [oOperatorRMatrix_def, map_sub, oOperatorTensor_def]
    have h1 : proj (TensorProduct.map (semidirectInl (dualRep ρ) (1 : R))
        (semidirectInr (dualRep ρ) (1 : R)) (homEquivMalcevTensorDual R A V T)) =
        homEquivMalcevTensorDual R A V T := by
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, semidirectFst_comp_semidirectInl,
        semidirectSnd_comp_semidirectInr, TensorProduct.map_id, LinearMap.id_apply]
    have h2 : ∀ t : A ⊗[R] Module.Dual R V,
        proj (malcevTensorSwap R _ (TensorProduct.map (semidirectInl (dualRep ρ) (1 : R))
          (semidirectInr (dualRep ρ) (1 : R)) t)) = 0 := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul x α =>
        simp only [proj, TensorProduct.map_tmul, malcevTensorSwap_tmul,
          semidirectFst_apply_semidirectInr, semidirectSnd_apply_semidirectInl,
          TensorProduct.zero_tmul]
      | add t₁ t₂ ht₁ ht₂ => simp [map_add, ht₁, ht₂]
    rw [h1, h2, sub_zero]
  intro T₁ T₂ hEq
  exact (homEquivMalcevTensorDual R A V).injective
    ((hleft T₁).symm.trans ((congrArg proj hEq).trans (hleft T₂)))

private lemma dual_basis_expansion {ι : Type*} [Fintype ι] (b : Module.Basis ι R V)
    (α : Module.Dual R V) : α = ∑ k : ι, α (b k) • b.coord k := by
  ext v
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.Basis.coord_apply, smul_eq_mul, mul_comm]

private lemma sum_dualRep_coord_smul {ι : Type*} [Fintype ι] {M : Type*}
    [AddCommGroup M] [Module R M] (ρ : A →ₗ[R] Module.End R V)
    (b : Module.Basis ι R V) (T : V →ₗ[R] A) (x : A)
    (F : A →ₗ[R] Module.Dual R V →ₗ[R] M) :
    ∑ j : ι, F (T (b j)) (dualRep ρ x (b.coord j)) =
      -∑ k : ι, F (T (ρ x (b k))) (b.coord k) := by
  have hexp : ∀ j : ι,
      F (T (b j)) (dualRep ρ x (b.coord j)) =
        -∑ k : ι, (b.repr (ρ x (b k)) j) • F (T (b j)) (b.coord k) := by
    intro j
    conv_lhs => rw [dual_basis_expansion b (dualRep ρ x (b.coord j))]
    simp only [dualRep_apply, Module.Basis.coord_apply, neg_smul, Finset.sum_neg_distrib,
      map_neg, map_sum, map_smul]
  simp_rw [hexp, Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsum : ∑ j : ι, (b.repr (ρ x (b k)) j) • F (T (b j)) (b.coord k) =
      F (T (∑ j : ι, (b.repr (ρ x (b k)) j) • b j)) (b.coord k) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [hsum, b.sum_repr]

private lemma bilin_sum_diag {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (B : M →ₗ[R] M →ₗ[R] N) (g : ι → M) :
    B (∑ i : ι, g i) (∑ j : ι, g j) = ∑ i : ι, ∑ j : ι, B (g i) (g j) := by
  simp_rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_comm

private def oOpSlot1 (ρ : A →ₗ[R] Module.End R V) (α : Module.Dual R V) :
    A →ₗ[R] Module.Dual R V →ₗ[R]
      (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R) ⊗[R]
        (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R) ⊗[R]
          MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R))) :=
  let inl := semidirectInl (dualRep ρ) (1 : R)
  let inr := semidirectInr (dualRep ρ) (1 : R)
  LinearMap.mk₂ R (fun y β ↦ inl y ⊗ₜ[R] (inr α ⊗ₜ[R] inr β))
    (fun _ _ _ ↦ by simp [map_add, TensorProduct.add_tmul])
    (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul])
    (fun _ _ _ ↦ by simp [map_add, TensorProduct.tmul_add]) (fun _ _ _ ↦ by simp)

private def oOpSlot1Flip (ρ : A →ₗ[R] Module.End R V) (α : Module.Dual R V) :
    A →ₗ[R] Module.Dual R V →ₗ[R]
      (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R) ⊗[R]
        (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R) ⊗[R]
          MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R))) :=
  let inl := semidirectInl (dualRep ρ) (1 : R)
  let inr := semidirectInr (dualRep ρ) (1 : R)
  LinearMap.mk₂ R (fun y β ↦ inl y ⊗ₜ[R] (inr β ⊗ₜ[R] inr α))
    (fun _ _ _ ↦ by simp [map_add, TensorProduct.add_tmul])
    (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul])
    (fun _ _ _ ↦ by simp [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add])
    (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul])

private def oOpSlot2 (ρ : A →ₗ[R] Module.End R V) (α : Module.Dual R V) :
    A →ₗ[R] Module.Dual R V →ₗ[R]
      (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R) ⊗[R]
        (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R) ⊗[R]
          MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R))) :=
  let inl := semidirectInl (dualRep ρ) (1 : R)
  let inr := semidirectInr (dualRep ρ) (1 : R)
  LinearMap.mk₂ R (fun y β ↦ inr α ⊗ₜ[R] (inl y ⊗ₜ[R] inr β))
    (fun _ _ _ ↦ by simp [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add])
    (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul])
    (fun _ _ _ ↦ by simp [map_add, TensorProduct.tmul_add]) (fun _ _ _ ↦ by simp)

private def oOpSlot2Flip (ρ : A →ₗ[R] Module.End R V) (α : Module.Dual R V) :
    A →ₗ[R] Module.Dual R V →ₗ[R]
      (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R) ⊗[R]
        (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R) ⊗[R]
          MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R))) :=
  let inl := semidirectInl (dualRep ρ) (1 : R)
  let inr := semidirectInr (dualRep ρ) (1 : R)
  LinearMap.mk₂ R (fun y β ↦ inr β ⊗ₜ[R] (inl y ⊗ₜ[R] inr α))
    (fun _ _ _ ↦ by simp [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add])
    (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul])
    (fun _ _ _ ↦ by simp [map_add, TensorProduct.add_tmul])
    (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul])

private def oOpSlot3 (ρ : A →ₗ[R] Module.End R V) (α : Module.Dual R V) :
    A →ₗ[R] Module.Dual R V →ₗ[R]
      (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R) ⊗[R]
        (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R) ⊗[R]
          MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R))) :=
  let inl := semidirectInl (dualRep ρ) (1 : R)
  let inr := semidirectInr (dualRep ρ) (1 : R)
  LinearMap.mk₂ R (fun y β ↦ inr α ⊗ₜ[R] (inr β ⊗ₜ[R] inl y))
    (fun _ _ _ ↦ by simp [map_add, TensorProduct.tmul_add]) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add])
    (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul])

private def oOpSlot3Flip (ρ : A →ₗ[R] Module.End R V) (α : Module.Dual R V) :
    A →ₗ[R] Module.Dual R V →ₗ[R]
      (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R) ⊗[R]
        (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R) ⊗[R]
          MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R))) :=
  let inl := semidirectInl (dualRep ρ) (1 : R)
  let inr := semidirectInr (dualRep ρ) (1 : R)
  LinearMap.mk₂ R (fun y β ↦ inr β ⊗ₜ[R] (inr α ⊗ₜ[R] inl y))
    (fun _ _ _ ↦ by simp [map_add, TensorProduct.tmul_add]) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp [map_add, TensorProduct.add_tmul])
    (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul])

private lemma sum_dualRep_slot_diag {ι N : Type*} [Fintype ι] [AddCommGroup N] [Module R N]
    (ρ : A →ₗ[R] Module.End R V) (b : Module.Basis ι R V) (T : V →ₗ[R] A)
    (F : Module.Dual R V → A →ₗ[R] Module.Dual R V →ₗ[R] N) :
    ∑ i : ι, ∑ j : ι, F (b.coord i) (T (b j)) (dualRep ρ (T (b i)) (b.coord j)) =
      -∑ p : ι, ∑ q : ι, F (b.coord p) (T (ρ (T (b p)) (b q))) (b.coord q) := by
  simp_rw [sum_dualRep_coord_smul ρ b T _ (F _), Finset.sum_neg_distrib]

private lemma sum_dualRep_slot_swap {ι N : Type*} [Fintype ι] [AddCommGroup N] [Module R N]
    (ρ : A →ₗ[R] Module.End R V) (b : Module.Basis ι R V) (T : V →ₗ[R] A)
    (F : Module.Dual R V → A →ₗ[R] Module.Dual R V →ₗ[R] N) :
    ∑ i : ι, ∑ j : ι, F (b.coord j) (T (b i)) (dualRep ρ (T (b j)) (b.coord i)) =
      -∑ p : ι, ∑ q : ι, F (b.coord q) (T (ρ (T (b q)) (b p))) (b.coord p) := by
  rw [Finset.sum_comm]
  simp_rw [sum_dualRep_coord_smul ρ b T _ (F _), Finset.sum_neg_distrib]
  rw [Finset.sum_comm]

private lemma mybeBracket1213_oOperatorRMatrix {ι : Type*} [Fintype ι]
    [Module.Finite R V] [Module.Projective R V] {ρ : A →ₗ[R] Module.End R V}
    (hρ : IsMalcevRep R ρ) (b : Module.Basis ι R V) (T : V →ₗ[R] A) :
    let _ : MalcevRing (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R)) :=
      semidirectAbelianMalcevRing (dualRep_isMalcevRep hρ) (1 : R)
    let _ : MalcevAlgebra R (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R)) :=
      semidirectAbelianMalcevAlgebra (dualRep_isMalcevRep hρ) (1 : R)
    mybeBracket1213 (oOperatorRMatrix ρ T) (oOperatorRMatrix ρ T) =
      ∑ p : ι, ∑ q : ι,
        (semidirectInl (dualRep ρ) (1 : R) ⁅T (b p), T (b q)⁆ ⊗ₜ[R]
            (semidirectInr (dualRep ρ) (1 : R) (b.coord p) ⊗ₜ[R]
              semidirectInr (dualRep ρ) (1 : R) (b.coord q)) -
          semidirectInr (dualRep ρ) (1 : R) (b.coord p) ⊗ₜ[R]
            (semidirectInl (dualRep ρ) (1 : R) (T (ρ (T (b q)) (b p))) ⊗ₜ[R]
              semidirectInr (dualRep ρ) (1 : R) (b.coord q)) +
          semidirectInr (dualRep ρ) (1 : R) (b.coord p) ⊗ₜ[R]
            (semidirectInr (dualRep ρ) (1 : R) (b.coord q) ⊗ₜ[R]
              semidirectInl (dualRep ρ) (1 : R) (T (ρ (T (b q)) (b p))))) := by
  dsimp only
  rw [oOperatorRMatrix_eq_sum_basis ρ b T, bilin_sum_diag]
  simp only [map_sub, LinearMap.sub_apply,
    @mybeBracket1213_tmul R _ _ (semidirectAbelianMalcevRing (dualRep_isMalcevRep hρ) (1 : R))
      (semidirectAbelianMalcevAlgebra (dualRep_isMalcevRep hρ) (1 : R)),
    lie_semidirectInl_semidirectInl, lie_semidirectInl_semidirectInr,
    lie_semidirectInr_semidirectInl, lie_semidirectInr_semidirectInr, TensorProduct.zero_tmul,
    TensorProduct.neg_tmul, sub_zero, sub_neg_eq_add, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have ha := sum_dualRep_slot_diag ρ b T (oOpSlot3Flip ρ)
  have hb := sum_dualRep_slot_swap ρ b T (oOpSlot2Flip ρ)
  rw [Finset.sum_comm (f := fun p q ↦ oOpSlot3Flip ρ (b.coord p) (T (ρ (T (b p)) (b q)))
    (b.coord q))] at ha
  dsimp only [oOpSlot3Flip, oOpSlot2Flip, LinearMap.mk₂_apply] at ha hb
  rw [ha, hb]
  abel

private lemma mybeBracket1223_oOperatorRMatrix {ι : Type*} [Fintype ι]
    [Module.Finite R V] [Module.Projective R V] {ρ : A →ₗ[R] Module.End R V}
    (hρ : IsMalcevRep R ρ) (b : Module.Basis ι R V) (T : V →ₗ[R] A) :
    let _ : MalcevRing (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R)) :=
      semidirectAbelianMalcevRing (dualRep_isMalcevRep hρ) (1 : R)
    let _ : MalcevAlgebra R (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R)) :=
      semidirectAbelianMalcevAlgebra (dualRep_isMalcevRep hρ) (1 : R)
    mybeBracket1223 (oOperatorRMatrix ρ T) (oOperatorRMatrix ρ T) =
      ∑ p : ι, ∑ q : ι,
        (semidirectInl (dualRep ρ) (1 : R) (T (ρ (T (b q)) (b p))) ⊗ₜ[R]
            (semidirectInr (dualRep ρ) (1 : R) (b.coord p) ⊗ₜ[R]
              semidirectInr (dualRep ρ) (1 : R) (b.coord q)) -
          semidirectInr (dualRep ρ) (1 : R) (b.coord p) ⊗ₜ[R]
            (semidirectInl (dualRep ρ) (1 : R) ⁅T (b p), T (b q)⁆ ⊗ₜ[R]
              semidirectInr (dualRep ρ) (1 : R) (b.coord q)) -
          semidirectInr (dualRep ρ) (1 : R) (b.coord p) ⊗ₜ[R]
            (semidirectInr (dualRep ρ) (1 : R) (b.coord q) ⊗ₜ[R]
              semidirectInl (dualRep ρ) (1 : R) (T (ρ (T (b p)) (b q))))) := by
  dsimp only
  rw [oOperatorRMatrix_eq_sum_basis ρ b T, bilin_sum_diag]
  simp only [map_sub, LinearMap.sub_apply,
    @mybeBracket1223_tmul R _ _ (semidirectAbelianMalcevRing (dualRep_isMalcevRep hρ) (1 : R))
      (semidirectAbelianMalcevAlgebra (dualRep_isMalcevRep hρ) (1 : R)),
    lie_semidirectInl_semidirectInl, lie_semidirectInl_semidirectInr,
    lie_semidirectInr_semidirectInl, lie_semidirectInr_semidirectInr, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, TensorProduct.neg_tmul, TensorProduct.tmul_neg, sub_zero,
    sub_sub_eq_add_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hc := sum_dualRep_slot_swap ρ b T (oOpSlot1Flip ρ)
  have hd := sum_dualRep_slot_diag ρ b T (oOpSlot3 ρ)
  dsimp only [oOpSlot1Flip, oOpSlot3, LinearMap.mk₂_apply] at hc hd
  rw [hc, hd]
  abel

private lemma mybeBracket1323_oOperatorRMatrix {ι : Type*} [Fintype ι]
    [Module.Finite R V] [Module.Projective R V] {ρ : A →ₗ[R] Module.End R V}
    (hρ : IsMalcevRep R ρ) (b : Module.Basis ι R V) (T : V →ₗ[R] A) :
    let _ : MalcevRing (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R)) :=
      semidirectAbelianMalcevRing (dualRep_isMalcevRep hρ) (1 : R)
    let _ : MalcevAlgebra R (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R)) :=
      semidirectAbelianMalcevAlgebra (dualRep_isMalcevRep hρ) (1 : R)
    mybeBracket1323 (oOperatorRMatrix ρ T) (oOperatorRMatrix ρ T) =
      ∑ p : ι, ∑ q : ι,
        (-(semidirectInl (dualRep ρ) (1 : R) (T (ρ (T (b p)) (b q))) ⊗ₜ[R]
            (semidirectInr (dualRep ρ) (1 : R) (b.coord p) ⊗ₜ[R]
              semidirectInr (dualRep ρ) (1 : R) (b.coord q))) +
          semidirectInr (dualRep ρ) (1 : R) (b.coord p) ⊗ₜ[R]
            (semidirectInl (dualRep ρ) (1 : R) (T (ρ (T (b p)) (b q))) ⊗ₜ[R]
              semidirectInr (dualRep ρ) (1 : R) (b.coord q)) +
          semidirectInr (dualRep ρ) (1 : R) (b.coord p) ⊗ₜ[R]
            (semidirectInr (dualRep ρ) (1 : R) (b.coord q) ⊗ₜ[R]
              semidirectInl (dualRep ρ) (1 : R) ⁅T (b p), T (b q)⁆)) := by
  dsimp only
  rw [oOperatorRMatrix_eq_sum_basis ρ b T, bilin_sum_diag]
  simp only [map_sub, LinearMap.sub_apply,
    @mybeBracket1323_tmul R _ _ (semidirectAbelianMalcevRing (dualRep_isMalcevRep hρ) (1 : R))
      (semidirectAbelianMalcevAlgebra (dualRep_isMalcevRep hρ) (1 : R)),
    lie_semidirectInl_semidirectInl, lie_semidirectInl_semidirectInr,
    lie_semidirectInr_semidirectInl, lie_semidirectInr_semidirectInr, TensorProduct.tmul_zero,
    TensorProduct.tmul_neg, zero_sub, sub_sub_eq_add_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have he := sum_dualRep_slot_swap ρ b T (oOpSlot1 ρ)
  have hf := sum_dualRep_slot_diag ρ b T (oOpSlot2 ρ)
  rw [Finset.sum_comm (f := fun p q ↦ oOpSlot1 ρ (b.coord q) (T (ρ (T (b q)) (b p)))
    (b.coord p))] at he
  dsimp only [oOpSlot1, oOpSlot2, LinearMap.mk₂_apply] at he hf
  rw [he, hf]
  abel

/-- **Explicit $3$-slot basis expansion of `malcevYBETensor (oOperatorRMatrix ρ T)`** in
`A ⋉_{ρ*} V*` with coefficients given by `oOperatorCurvature ρ T`. -/
theorem malcevYBETensor_oOperatorRMatrix_eq_sum_basis {ι : Type*} [Fintype ι]
    [Module.Finite R V] [Module.Projective R V] {ρ : A →ₗ[R] Module.End R V}
    (hρ : IsMalcevRep R ρ) (b : Module.Basis ι R V) (T : V →ₗ[R] A) :
    let _ : MalcevRing (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R)) :=
      semidirectAbelianMalcevRing (dualRep_isMalcevRep hρ) (1 : R)
    let _ : MalcevAlgebra R (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R)) :=
      semidirectAbelianMalcevAlgebra (dualRep_isMalcevRep hρ) (1 : R)
    malcevYBETensor (oOperatorRMatrix ρ T) =
      ∑ p : ι, ∑ q : ι,
        (semidirectInl (dualRep ρ) (1 : R) (oOperatorCurvature ρ T (b p) (b q)) ⊗ₜ[R]
            (semidirectInr (dualRep ρ) (1 : R) (b.coord p) ⊗ₜ[R]
              semidirectInr (dualRep ρ) (1 : R) (b.coord q)) -
          semidirectInr (dualRep ρ) (1 : R) (b.coord p) ⊗ₜ[R]
            (semidirectInl (dualRep ρ) (1 : R) (oOperatorCurvature ρ T (b p) (b q)) ⊗ₜ[R]
              semidirectInr (dualRep ρ) (1 : R) (b.coord q)) +
          semidirectInr (dualRep ρ) (1 : R) (b.coord p) ⊗ₜ[R]
            (semidirectInr (dualRep ρ) (1 : R) (b.coord q) ⊗ₜ[R]
              semidirectInl (dualRep ρ) (1 : R) (oOperatorCurvature ρ T (b p) (b q)))) := by
  let _ : MalcevRing (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R)) :=
    semidirectAbelianMalcevRing (dualRep_isMalcevRep hρ) (1 : R)
  let _ : MalcevAlgebra R (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R)) :=
    semidirectAbelianMalcevAlgebra (dualRep_isMalcevRep hρ) (1 : R)
  dsimp only
  rw [malcevYBETensor_def, mybeBracket1213_oOperatorRMatrix hρ b T,
    mybeBracket1223_oOperatorRMatrix hρ b T, mybeBracket1323_oOperatorRMatrix hρ b T,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hcurv : semidirectInl (dualRep ρ) (1 : R) (oOperatorCurvature ρ T (b p) (b q)) =
      semidirectInl (dualRep ρ) (1 : R) ⁅T (b p), T (b q)⁆ -
        semidirectInl (dualRep ρ) (1 : R) (T (ρ (T (b p)) (b q))) +
        semidirectInl (dualRep ρ) (1 : R) (T (ρ (T (b q)) (b p))) := by
    simp only [oOperatorCurvature_apply, map_sub]
    abel
  rw [hcurv]
  simp only [TensorProduct.add_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_add,
    TensorProduct.tmul_sub]
  abel

private def oOpProj (ρ : A →ₗ[R] Module.End R V) (u v : V) :
    (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R) ⊗[R]
      (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R) ⊗[R]
        MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R))) →ₗ[R] A :=
  let ψ₂ : Module.Dual R (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R)) :=
    (LinearMap.applyₗ u).comp (semidirectSnd (dualRep ρ) (1 : R))
  let ψ₃ : Module.Dual R (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R)) :=
    (LinearMap.applyₗ v).comp (semidirectSnd (dualRep ρ) (1 : R))
  (TensorProduct.lid R A).toLinearMap.comp
    ((TensorProduct.comm R A R).toLinearMap.comp
      (TensorProduct.map (semidirectFst (dualRep ρ) (1 : R)) (pairDualEval ψ₂ ψ₃)))

private lemma oOpProj_curv_sum {ι : Type*} [Fintype ι] (ρ : A →ₗ[R] Module.End R V)
    (b : Module.Basis ι R V) (T : V →ₗ[R] A) (u v : V) :
    oOpProj ρ u v
        (∑ p : ι, ∑ q : ι,
          (semidirectInl (dualRep ρ) (1 : R) (oOperatorCurvature ρ T (b p) (b q)) ⊗ₜ[R]
              (semidirectInr (dualRep ρ) (1 : R) (b.coord p) ⊗ₜ[R]
                semidirectInr (dualRep ρ) (1 : R) (b.coord q)) -
            semidirectInr (dualRep ρ) (1 : R) (b.coord p) ⊗ₜ[R]
              (semidirectInl (dualRep ρ) (1 : R) (oOperatorCurvature ρ T (b p) (b q)) ⊗ₜ[R]
                semidirectInr (dualRep ρ) (1 : R) (b.coord q)) +
            semidirectInr (dualRep ρ) (1 : R) (b.coord p) ⊗ₜ[R]
              (semidirectInr (dualRep ρ) (1 : R) (b.coord q) ⊗ₜ[R]
                semidirectInl (dualRep ρ) (1 : R) (oOperatorCurvature ρ T (b p) (b q))))) =
      oOperatorCurvature ρ T u v := by
  simp only [oOpProj, map_sum, map_add, map_sub, map_zero, LinearMap.comp_apply,
    TensorProduct.map_tmul, semidirectFst_apply_semidirectInl, semidirectFst_apply_semidirectInr,
    pairDualEval_tmul, semidirectSnd_apply_semidirectInr, LinearMap.applyₗ_apply_apply,
    Module.Basis.coord_apply, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
    TensorProduct.lid_tmul, TensorProduct.zero_tmul, sub_zero, add_zero]
  have hsum :
      ∑ p, ∑ q, (b.repr u p * b.repr v q) • oOperatorCurvature ρ T (b p) (b q) =
        oOperatorCurvature ρ T (∑ p, b.repr u p • b p) (∑ q, b.repr v q • b q) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
    rw [Finset.sum_comm (f := fun q p ↦ b.repr v q • (b.repr u p • _))]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [mul_comm, mul_smul]
  rw [hsum, b.sum_repr u, b.sum_repr v]

/-- **Unified $\mathcal{O}$-Operator / MYBE Theorem**: when `V` is a finite free `R`-module and
`ρ` is a Malcev representation of `A` on `V`, `r_T = T - σ(T)` satisfies the Malcev Yang–Baxter
equation in `A ⋉_{ρ*} V*` if and only if `T : V →ₗ[R] A` is an $\mathcal{O}$-operator
associated to `(V, ρ)`. -/
theorem satisfiesMalcevYBE_oOperatorRMatrix_iff [Module.Finite R V] [Module.Free R V]
    {ρ : A →ₗ[R] Module.End R V} (hρ : IsMalcevRep R ρ) (T : V →ₗ[R] A) :
    let _ : MalcevRing (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R)) :=
      semidirectAbelianMalcevRing (dualRep_isMalcevRep hρ) (1 : R)
    let _ : MalcevAlgebra R (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R)) :=
      semidirectAbelianMalcevAlgebra (dualRep_isMalcevRep hρ) (1 : R)
    SatisfiesMalcevYBE (oOperatorRMatrix ρ T) ↔ IsMalcevOOp ρ T := by
  dsimp only
  let b := Module.Free.chooseBasis R V
  let _ : Fintype (Module.Free.ChooseBasisIndex R V) := Module.Free.ChooseBasisIndex.fintype R V
  rw [@satisfiesMalcevYBE_iff R _ _
    (semidirectAbelianMalcevRing (dualRep_isMalcevRep hρ) (1 : R))
    (semidirectAbelianMalcevAlgebra (dualRep_isMalcevRep hρ) (1 : R)),
    isMalcevOOp_iff_oOperatorCurvature_eq_zero]
  refine ⟨fun hybe ↦ ?_, fun hcurv ↦ ?_⟩
  · ext u v
    rw [LinearMap.zero_apply, LinearMap.zero_apply]
    have hproj0 : oOpProj ρ u v
        (@malcevYBETensor R _ _ (semidirectAbelianMalcevRing (dualRep_isMalcevRep hρ) (1 : R))
          (semidirectAbelianMalcevAlgebra (dualRep_isMalcevRep hρ) (1 : R))
          (oOperatorRMatrix ρ T)) = 0 := by rw [hybe, map_zero]
    rw [malcevYBETensor_oOperatorRMatrix_eq_sum_basis hρ b T] at hproj0
    rw [← oOpProj_curv_sum ρ b T u v]
    exact hproj0
  · rw [malcevYBETensor_oOperatorRMatrix_eq_sum_basis hρ b T, hcurv]
    simp

/-- Field specialization of `satisfiesMalcevYBE_oOperatorRMatrix_iff`. -/
theorem satisfiesMalcevYBE_oOperatorRMatrix_iff_field {K M W : Type*} [Field K] [MalcevRing M]
    [MalcevAlgebra K M] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {ρ : M →ₗ[K] Module.End K W} (hρ : IsMalcevRep K ρ) (T : W →ₗ[K] M) :
    let _ : MalcevRing (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : K)) :=
      semidirectAbelianMalcevRing (dualRep_isMalcevRep hρ) (1 : K)
    let _ : MalcevAlgebra K (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : K)) :=
      semidirectAbelianMalcevAlgebra (dualRep_isMalcevRep hρ) (1 : K)
    SatisfiesMalcevYBE (oOperatorRMatrix ρ T) ↔ IsMalcevOOp ρ T :=
  satisfiesMalcevYBE_oOperatorRMatrix_iff hρ T

/-- **Three-way equivalence for $\mathcal{O}$-operators and MYBE**: over free `A` and finite free
`V`, for a Malcev representation `ρ` and linear map `T : V →ₗ[R] A`, the following are equivalent:
(i) `T` is an $\mathcal{O}$-operator associated to `ρ`;
(ii) `r_T = T - σ(T)` is a skew-symmetric solution of MYBE in `A ⋉_{ρ*} V*`;
(iii) `rToLinearMap r_T` is an $\mathcal{O}$-operator of `A ⋉_{ρ*} V*` associated to `ad*`. -/
theorem satisfiesMalcevYBE_oOperatorRMatrix_tfae [Module.Free R A]
    [Module.Finite R V] [Module.Free R V] {ρ : A →ₗ[R] Module.End R V} (hρ : IsMalcevRep R ρ)
    (T : V →ₗ[R] A) :
    let _ : MalcevRing (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R)) :=
      semidirectAbelianMalcevRing (dualRep_isMalcevRep hρ) (1 : R)
    let _ : MalcevAlgebra R (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R)) :=
      semidirectAbelianMalcevAlgebra (dualRep_isMalcevRep hρ) (1 : R)
    List.TFAE
      [ IsMalcevOOp ρ T,
        IsSkewSymmRMatrix (oOperatorRMatrix ρ T) ∧ SatisfiesMalcevYBE (oOperatorRMatrix ρ T),
        IsMalcevOOp (dualRep (adRep R (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R))))
          (rToLinearMap (oOperatorRMatrix ρ T)) ] := by
  let _ : MalcevRing (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R)) :=
    semidirectAbelianMalcevRing (dualRep_isMalcevRep hρ) (1 : R)
  let _ : MalcevAlgebra R (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R)) :=
    semidirectAbelianMalcevAlgebra (dualRep_isMalcevRep hρ) (1 : R)
  dsimp only
  have h12 :
      (IsSkewSymmRMatrix (oOperatorRMatrix ρ T) ∧ SatisfiesMalcevYBE (oOperatorRMatrix ρ T)) ↔
        IsMalcevOOp ρ T := by
    rw [and_iff_right (isSkewSymmRMatrix_oOperatorRMatrix ρ T)]
    exact satisfiesMalcevYBE_oOperatorRMatrix_iff hρ T
  have h23 :
      IsMalcevOOp (dualRep (adRep R (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : R))))
          (rToLinearMap (oOperatorRMatrix ρ T)) ↔
        IsMalcevOOp ρ T := by
    rw [← (satisfiesMalcevYBE_iff_oOp_dualRep (isSkewSymmRMatrix_oOperatorRMatrix ρ T))]
    exact satisfiesMalcevYBE_oOperatorRMatrix_iff hρ T
  refine List.tfae_of_forall (b := IsMalcevOOp ρ T) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact h12
  · exact h23

/-- Field specialization of `satisfiesMalcevYBE_oOperatorRMatrix_tfae`. -/
theorem satisfiesMalcevYBE_oOperatorRMatrix_tfae_field {K M W : Type*} [Field K] [MalcevRing M]
    [MalcevAlgebra K M] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {ρ : M →ₗ[K] Module.End K W} (hρ : IsMalcevRep K ρ)
    (T : W →ₗ[K] M) :
    let _ : MalcevRing (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : K)) :=
      semidirectAbelianMalcevRing (dualRep_isMalcevRep hρ) (1 : K)
    let _ : MalcevAlgebra K (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : K)) :=
      semidirectAbelianMalcevAlgebra (dualRep_isMalcevRep hρ) (1 : K)
    List.TFAE
      [ IsMalcevOOp ρ T,
        IsSkewSymmRMatrix (oOperatorRMatrix ρ T) ∧ SatisfiesMalcevYBE (oOperatorRMatrix ρ T),
        IsMalcevOOp (dualRep (adRep K (MalcevSemidirect (abelianizeRep (dualRep ρ)) (1 : K))))
          (rToLinearMap (oOperatorRMatrix ρ T)) ] :=
  satisfiesMalcevYBE_oOperatorRMatrix_tfae hρ T

end SemidirectOOperatorMYBE

/-! ### 5. Domain-Authentic Non-Lie Split Octonion Witnesses -/

section OctonionWitnesses

private def octE0 : AltMalcev (TauCeti.Octonion ℚ) := AltMalcev.of ⟨0, 0, ![1, 0, 0], 0⟩
private def octE1 : AltMalcev (TauCeti.Octonion ℚ) := AltMalcev.of ⟨1, -1, 0, 0⟩
private def octX0 : AltMalcev (TauCeti.Octonion ℚ) := AltMalcev.of ⟨0, 0, 0, ![1, 0, 0]⟩
private def octY0 : AltMalcev (TauCeti.Octonion ℚ) := AltMalcev.of ⟨0, 1, 0, 0⟩

private def octRB : AltMalcev (TauCeti.Octonion ℚ) →ₗ[ℚ] AltMalcev (TauCeti.Octonion ℚ) where
  toFun x := x.toRing.w 0 • octE0
  map_add' _ _ := by simp [add_smul]
  map_smul' _ _ := by simp [mul_smul]

@[simp] private lemma octRB_apply (x : AltMalcev (TauCeti.Octonion ℚ)) :
    octRB x = x.toRing.w 0 • octE0 := rfl

private lemma oct_lie_w0 (y : AltMalcev (TauCeti.Octonion ℚ)) : (⁅octE0, y⁆).toRing.w 0 = 0 := by
  simp [AltMalcev.lie_def, octE0, cross_apply]

private lemma octRB_isMalcevRotaBaxterOp : IsMalcevRotaBaxterOp (0 : ℚ) octRB := by
  rw [isMalcevRotaBaxterOp_zero_iff]
  intro x y
  simp only [octRB_apply, MalcevAlgebra.smul_lie, MalcevAlgebra.lie_smul, MalcevRing.lie_self,
    smul_zero]
  rw [MalcevRing.lie_skew x octE0]
  have hw : (x.toRing.w 0 • ⁅octE0, y⁆ + y.toRing.w 0 • -⁅octE0, x⁆).toRing.w 0 = 0 := by
    simp only [AltMalcev.toRing_add, AltMalcev.toRing_smul, AltMalcev.toRing_neg,
      TauCeti.Octonion.add_w, TauCeti.Octonion.smul_w, TauCeti.Octonion.neg_w, Pi.add_apply,
      Pi.smul_apply, Pi.neg_apply, oct_lie_w0, smul_zero, neg_zero, add_zero]
  rw [hw, zero_smul]

private def octAlphaA : Module.Dual ℚ (AltMalcev (TauCeti.Octonion ℚ)) where
  toFun x := x.toRing.a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def octAlphaV0 : Module.Dual ℚ (AltMalcev (TauCeti.Octonion ℚ)) where
  toFun x := x.toRing.v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def octLinearEquiv : TauCeti.Octonion ℚ ≃ₗ[ℚ] AltMalcev (TauCeti.Octonion ℚ) where
  toFun := AltMalcev.of
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := AltMalcev.toRing
  left_inv _ := rfl
  right_inv _ := rfl

private lemma octE1_lie_octE0 : ⁅octE1, octE0⁆ = (2 : ℚ) • octE0 := by
  rw [AltMalcev.lie_def]
  change AltMalcev.of (octE1.toRing * octE0.toRing - octE0.toRing * octE1.toRing) =
    AltMalcev.of ((2 : ℚ) • octE0.toRing)
  congr 1
  refine TauCeti.Octonion.ext ?_ ?_ (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp [octE1, octE0]
  · simp [octE1, octE0]
  · fin_cases i <;> simp [octE1, octE0]; norm_num
  · fin_cases i <;> simp [octE1, octE0]

private lemma octRB_ne_zero : octRB ≠ 0 := by
  intro h0
  have hval := congrArg (fun f : AltMalcev (TauCeti.Octonion ℚ) →ₗ[ℚ]
      AltMalcev (TauCeti.Octonion ℚ) ↦ (f octX0).toRing.v 0) h0
  have hl : (octRB octX0).toRing.v 0 = 1 := by simp [octX0, octE0]
  have hr : ((0 : AltMalcev (TauCeti.Octonion ℚ) →ₗ[ℚ]
      AltMalcev (TauCeti.Octonion ℚ)) octX0).toRing.v 0 = 0 := rfl
  rw [hl, hr] at hval
  norm_num at hval

/-- Madariaga's theorem on the non-Lie split octonion Malcev algebra
`AltMalcev (TauCeti.Octonion ℚ)`: there exists a nonzero weight-0 Rota–Baxter operator `P` whose
induced `PreMalcevRing` and `PreMalcevAlgebra` operations on `RotaBaxterPreMalcev P` are
non-commutative and non-associative. -/
theorem exists_nontrivial_rotaBaxterPreMalcev_octonion :
    ∃ (P : AltMalcev (TauCeti.Octonion ℚ) →ₗ[ℚ] AltMalcev (TauCeti.Octonion ℚ))
      (hP : IsMalcevRotaBaxterOp (0 : ℚ) P),
      let instR := PreMalcevRing.ofRotaBaxter (R := ℚ)
        (A := AltMalcev (TauCeti.Octonion ℚ))
        (@AltMalcev.satisfiesSagle (TauCeti.Octonion ℚ) _ _) hP
      P ≠ 0 ∧
      (∃ x y : RotaBaxterPreMalcev P,
        @PreMalcevRing.tri _ instR x y ≠ @PreMalcevRing.tri _ instR y x) ∧
      (∃ x y z : RotaBaxterPreMalcev P,
        @PreMalcevRing.tri _ instR (@PreMalcevRing.tri _ instR x y) z ≠
          @PreMalcevRing.tri _ instR x (@PreMalcevRing.tri _ instR y z)) := by
  refine ⟨octRB, octRB_isMalcevRotaBaxterOp, octRB_ne_zero, ?_, ?_⟩
  · refine ⟨RotaBaxterPreMalcev.of octRB octX0, RotaBaxterPreMalcev.of octRB octY0, fun htri ↦ ?_⟩
    rw [RotaBaxterPreMalcev.tri_ofRotaBaxter, RotaBaxterPreMalcev.tri_ofRotaBaxter] at htri
    have hv := congrArg (fun u : RotaBaxterPreMalcev octRB ↦ u.toMalcev.toRing.v 0) htri
    simp only [RotaBaxterPreMalcev.toMalcev_of] at hv
    have hL : (⁅octRB octX0, octY0⁆).toRing.v 0 = 1 := by
      have : octRB octX0 = octE0 := by simp [octX0]
      rw [this, AltMalcev.lie_def]
      simp [octE0, octY0]
    have hR : (⁅octRB octY0, octX0⁆).toRing.v 0 = 0 := by
      have : octRB octY0 = 0 := by simp [octY0]
      rw [this, MalcevRing.zero_lie]
      rfl
    rw [hL, hR] at hv
    norm_num at hv
  · refine ⟨RotaBaxterPreMalcev.of octRB octX0, RotaBaxterPreMalcev.of octRB octX0,
      RotaBaxterPreMalcev.of octRB octX0, fun hassoc ↦ ?_⟩
    simp_rw [RotaBaxterPreMalcev.tri_ofRotaBaxter] at hassoc
    have hv := congrArg (fun u : RotaBaxterPreMalcev octRB ↦ u.toMalcev.toRing.v 0) hassoc
    simp only [RotaBaxterPreMalcev.toMalcev_of] at hv
    have hp0 : octRB octX0 = octE0 := by simp [octX0]
    have hp1 : octRB ⁅octE0, octX0⁆ = 0 := by rw [octRB_apply, oct_lie_w0, zero_smul]
    have hR : (⁅octE0, ⁅octE0, octX0⁆⁆).toRing.v 0 = -2 := by
      have hbr : ⁅octE0, octX0⁆ = octE1 := by
        rw [AltMalcev.lie_def]
        congr 1
        refine TauCeti.Octonion.ext ?_ ?_ (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · simp [octE0, octX0]
        · simp [octE0, octX0]
        · fin_cases i <;> simp [octE0, octX0]
        · fin_cases i <;> simp [octE0, octX0]
      rw [hbr, MalcevRing.lie_skew octE0 octE1, octE1_lie_octE0]
      norm_num [octE0]
    rw [hp0, hp1, MalcevRing.zero_lie, hR] at hv
    change (0 : ℚ) = -2 at hv
    norm_num at hv

/-- On `AltMalcev (TauCeti.Octonion ℚ)`, `rPos = octE1 ⊗ₜ octE0 - octE0 ⊗ₜ octE1` is a nonzero
skew-symmetric solution of MYBE (hence `rToLinearMap rPos` is an $\mathcal{O}$-operator for
`dualRep (adRep ℚ _)`), whereas `rNeg = octE1 ⊗ₜ octE0` fails both skew-symmetry and MYBE. -/
theorem exists_nontrivial_malcevYBE_octonion :
    ∃ rPos rNeg : AltMalcev (TauCeti.Octonion ℚ) ⊗[ℚ] AltMalcev (TauCeti.Octonion ℚ),
      rPos ≠ 0 ∧ IsSkewSymmRMatrix rPos ∧ SatisfiesMalcevYBE rPos ∧
      IsMalcevOOp (dualRep (adRep ℚ (AltMalcev (TauCeti.Octonion ℚ)))) (rToLinearMap rPos) ∧
      ¬ IsSkewSymmRMatrix rNeg ∧ ¬ SatisfiesMalcevYBE rNeg := by
  have h21 : ⁅octE0, octE1⁆ = -((2 : ℚ) • octE0) := by
    rw [MalcevRing.lie_skew, octE1_lie_octE0]
  let _ : Module.Finite ℚ (AltMalcev (TauCeti.Octonion ℚ)) := Module.Finite.equiv octLinearEquiv
  let _ : Module.Free ℚ (AltMalcev (TauCeti.Octonion ℚ)) := Module.Free.of_equiv octLinearEquiv
  have hpos : SatisfiesMalcevYBE (octE1 ⊗ₜ[ℚ] octE0 - octE0 ⊗ₜ[ℚ] octE1) := by
    rw [satisfiesMalcevYBE_iff, malcevYBETensor_def]
    simp only [map_sub, LinearMap.sub_apply, mybeBracket1213_tmul, mybeBracket1223_tmul,
      mybeBracket1323_tmul, MalcevRing.lie_self, octE1_lie_octE0, h21, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    module
  have hskew : IsSkewSymmRMatrix (octE1 ⊗ₜ[ℚ] octE0 - octE0 ⊗ₜ[ℚ] octE1) :=
    isSkewSymmRMatrix_sub_swap (octE1 ⊗ₜ[ℚ] octE0)
  have ha1 : octAlphaA octE1 = 1 := rfl
  have ha0 : octAlphaA octE0 = 0 := rfl
  have hv1 : octAlphaV0 octE1 = 0 := rfl
  have hv0 : octAlphaV0 octE0 = 1 := rfl
  refine ⟨octE1 ⊗ₜ[ℚ] octE0 - octE0 ⊗ₜ[ℚ] octE1, octE1 ⊗ₜ[ℚ] octE0, ?_, hskew, hpos,
    (satisfiesMalcevYBE_iff_oOp_dualRep hskew).mp hpos, ?_, ?_⟩
  · intro h0
    have hv := congrArg (pairDualEval octAlphaA octAlphaV0) h0
    simp only [map_sub, pairDualEval_tmul, map_zero, ha1, ha0, hv1, hv0] at hv
    norm_num at hv
  · intro hns
    have hv := congrArg (pairDualEval octAlphaV0 octAlphaA) hns
    simp only [pairDualEval_malcevTensorSwap, map_neg, pairDualEval_tmul, ha1, ha0, hv1,
      hv0] at hv
    norm_num at hv
  · intro hybe
    have hv := congrArg (tripleDualEval octAlphaA octAlphaV0 octAlphaV0) hybe
    simp only [malcevYBETensor_tmul, h21, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
      map_neg, map_smul, tripleDualEval_tmul, map_zero, ha1, hv0] at hv
    norm_num at hv

/-- On `AltMalcev (TauCeti.Octonion ℚ)`, there exist linear operators `TPos` and `TNeg` such that
`TPos ≠ 0` is an $\mathcal{O}$-operator whose `oOperatorRMatrix` is a nonzero solution of MYBE in
the semidirect product, whereas `TNeg` fails both `IsMalcevOOp` and MYBE. -/
theorem exists_nontrivial_oOperatorRMatrix_octonion :
    ∃ (fin : Module.Finite ℚ (AltMalcev (TauCeti.Octonion ℚ)))
      (free : Module.Free ℚ (AltMalcev (TauCeti.Octonion ℚ)))
      (TPos TNeg : AltMalcev (TauCeti.Octonion ℚ) →ₗ[ℚ] AltMalcev (TauCeti.Octonion ℚ)),
      let _ := fin
      let _ := free
      let hrep : IsMalcevRep ℚ
          (dualRep (adRep ℚ (AltMalcev (TauCeti.Octonion ℚ)))) :=
        dualRep_isMalcevRep (adRep_isMalcevRep_of_sagle ℚ (AltMalcev (TauCeti.Octonion ℚ))
          (@AltMalcev.satisfiesSagle (TauCeti.Octonion ℚ) _ _))
      TPos ≠ 0 ∧ IsMalcevOOp (adRep ℚ _) TPos ∧
      oOperatorRMatrix (adRep ℚ _) TPos ≠ 0 ∧
      @SatisfiesMalcevYBE ℚ _ _
        (semidirectAbelianMalcevRing hrep (1 : ℚ))
        (semidirectAbelianMalcevAlgebra hrep (1 : ℚ))
        (oOperatorRMatrix (adRep ℚ _) TPos) ∧
      ¬ IsMalcevOOp (adRep ℚ _) TNeg ∧
      ¬ @SatisfiesMalcevYBE ℚ _ _
        (semidirectAbelianMalcevRing hrep (1 : ℚ))
        (semidirectAbelianMalcevAlgebra hrep (1 : ℚ))
        (oOperatorRMatrix (adRep ℚ _) TNeg) := by
  let _ : Module.Finite ℚ (AltMalcev (TauCeti.Octonion ℚ)) := Module.Finite.equiv octLinearEquiv
  let _ : Module.Free ℚ (AltMalcev (TauCeti.Octonion ℚ)) := Module.Free.of_equiv octLinearEquiv
  have hop : IsMalcevOOp (adRep ℚ _) octRB :=
    (isMalcevRotaBaxterOp_zero_iff_isMalcevOOp octRB).mp octRB_isMalcevRotaBaxterOp
  have hneg : ¬ IsMalcevOOp (adRep ℚ _)
      (LinearMap.id : AltMalcev (TauCeti.Octonion ℚ) →ₗ[ℚ] _) := by
    intro hid
    have heq := hid octE1 octE0
    simp only [LinearMap.id_apply, adRep_apply,
      MalcevRing.lie_skew octE0 octE1, sub_neg_eq_add, octE1_lie_octE0] at heq
    have hv := congrArg (fun u : AltMalcev (TauCeti.Octonion ℚ) ↦ u.toRing.v 0) heq
    simp only [octE0, AltMalcev.toRing_add, AltMalcev.toRing_smul, TauCeti.Octonion.add_v,
      TauCeti.Octonion.smul_v, Pi.add_apply, Pi.smul_apply, AltMalcev.toRing_of] at hv
    norm_num at hv
  have hSagle : SatisfiesSagle (AltMalcev (TauCeti.Octonion ℚ)) :=
    @AltMalcev.satisfiesSagle (TauCeti.Octonion ℚ) _ _
  refine ⟨inferInstance, inferInstance, octRB, LinearMap.id, octRB_ne_zero, hop, ?_,
    (satisfiesMalcevYBE_oOperatorRMatrix_iff
      (adRep_isMalcevRep_of_sagle ℚ (AltMalcev (TauCeti.Octonion ℚ)) hSagle) octRB).mpr hop,
    hneg, mt (satisfiesMalcevYBE_oOperatorRMatrix_iff
      (adRep_isMalcevRep_of_sagle ℚ (AltMalcev (TauCeti.Octonion ℚ)) hSagle)
      LinearMap.id).mp hneg⟩
  intro hr0
  have hrzero : oOperatorRMatrix (adRep ℚ _) octRB =
      oOperatorRMatrix (adRep ℚ _) (0 : AltMalcev (TauCeti.Octonion ℚ) →ₗ[ℚ] _) := by
    simpa [oOperatorRMatrix_def, oOperatorTensor_def] using hr0
  exact octRB_ne_zero (oOperatorRMatrix_injective (adRep ℚ _) hrzero)

end OctonionWitnesses

end Papers.arxiv_2206_03629
