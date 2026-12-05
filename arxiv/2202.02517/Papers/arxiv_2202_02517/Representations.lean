module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hader A. Elgendy, "On the irreducible
   representations of the Jordan triple system of $p \times q$ matrices", arXiv:2202.02517,
   https://arxiv.org/abs/2202.02517, DOI: https://doi.org/10.24330/ieja.1226320. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2202_02517.MatrixIso

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Classification of Irreducible Representations

Construction of the standard $(p + q)$-dimensional irreducible representation
$\Theta : M_{p \times q}(F) \to \mathrm{End}_F(F^{p+q})$ of the rectangular matrix Jordan triple
system $\mathcal{J}_{\mathbb{F}}$, proof that every nontrivial irreducible representation of
$\mathcal{J}_{\mathbb{F}}$ (without any a priori finite-dimensionality hypothesis) is equivalent to
$\Theta$ when $p, q > 1$ over a field $F$ with $2$ invertible (in particular, characteristic $0$),
and a counterexample showing that the irreducibility hypothesis is essential for uniqueness up to
equivalence.

## Main declarations

- `Papers.arxiv_2202_02517.stdRep`: the standard representation of $M_{p \times q}(F)$ on
  $\mathrm{Fin}(p + q) \to F$ induced by `stdMatrixHom`.
- `Papers.arxiv_2202_02517.isJordanTripleRep_stdRep`,
  `Papers.arxiv_2202_02517.stdRep_ne_zero`,
  `Papers.arxiv_2202_02517.isIrreducibleRep_stdRep`: $\Theta$ is a nontrivial irreducible
  representation for $p, q > 1$ over any field with $2$ invertible.
- `Papers.arxiv_2202_02517.repEquiv_stdRep_of_isIrreducibleRep`: every nontrivial irreducible
  representation of $M_{p \times q}(F)$ on any $F$-vector space $V$ is equivalent to `stdRep`.
- `Papers.arxiv_2202_02517.stdRepDirectSum`,
  `Papers.arxiv_2202_02517.not_repEquiv_stdRepDirectSum_stdRep`: direct-sum counterexample
  demonstrating that a nontrivial reducible representation need not be equivalent to `stdRep`.

## Source correspondence

- `Jpqxx2New.tex` (`arXiv:2202.02517`):
  - Abstract & Section 1 (uniqueness of nontrivial irreducible representations) and Corollary
    3.3 — `stdRep`, `isJordanTripleRep_stdRep`, `stdRep_ne_zero`,
    `isIrreducibleRep_stdRep`, `repEquiv_stdRep_of_isIrreducibleRep`.

## Formalization Notes

- Corollary 3.3 (, `Jpqxx2New.tex:429`) omits the adjective "irreducible" (which is
  explicitly stated in the Abstract and Introduction) and asserts uniqueness among all nontrivial
  representations. Without irreducibility, the direct sum `stdRepDirectSum` is a nontrivial
  representation inequivalent to `stdRep` (`not_repEquiv_stdRepDirectSum_stdRep`). The repaired
  uniqueness theorem `repEquiv_stdRep_of_isIrreducibleRep` includes `IsIrreducibleRep`.
-/

public section

namespace Papers.arxiv_2202_02517

open Matrix

section StandardRep

variable (F : Type*) [CommRing F] (p q : ℕ)

/-- The standard $(p+q)$-dimensional representation
$\Theta : M_{p \times q}(F) \to \mathrm{End}_F(F^{p+q})$ acting on column vectors via
$\begin{pmatrix} 0 & X \\ X^t & 0 \end{pmatrix}$. -/
noncomputable def stdRep :
    Matrix (Fin p) (Fin q) F →ₗ[F] Module.End F (Fin (p + q) → F) :=
  (Matrix.toLin' : Matrix (Fin (p + q)) (Fin (p + q)) F ≃ₗ[F]
    Module.End F (Fin (p + q) → F)).toLinearMap.comp (stdMatrixHom F p q)

/-- Action of `stdRep` on a matrix $X$ and vector $v$. -/
@[simp]
theorem stdRep_apply (X : Matrix (Fin p) (Fin q) F) (v : Fin (p + q) → F) :
    stdRep F p q X v = stdMatrixHom F p q X *ᵥ v := by rfl

/-- `stdRep` is a Jordan triple representation of $M_{p \times q}(F)$ on $F^{p+q}$. -/
theorem isJordanTripleRep_stdRep : IsJordanTripleRep (stdRep F p q) := by
  rw [isJordanTripleRep_iff, isJordanTripleHom_iff]
  intro X Y Z
  apply LinearMap.ext
  intro v
  have h := (isJordanTripleHom_iff _).mp (isJordanTripleHom_stdMatrixHom F p q) X Y Z
  rw [assocTriple_def] at h ⊢
  simp only [stdRep_apply, h, mul_apply_eq_comp, LinearMap.add_apply, add_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- `stdRep` is nontrivial whenever $F$ is nontrivial and $p, q > 0$. -/
theorem stdRep_ne_zero [Nontrivial F] (hp : 0 < p) (hq : 0 < q) : stdRep F p q ≠ 0 := by
  intro h0
  let i0 : Fin p := ⟨0, hp⟩
  let j0 : Fin q := ⟨0, hq⟩
  have hv : stdRep F p q (rectBasisUnit F p q i0 j0) (Pi.single (Fin.natAdd p j0) 1)
      (Fin.castAdd q i0) = 0 := by
    rw [h0]; simp
  rw [stdRep_apply, Matrix.mulVec_single_one] at hv
  change stdMatrixHom F p q (rectBasisUnit F p q i0 j0) (Fin.castAdd q i0) (Fin.natAdd p j0) = 0
    at hv
  rw [stdMatrixHom_apply_castAdd_natAdd, rectBasisUnit_apply] at hv
  simp at hv

end StandardRep

section IrreducibilityAndClassification

variable {F : Type*}

private def invEndSubalgebra [CommRing F] {V : Type*} [AddCommGroup V] [Module F V]
    (W : Submodule F V) : NonUnitalSubalgebra F (Module.End F V) where
  carrier := { f | ∀ w ∈ W, f w ∈ W }
  zero_mem' w _ := by simp
  add_mem' hf hg w hw := W.add_mem (hf w hw) (hg w hw)
  mul_mem' hf hg w hw := hf _ (hg w hw)
  smul_mem' c f hf w hw := W.smul_mem c (hf w hw)

private theorem liftNonUnitalAlgHom_mem_invariant [CommRing F] {p q : ℕ} {V : Type*}
    [AddCommGroup V] [Module F V] {ρ : Matrix (Fin p) (Fin q) F →ₗ[F] Module.End F V}
    (hρ : IsJordanTripleHom ρ) {W : Submodule F V} (hW : IsInvariantSubspace ρ W)
    (u : UniversalEnvelope F p q) {w : V} (hw : w ∈ W) :
    liftNonUnitalAlgHom F p q ρ hρ u w ∈ W := by
  let ρsub : Matrix (Fin p) (Fin q) F →ₗ[F] invEndSubalgebra (F := F) W :=
    { toFun := fun x ↦ ⟨ρ x, (isInvariantSubspace_iff ρ W).mp hW x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add ρ x y)
      map_smul' := fun c x ↦ Subtype.ext (map_smul ρ c x) }
  have hρsub : IsJordanTripleHom ρsub := by
    rw [isJordanTripleHom_iff]
    intro x y z
    apply Subtype.ext
    have h := (isJordanTripleHom_iff _).mp hρ x y z
    rw [assocTriple_def] at h ⊢
    exact h
  let φ : UniversalEnvelope F p q →ₙₐ[F] invEndSubalgebra (F := F) W :=
    liftNonUnitalAlgHom F p q ρsub hρsub
  let incl : invEndSubalgebra (F := F) W →ₙₐ[F] Module.End F V :=
    { toFun := Subtype.val
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have heq : incl.comp φ = liftNonUnitalAlgHom F p q ρ hρ := by
    apply nonUnitalAlgHom_ext
    intro i j
    rw [NonUnitalAlgHom.comp_apply, liftNonUnitalAlgHom_gen, liftNonUnitalAlgHom_gen]
    rfl
  have hu : liftNonUnitalAlgHom F p q ρ hρ u = (φ u).val := by
    rw [← heq]; rfl
  rw [hu]
  exact (φ u).2 w hw

private theorem lift_stdRep_eq_toLin [CommRing F] (p q : ℕ) (u : UniversalEnvelope F p q) :
    liftNonUnitalAlgHom F p q (stdRep F p q)
        ((isJordanTripleRep_iff _).mp (isJordanTripleRep_stdRep F p q)) u =
      Matrix.toLin' (toMatrixHom F p q u) := by
  let toLinHom : Matrix (Fin (p + q)) (Fin (p + q)) F →ₙₐ[F]
      Module.End F (Fin (p + q) → F) :=
    { toFun := Matrix.toLin'
      map_zero' := map_zero Matrix.toLin'
      map_add' := map_add Matrix.toLin'
      map_smul' := map_smul Matrix.toLin'
      map_mul' := fun M N ↦ Matrix.mulVecLin_mul M N }
  have hcomp : liftNonUnitalAlgHom F p q (stdRep F p q)
        ((isJordanTripleRep_iff _).mp (isJordanTripleRep_stdRep F p q)) =
      toLinHom.comp (toMatrixHom F p q) := by
    apply nonUnitalAlgHom_ext
    intro i j
    rw [NonUnitalAlgHom.comp_apply, liftNonUnitalAlgHom_gen, toMatrixHom_gen]
    apply LinearMap.ext
    intro v
    rw [stdRep_apply, stdMatrixHom_rectBasisUnit]
    rfl
  exact DFunLike.congr_fun hcomp u

/-- The standard representation `stdRep F p q` is irreducible for $p, q > 1$ over any field $F$
in which $2$ is invertible (in particular, any field of characteristic $0$). -/
theorem isIrreducibleRep_stdRep [Field F] [Invertible (2 : F)] {p q : ℕ}
    (hp : 1 < p) (hq : 1 < q) : IsIrreducibleRep (stdRep F p q) := by
  rw [isIrreducibleRep_iff]
  refine ⟨isJordanTripleRep_stdRep F p q, ?_, ?_⟩
  · have : Nonempty (Fin (p + q)) := ⟨⟨0, by omega⟩⟩
    infer_instance
  · intro W hW
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      rw [eq_top_iff]
      have hne : ∃ w ∈ W, w ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hbot
        rw [eq_bot_iff]
        intro w hw
        exact hall w hw
      rcases hne with ⟨w, hwW, hw0⟩
      have hexk : ∃ k : Fin (p + q), w k ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hw0 (funext hall)
      rcases hexk with ⟨k, hwk⟩
      have hbasis : ∀ a : Fin (p + q), Pi.single a (1 : F) ∈ W := by
        intro a
        let M : Matrix (Fin (p + q)) (Fin (p + q)) F := Matrix.single a k (w k)⁻¹
        have hmem := liftNonUnitalAlgHom_mem_invariant
          ((isJordanTripleRep_iff _).mp (isJordanTripleRep_stdRep F p q)) hW
          (fromMatrixHom F hp hq M) hwW
        rw [lift_stdRep_eq_toLin, toMatrixHom_fromMatrixHom, Matrix.toLin'_apply] at hmem
        have hvec : M *ᵥ w = Pi.single a (1 : F) := by
          ext r
          simp only [M, Matrix.mulVec, dotProduct, Matrix.single_apply, ite_mul, zero_mul,
            Pi.single_apply]
          rw [Finset.sum_eq_single k]
          · by_cases har : a = r
            · subst har; simp [inv_mul_cancel₀ hwk]
            · simp [har, Ne.symm har]
          · intro b _ hbk; simp [Ne.symm hbk]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rwa [hvec] at hmem
      intro v _
      have hv : v = ∑ a : Fin (p + q), v a • Pi.single a (1 : F) := by
        ext r
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
          mul_zero]
        rw [Finset.sum_eq_single r]
        · simp
        · intro a _ ha; simp [Ne.symm ha]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      rw [hv]
      exact W.sum_mem fun a _ ↦ W.smul_mem (v a) (hbasis a)

/-- **Uniqueness of nontrivial irreducible representations**: over any field $F$ with $2$
invertible (in particular, any field of characteristic $0$) and $p, q > 1$, every nontrivial
irreducible representation $\rho$ of $M_{p \times q}(F)$ on any $F$-vector space $V$ is
equivalent to the standard $(p+q)$-dimensional representation `stdRep F p q`. -/
theorem repEquiv_stdRep_of_isIrreducibleRep [Field F] [Invertible (2 : F)] {p q : ℕ}
    (hp : 1 < p) (hq : 1 < q) {V : Type*} [AddCommGroup V] [Module F V]
    {ρ : Matrix (Fin p) (Fin q) F →ₗ[F] Module.End F V}
    (hirr : IsIrreducibleRep ρ) (hne : ρ ≠ 0) :
    RepEquiv ρ (stdRep F p q) := by
  have hrep : IsJordanTripleHom ρ :=
    (isJordanTripleRep_iff ρ).mp ((isIrreducibleRep_iff ρ).mp hirr).1
  have hnt : Nontrivial V := ((isIrreducibleRep_iff ρ).mp hirr).2.1
  have hsub : ∀ W : Submodule F V, IsInvariantSubspace ρ W → W = ⊥ ∨ W = ⊤ :=
    ((isIrreducibleRep_iff ρ).mp hirr).2.2
  let φ : Matrix (Fin (p + q)) (Fin (p + q)) F →ₙₐ[F] Module.End F V :=
    (liftNonUnitalAlgHom F p q ρ hrep).comp (fromMatrixHom F hp hq)
  have hφ_std : ∀ X : Matrix (Fin p) (Fin q) F, φ (stdMatrixHom F p q X) = ρ X := by
    intro X
    change liftNonUnitalAlgHom F p q ρ hrep (fromMatrixHom F hp hq (stdMatrixHom F p q X)) = ρ X
    rw [← toMatrixHom_iota F p q X, fromMatrixHom_toMatrixHom, liftNonUnitalAlgHom_iota]
  let P : Module.End F V := φ 1
  have hP_comm : ∀ M : Matrix (Fin (p + q)) (Fin (p + q)) F, P * φ M = φ M * P := by
    intro M
    change φ 1 * φ M = φ M * φ 1
    rw [← map_mul, ← map_mul, one_mul, mul_one]
  have hP_inv : IsInvariantSubspace ρ (LinearMap.range P) := by
    rw [isInvariantSubspace_iff]
    rintro X _ ⟨v, rfl⟩
    refine ⟨ρ X v, ?_⟩
    have hc := congrArg (fun f : Module.End F V ↦ f v) (hP_comm (stdMatrixHom F p q X))
    simpa only [mul_apply_eq_comp, hφ_std] using hc
  have hP_ne_bot : LinearMap.range P ≠ ⊥ := by
    have hex : ∃ X : Matrix (Fin p) (Fin q) F, ∃ v : V, ρ X v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext X v
      exact hall X v
    rcases hex with ⟨X, v, hXv⟩
    intro hbot
    have hmem : ρ X v ∈ LinearMap.range P := by
      refine ⟨ρ X v, ?_⟩
      have h1 : P * φ (stdMatrixHom F p q X) = φ (stdMatrixHom F p q X) := by
        change φ 1 * φ (stdMatrixHom F p q X) = φ (stdMatrixHom F p q X)
        rw [← map_mul, one_mul]
      have h1v := congrArg (fun f : Module.End F V ↦ f v) h1
      simpa only [mul_apply_eq_comp, hφ_std] using h1v
    rw [hbot, Submodule.mem_bot] at hmem
    exact hXv hmem
  have hP_top : LinearMap.range P = ⊤ :=
    (hsub _ hP_inv).resolve_left hP_ne_bot
  have hP_id : ∀ v : V, P v = v := by
    intro v
    have hv : v ∈ LinearMap.range P := by rw [hP_top]; trivial
    rcases hv with ⟨u, rfl⟩
    have hPP : P * P = P := by change φ 1 * φ 1 = φ 1; rw [← map_mul, mul_one]
    exact congrArg (fun f : Module.End F V ↦ f u) hPP
  have h1_sum : (1 : Matrix (Fin (p + q)) (Fin (p + q)) F) =
      ∑ k : Fin (p + q), Matrix.single k k 1 := by
    ext r s
    simp only [Matrix.one_apply, Matrix.sum_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single r]
    · by_cases hrs : r = s <;> simp [hrs]
    · intro k _ hkr; simp [hkr]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hexk : ∃ k : Fin (p + q), φ (Matrix.single k k 1) v₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv₀
    calc
      v₀ = P v₀ := (hP_id v₀).symm
      _ = φ (∑ k : Fin (p + q), Matrix.single k k 1) v₀ := by rw [← h1_sum]
      _ = ∑ k : Fin (p + q), φ (Matrix.single k k 1) v₀ := by
            rw [map_sum, LinearMap.sum_apply]
      _ = 0 := Finset.sum_eq_zero fun k _ ↦ hall k
  rcases hexk with ⟨k, hwk⟩
  let w : V := φ (Matrix.single k k 1) v₀
  let ψ : (Fin (p + q) → F) →ₗ[F] V :=
    { toFun := fun c ↦ ∑ a : Fin (p + q), c a • φ (Matrix.single a k 1) w
      map_add' := fun c₁ c₂ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hmul_single : ∀ (M : Matrix (Fin (p + q)) (Fin (p + q)) F) (a : Fin (p + q)),
      M * Matrix.single a k 1 = ∑ r : Fin (p + q), M r a • Matrix.single r k 1 := by
    intro M a
    ext r s
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.single_apply]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single r]
    · by_cases hks : k = s <;> simp [hks]
    · intro r' _ hr'; simp [hr']
    · intro hr; exact absurd (Finset.mem_univ r) hr
    · intro b _ hba; simp [Ne.symm hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hψ_intertwine : ∀ (M : Matrix (Fin (p + q)) (Fin (p + q)) F) (c : Fin (p + q) → F),
      φ M (ψ c) = ψ (M *ᵥ c) := by
    intro M c
    calc
      φ M (ψ c)
        = ∑ a : Fin (p + q), c a • φ (M * Matrix.single a k 1) w := by
            simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, map_mul,
              mul_apply_eq_comp]
      _ = ∑ a : Fin (p + q), ∑ r : Fin (p + q),
            (M r a * c a) • φ (Matrix.single r k 1) w := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [hmul_single M a, map_sum, LinearMap.sum_apply, Finset.smul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [map_smul, LinearMap.smul_apply, smul_smul, mul_comm (c a) (M r a)]
      _ = ∑ r : Fin (p + q), (∑ a : Fin (p + q), M r a * c a) • φ (Matrix.single r k 1) w := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_smul]
      _ = ψ (M *ᵥ c) := rfl
  have hψ_eq : ∀ X c, ρ X (ψ c) = ψ (stdRep F p q X c) := by
    intro X c
    rw [← hφ_std X, hψ_intertwine, stdRep_apply]
  have hψ_ek : ψ (Pi.single k 1) = w := by
    have hkk : Matrix.single k k (1 : F) * Matrix.single k k (1 : F) = Matrix.single k k 1 := by
      simp
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, w]
      change (φ (Matrix.single k k 1) * φ (Matrix.single k k 1)) v₀ = φ (Matrix.single k k 1) v₀
      rw [← map_mul, hkk]
    · intro a _ hak; simp [hak]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hrange_inv : IsInvariantSubspace ρ (LinearMap.range ψ) := by
    rw [isInvariantSubspace_iff]
    rintro X _ ⟨c, rfl⟩
    exact ⟨stdRep F p q X c, (hψ_eq X c).symm⟩
  have hrange_ne_bot : LinearMap.range ψ ≠ ⊥ := by
    intro hbot
    have hwmem : w ∈ LinearMap.range ψ := ⟨Pi.single k 1, hψ_ek⟩
    rw [hbot, Submodule.mem_bot] at hwmem
    exact hwk hwmem
  have hsurj : Function.Surjective ψ := by
    rw [← LinearMap.range_eq_top]
    exact (hsub _ hrange_inv).resolve_left hrange_ne_bot
  have hker_inv : IsInvariantSubspace (stdRep F p q) (LinearMap.ker ψ) := by
    rw [isInvariantSubspace_iff]
    intro X c hc
    rw [LinearMap.mem_ker] at hc ⊢
    rw [← hψ_eq X c, hc, map_zero]
  have hker_ne_top : LinearMap.ker ψ ≠ ⊤ := by
    intro htop
    have hkmem : Pi.single k (1 : F) ∈ LinearMap.ker ψ := by rw [htop]; trivial
    rw [LinearMap.mem_ker, hψ_ek] at hkmem
    exact hwk hkmem
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot]
    exact (((isIrreducibleRep_iff _).mp (isIrreducibleRep_stdRep hp hq)).2.2 _
      hker_inv).resolve_right hker_ne_top
  exact ((repEquiv_iff (stdRep F p q) ρ).mpr
    ⟨LinearEquiv.ofBijective ψ ⟨hinj, hsurj⟩, fun X c ↦ (hψ_eq X c).symm⟩).symm

end IrreducibilityAndClassification

section DirectSumCounterexample

variable (F : Type*) [CommRing F] (p q : ℕ)

/-- Direct sum $\Theta \oplus \Theta$ of two copies of the standard representation on
$F^{p+q} \times F^{p+q}$. -/
noncomputable def stdRepDirectSum :
    Matrix (Fin p) (Fin q) F →ₗ[F] Module.End F ((Fin (p + q) → F) × (Fin (p + q) → F)) where
  toFun X := LinearMap.prodMap (stdRep F p q X) (stdRep F p q X)
  map_add' X Y := by
    apply LinearMap.ext
    rintro ⟨v₁, v₂⟩
    apply Prod.ext <;> simp
  map_smul' c X := by
    apply LinearMap.ext
    rintro ⟨v₁, v₂⟩
    apply Prod.ext <;> simp

/-- `stdRepDirectSum` is a Jordan triple representation of $M_{p \times q}(F)$. -/
theorem isJordanTripleRep_stdRepDirectSum : IsJordanTripleRep (stdRepDirectSum F p q) := by
  rw [isJordanTripleRep_iff, isJordanTripleHom_iff]
  intro X Y Z
  have h := (isJordanTripleHom_iff _).mp
    ((isJordanTripleRep_iff _).mp (isJordanTripleRep_stdRep F p q)) X Y Z
  rw [assocTriple_def] at h ⊢
  apply LinearMap.ext
  rintro ⟨v₁, v₂⟩
  have h1 := congrArg (fun f : Module.End F (Fin (p + q) → F) ↦ f v₁) h
  have h2 := congrArg (fun f : Module.End F (Fin (p + q) → F) ↦ f v₂) h
  simp only [stdRepDirectSum, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    mul_apply_eq_comp, LinearMap.prodMap_apply] at h1 h2 ⊢
  exact Prod.ext h1 h2

/-- `stdRepDirectSum` is nontrivial whenever $F$ is nontrivial and $p, q > 0$. -/
theorem stdRepDirectSum_ne_zero [Nontrivial F] (hp : 0 < p) (hq : 0 < q) :
    stdRepDirectSum F p q ≠ 0 := by
  intro h0
  apply stdRep_ne_zero F p q hp hq
  apply LinearMap.ext
  intro X
  apply LinearMap.ext
  intro v
  have h := congrArg (fun f ↦ (f X (v, 0)).1) h0
  simpa [stdRepDirectSum] using h

end DirectSumCounterexample

section DirectSumInequivalence

/-- Counterexample showing irreducibility cannot be omitted from the uniqueness of nontrivial
representations: over any field $F$ and $p, q > 0$, `stdRepDirectSum F p q` is a nontrivial
representation of $M_{p \times q}(F)$ that is not equivalent to `stdRep F p q`. -/
theorem not_repEquiv_stdRepDirectSum_stdRep (F : Type*) [Field F] {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) :
    ¬ RepEquiv (stdRepDirectSum F p q) (stdRep F p q) := by
  rw [repEquiv_iff]
  rintro ⟨e, _⟩
  have hdim := e.finrank_eq
  rw [Module.finrank_prod, Module.finrank_fin_fun] at hdim
  omega

end DirectSumInequivalence

section IntendedDomainWitness

/-- Intended-domain non-vacuity check on $F = \mathbb{Q}$, $p = 2$, $q = 3$ ($p \neq q$,
$p, q > 1$, $\mathrm{char}(\mathbb{Q}) = 0$): `stdRep ℚ 2 3` is a nontrivial irreducible
representation, while `stdRepDirectSum ℚ 2 3` is a nontrivial representation inequivalent to
`stdRep ℚ 2 3`. -/
theorem intended_domain_representations_rat_2_3 :
    IsIrreducibleRep (stdRep ℚ 2 3) ∧ stdRep ℚ 2 3 ≠ 0 ∧
      IsJordanTripleRep (stdRepDirectSum ℚ 2 3) ∧ stdRepDirectSum ℚ 2 3 ≠ 0 ∧
      ¬ RepEquiv (stdRepDirectSum ℚ 2 3) (stdRep ℚ 2 3) := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  exact ⟨isIrreducibleRep_stdRep (by decide) (by decide),
    stdRep_ne_zero ℚ 2 3 (by decide) (by decide),
    isJordanTripleRep_stdRepDirectSum ℚ 2 3,
    stdRepDirectSum_ne_zero ℚ 2 3 (by decide) (by decide),
    not_repEquiv_stdRepDirectSum_stdRep ℚ (by decide) (by decide)⟩

end IntendedDomainWitness

end Papers.arxiv_2202_02517
